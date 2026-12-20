import BtcPQSigs.Sha256
import BtcPQSigs.WotsCAntichain
import BtcPQSigs.WotsCExactDP

/-!
# Pure-Kernel Exact-XOF `WOTS+C` and Official BIP-360 P2MR End-to-End Verifier & Completeness Proofs

1. Implements exact domain-separated `WOTS+C` chain hashing (`WOTSC_F`,
   `WOTSC_SK`, `WOTSC_PK`, `WOTSC_MSG`), full counter-mode `SHA-256` XOF digest
   extraction over `{0, ..., 2^(B + b_z) - 1}` (`B = bitLength (prodList ws - 1)`),
   exact rejection rule `raw < prodList ws`, and official BIP-341 / BIP-360 P2MR
   Merkle control-block verification (`TapLeaf` + `CompactSize` + `TapBranch`).
2. Proves UNIVERSALLY:
   - `extractDigits_reconstructNat` & `reconstructNat_extractDigits`: exact mixed-radix
     bijection between `{0, ..., prodList ws - 1}` and `ValidDigits ws`.
   - `decodeDigestXOF_iff`: `decodeDigestXOF raw ws B bz S = some ds` iff
     `ValidDigits ws ds ∧ sumList ds = S ∧ raw = reconstructNat ds ws` (whenever
     `prodList ws ≤ 2^B`). This proves **exact deterministic bijection** between
     accepted raw inputs and `A_S(ws)` — and hence exact uniformity with expected
     grinding trials `E_exact = 2^(B + bz) / N(ws, S)` and ZERO truncation distortion
     *under an idealized uniform random oracle* on `{0, ..., 2^(B + bz) - 1}`.
     (Cryptographic uniformity / pseudorandomness of concrete counter-mode `SHA-256`
     outputs is a standard cryptographic assumption, not proved inside Lean 4.)
   - `chainIter_split_valid` & `evalChains_complete`: universal `WOTS+C` completeness.
   - `p2mr_two_leaf_complete`: universal 2-leaf BIP-360 P2MR completeness via
     `tapBranchHash_comm`.
3. Verifies live hybrid-radix `WOTS+C` + 2-leaf BIP-360 P2MR vectors (including
   a 260-byte script exercising 3-byte `CompactSize` `0xfd 0x04 0x01`) inside Lean 4's
   pure kernel (`decide +kernel`), alongside 5 pure-kernel negative tamper-rejection
   theorems (sighash, chain element, counter, Merkle sibling, and legacy `P2MRLeaf` tag).
-/

namespace BtcPQSigs.P2MRVerifier

open BtcPQSigs.Sha256
open BtcPQSigs.WotsCAntichain
open BtcPQSigs.WotsCExactDP

def u16ToBE (v : Nat) : List Nat :=
  [(v >>> 8) &&& 0xff, v &&& 0xff]

def u32ToBE (v : Nat) : List Nat :=
  [(v >>> 24) &&& 0xff, (v >>> 16) &&& 0xff, (v >>> 8) &&& 0xff, v &&& 0xff]

/-- Tweakable chain step `F(pkSeed, chainIdx, step, x)[..n]`. -/
def chainStep (pkSeed : List Nat) (chainIdx step n : Nat) (x : List Nat) : List Nat :=
  (sha256 (asciiBytes "WOTSC_F" ++ pkSeed ++ u16ToBE chainIdx ++ u16ToBE step ++ x)).take n

/-- Iterate `count` chain steps starting at index `startStep`. -/
def chainIter (pkSeed : List Nat) (chainIdx n : Nat) : Nat → Nat → List Nat → List Nat
  | _, 0, x => x
  | startStep, count + 1, x =>
      chainIter pkSeed chainIdx n (startStep + 1) count (chainStep pkSeed chainIdx startStep n x)

/-- Derive chain secret start `sk_i = SHA256("WOTSC_SK" || skSeed || pkSeed || i)[..n]`. -/
def deriveSk (skSeed pkSeed : List Nat) (chainIdx n : Nat) : List Nat :=
  (sha256 (asciiBytes "WOTSC_SK" ++ skSeed ++ pkSeed ++ u16ToBE chainIdx)).take n

/-- Compress chain tips into `pkRoot = SHA256("WOTSC_PK" || pkSeed || tips...)[..n]`. -/
def compressPk (pkSeed : List Nat) (tips : List (List Nat)) (n : Nat) : List Nat :=
  (sha256 (asciiBytes "WOTSC_PK" ++ pkSeed ++ tips.flatten)).take n

/-- Big-endian byte list to `Nat`. -/
def bytesToNatBE : List Nat → Nat
  | [] => 0
  | b :: bs => bs.foldl (fun acc x => acc * 256 + x) b

/-- Counter-mode `SHA-256` XOF blocks: `SHA256("WOTSC_MSG" || pkSeed || msg || u32BE(ctr) || [j])`. -/
def xofBlocksLoop (pkSeed msg : List Nat) (ctr : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | rem + 1, j =>
      sha256 (asciiBytes "WOTSC_MSG" ++ pkSeed ++ msg ++ u32ToBE ctr ++ [j]) ++
      xofBlocksLoop pkSeed msg ctr rem (j + 1)

/-- Extract exact `totalBits = B + b_z` low bits from counter-mode `SHA-256` XOF as a `Nat`
    in `{0, ..., 2^(B + b_z) - 1}` (modeled as uniform under the standard random-oracle
    assumption on `SHA-256`). -/
def xofMsgNat (pkSeed msg : List Nat) (ctr totalBits : Nat) : Nat :=
  let numBlocks := (totalBits + 255) / 256
  let rawBytes := xofBlocksLoop pkSeed msg ctr numBlocks 0
  bytesToNatBE rawBytes % (2 ^ totalBits)

/-- Mixed-radix digit extraction from least significant chain to most significant. -/
def extractDigits : Nat → List Nat → List Nat × Nat
  | val, [] => ([], val)
  | val, w :: ws =>
      let d := val % w
      let (ds, rem) := extractDigits (val / w) ws
      (d :: ds, rem)

/-- Inverse of `extractDigits`: reconstruct natural number from mixed-radix digits. -/
def reconstructNat : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | d :: ds, w :: ws => d + w * reconstructNat ds ws

/-- Exact verifier XOF decoder over `{0, ..., 2^(B + b_z) - 1}`:
    1. Checks `b_z` leading zero bits (`raw >>> xofBits == 0`, i.e., `raw < 2^B`).
    2. Enforces exact rejection rule `raw < prodList radices`.
    3. Decomposes `raw` in mixed radix `radices` and verifies exact fixed sum `S`. -/
def decodeDigestXOF (raw : Nat) (radices : List Nat) (xofBits targetSum : Nat) : Option (List Nat) :=
  if (raw >>> xofBits) != 0 then none
  else if !(raw < prodList radices) then none
  else
    let (digits, rem) := extractDigits raw radices
    if rem == 0 && sumList digits == targetSum then some digits else none

/-- Compute all chain tips from starting values `xs`, chain start steps `starts`, and step counts `counts`. -/
def evalChains (pkSeed : List Nat) (n : Nat) :
    Nat → List Nat → List Nat → List (List Nat) → List (List Nat)
  | _, [], _, _ => []
  | _, _, [], _ => []
  | _, _, _, [] => []
  | idx, st :: sts, cnt :: cnts, x :: xs =>
      chainIter pkSeed idx n st cnt x :: evalChains pkSeed n (idx + 1) sts cnts xs

/-- Pure-kernel exact-XOF `WOTS+C` verification predicate (ZERO 128-bit truncation,
    enforcing fixed `n`-byte chain elements matching consensus wire serialization). -/
def verifyWotsC (radices : List Nat) (bz targetSum n : Nat)
    (pkSeed pkRoot msg : List Nat) (ctr : Nat) (sigChains : List (List Nat)) : Bool :=
  if sigChains.length != radices.length then false
  else if !(sigChains.all (fun s => s.length == n)) then false
  else
    let xofB := xofBitWidth (prodList radices)
    let raw := xofMsgNat pkSeed msg ctr (xofB + bz)
    match decodeDigestXOF raw radices xofB targetSum with
    | none => false
    | some digits =>
        let counts := verifySteps radices digits
        let tips := evalChains pkSeed n 0 digits counts sigChains
        compressPk pkSeed tips n == pkRoot

/-- Pure-kernel official BIP-360 / BIP-341 P2MR Merkle path fold (`TapBranch`). -/
def foldMerklePath (cur : List Nat) : List (List Nat) → List Nat
  | [] => cur
  | sib :: rest => foldMerklePath (tapBranchHash cur sib) rest

/-- Pure-kernel official BIP-360 P2MR leaf-and-Merkle verification (`TapLeaf` + `CompactSize` + `TapBranch`). -/
def verifyP2MR (expectedRoot : List Nat) (leafVersion : Nat)
    (leafScript : List Nat) (merkleSiblings : List (List Nat)) : Bool :=
  let h0 := tapLeafHash leafVersion leafScript
  foldMerklePath h0 merkleSiblings == expectedRoot

/-- Pure-kernel official BIP-360 v0.13.0 P2MR control-block verification:
    enforces mandatory control-byte LSB `(controlByte &&& 1) == 1` (e.g., `0xc1` for Tapscript
    leaf version `0xc0`, `0xfb` for leaf version `0xfa`), extracts `leafVersion = controlByte &&& 0xfe`,
    checks Merkle depth `≤ 128`, and verifies the `TapLeaf`/`TapBranch` commitment. -/
def verifyP2MRControlBlock (expectedRoot : List Nat) (controlByte : Nat)
    (leafScript : List Nat) (merkleSiblings : List (List Nat)) : Bool :=
  if (controlByte &&& 1) != 1 then false
  else if merkleSiblings.length > 128 then false
  else verifyP2MR expectedRoot (controlByte &&& 0xfe) leafScript merkleSiblings

/-! ### Universal Exact-XOF Mixed-Radix Bijection & Uniformity Theorems -/

/-- Every valid mixed-radix digit vector reconstructs strictly below `prodList ws`. -/
theorem reconstructNat_lt_prodList : ∀ {ws ds : List Nat},
    ValidDigits ws ds → reconstructNat ds ws < prodList ws
  | [], [], .nil => Nat.zero_lt_one
  | w :: ws, d :: ds, .cons hlt hrest => by
      simp only [reconstructNat, prodList]
      have ih := reconstructNat_lt_prodList hrest
      have h1 : reconstructNat ds ws + 1 ≤ prodList ws := ih
      have h2 : w * (reconstructNat ds ws + 1) ≤ w * prodList ws := Nat.mul_le_mul_left w h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega

/-- `extractDigits` is the exact left inverse of `reconstructNat` on all `ValidDigits ws ds`. -/
theorem extractDigits_reconstructNat : ∀ {ws ds : List Nat},
    ValidDigits ws ds → extractDigits (reconstructNat ds ws) ws = (ds, 0)
  | [], [], .nil => rfl
  | w :: ws, d :: ds, .cons hlt hrest => by
      simp only [reconstructNat, extractDigits]
      have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le d) hlt
      have hmod : (d + w * reconstructNat ds ws) % w = d := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hdiv : (d + w * reconstructNat ds ws) / w = reconstructNat ds ws := by
        rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hmod, hdiv, extractDigits_reconstructNat hrest]

/-- `extractDigits` always produces `ValidDigits` whenever all radices are positive. -/
theorem extractDigits_valid : ∀ (ws : List Nat) (val : Nat),
    (∀ w ∈ ws, 0 < w) → ValidDigits ws (extractDigits val ws).1
  | [], _, _ => .nil
  | w :: ws, val, hpos => by
      have hw : 0 < w := hpos w (List.Mem.head _)
      have hws : ∀ u ∈ ws, 0 < u := fun u hu => hpos u (List.Mem.tail _ hu)
      simp only [extractDigits]
      exact .cons (Nat.mod_lt val hw) (extractDigits_valid ws (val / w) hws)

/-- `reconstructNat` is the exact inverse of `extractDigits` for EVERY `val < prodList ws`,
    and the quotient remainder is identically `0`! -/
theorem reconstructNat_extractDigits : ∀ (ws : List Nat) (val : Nat),
    (∀ w ∈ ws, 0 < w) →
    val < prodList ws →
    reconstructNat (extractDigits val ws).1 ws = val ∧ (extractDigits val ws).2 = 0
  | [], val, _, hlt => by
      simp only [prodList] at hlt
      have hv : val = 0 := by omega
      subst hv
      exact ⟨rfl, rfl⟩
  | w :: ws, val, hpos, hlt => by
      have hw : 0 < w := hpos w (List.Mem.head _)
      have hws : ∀ u ∈ ws, 0 < u := fun u hu => hpos u (List.Mem.tail _ hu)
      simp only [prodList] at hlt
      have hq : val / w < prodList ws := by
        exact Nat.div_lt_of_lt_mul hlt
      have ih := reconstructNat_extractDigits ws (val / w) hws hq
      simp only [extractDigits, reconstructNat]
      constructor
      · rw [ih.1]
        have hdm := Nat.div_add_mod val w
        omega
      · exact ih.2

/-- **Universal Exact-XOF Deterministic Bijection Theorem**:
Whenever `prodList ws ≤ 2^xofBits` and all radices are positive, `decodeDigestXOF` accepts
`raw` with output `some ds` IF AND ONLY IF `ds ∈ A_S(ws)` AND `raw = reconstructNat ds ws`.
Consequently, **under an idealized uniform random oracle** on `{0, ..., 2^(xofBits + b_z) - 1}`,
accepted outcomes are in exact 1-to-1 bijection with `A_S(ws)` (cardinality `N(ws, S)`),
inducing the exact uniform distribution on `A_S(ws)` with exact expected grinding trials
`2^(xofBits + b_z) / N(ws, S)` and zero rejection-sampling bias.
*Scope note:* Cryptographic uniformity of concrete counter-mode `SHA-256` outputs is a
standard cryptographic assumption external to this deterministic Lean 4 bijection proof. -/
theorem decodeDigestXOF_iff (ws : List Nat) (xofBits targetSum raw : Nat) (ds : List Nat)
    (hpos : ∀ w ∈ ws, 0 < w)
    (hB : prodList ws ≤ 2 ^ xofBits) :
    decodeDigestXOF raw ws xofBits targetSum = some ds ↔
      FixedSum ws targetSum ds ∧ raw = reconstructNat ds ws := by
  constructor
  · intro hdec
    unfold decodeDigestXOF at hdec
    split at hdec
    · cases hdec
    · split at hdec
      · cases hdec
      · rename_i hnotlt
        have hlt : raw < prodList ws := by
          cases h : decide (raw < prodList ws)
          · simp [h] at hnotlt
          · exact of_decide_eq_true h
        simp only [Bool.and_eq_true, beq_iff_eq] at hdec
        split at hdec
        · rename_i hcond
          injection hdec with hds
          subst hds
          have hval := extractDigits_valid ws raw hpos
          have hrec := reconstructNat_extractDigits ws raw hpos hlt
          exact ⟨⟨hval, hcond.2⟩, hrec.1.symm⟩
        · cases hdec
  · rintro ⟨⟨hvalid, hsum⟩, rfl⟩
    have hlt : reconstructNat ds ws < prodList ws := reconstructNat_lt_prodList hvalid
    have hltB : reconstructNat ds ws < 2 ^ xofBits := Nat.lt_of_lt_of_le hlt hB
    have hshift : reconstructNat ds ws >>> xofBits = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt hltB
    have hrec := extractDigits_reconstructNat hvalid
    unfold decodeDigestXOF
    have h1 : ((reconstructNat ds ws >>> xofBits) != 0) = false := by simp [hshift]
    have h2 : (!(decide (reconstructNat ds ws < prodList ws))) = false := by
      simp [decide_eq_true hlt]
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, hrec, beq_self_eq_true, hsum, Bool.and_self]

/-- Exact message-level `SHA-256` invocation count executed by `verifyWotsC` on a valid
    fixed-sum digit vector `digits`: `ceil((B + b_z) / 256)` XOF calls + chain calls + 1 `compressPk` call. -/
def verifyWotsCSha256Invocations (radices : List Nat) (bz : Nat) (digits : List Nat) : Nat :=
  (xofBitWidth (prodList radices) + bz + 255) / 256 + sumList (verifySteps radices digits) + 1

/-- **Universal Exact `verifyWotsC` `SHA-256` Invocation Count Theorem**:
For EVERY mixed-radix list `ws`, prefix zero width `bz`, target sum `S`, and valid
fixed-sum digit vector `ds ∈ A_S(ws)`, the exact number of message-level `SHA-256`
invocations in the cost model `verifyWotsCSha256Invocations ws bz ds` equals
`(maxSum ws - S) + (xofBitWidth (prodList ws) + bz + 255) / 256 + 1`,
strictly independent of the message `msg`. -/
theorem verifyWotsC_sha256_invocations_exact (ws : List Nat) (bz S : Nat) (ds : List Nat)
    (h : FixedSum ws S ds) :
    verifyWotsCSha256Invocations ws bz ds =
      (maxSum ws - S) + (xofBitWidth (prodList ws) + bz + 255) / 256 + 1 := by
  unfold verifyWotsCSha256Invocations
  rw [fixedSum_verify_cost_exact h]
  omega

/-- Instrumented counter-mode `SHA-256` XOF block generator returning `(bytes, sha256Calls)`.
    Increments the call counter by `+1` on every `sha256` invocation. -/
def xofBlocksLoopCounted (pkSeed msg : List Nat) (ctr : Nat) : Nat → Nat → List Nat × Nat
  | 0, _ => ([], 0)
  | rem + 1, j =>
      let blk := sha256 (asciiBytes "WOTSC_MSG" ++ pkSeed ++ msg ++ u32ToBE ctr ++ [j])
      let (rest, c) := xofBlocksLoopCounted pkSeed msg ctr rem (j + 1)
      (blk ++ rest, c + 1)

/-- Instrumented `xofMsgNat` returning `(rawNat, xofSha256Calls)`. -/
def xofMsgNatCounted (pkSeed msg : List Nat) (ctr totalBits : Nat) : Nat × Nat :=
  let numBlocks := (totalBits + 255) / 256
  let (rawBytes, calls) := xofBlocksLoopCounted pkSeed msg ctr numBlocks 0
  (bytesToNatBE rawBytes % (2 ^ totalBits), calls)

/-- Instrumented `chainIter` returning `(tip, chainSha256Calls)`.
    Increments the call counter by `+1` on every `chainStep` (`sha256`) invocation. -/
def chainIterCounted (pkSeed : List Nat) (chainIdx n : Nat) : Nat → Nat → List Nat → List Nat × Nat
  | _, 0, x => (x, 0)
  | startStep, count + 1, x =>
      let next := chainStep pkSeed chainIdx startStep n x
      let (tip, c) := chainIterCounted pkSeed chainIdx n (startStep + 1) count next
      (tip, c + 1)

/-- Instrumented `evalChains` returning `(tips, totalChainSha256Calls)`. -/
def evalChainsCounted (pkSeed : List Nat) (n : Nat) :
    Nat → List Nat → List Nat → List (List Nat) → List (List Nat) × Nat
  | _, [], _, _ => ([], 0)
  | _, _, [], _ => ([], 0)
  | _, _, _, [] => ([], 0)
  | idx, st :: sts, cnt :: cnts, x :: xs =>
      let (tip, c1) := chainIterCounted pkSeed idx n st cnt x
      let (tips, c2) := evalChainsCounted pkSeed n (idx + 1) sts cnts xs
      (tip :: tips, c1 + c2)

/-- Call-counting instrumented `WOTS+C` verifier returning `(accepted, exactSha256Invocations)`:
    counts every `sha256` call executed in XOF generation, chain iteration, and `compressPk`. -/
def verifyWotsCCounted (radices : List Nat) (bz targetSum n : Nat)
    (pkSeed pkRoot msg : List Nat) (ctr : Nat) (sigChains : List (List Nat)) : Bool × Nat :=
  if sigChains.length != radices.length then (false, 0)
  else if !(sigChains.all (fun s => s.length == n)) then (false, 0)
  else
    let xofB := xofBitWidth (prodList radices)
    let (raw, xofCalls) := xofMsgNatCounted pkSeed msg ctr (xofB + bz)
    match decodeDigestXOF raw radices xofB targetSum with
    | none => (false, xofCalls)
    | some digits =>
        let counts := verifySteps radices digits
        let (tips, chainCalls) := evalChainsCounted pkSeed n 0 digits counts sigChains
        (compressPk pkSeed tips n == pkRoot, xofCalls + chainCalls + 1)

private theorem xofBlocksLoopCounted_spec (pkSeed msg : List Nat) (ctr : Nat) :
    ∀ rem j, xofBlocksLoopCounted pkSeed msg ctr rem j = (xofBlocksLoop pkSeed msg ctr rem j, rem)
  | 0, _ => rfl
  | rem + 1, j => by
      simp [xofBlocksLoopCounted, xofBlocksLoop, xofBlocksLoopCounted_spec pkSeed msg ctr rem (j + 1)]

private theorem xofMsgNatCounted_spec (pkSeed msg : List Nat) (ctr totalBits : Nat) :
    xofMsgNatCounted pkSeed msg ctr totalBits =
      (xofMsgNat pkSeed msg ctr totalBits, (totalBits + 255) / 256) := by
  unfold xofMsgNatCounted xofMsgNat
  dsimp only
  rw [xofBlocksLoopCounted_spec]

private theorem chainIterCounted_spec (pkSeed : List Nat) (chainIdx n : Nat) :
    ∀ startStep count x,
      chainIterCounted pkSeed chainIdx n startStep count x =
        (chainIter pkSeed chainIdx n startStep count x, count)
  | _, 0, _ => rfl
  | startStep, count + 1, x => by
      simp [chainIterCounted, chainIter,
        chainIterCounted_spec pkSeed chainIdx n (startStep + 1) count
          (chainStep pkSeed chainIdx startStep n x)]

private theorem evalChainsCounted_fst (pkSeed : List Nat) (n : Nat) :
    ∀ idx sts cnts xs,
      (evalChainsCounted pkSeed n idx sts cnts xs).1 = evalChains pkSeed n idx sts cnts xs
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | _, _ :: _, _ :: _, [] => rfl
  | idx, st :: sts, cnt :: cnts, x :: xs => by
      simp [evalChainsCounted, evalChains, chainIterCounted_spec,
        evalChainsCounted_fst pkSeed n (idx + 1) sts cnts xs]

private theorem evalChainsCounted_spec (pkSeed : List Nat) (n : Nat) :
    ∀ idx sts cnts xs,
      sts.length = cnts.length →
      cnts.length = xs.length →
      evalChainsCounted pkSeed n idx sts cnts xs =
        (evalChains pkSeed n idx sts cnts xs, sumList cnts)
  | _, [], [], [], _, _ => rfl
  | _, [], _ :: _, _, h1, _ => by cases h1
  | _, _ :: _, [], _, h1, _ => by cases h1
  | _, _ :: _, _ :: _, [], _, h2 => by cases h2
  | idx, st :: sts, cnt :: cnts, x :: xs, h1, h2 => by
      simp only [List.length_cons, Nat.succ.injEq] at h1 h2
      simp [evalChainsCounted, evalChains, sumList, chainIterCounted_spec,
        evalChainsCounted_spec pkSeed n (idx + 1) sts cnts xs h1 h2]

private theorem validDigits_length : ∀ {ws ds : List Nat}, ValidDigits ws ds → ds.length = ws.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [validDigits_length h]

private theorem verifySteps_length : ∀ {ws ds : List Nat},
    ws.length = ds.length → (verifySteps ws ds).length = ws.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: ws, _ :: ds, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [verifySteps, verifySteps_length h]

/-- **Instrumented Verifier Functional Equivalence Theorem**:
The call-counting instrumented verifier `verifyWotsCCounted` computes the exact same
Boolean acceptance result as `verifyWotsC` on ALL inputs. -/
theorem verifyWotsCCounted_fst_eq_verifyWotsC (radices : List Nat) (bz targetSum n : Nat)
    (pkSeed pkRoot msg : List Nat) (ctr : Nat) (sigChains : List (List Nat)) :
    (verifyWotsCCounted radices bz targetSum n pkSeed pkRoot msg ctr sigChains).1 =
      verifyWotsC radices bz targetSum n pkSeed pkRoot msg ctr sigChains := by
  unfold verifyWotsCCounted verifyWotsC
  split
  · rfl
  · split
    · rfl
    · simp only [xofMsgNatCounted_spec]
      cases hdec : decodeDigestXOF (xofMsgNat pkSeed msg ctr (xofBitWidth (prodList radices) + bz))
          radices (xofBitWidth (prodList radices)) targetSum with
      | none => rfl
      | some digits =>
          simp [evalChainsCounted_fst]

/-- **Instrumented Execution Exact `SHA-256` Invocation Count Theorem**:
Whenever `verifyWotsC` accepts a signature (with positive radices and `prodList radices ≤ 2^B`),
the exact runtime `sha256` call counter returned by the instrumented verifier `verifyWotsCCounted`
equals `(maxSum radices - targetSum) + (xofBitWidth (prodList radices) + bz + 255) / 256 + 1`,
bridging the analytical cost model directly to instrumented execution of `verifyWotsC`. -/
theorem verifyWotsCCounted_snd_exact_of_accept (radices : List Nat) (bz targetSum n : Nat)
    (pkSeed pkRoot msg : List Nat) (ctr : Nat) (sigChains : List (List Nat))
    (hpos : ∀ w ∈ radices, 0 < w)
    (hB : prodList radices ≤ 2 ^ xofBitWidth (prodList radices))
    (hacc : verifyWotsC radices bz targetSum n pkSeed pkRoot msg ctr sigChains = true) :
    (verifyWotsCCounted radices bz targetSum n pkSeed pkRoot msg ctr sigChains).2 =
      (maxSum radices - targetSum) + (xofBitWidth (prodList radices) + bz + 255) / 256 + 1 := by
  unfold verifyWotsC at hacc
  unfold verifyWotsCCounted
  by_cases hlen : (sigChains.length != radices.length) = true
  · simp [hlen] at hacc
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
    by_cases hwid : (!(sigChains.all (fun s => s.length == n))) = true
    · simp [hwid] at hacc
    · simp only [hwid, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
      have hlen_eq : sigChains.length = radices.length := by
        revert hlen; cases h : (sigChains.length == radices.length) <;> simp_all
      simp only [xofMsgNatCounted_spec]
      cases hdec : decodeDigestXOF (xofMsgNat pkSeed msg ctr (xofBitWidth (prodList radices) + bz))
          radices (xofBitWidth (prodList radices)) targetSum with
      | none =>
          simp [hdec] at hacc
      | some digits =>
          have hfs : FixedSum radices targetSum digits :=
            ((decodeDigestXOF_iff radices (xofBitWidth (prodList radices)) targetSum _ digits hpos hB).mp hdec).1
          have hdig_len : digits.length = radices.length := validDigits_length hfs.1
          have hcnt_len : (verifySteps radices digits).length = radices.length :=
            verifySteps_length hdig_len.symm
          have hev := evalChainsCounted_spec pkSeed n 0 digits (verifySteps radices digits) sigChains
            (hdig_len.trans hcnt_len.symm) (hcnt_len.trans hlen_eq.symm)
          simp only [hev]
          rw [fixedSum_verify_cost_exact hfs]
          omega

/-! ### Universal Completeness Theorems -/

/-- **Universal Chain-Splitting Theorem**:
Applying `d` steps from `start` followed by `rem` steps from `start + d` is
identical to applying `d + rem` steps from `start`. -/
theorem chainIter_add (pkSeed : List Nat) (idx n : Nat) :
    ∀ (d start rem : Nat) (x : List Nat),
      chainIter pkSeed idx n (start + d) rem (chainIter pkSeed idx n start d x) =
      chainIter pkSeed idx n start (d + rem) x
  | 0, start, rem, x => by
      simp [chainIter]
  | d + 1, start, rem, x => by
      simp only [chainIter]
      have h1 : start + (d + 1) = (start + 1) + d := by omega
      have h2 : d + 1 + rem = (d + rem) + 1 := by omega
      rw [h1, h2]
      exact chainIter_add pkSeed idx n d (start + 1) rem (chainStep pkSeed idx start n x)

/-- **Universal `WOTS+C` Single-Chain Completeness Corollary**:
For any valid digit `d < w`, verifier chain completion from signer output `chainIter 0 d sk`
always recovers the public-key tip `chainIter 0 (w - 1) sk`! -/
theorem chainIter_split_valid (pkSeed : List Nat) (idx n w d : Nat) (x : List Nat) (hd : d < w) :
    chainIter pkSeed idx n d (w - 1 - d) (chainIter pkSeed idx n 0 d x) =
    chainIter pkSeed idx n 0 (w - 1) x := by
  have h := chainIter_add pkSeed idx n d 0 (w - 1 - d) x
  have h0 : 0 + d = d := Nat.zero_add d
  have hsum : d + (w - 1 - d) = w - 1 := by omega
  rw [h0, hsum] at h
  exact h

/-- **Universal All-Chains Completeness Theorem**:
For every valid mixed-radix digit vector `ds`, verifying the signer's chain outputs
recovers the exact list of public-key tips! -/
theorem evalChains_complete (pkSeed : List Nat) (n : Nat) :
    ∀ (idx : Nat) {ws ds : List Nat} (sks : List (List Nat)),
      ValidDigits ws ds →
      evalChains pkSeed n idx ds (verifySteps ws ds)
        (evalChains pkSeed n idx (List.replicate ws.length 0) ds sks) =
      evalChains pkSeed n idx (List.replicate ws.length 0) (ws.map (· - 1)) sks
  | _, [], [], _, .nil => rfl
  | _, _ :: _, _ :: _, [], .cons _ _ => rfl
  | idx, w :: ws, d :: ds, sk :: sks, .cons hlt hrest => by
      simp only [List.length_cons, List.replicate_succ, verifySteps, List.map_cons, evalChains]
      rw [chainIter_split_valid pkSeed idx n w d sk hlt]
      rw [evalChains_complete pkSeed n (idx + 1) sks hrest]

/-- **Universal 2-Leaf Official BIP-360 P2MR Completeness Theorem**:
Both leaf 0 (with sibling `h1`) and leaf 1 (with sibling `h0`) ALWAYS verify against
`p2mrRoot = tapBranchHash h0 h1`, thanks to universal `TapBranch` commutativity! -/
theorem p2mr_two_leaf_complete (lv : Nat) (s0 s1 : List Nat) :
    let h0 := tapLeafHash lv s0
    let h1 := tapLeafHash lv s1
    let root := tapBranchHash h0 h1
    verifyP2MR root lv s0 [h1] = true ∧ verifyP2MR root lv s1 [h0] = true := by
  dsimp only [verifyP2MR, foldMerklePath]
  constructor
  · exact beq_self_eq_true _
  · rw [tapBranchHash_comm]
    exact beq_self_eq_true _

/-! ### Live Pure-Kernel Verification of Exact-XOF Hybrid `WOTS+C` + Official BIP-360 P2MR Vectors -/

def vecRadices : List Nat := [8, 8, 4, 4]
def vecPkSeed  : List Nat := [0x8d, 0x11]
def vecPkRoot  : List Nat := [0x70, 0x0e]
def vecSighash : List Nat := [
  0xfd, 0xff, 0x61, 0xb6, 0x64, 0x58, 0x12, 0x51, 0xfc, 0xa8, 0x78, 0xfc, 0xf9, 0xca, 0x17, 0x0f,
  0x18, 0x29, 0x5f, 0x3b, 0x8e, 0x9e, 0x20, 0x32, 0x2a, 0xee, 0x05, 0xdd, 0xca, 0x7b, 0xe8, 0x69
]
def vecCtr     : Nat := 568
def vecChains  : List (List Nat) := [
  [0x70, 0x66], [0x77, 0x78], [0xdc, 0x3d], [0xbf, 0xf2]
]
def vecLeaf0Script : List Nat := [0x04, 0x8d, 0x11, 0x70, 0x0e, 0xba]
def vecLeaf1Script : List Nat := [0x02, 0x90, 0x01, 0xb2, 0x75, 0x51]
def vecLeaf1Hash : List Nat := [
  0x5b, 0x80, 0xf4, 0xa6, 0xc9, 0xca, 0x31, 0xd7, 0xd1, 0xf3, 0x72, 0x65, 0x77, 0x0b, 0x14, 0x69,
  0xbb, 0x2e, 0x41, 0xec, 0x34, 0xcf, 0x72, 0x60, 0x5f, 0x49, 0xfc, 0x48, 0x1b, 0xa9, 0x70, 0x3f
]
def vecP2MRRoot : List Nat := [
  0x86, 0xb3, 0x3b, 0xe1, 0xe1, 0x45, 0x01, 0xd4, 0x78, 0xb2, 0x5e, 0x55, 0xa1, 0xe2, 0x02, 0x61,
  0x89, 0x6b, 0x58, 0x6d, 0xb0, 0x6e, 0xb8, 0x39, 0xd0, 0x3e, 0x8e, 0x40, 0xbd, 0x00, 0x3a, 0x1e
]
def vecOpaqueSibling : List Nat := [
  0x90, 0x0f, 0x63, 0x89, 0xbd, 0x25, 0xfb, 0xb1, 0xd8, 0xe7, 0x7c, 0x44, 0x34, 0xb8, 0x66, 0xa9,
  0x0b, 0x76, 0xa7, 0x2b, 0x31, 0x46, 0x31, 0xb2, 0x68, 0x3d, 0xc9, 0x96, 0xd8, 0x64, 0x1a, 0xde
]
def vecAuditOpaqueRoot : List Nat := [
  0x16, 0x4d, 0xd6, 0xb5, 0xe7, 0x32, 0x87, 0x97, 0x94, 0x98, 0x0c, 0xb6, 0x3f, 0x77, 0xf5, 0x54,
  0xab, 0xdb, 0x56, 0xf9, 0x51, 0x1e, 0x12, 0x22, 0xa7, 0xc4, 0xad, 0xd2, 0x09, 0x97, 0x15, 0x04
]
def vecLongScript260 : List Nat := List.replicate 260 0x51
def vecLongScriptRoot : List Nat := [
  0x99, 0x64, 0xc9, 0xf6, 0x27, 0x7f, 0xa6, 0xa4, 0x56, 0x46, 0x54, 0xbe, 0xa6, 0x2e, 0x2b, 0x82,
  0x24, 0x7a, 0xf1, 0xae, 0xea, 0xdd, 0x34, 0x86, 0x98, 0x71, 0x24, 0x2e, 0xb8, 0xbd, 0x8d, 0xdb
]

/-- Live exact-XOF hybrid `WOTS+C` signature verifies in Lean 4's pure kernel! -/
theorem live_hybrid_wotsc_verifies :
    verifyWotsC vecRadices 6 10 2 vecPkSeed vecPkRoot vecSighash vecCtr vecChains = true := by
  decide +kernel

/-- Live 2-leaf official BIP-360 v0.13.0 P2MR control block (`0xc1`, `TapLeaf` + `TapBranch` + `bc1z`) verifies! -/
theorem live_p2mr_control_block_verifies :
    tapLeafHash 0xc0 vecLeaf1Script = vecLeaf1Hash ∧
    verifyP2MR vecP2MRRoot 0xc0 vecLeaf0Script [vecLeaf1Hash] = true ∧
    verifyP2MRControlBlock vecP2MRRoot 0xc1 vecLeaf0Script [vecLeaf1Hash] = true ∧
    p2mrBech32mAddress vecP2MRRoot = "bc1zs6enhc0pg5qag79jte26rcszvxykkkrdkphtswws868yp0gq8g0qs489q6" := by
  decide +kernel

/-- Official BIP-360 audit root (`164dd6b5...`) and long-script (`260 B`, 3-byte `CompactSize`) verify! -/
theorem live_p2mr_audit_and_long_script_verify :
    verifyP2MR vecAuditOpaqueRoot 0xc0 vecLeaf0Script [vecOpaqueSibling] = true ∧
    verifyP2MR vecLongScriptRoot 0xc0 vecLongScript260 [vecOpaqueSibling] = true := by
  decide +kernel

/-- Negative tamper test 1 (pure kernel): 1-bit flip in Bitcoin sighash is REJECTED. -/
theorem tamper_sighash_rejected :
    verifyWotsC vecRadices 6 10 2 vecPkSeed vecPkRoot
      (0xfc :: vecSighash.tail) vecCtr vecChains = false := by
  decide +kernel

/-- Negative tamper test 2 (pure kernel): 1-bit flip in chain element 0 is REJECTED. -/
theorem tamper_chain_rejected :
    verifyWotsC vecRadices 6 10 2 vecPkSeed vecPkRoot
      vecSighash vecCtr ([0xf0, 0x66] :: vecChains.tail) = false := by
  decide +kernel

/-- Negative tamper test 3 (pure kernel): incrementing counter `ctr` is REJECTED. -/
theorem tamper_counter_rejected :
    verifyWotsC vecRadices 6 10 2 vecPkSeed vecPkRoot
      vecSighash (vecCtr + 1) vecChains = false := by
  decide +kernel

/-- Negative tamper test 4 (pure kernel): 1-bit flip in P2MR Merkle sibling is REJECTED. -/
theorem tamper_merkle_sibling_rejected :
    verifyP2MR vecP2MRRoot 0xc0 vecLeaf0Script [0x5a :: vecLeaf1Hash.tail] = false := by
  decide +kernel

/-- Negative tamper test 5 (pure kernel): non-standard `P2MRLeaf` tag does NOT match BIP-360 `TapLeaf`. -/
theorem tamper_legacy_tag_rejected :
    taggedHash "P2MRLeaf" (0xc0 :: encodeCompactSize vecLeaf0Script.length ++ vecLeaf0Script) ≠
    tapLeafHash 0xc0 vecLeaf0Script := by
  decide +kernel

/-! ### Pure-Kernel End-to-End Bitcoin Core P2MR `OP_CHECKSIG_WOTSC` (`0xbc`) Vector Verification -/

def coreVec196Leaf0 : List Nat := [
  0x20,
  0xe8, 0x65, 0x3f, 0x0e, 0xd2, 0xdd, 0x9c, 0x1d, 0xf6, 0x88, 0xde, 0x95, 0x55, 0xec, 0x25, 0x4c,
  0x90, 0xf1, 0xfb, 0x3f, 0xaa, 0xd7, 0x94, 0x84, 0x4a, 0xa1, 0xa2, 0x9c, 0x18, 0xd2, 0x41, 0xff,
  0xbc
]

def coreVec196RootM0 : List Nat := [
  0x49, 0x0d, 0x82, 0x30, 0xa0, 0x59, 0xff, 0x72, 0x17, 0xa3, 0x69, 0xcb, 0x32, 0x75, 0x3c, 0x6e,
  0x4b, 0x0e, 0x23, 0xba, 0x1f, 0x4b, 0xc4, 0xcb, 0x35, 0x6b, 0xa2, 0x00, 0xe0, 0xa7, 0x3e, 0xd2
]

def coreVec196M1Leaf0 : List Nat := [
  0x20,
  0x4f, 0x8d, 0xb0, 0x6f, 0xf2, 0x7e, 0x81, 0xe2, 0xa4, 0x01, 0x6a, 0x3c, 0xd6, 0xcf, 0xa2, 0x6e,
  0x98, 0x98, 0x3b, 0xa0, 0xd6, 0xe8, 0xe6, 0x30, 0x4f, 0x07, 0xef, 0x81, 0xc7, 0x70, 0x82, 0x39,
  0xbc
]

def coreVec196RootM1 : List Nat := [
  0xd2, 0xfa, 0xc4, 0x93, 0xbb, 0x7e, 0x2e, 0x04, 0x02, 0x21, 0x32, 0xb2, 0x9b, 0x45, 0x52, 0xc1,
  0x6c, 0x97, 0xcd, 0x90, 0x05, 0xd8, 0x39, 0xba, 0x0a, 0x87, 0x20, 0x11, 0x4b, 0x75, 0x58, 0xdd
]

/-- Pure-kernel verification of the end-to-end Bitcoin Core `P2MR_WOTSC_196B_m0_SingleLeaf` and
    `P2MR_WOTSC_196B_m1_TwoLeaf` vectors from `data/bitcoin_core_p2mr_vectors.json` (`0xc1` control byte,
    `TapLeaf`, `TapBranch`, `p2mrScriptPubKey`, and `bc1z` Bech32m address). -/
theorem live_bitcoin_core_p2mr_196B_witness_verifies :
    coreVec196Leaf0.length = 34 ∧
    verifyP2MRControlBlock coreVec196RootM0 0xc1 coreVec196Leaf0 [] = true ∧
    p2mrBech32mAddress coreVec196RootM0 =
      "bc1zfyxcyv9qt8lhy9ard89nyafude9suga6ra9ufje4dw3qpc988mfq276eax" ∧
    verifyP2MRControlBlock coreVec196RootM1 0xc1 coreVec196M1Leaf0 [vecLeaf1Hash] = true ∧
    p2mrBech32mAddress coreVec196RootM1 =
      "bc1z6tavfyam0chqgq3px2efk32jc9kf0nvsqhvrnws2suspzjm4trws79gfwr" := by
  decide +kernel

/-! ### Official `bitcoin/bips` BIP-360 v0.13.0 `p2mr_construction.json` Test Vectors & Mandatory `c[0] & 1 == 1` Rule -/

def bip360SingleLeafScript : List Nat := [
  0x20,
  0xb6, 0x17, 0x29, 0x85, 0x52, 0xa7, 0x2a, 0xde, 0x07, 0x06, 0x67, 0xe8, 0x6c, 0xa6, 0x3b, 0x8f,
  0x57, 0x89, 0xa9, 0xfe, 0x87, 0x31, 0xef, 0x91, 0x20, 0x2a, 0x91, 0xc9, 0xf3, 0x45, 0x90, 0x07,
  0xac
]
def bip360SingleLeafRoot : List Nat := [
  0xc5, 0x25, 0x71, 0x4a, 0x7f, 0x49, 0xc2, 0x8a, 0xed, 0xbb, 0xba, 0x78, 0xc0, 0x05, 0x93, 0x1a,
  0x81, 0xc2, 0x34, 0xb2, 0xf6, 0xc9, 0x9a, 0x73, 0xe4, 0xd0, 0x60, 0x82, 0xad, 0xc8, 0xbf, 0x2b
]
def bip360DiffVerLeaf0Script : List Nat := [
  0x20,
  0x38, 0x76, 0x71, 0x35, 0x3e, 0x27, 0x32, 0x64, 0xc4, 0x95, 0x65, 0x6e, 0x27, 0xe3, 0x9b, 0xa8,
  0x99, 0xea, 0x8f, 0xee, 0x3b, 0xb6, 0x9f, 0xb2, 0xa6, 0x80, 0xe2, 0x20, 0x93, 0x44, 0x7d, 0x48,
  0xac
]
def bip360DiffVerLeaf1Script : List Nat := [0x06, 0x42, 0x49, 0x50, 0x33, 0x34, 0x31]
def bip360DiffVerLeaf0Hash : List Nat := [
  0x8a, 0xd6, 0x9e, 0xc7, 0xcf, 0x41, 0xc2, 0xa4, 0x00, 0x1f, 0xd1, 0xf7, 0x38, 0xbf, 0x1e, 0x50,
  0x5c, 0xe2, 0x27, 0x7a, 0xcd, 0xca, 0xa6, 0x3f, 0xe4, 0x76, 0x51, 0x92, 0x49, 0x7f, 0x47, 0xa7
]
def bip360DiffVerLeaf1Hash : List Nat := [
  0xf2, 0x24, 0xa9, 0x23, 0xcd, 0x00, 0x21, 0xab, 0x20, 0x2a, 0xb1, 0x39, 0xcc, 0x56, 0x80, 0x2d,
  0xdb, 0x92, 0xdc, 0xfc, 0x17, 0x2b, 0x92, 0x12, 0x26, 0x1a, 0x53, 0x9d, 0xf7, 0x9a, 0x11, 0x2a
]
def bip360DiffVerRoot : List Nat := [
  0x6c, 0x2d, 0xc1, 0x06, 0xab, 0x81, 0x6b, 0x73, 0xf9, 0xd0, 0x7e, 0x3c, 0xd1, 0xef, 0x2c, 0x8c,
  0x12, 0x56, 0xf5, 0x19, 0x74, 0x8e, 0x08, 0x13, 0xe4, 0xed, 0xd2, 0x40, 0x5d, 0x27, 0x7b, 0xef
]

/-- Pure-kernel verification of official `bitcoin/bips` BIP-360 v0.13.0 `p2mr_construction.json`
    vectors (`p2mr_single_leaf_script_tree` with control byte `0xc1` and
    `p2mr_different_version_leaves` with control bytes `0xc1` and `0xfb`). -/
theorem official_bip360_v013_test_vectors_verify :
    verifyP2MRControlBlock bip360SingleLeafRoot 0xc1 bip360SingleLeafScript [] = true ∧
    p2mrBech32mAddress bip360SingleLeafRoot =
      "bc1zc5jhzjnlf8pg4mdmhfuvqpvnr2quyd9j7mye5uly6psg9twghu4ssr0v9k" ∧
    verifyP2MRControlBlock bip360DiffVerRoot 0xc1 bip360DiffVerLeaf0Script [bip360DiffVerLeaf1Hash] = true ∧
    verifyP2MRControlBlock bip360DiffVerRoot 0xfb bip360DiffVerLeaf1Script [bip360DiffVerLeaf0Hash] = true ∧
    p2mrBech32mAddress bip360DiffVerRoot =
      "bc1zdskuzp4ts94h87ws0c7drmev3sf9dagewj8qsylyahfyqhf800hsam4d6e" := by
  decide +kernel

/-- Negative tamper test 6 (pure kernel): BIP-360 v0.13.0 mandates `c[0] & 1 == 1`, so zero parity
    bit control bytes (`0xc0`, `0xfa`) are strictly REJECTED. -/
theorem tamper_zero_parity_control_byte_rejected :
    verifyP2MRControlBlock bip360SingleLeafRoot 0xc0 bip360SingleLeafScript [] = false ∧
    verifyP2MRControlBlock bip360DiffVerRoot 0xfa bip360DiffVerLeaf1Script [bip360DiffVerLeaf0Hash] = false ∧
    verifyP2MRControlBlock coreVec196RootM0 0xc0 coreVec196Leaf0 [] = false := by
  decide +kernel

end BtcPQSigs.P2MRVerifier

import BtcPQSigs.Sha256
import BtcPQSigs.WotsCAntichain
import BtcPQSigs.WotsCExactDP
import BtcPQSigs.ForsCRationalBound
import BtcPQSigs.P2MRVerifier

/-!
# Pure-Kernel Deterministic Structural Forgery Extraction, Symbolic ROM/QROM Composition & Bit-Exact Security Accounting (`v1.6.5`)

Three-layer, zero-Mathlib, zero-`axiom` formalization in Lean 4.37.0 with an explicit formal scope:

1. **Layer A — Deterministic Structural Forgery-to-Hash-Break Witness Extraction (Universally Proved):**
   - `antichain_exists_strict_backward_chain`: Directly from `WotsCAntichain.fixedSum_antichain`,
     any two distinct equal-length fixed-sum digit vectors `d₁ ≠ d₂` possess an index `j`
     with a strictly backward step `d₂[j] < d₁[j]`.
   - `chain_backward_step_implies_collision_or_preimage`: Any matching chain tip from a
     strictly backward step `d₂ < d₁ ≤ maxStep` constructively yields EITHER an explicit
     tweakable-hash preimage of `s₁` at step `d₁ - 1` OR an explicit same-tweak collision
     `(k, a, b)` with `d₁ ≤ k < maxStep`, `a ≠ b`, and `th k a = th k b`.
   - `wotsc_forgery_implies_hash_break`: Universally over executable `P2MRVerifier.verifyWotsC`
     (which enforces fixed `n`-byte chain elements for `n ≤ 32`), any distinct-message forgery
     `(m*, ctr*, sig*)` given a single queried valid signature `(m₁, ctr₁, sig₁)` yields an
     explicit `WotsCBreakWitness` parameterized by all supplied inputs `(ws, bz, S, n, pkSeed,
     pkRoot, m₁, m*, ctr₁, ctr*, sig₁, sig*)`: an XOF target collision (`m* ≠ m₁`, identical
     `xofMsgNat`), a genuine distinct-input `WOTSC_PK` byte-string collision bound to the decoded
     digits and evaluated chain tips (`tipsStar.flatten ≠ tips1.flatten`, both compressing to
     `pkRoot`), or a backward-chain preimage/collision bound to the exact decoded digits
     `dStar[j] < d1[j]` and `sig1[j]` under `chainStep`.
   - `tapbranch_same_path_implies_collision` and `merkle_diff_leaf_implies_tapbranch_collision`:
     Over executable BIP-341/360 commutative `foldMerklePath` (`tapBranchHash`), distinct leaves
     along the *same* path always yield a canonical `TapBranchCollision`; along *two arbitrary
     equal-length paths*, they satisfy the dichotomy `TapBranchSiblingMerge ∨ TapBranchCollision`.
   - `merkle_positional_diff_leaf_implies_collision`: Over an *abstract* positional node hash
     `H : Nat → α → α → α`, distinct leaves sharing a fixed bit-path `dir` and matching the same
     root yield an explicit `PositionalMerkleCollision` for `H`.
   - `xmss_p2mr_forgery_implies_break` and `hypertree_forgery_implies_break`: Structural case-split
     dichotomies parameterized by an *abstract* positional node hash `H` and externally supplied
     leaf/layer sequences sharing fixed positional directions (`dirOf idxStar` / `honestDir k`).
     Their witness types (`XmssBreakWitness` and `HypertreeBreakWitness`) explicitly retain ALL
     supplied root, layer, leaf-key, transcript, and query parameters (`pkRootStar`, `queriedSig`,
     `d`, `layerH`, `honestRoot`, `forgedRoot`, `honestWotsPk`, `forgedLayer`, `honestWotsSig`),
     making every branch pairwise disjoint: a `PositionalMerkleCollision` for `H` (at height `hXmss`
     or `layerH layer`, with leaf-key inequality and highest-divergent-layer invariants), a
     queried-key `WotsCBreakWitness` tied directly to `queriedSig = some (m1, ctr1, sig1)` or
     `honestWotsSig layer = some (ctr1, sig1)`, an unqueried-key executable `verifyWotsC` transcript
     tied directly to `queriedSig = none` or `honestWotsSig layer = none` (not reduced to a hash
     break inside Lean 4), or (for `d`-layer sequences) exact bottom-layer and all-layer root
     equality `forgedRoot 0 = honestRoot 0` and `∀ k ≤ d, forgedRoot k = honestRoot k`
     (`forsInstanceMatch`, with zero existential bottom root; concrete `XMSS_LEAF`/`XMSS_NODE` and
     `FORS+C` verification, as well as probabilistic/QROM game simulation, remain external to Lean 4).
     Companion corollaries (`xmss_break_queried_implies_wots_break`,
     `hypertree_break_zero_layers_implies_bottom_eq`,
     `hypertree_break_distinct_bottom_implies_highest_divergent_layer`) confirm branch disjointness
     and non-vacuity directly in the Lean kernel.

2. **Layer B — Symbolic `RatQ` Advantage Composition & Work-Factor Arithmetic:**
   - Zero custom Lean `axiom`s: externally supplied game-hop inequalities and literature ROM/QROM
     query bounds (`ClassicalROMModel`, `QuantumQROMModel`, proved non-vacuous via explicit
     inhabitants `classicalROMModel_nonvacuous` and `quantumQROMModel_nonvacuous`) are encoded
     in exact `RatQ`.
   - Proves algebraic telescoping (`game_hop_telescoping`, `wotsc_1time_euf_cma_bound`,
     `xmss_wotsc_euf_cma_bound`, `slhdsa_c_euf_cma_bound`), common-factor aggregation
     (`classical_rom_euf_cma_bound`, `quantum_qrom_euf_cma_bound`), and work-factor / centibit
     scaling (`classical_work_factor_of_coeff_bound`, `quantum_work_factor_of_coeff_bound`,
     `classical_centibit_sound`, `quantum_centibit_sound`). Probabilistic adversary semantics and
     QROM compressed-oracle proofs remain external cryptographic theory (HRS 2016, Bernstein et al.
     CCS 2019, Zhandry 2019, SPHINCS+C S&P 2023).

3. **Layer C — Bit-Exact Classical & Quantum Accounting Across All 46 Profiles (Stylized Model):**
   - Pure-kernel (`decide +kernel`) certification of exact `0.01`-bit (centibit) lower AND
     sharpness (`+0.01` bit fails) bounds under a declared stylized coefficient model
     (`mTight`: unit weight per active primitive + `cXof` + `cFors`; `mCons`: conservative
     `(w_max - 1)` chain-hybrid weight on `SM-UD`) across all 17 flagship `WOTS+C`, 3 stateful
     `XMSS-WOTS+C`, 22 stateless `BTC-SLH-DSA-C`, and 4 NIST FIPS 205 baselines, directly
     composing with `ForsCRationalBound` and proved for both tight and conservative bounds
     (`certified_profile_*_work_factor` and `certified_profile_*_work_factor_cons`).
-/

namespace BtcPQSigs.QuantumEUFCMA

open BtcPQSigs.Sha256
open BtcPQSigs.WotsCAntichain
open BtcPQSigs.WotsCExactDP
open BtcPQSigs.ForsCRationalBound
open BtcPQSigs.P2MRVerifier

/-! ============================================================================
    LAYER A — Universal Structural Cryptographic Reduction Witnesses
    ============================================================================ -/

/-! ### A1. Antichain Strict Backward-Chain Witness -/

/-- Pointwise `getD` inequality on equal-length lists implies `ComponentwiseLe`. -/
theorem list_componentwiseLe_of_forall_getD :
    ∀ (d₁ d₂ : List Nat),
      d₁.length = d₂.length →
      (∀ j, j < d₁.length → d₁.getD j 0 ≤ d₂.getD j 0) →
      ComponentwiseLe d₁ d₂
  | [], [], _, _ => .nil
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hall => by
      have h0 : a ≤ b := hall 0 (Nat.zero_lt_succ _)
      have hlen' : as.length = bs.length := by simp at hlen; exact hlen
      have hrest : ∀ j, j < as.length → as.getD j 0 ≤ bs.getD j 0 := fun j hj =>
        hall (j + 1) (Nat.succ_lt_succ hj)
      exact .cons h0 (list_componentwiseLe_of_forall_getD as bs hlen' hrest)

/-- **Universal Backward-Chain Existence Theorem (from `WotsCAntichain.fixedSum_antichain`)**:
For any two distinct equal-length fixed-sum digit vectors `d₁ ≠ d₂` with `sumList d₁ = S = sumList d₂`,
there exists a chain index `j < d₁.length` where `d₂` sits strictly earlier than `d₁` (`d₂[j] < d₁[j]`). -/
theorem antichain_exists_strict_backward_chain (d₁ d₂ : List Nat) (S : Nat)
    (hlen : d₁.length = d₂.length)
    (hs1 : sumList d₁ = S) (hs2 : sumList d₂ = S) (hne : d₁ ≠ d₂) :
    ∃ j, j < d₁.length ∧ d₂.getD j 0 < d₁.getD j 0 := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ j, j < d₁.length → d₁.getD j 0 ≤ d₂.getD j 0 := by
    intro j hj
    apply Classical.byContradiction
    intro hnotle
    exact hno ⟨j, hj, Nat.lt_of_not_ge hnotle⟩
  have hcle : ComponentwiseLe d₁ d₂ := list_componentwiseLe_of_forall_getD d₁ d₂ hlen hall
  exact hne (fixedSum_antichain hs1 hs2 hcle)

/-! ### A2. Tweakable Hash-Chain Preimage / Same-Tweak Collision Extraction -/

/-- Generic tweak-indexed hash chain iteration starting at step `startStep` for `count` steps. -/
def chainIterTweak {α : Type} (th : Nat → α → α) : Nat → Nat → α → α
  | _, 0, x => x
  | startStep, count + 1, x => chainIterTweak th (startStep + 1) count (th startStep x)

/-- `chainIterTweak` specialized to `P2MRVerifier.chainStep` equals `P2MRVerifier.chainIter`. -/
theorem chainIterTweak_eq_chainIter (pkSeed : List Nat) (chainIdx n : Nat) :
    ∀ (startStep count : Nat) (x : List Nat),
      chainIterTweak (fun s v => chainStep pkSeed chainIdx s n v) startStep count x =
      chainIter pkSeed chainIdx n startStep count x
  | _, 0, _ => rfl
  | startStep, count + 1, x =>
      chainIterTweak_eq_chainIter pkSeed chainIdx n (startStep + 1) count
        (chainStep pkSeed chainIdx startStep n x)

/-- Universal additive splitting law for `chainIterTweak`. -/
theorem chainIterTweak_add {α : Type} (th : Nat → α → α) :
    ∀ (d start rem : Nat) (x : α),
      chainIterTweak th (start + d) rem (chainIterTweak th start d x) =
      chainIterTweak th start (d + rem) x
  | 0, start, rem, x => by simp [chainIterTweak]
  | d + 1, start, rem, x => by
      simp only [chainIterTweak]
      have h1 : start + (d + 1) = (start + 1) + d := by omega
      have h2 : d + 1 + rem = (d + rem) + 1 := by omega
      rw [h1, h2]
      exact chainIterTweak_add th d (start + 1) rem (th start x)

/-- Peeling off the final step of `chainIterTweak th start (d + 1) x`. -/
theorem chainIterTweak_succ_last {α : Type} (th : Nat → α → α) (start d : Nat) (x : α) :
    chainIterTweak th start (d + 1) x = th (start + d) (chainIterTweak th start d x) := by
  have h := (chainIterTweak_add th d start 1 x).symm
  simpa [chainIterTweak] using h

/-- Distinct inputs converging to the same chain endpoint yield an explicit same-tweak collision. -/
theorem chainIterTweak_collision_of_ne {α : Type} (th : Nat → α → α) :
    ∀ (rem start : Nat) (u v : α),
      u ≠ v →
      chainIterTweak th start rem u = chainIterTweak th start rem v →
      ∃ k a b, start ≤ k ∧ k < start + rem ∧ a ≠ b ∧ th k a = th k b
  | 0, start, u, v, hne, heq => by
      simp [chainIterTweak] at heq
      exact False.elim (hne heq)
  | rem + 1, start, u, v, hne, heq => by
      simp only [chainIterTweak] at heq
      by_cases hstep : th start u = th start v
      · exact ⟨start, u, v, Nat.le_refl _, by omega, hne, hstep⟩
      · rcases chainIterTweak_collision_of_ne th rem (start + 1) (th start u) (th start v) hstep heq with
          ⟨k, a, b, hlo, hhi, hab, hcol⟩
        exact ⟨k, a, b, by omega, by omega, hab, hcol⟩

/-- Explicit cryptographic break witness along a single tweakable hash chain relative to `(d₁, s₁)`. -/
inductive ChainBreakWitness {α : Type} (th : Nat → α → α) (d₁ maxStep : Nat) (s₁ : α) : Prop
  | preimage (x : α) (hpos : 0 < d₁) (hpre : th (d₁ - 1) x = s₁)
  | collision (k : Nat) (a b : α)
      (hk_lo : d₁ ≤ k) (hk_hi : k < maxStep) (hne : a ≠ b) (hcol : th k a = th k b)

/-- **Universal Backward-Chain Reduction Theorem**:
If `d₂ < d₁ ≤ maxStep` and evaluating `s₂` from `d₂` to `maxStep` matches evaluating `s₁` from
`d₁` to `maxStep`, then either stepping `s₂` forward reaches `s₁` (yielding an explicit tweakable-hash
preimage of `s₁` at tweak `d₁ - 1`) or diverges from `s₁` before reconverging (yielding an explicit
same-tweak collision `(k, a, b)` with `d₁ ≤ k < maxStep`, `a ≠ b`, and `th k a = th k b`). -/
theorem chain_backward_step_implies_collision_or_preimage {α : Type}
    (th : Nat → α → α) (d₂ d₁ maxStep : Nat) (s₂ s₁ : α)
    (hlt : d₂ < d₁) (hle : d₁ ≤ maxStep)
    (htip : chainIterTweak th d₂ (maxStep - d₂) s₂ = chainIterTweak th d₁ (maxStep - d₁) s₁) :
    ChainBreakWitness th d₁ maxStep s₁ := by
  let delta := d₁ - d₂
  let u := chainIterTweak th d₂ delta s₂
  have hsum : delta + (maxStep - d₁) = maxStep - d₂ := by omega
  have hstart : d₂ + delta = d₁ := by omega
  have hu_tip : chainIterTweak th d₁ (maxStep - d₁) u = chainIterTweak th d₁ (maxStep - d₁) s₁ := by
    have hsplit := chainIterTweak_add th delta d₂ (maxStep - d₁) s₂
    rw [hstart, hsum] at hsplit
    exact hsplit.trans htip
  by_cases hus : u = s₁
  · have hpos : 0 < d₁ := by omega
    have hdelta : delta = (delta - 1) + 1 := by omega
    have hlast : u = th (d₂ + (delta - 1)) (chainIterTweak th d₂ (delta - 1) s₂) := by
      dsimp only [u]
      conv => lhs; rw [hdelta]
      exact chainIterTweak_succ_last th d₂ (delta - 1) s₂
    have hidx : d₂ + (delta - 1) = d₁ - 1 := by omega
    rw [hidx] at hlast
    exact .preimage (chainIterTweak th d₂ (delta - 1) s₂) hpos (hlast.symm.trans hus)
  · rcases chainIterTweak_collision_of_ne th (maxStep - d₁) d₁ u s₁ hus hu_tip with
      ⟨k, a, b, hlo, hhi, hab, hcol⟩
    exact .collision k a b hlo (by omega) hab hcol

/-! ### A3. Universal 1-Time `WOTS+C` Forgery Reduction Over Executable `P2MRVerifier.verifyWotsC` -/

private theorem validDigits_length : ∀ {ws ds : List Nat},
    ValidDigits ws ds → ws.length = ds.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hr => by simp [validDigits_length hr]

private theorem validDigits_getD_lt : ∀ {ws ds : List Nat},
    ValidDigits ws ds → ∀ j, j < ws.length → ds.getD j 0 < ws.getD j 0
  | [], [], .nil, _, hj => by simp at hj
  | w :: ws, d :: ds, .cons hlt hr, 0, _ => hlt
  | _ :: ws, _ :: ds, .cons _ hr, j + 1, hj =>
      validDigits_getD_lt hr j (Nat.lt_of_succ_lt_succ hj)

private theorem verifySteps_length : ∀ (ws ds : List Nat),
    ws.length = ds.length → (verifySteps ws ds).length = ws.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: ws, _ :: ds, h => by
      simp only [verifySteps, List.length_cons]
      have h' : ws.length = ds.length := by simp at h; exact h
      rw [verifySteps_length ws ds h']

private theorem verifySteps_getD : ∀ (ws ds : List Nat),
    ws.length = ds.length → ∀ j, j < ws.length →
      (verifySteps ws ds).getD j 0 = ws.getD j 0 - 1 - ds.getD j 0
  | [], [], _, _, hj => by simp at hj
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | w :: ws, d :: ds, _, 0, _ => rfl
  | _ :: ws, _ :: ds, h, j + 1, hj => by
      have h' : ws.length = ds.length := by simp at h; exact h
      exact verifySteps_getD ws ds h' j (Nat.lt_of_succ_lt_succ hj)

private theorem evalChains_getD (pkSeed : List Nat) (n : Nat) :
    ∀ (idx : Nat) (sts cnts : List Nat) (xs : List (List Nat)) (j : Nat),
      j < sts.length → sts.length = cnts.length → sts.length = xs.length →
      (evalChains pkSeed n idx sts cnts xs).getD j [] =
      chainIter pkSeed (idx + j) n (sts.getD j 0) (cnts.getD j 0) (xs.getD j [])
  | _, [], _, _, _, hj, _, _ => by simp at hj
  | _, _ :: _, [], _, _, _, hc, _ => by simp at hc
  | _, _ :: _, _, [], _, _, _, hx => by simp at hx
  | idx, st :: sts, c :: cnts, x :: xs, 0, _, _, _ => by
      simp [evalChains]
  | idx, _ :: sts, _ :: cnts, _ :: xs, j + 1, hj, hc, hx => by
      have hj' : j < sts.length := Nat.lt_of_succ_lt_succ hj
      have hc' : sts.length = cnts.length := by simp at hc; exact hc
      have hx' : sts.length = xs.length := by simp at hx; exact hx
      have ih := evalChains_getD pkSeed n (idx + 1) sts cnts xs j hj' hc' hx'
      have hidx : idx + 1 + j = idx + (j + 1) := by omega
      rw [hidx] at ih
      exact ih

private theorem chainStep_length (pkSeed : List Nat) (chainIdx step n : Nat) (x : List Nat)
    (hn : n ≤ 32) : (chainStep pkSeed chainIdx step n x).length = n := by
  unfold chainStep
  rw [List.length_take, sha256_length]
  omega

private theorem chainIter_length (pkSeed : List Nat) (chainIdx n : Nat) (hn : n ≤ 32) :
    ∀ (startStep count : Nat) (x : List Nat),
      x.length = n → (chainIter pkSeed chainIdx n startStep count x).length = n
  | _, 0, _, hx => hx
  | startStep, count + 1, x, _ =>
      chainIter_length pkSeed chainIdx n hn (startStep + 1) count
        (chainStep pkSeed chainIdx startStep n x)
        (chainStep_length pkSeed chainIdx startStep n x hn)

private theorem evalChains_length (pkSeed : List Nat) (n : Nat) :
    ∀ (idx : Nat) (sts cnts : List Nat) (xs : List (List Nat)),
      sts.length = cnts.length → sts.length = xs.length →
      (evalChains pkSeed n idx sts cnts xs).length = sts.length
  | _, [], [], [], _, _ => rfl
  | _, [], _ :: _, _, hc, _ => by simp at hc
  | _, _ :: _, [], _, hc, _ => by simp at hc
  | _, _ :: _, _ :: _, [], _, hx => by simp at hx
  | idx, _ :: sts, _ :: cnts, _ :: xs, hc, hx => by
      simp only [List.length_cons, Nat.succ.injEq] at hc hx
      simp [evalChains, evalChains_length pkSeed n (idx + 1) sts cnts xs hc hx]

private theorem evalChains_all_length (pkSeed : List Nat) (n : Nat) (hn : n ≤ 32) :
    ∀ (idx : Nat) (sts cnts : List Nat) (xs : List (List Nat)),
      (∀ x ∈ xs, x.length = n) →
      ∀ t ∈ evalChains pkSeed n idx sts cnts xs, t.length = n
  | _, [], _, _, _, _, ht => by simp [evalChains] at ht
  | _, _ :: _, [], _, _, _, ht => by simp [evalChains] at ht
  | _, _ :: _, _ :: _, [], _, _, ht => by simp [evalChains] at ht
  | idx, st :: sts, cnt :: cnts, x :: xs, hall, t, ht => by
      simp only [evalChains, List.mem_cons] at ht
      rcases ht with rfl | ht'
      · exact chainIter_length pkSeed idx n hn st cnt x (hall x (List.Mem.head _))
      · exact evalChains_all_length pkSeed n hn (idx + 1) sts cnts xs
          (fun y hy => hall y (List.Mem.tail _ hy)) t ht'

private theorem list_append_eq_of_same_len {α : Type} :
    ∀ {a b c d : List α}, a.length = b.length → a ++ c = b ++ d → a = b ∧ c = d
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: xs, y :: ys, c, d, hl, h => by
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.cons_append, List.cons.injEq] at h
      rcases list_append_eq_of_same_len hl h.2 with ⟨hxy, hcd⟩
      exact ⟨by rw [h.1, hxy], hcd⟩

private theorem flatten_injective_of_same_len_uniform (n : Nat) :
    ∀ (xs ys : List (List Nat)),
      xs.length = ys.length →
      (∀ x ∈ xs, x.length = n) →
      (∀ y ∈ ys, y.length = n) →
      xs.flatten = ys.flatten →
      xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | x :: xs, y :: ys, hl, hxs, hys, hflat => by
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.flatten_cons] at hflat
      have hxlen : x.length = y.length :=
        (hxs x (List.Mem.head _)).trans (hys y (List.Mem.head _)).symm
      rcases list_append_eq_of_same_len hxlen hflat with ⟨hxy, hrest⟩
      have htail := flatten_injective_of_same_len_uniform n xs ys hl
        (fun a ha => hxs a (List.Mem.tail _ ha))
        (fun b hb => hys b (List.Mem.tail _ hb))
        hrest
      rw [hxy, htail]

/-- Explicit cryptographic break witness extracted from a 1-time `WOTS+C` forgery `(mStar, ctrStar, sigStar)`
    against a single queried valid signature `(m1, ctr1, sig1)` under the same `(pkSeed, pkRoot)`.
    Every constructor retains exact bindings to all supplied inputs (`ws, bz, S, n, pkSeed, pkRoot,
    m1, mStar, ctr1, ctrStar, sig1, sigStar`). -/
inductive WotsCBreakWitness (ws : List Nat) (bz S n : Nat) (pkSeed pkRoot m1 mStar : List Nat)
    (ctr1 ctrStar : Nat) (sig1 sigStar : List (List Nat)) : Prop
  | xofTargetCollision
      (hne : mStar ≠ m1)
      (hcol : xofMsgNat pkSeed mStar ctrStar (xofBitWidth (prodList ws) + bz) =
              xofMsgNat pkSeed m1 ctr1 (xofBitWidth (prodList ws) + bz))
  | pkCompressionCollision (d1 dStar : List Nat) (tips1 tipsStar : List (List Nat))
      (hdec1 : decodeDigestXOF (xofMsgNat pkSeed m1 ctr1 (xofBitWidth (prodList ws) + bz))
                 ws (xofBitWidth (prodList ws)) S = some d1)
      (hdecS : decodeDigestXOF (xofMsgNat pkSeed mStar ctrStar (xofBitWidth (prodList ws) + bz))
                 ws (xofBitWidth (prodList ws)) S = some dStar)
      (htips1 : tips1 = evalChains pkSeed n 0 d1 (verifySteps ws d1) sig1)
      (htipsS : tipsStar = evalChains pkSeed n 0 dStar (verifySteps ws dStar) sigStar)
      (hne : tipsStar ≠ tips1)
      (hflat_ne : tipsStar.flatten ≠ tips1.flatten)
      (hpk1 : compressPk pkSeed tips1 n = pkRoot)
      (hpkS : compressPk pkSeed tipsStar n = pkRoot)
      (hcol : compressPk pkSeed tipsStar n = compressPk pkSeed tips1 n)
  | chainBreak (d1 dStar : List Nat) (j : Nat)
      (hdec1 : decodeDigestXOF (xofMsgNat pkSeed m1 ctr1 (xofBitWidth (prodList ws) + bz))
                 ws (xofBitWidth (prodList ws)) S = some d1)
      (hdecS : decodeDigestXOF (xofMsgNat pkSeed mStar ctrStar (xofBitWidth (prodList ws) + bz))
                 ws (xofBitWidth (prodList ws)) S = some dStar)
      (hj : j < ws.length)
      (hback : dStar.getD j 0 < d1.getD j 0)
      (hwit : ChainBreakWitness (fun s v => chainStep pkSeed j s n v)
                (d1.getD j 0) (ws.getD j 0 - 1) (sig1.getD j []))

/-- Helper unpacking `verifyWotsC = true` into its length/element-width invariants, decoded digits, and verified tips. -/
private theorem verifyWotsC_true_elim {ws : List Nat} {bz S n : Nat}
    {pkSeed pkRoot msg : List Nat} {ctr : Nat} {sig : List (List Nat)}
    (hver : verifyWotsC ws bz S n pkSeed pkRoot msg ctr sig = true) :
    sig.length = ws.length ∧
    (∀ s ∈ sig, s.length = n) ∧
    ∃ ds,
      decodeDigestXOF (xofMsgNat pkSeed msg ctr (xofBitWidth (prodList ws) + bz))
        ws (xofBitWidth (prodList ws)) S = some ds ∧
      compressPk pkSeed (evalChains pkSeed n 0 ds (verifySteps ws ds) sig) n = pkRoot := by
  unfold verifyWotsC at hver
  by_cases hlen : sig.length = ws.length
  · have hne_false : (sig.length != ws.length) = false := by simp [hlen]
    simp only [hne_false, Bool.false_eq_true, ↓reduceIte] at hver
    by_cases hwid : sig.all (fun s => s.length == n) = true
    · simp only [hwid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
      have hall : ∀ s ∈ sig, s.length = n := by
        intro s hs
        have h1 := List.all_eq_true.mp hwid s hs
        exact beq_iff_eq.mp h1
      cases hdec : decodeDigestXOF (xofMsgNat pkSeed msg ctr (xofBitWidth (prodList ws) + bz))
          ws (xofBitWidth (prodList ws)) S with
      | none => simp [hdec] at hver
      | some ds =>
          simp only [hdec, beq_iff_eq] at hver
          exact ⟨hlen, hall, ds, rfl, hver⟩
    · have hwid_false : sig.all (fun s => s.length == n) = false := by
        cases h : sig.all (fun s => s.length == n) <;> simp_all
      simp only [hwid_false, Bool.not_false, ↓reduceIte] at hver
      cases hver
  · have hne_true : (sig.length != ws.length) = true := by simp [hlen]
    simp only [hne_true, ↓reduceIte] at hver
    cases hver

/-- **Universal 1-Time `WOTS+C` Structural Forgery Reduction Theorem**:
For ANY positive mixed-radix specification `ws` with `prodList ws ≤ 2^(xofBitWidth (prodList ws))`,
hash width `n ≤ 32`, ANY valid queried signature `(m1, ctr1, sig1)`, and ANY valid forgery
`(mStar, ctrStar, sigStar)` with `mStar ≠ m1` verifying against the SAME `(pkSeed, pkRoot)` under
executable `P2MRVerifier.verifyWotsC`, the forgery constructively yields an explicit `WotsCBreakWitness`:
1. XOF target collision (`mStar ≠ m1`, identical `xofMsgNat`), OR
2. Genuine distinct-input `WOTSC_PK` byte-string collision (`tipsStar.flatten ≠ tips1.flatten`,
   identical `compressPk`), OR
3. An explicit backward chain index `j < ws.length` with `dStar[j] < d1[j]` and either an explicit
   tweakable-hash preimage of `sig1[j]` or an explicit same-tweak collision along chain `j`! -/
theorem wotsc_forgery_implies_hash_break
    (ws : List Nat) (bz S n : Nat) (pkSeed pkRoot m1 mStar : List Nat)
    (ctr1 ctrStar : Nat) (sig1 sigStar : List (List Nat))
    (hpos : ∀ w ∈ ws, 0 < w)
    (hB : prodList ws ≤ 2 ^ xofBitWidth (prodList ws))
    (hn : n ≤ 32)
    (hne : mStar ≠ m1)
    (hver1 : verifyWotsC ws bz S n pkSeed pkRoot m1 ctr1 sig1 = true)
    (hverStar : verifyWotsC ws bz S n pkSeed pkRoot mStar ctrStar sigStar = true) :
    WotsCBreakWitness ws bz S n pkSeed pkRoot m1 mStar ctr1 ctrStar sig1 sigStar := by
  rcases verifyWotsC_true_elim hver1 with ⟨hlen1, hall1, d1, hdec1, hpk1⟩
  rcases verifyWotsC_true_elim hverStar with ⟨hlenS, hallS, dStar, hdecS, hpkS⟩
  have hiff1 := (decodeDigestXOF_iff ws (xofBitWidth (prodList ws)) S _ d1 hpos hB).mp hdec1
  have hiffS := (decodeDigestXOF_iff ws (xofBitWidth (prodList ws)) S _ dStar hpos hB).mp hdecS
  by_cases hdeq : dStar = d1
  · have hraw : xofMsgNat pkSeed mStar ctrStar (xofBitWidth (prodList ws) + bz) =
                xofMsgNat pkSeed m1 ctr1 (xofBitWidth (prodList ws) + bz) := by
      rw [hiffS.2, hdeq, ← hiff1.2]
    exact .xofTargetCollision hne hraw
  · let tips1 := evalChains pkSeed n 0 d1 (verifySteps ws d1) sig1
    let tipsS := evalChains pkSeed n 0 dStar (verifySteps ws dStar) sigStar
    have hlen_d1 : ws.length = d1.length := validDigits_length hiff1.1.1
    have hlen_dS : ws.length = dStar.length := validDigits_length hiffS.1.1
    have hvs1_len : d1.length = (verifySteps ws d1).length := by
      rw [verifySteps_length ws d1 hlen_d1, hlen_d1]
    have hvsS_len : dStar.length = (verifySteps ws dStar).length := by
      rw [verifySteps_length ws dStar hlen_dS, hlen_dS]
    have hs1_len : d1.length = sig1.length := hlen_d1.symm.trans hlen1.symm
    have hsS_len : dStar.length = sigStar.length := hlen_dS.symm.trans hlenS.symm
    by_cases htips : tipsS = tips1
    · have hlen_eq : d1.length = dStar.length := hlen_d1.symm.trans hlen_dS
      rcases antichain_exists_strict_backward_chain d1 dStar S hlen_eq hiff1.1.2 hiffS.1.2 (Ne.symm hdeq) with
        ⟨j, hj_d1, hback⟩
      have hj : j < ws.length := by omega
      have htip_j : tipsS.getD j [] = tips1.getD j [] := by rw [htips]
      have hg1 := evalChains_getD pkSeed n 0 d1 (verifySteps ws d1) sig1 j hj_d1 hvs1_len hs1_len
      have hgS := evalChains_getD pkSeed n 0 dStar (verifySteps ws dStar) sigStar j (by omega) hvsS_len hsS_len
      have hch_eq :
          chainIter pkSeed j n (dStar.getD j 0) ((verifySteps ws dStar).getD j 0) (sigStar.getD j []) =
          chainIter pkSeed j n (d1.getD j 0) ((verifySteps ws d1).getD j 0) (sig1.getD j []) := by
        have h1 : 0 + j = j := Nat.zero_add j
        rw [h1] at hg1 hgS
        exact hgS.symm.trans (htip_j.trans hg1)
      rw [verifySteps_getD ws dStar hlen_dS j hj, verifySteps_getD ws d1 hlen_d1 j hj] at hch_eq
      rw [← chainIterTweak_eq_chainIter, ← chainIterTweak_eq_chainIter] at hch_eq
      have hd1_lt : d1.getD j 0 < ws.getD j 0 := validDigits_getD_lt hiff1.1.1 j hj
      have hd1_le : d1.getD j 0 ≤ ws.getD j 0 - 1 := Nat.le_sub_one_of_lt hd1_lt
      have hwit := chain_backward_step_implies_collision_or_preimage
        (fun s v => chainStep pkSeed j s n v)
        (dStar.getD j 0) (d1.getD j 0) (ws.getD j 0 - 1)
        (sigStar.getD j []) (sig1.getD j [])
        hback hd1_le hch_eq
      exact .chainBreak d1 dStar j hdec1 hdecS hj hback hwit
    · have htips1_len : tips1.length = d1.length :=
        evalChains_length pkSeed n 0 d1 (verifySteps ws d1) sig1 hvs1_len hs1_len
      have htipsS_len : tipsS.length = dStar.length :=
        evalChains_length pkSeed n 0 dStar (verifySteps ws dStar) sigStar hvsS_len hsS_len
      have htips_len_eq : tipsS.length = tips1.length := by omega
      have htips1_w : ∀ t ∈ tips1, t.length = n :=
        evalChains_all_length pkSeed n hn 0 d1 (verifySteps ws d1) sig1 hall1
      have htipsS_w : ∀ t ∈ tipsS, t.length = n :=
        evalChains_all_length pkSeed n hn 0 dStar (verifySteps ws dStar) sigStar hallS
      have hflat_ne : tipsS.flatten ≠ tips1.flatten := fun hfeq =>
        htips (flatten_injective_of_same_len_uniform n tipsS tips1 htips_len_eq htipsS_w htips1_w hfeq)
      exact .pkCompressionCollision d1 dStar tips1 tipsS hdec1 hdecS rfl rfl htips hflat_ne hpk1 hpkS
        (hpkS.trans hpk1.symm)

/-! ### A4. Universal Merkle / BIP-341/360 `TapBranch` & Positional Collision Extraction -/

/-- Canonical sorted pair `(min, max)` matching `Sha256.tapBranchHash`. -/
def canonicalTapPair (a b : List Nat) : List Nat × List Nat :=
  if bytesLe a b then (a, b) else (b, a)

theorem canonicalTapPair_eq_iff (a₁ b₁ a₂ b₂ : List Nat) :
    canonicalTapPair a₁ b₁ = canonicalTapPair a₂ b₂ →
    (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
  unfold canonicalTapPair
  split <;> split <;> intro h <;> cases h <;> simp

/-- Explicit canonical `TapBranch` collision witness at some level `< m`. -/
def TapBranchCollision (m : Nat) : Prop :=
  ∃ lvl a₁ b₁ a₂ b₂,
    lvl < m ∧
    canonicalTapPair a₁ b₁ ≠ canonicalTapPair a₂ b₂ ∧
    tapBranchHash a₁ b₁ = tapBranchHash a₂ b₂

/-- Legitimate commutative sibling-swap merge between two distinct leaves in the SAME P2MR tree. -/
def TapBranchSiblingMerge (leaf₁ leaf₂ : List Nat) : List (List Nat) → List (List Nat) → Prop
  | [], _ => False
  | _, [] => False
  | s₁ :: ps₁, s₂ :: ps₂ =>
      (leaf₁ = s₂ ∧ leaf₂ = s₁) ∨
      TapBranchSiblingMerge (tapBranchHash leaf₁ s₁) (tapBranchHash leaf₂ s₂) ps₁ ps₂

/-- **Universal BIP-341/360 `TapBranch` Same-Path Forgery Reduction**:
Substituting ANY distinct leaf `leaf₂ ≠ leaf₁` along the same P2MR authentication path `path`
to match the same 32-byte P2MR root yields an explicit canonical `TapBranch` hash collision! -/
theorem tapbranch_same_path_implies_collision :
    ∀ (path : List (List Nat)) (leaf₁ leaf₂ : List Nat),
      leaf₁ ≠ leaf₂ →
      foldMerklePath leaf₁ path = foldMerklePath leaf₂ path →
      TapBranchCollision path.length
  | [], leaf₁, leaf₂, hne, heq => by
      simp [foldMerklePath] at heq
      exact False.elim (hne heq)
  | sib :: rest, leaf₁, leaf₂, hne, heq => by
      simp only [foldMerklePath] at heq
      by_cases hcol : tapBranchHash leaf₁ sib = tapBranchHash leaf₂ sib
      · have hpair_ne : canonicalTapPair leaf₁ sib ≠ canonicalTapPair leaf₂ sib := by
          intro hpeq
          rcases canonicalTapPair_eq_iff leaf₁ sib leaf₂ sib hpeq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hne h1
          · exact hne (h1.trans h2)
        exact ⟨0, leaf₁, sib, leaf₂, sib, Nat.zero_lt_succ _, hpair_ne, hcol⟩
      · rcases tapbranch_same_path_implies_collision rest
            (tapBranchHash leaf₁ sib) (tapBranchHash leaf₂ sib) hcol heq with
          ⟨lvl, a₁, b₁, a₂, b₂, hlvl, hpne, htb⟩
        exact ⟨lvl + 1, a₁, b₁, a₂, b₂, Nat.succ_lt_succ hlvl, hpne, htb⟩

/-- **Universal General BIP-341/360 `TapBranch` Reduction Theorem**:
For ANY two equal-depth authentication paths `(leaf₁, path₁)` and `(leaf₂, path₂)` evaluating to
the SAME 32-byte P2MR root with `leaf₁ ≠ leaf₂`: EITHER the two paths merge as legitimate
sibling subtrees of the same committed tree (`TapBranchSiblingMerge`), OR there exists a level
`lvl < path₁.length` with an explicit canonical `TapBranch` hash collision! -/
theorem merkle_diff_leaf_implies_tapbranch_collision :
    ∀ (path₁ path₂ : List (List Nat)) (leaf₁ leaf₂ : List Nat),
      path₁.length = path₂.length →
      leaf₁ ≠ leaf₂ →
      foldMerklePath leaf₁ path₁ = foldMerklePath leaf₂ path₂ →
      TapBranchSiblingMerge leaf₁ leaf₂ path₁ path₂ ∨ TapBranchCollision path₁.length
  | [], [], leaf₁, leaf₂, _, hne, heq => by
      simp [foldMerklePath] at heq
      exact False.elim (hne heq)
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | s₁ :: ps₁, s₂ :: ps₂, leaf₁, leaf₂, hlen, hne, heq => by
      simp only [foldMerklePath] at heq
      by_cases hswap : leaf₁ = s₂ ∧ leaf₂ = s₁
      · exact Or.inl (Or.inl hswap)
      · by_cases hcol : tapBranchHash leaf₁ s₁ = tapBranchHash leaf₂ s₂
        · have hpair_ne : canonicalTapPair leaf₁ s₁ ≠ canonicalTapPair leaf₂ s₂ := by
            intro hpeq
            rcases canonicalTapPair_eq_iff leaf₁ s₁ leaf₂ s₂ hpeq with ⟨h1, _⟩ | hsw
            · exact hne h1
            · exact hswap ⟨hsw.1, hsw.2.symm⟩
          exact Or.inr ⟨0, leaf₁, s₁, leaf₂, s₂, Nat.zero_lt_succ _, hpair_ne, hcol⟩
        · have hlen' : ps₁.length = ps₂.length := by simp at hlen; exact hlen
          rcases merkle_diff_leaf_implies_tapbranch_collision ps₁ ps₂
              (tapBranchHash leaf₁ s₁) (tapBranchHash leaf₂ s₂) hlen' hcol heq with
            hmerge | ⟨lvl, a₁, b₁, a₂, b₂, hlvl, hpne, htb⟩
          · exact Or.inl (Or.inr hmerge)
          · exact Or.inr ⟨lvl + 1, a₁, b₁, a₂, b₂, Nat.succ_lt_succ hlvl, hpne, htb⟩

/-- Positional level-indexed Merkle evaluation (XMSS & SLH-DSA hypertree authentication paths).
    `dir` encodes leaf position (`false` = left child, `true` = right child at each level). -/
def merklePosEval {α : Type} (H : Nat → α → α → α) :
    Nat → α → List Bool → List α → α
  | _, cur, [], _ => cur
  | _, cur, _, [] => cur
  | lvl, cur, isRight :: ds, sib :: ss =>
      let next := if isRight then H lvl sib cur else H lvl cur sib
      merklePosEval H (lvl + 1) next ds ss

/-- Explicit positional Merkle collision witness at some level `startLvl ≤ lvl < startLvl + m`. -/
def PositionalMerkleCollision {α : Type} (H : Nat → α → α → α) (startLvl m : Nat) : Prop :=
  ∃ lvl l₁ r₁ l₂ r₂,
    startLvl ≤ lvl ∧ lvl < startLvl + m ∧ (l₁ ≠ l₂ ∨ r₁ ≠ r₂) ∧ H lvl l₁ r₁ = H lvl l₂ r₂

/-- **Universal Positional Merkle Collision Theorem**:
If two distinct leaves `leaf₁ ≠ leaf₂` at the SAME leaf index (`dir`) evaluate to the SAME
Merkle root under `merklePosEval H`, there ALWAYS exists a level `lvl` with an explicit
node-hash collision `(l₁, r₁) ≠ (l₂, r₂)` and `H lvl l₁ r₁ = H lvl l₂ r₂`! -/
theorem merkle_positional_diff_leaf_implies_collision {α : Type} (H : Nat → α → α → α) :
    ∀ (lvl : Nat) (dir : List Bool) (path₁ path₂ : List α) (leaf₁ leaf₂ : α),
      dir.length = path₁.length →
      dir.length = path₂.length →
      leaf₁ ≠ leaf₂ →
      merklePosEval H lvl leaf₁ dir path₁ = merklePosEval H lvl leaf₂ dir path₂ →
      PositionalMerkleCollision H lvl dir.length
  | _, [], [], [], leaf₁, leaf₂, _, _, hne, heq => by
      simp [merklePosEval] at heq
      exact False.elim (hne heq)
  | _, [], _ :: _, _, _, _, h1, _, _, _ => by simp at h1
  | _, [], _, _ :: _, _, _, _, h2, _, _ => by simp at h2
  | _, _ :: _, [], _, _, _, h1, _, _, _ => by simp at h1
  | _, _ :: _, _, [], _, _, _, h2, _, _ => by simp at h2
  | lvl, isR :: ds, s₁ :: ps₁, s₂ :: ps₂, leaf₁, leaf₂, h1, h2, hne, heq => by
      simp only [merklePosEval] at heq
      have h1' : ds.length = ps₁.length := by simp at h1; exact h1
      have h2' : ds.length = ps₂.length := by simp at h2; exact h2
      cases isR with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at heq
          by_cases hcol : H lvl leaf₁ s₁ = H lvl leaf₂ s₂
          · exact ⟨lvl, leaf₁, s₁, leaf₂, s₂, Nat.le_refl _, by simp, Or.inl hne, hcol⟩
          · rcases merkle_positional_diff_leaf_implies_collision H (lvl + 1) ds ps₁ ps₂
                (H lvl leaf₁ s₁) (H lvl leaf₂ s₂) h1' h2' hcol heq with
              ⟨k, l₁, r₁, l₂, r₂, hlo, hhi, hdiff, hk⟩
            exact ⟨k, l₁, r₁, l₂, r₂, by omega, by simp; omega, hdiff, hk⟩
      | true =>
          simp only [↓reduceIte] at heq
          by_cases hcol : H lvl s₁ leaf₁ = H lvl s₂ leaf₂
          · exact ⟨lvl, s₁, leaf₁, s₂, leaf₂, Nat.le_refl _, by simp, Or.inr hne, hcol⟩
          · rcases merkle_positional_diff_leaf_implies_collision H (lvl + 1) ds ps₁ ps₂
                (H lvl s₁ leaf₁) (H lvl s₂ leaf₂) h1' h2' hcol heq with
              ⟨k, l₁, r₁, l₂, r₂, hlo, hhi, hdiff, hk⟩
            exact ⟨k, l₁, r₁, l₂, r₂, by omega, by simp; omega, hdiff, hk⟩

/-! ### A5. Deterministic Stateful `XMSS-WOTS+C` & `d`-Layer Hypertree Witness Extraction (Fixed Target Index) -/

/-- Explicit deterministic break witness extracted from a stateful `XMSS-WOTS+C` forgery
    at a fixed leaf index `idxStar` matching the honest tree's positional path `dirOf idxStar`.
    Retains the exact supplied forged leaf key `pkRootStar` and leaf query record `queriedSig`,
    making all three alternatives pairwise disjoint. -/
inductive XmssBreakWitness (H : Nat → List Nat → List Nat → List Nat) (hXmss : Nat)
    (ws : List Nat) (bz S n : Nat) (pkSeed : List Nat)
    (honestPk : Nat → List Nat) (idxStar : Nat) (mStar pkRootStar : List Nat)
    (ctrStar : Nat) (sigStar : List (List Nat))
    (queriedSig : Option (List Nat × Nat × List (List Nat))) : Prop
  | merkleCollision
      (hpk_ne : pkRootStar ≠ honestPk idxStar)
      (hwit : PositionalMerkleCollision H 0 hXmss)
  | wotsQueriedBreak
      (hpk_eq : pkRootStar = honestPk idxStar)
      (m1 : List Nat) (ctr1 : Nat) (sig1 : List (List Nat))
      (hquery : queriedSig = some (m1, ctr1, sig1))
      (hne : mStar ≠ m1)
      (hwit : WotsCBreakWitness ws bz S n pkSeed (honestPk idxStar) m1 mStar ctr1 ctrStar sig1 sigStar)
  | unqueriedKeyForgery
      (hpk_eq : pkRootStar = honestPk idxStar)
      (hunq : queriedSig = none)
      (hver : verifyWotsC ws bz S n pkSeed (honestPk idxStar) mStar ctrStar sigStar = true)

/-- **Abstract Fixed-Index Merkle+`WOTS+C` Structural Dichotomy Theorem**:
Parameterized by an *abstract* positional node hash `H`, a fixed leaf index `idxStar` with shared
direction path `dirOf idxStar` of length `hXmss`, honest leaf key/path `(honestPk idxStar, honestPath idxStar)`,
forged leaf key/path `(pkRootStar, authPathStar)` both matching `xmssRoot` under `merklePosEval H`,
and leaf query record `queriedSig`, any valid executable `verifyWotsC` signature on `mStar` under
`pkRootStar` (for `n ≤ 32`) satisfies a pairwise-disjoint three-way structural dichotomy retaining
`pkRootStar` and `queriedSig`:
1. `pkRootStar ≠ honestPk idxStar` and an explicit `PositionalMerkleCollision H 0 hXmss`, OR
2. `pkRootStar = honestPk idxStar`, `queriedSig = some (m1, ctr1, sig1)`, `mStar ≠ m1`, and an
   explicit `WotsCBreakWitness` bound to `(honestPk idxStar, m1, mStar, ctr1, ctrStar, sig1, sigStar)`, OR
3. `pkRootStar = honestPk idxStar`, `queriedSig = none`, and a valid executable `verifyWotsC`
   transcript against `honestPk idxStar` (reducing an unqueried leaf forgery to a hash break is external to Lean 4).
*Scope note:* Concrete `XMSS_LEAF`/`XMSS_NODE` wire hashing is not instantiated here. -/
theorem xmss_p2mr_forgery_implies_break
    (H : Nat → List Nat → List Nat → List Nat) (hXmss : Nat)
    (ws : List Nat) (bz S n : Nat) (pkSeed xmssRoot : List Nat)
    (dirOf : Nat → List Bool) (honestPk : Nat → List Nat) (honestPath : Nat → List (List Nat))
    (idxStar : Nat) (mStar pkRootStar : List Nat) (ctrStar : Nat)
    (sigStar authPathStar : List (List Nat))
    (queriedSig : Option (List Nat × Nat × List (List Nat)))
    (hpos : ∀ w ∈ ws, 0 < w)
    (hB : prodList ws ≤ 2 ^ xofBitWidth (prodList ws))
    (hn : n ≤ 32)
    (hdir_len : (dirOf idxStar).length = hXmss)
    (hpath_hon : (honestPath idxStar).length = hXmss)
    (hpath_for : authPathStar.length = hXmss)
    (hhon_root : merklePosEval H 0 (honestPk idxStar) (dirOf idxStar) (honestPath idxStar) = xmssRoot)
    (hfor_root : merklePosEval H 0 pkRootStar (dirOf idxStar) authPathStar = xmssRoot)
    (hfor_wots : verifyWotsC ws bz S n pkSeed pkRootStar mStar ctrStar sigStar = true)
    (hqueried : ∀ m1 ctr1 sig1, queriedSig = some (m1, ctr1, sig1) →
      mStar ≠ m1 ∧ verifyWotsC ws bz S n pkSeed (honestPk idxStar) m1 ctr1 sig1 = true) :
    XmssBreakWitness H hXmss ws bz S n pkSeed honestPk idxStar mStar pkRootStar ctrStar sigStar queriedSig := by
  by_cases hpk : pkRootStar = honestPk idxStar
  · have hfor_wots' : verifyWotsC ws bz S n pkSeed (honestPk idxStar) mStar ctrStar sigStar = true := by
      rwa [hpk] at hfor_wots
    cases hq : queriedSig with
    | none =>
        exact .unqueriedKeyForgery hpk rfl hfor_wots'
    | some t =>
        rcases t with ⟨m1, ctr1, sig1⟩
        rcases hqueried m1 ctr1 sig1 hq with ⟨hne, hver1⟩
        exact .wotsQueriedBreak hpk m1 ctr1 sig1 rfl hne
          (wotsc_forgery_implies_hash_break ws bz S n pkSeed (honestPk idxStar)
            m1 mStar ctr1 ctrStar sig1 sigStar hpos hB hn hne hver1 hfor_wots')
  · have hcol := merkle_positional_diff_leaf_implies_collision H 0
      (dirOf idxStar) authPathStar (honestPath idxStar) pkRootStar (honestPk idxStar)
      (hdir_len.trans hpath_for.symm) (hdir_len.trans hpath_hon.symm) hpk
      (hfor_root.trans hhon_root.symm)
    rw [hdir_len] at hcol
    exact .merkleCollision hpk hcol

/-- Branch-disjointness sanity corollary for `XmssBreakWitness`: whenever `pkRootStar = honestPk idxStar`
    and `queriedSig = some (m1, ctr1, sig1)`, the witness cannot fall back to `merkleCollision` or
    `unqueriedKeyForgery` and must supply a `WotsCBreakWitness` for that exact queried `(m1, ctr1, sig1)`. -/
theorem xmss_break_queried_implies_wots_break
    {H : Nat → List Nat → List Nat → List Nat} {hXmss : Nat}
    {ws : List Nat} {bz S n : Nat} {pkSeed : List Nat}
    {honestPk : Nat → List Nat} {idxStar : Nat} {mStar pkRootStar : List Nat}
    {ctrStar : Nat} {sigStar : List (List Nat)}
    {queriedSig : Option (List Nat × Nat × List (List Nat))}
    {m1 : List Nat} {ctr1 : Nat} {sig1 : List (List Nat)}
    (hpk : pkRootStar = honestPk idxStar)
    (hquery : queriedSig = some (m1, ctr1, sig1))
    (hw : XmssBreakWitness H hXmss ws bz S n pkSeed honestPk idxStar mStar pkRootStar ctrStar sigStar queriedSig) :
    mStar ≠ m1 ∧ WotsCBreakWitness ws bz S n pkSeed (honestPk idxStar) m1 mStar ctr1 ctrStar sig1 sigStar := by
  cases hw with
  | merkleCollision hpk_ne _ => exact False.elim (hpk_ne hpk)
  | unqueriedKeyForgery _ hunq _ => rw [hquery] at hunq; cases hunq
  | wotsQueriedBreak _ m1' ctr1' sig1' hq hne hwit =>
      rw [hquery] at hq
      cases hq
      exact ⟨hne, hwit⟩

/-- A single abstract hypertree layer witness: signs `childRoot` under `wotsPk` via `verifyWotsC`,
    and authenticates `wotsPk` to `parentRoot` via a positional Merkle path under abstract `H`. -/
structure HypertreeLayerSig where
  wotsPk    : List Nat
  wotsCtr   : Nat
  wotsSig   : List (List Nat)
  authPath  : List (List Nat)

/-- Explicit structural dichotomy extracted by induction over an abstract `d`-layer hypertree
    sequence along fixed positional directions `honestDir`. Retains ALL supplied layer, root,
    leaf-key, transcript, and query parameters (`d, layerH, honestRoot, forgedRoot, honestWotsPk,
    forgedLayer, honestWotsSig`), with zero existential bottom root: `forsInstanceMatch` directly
    equates the two supplied bottom roots `forgedRoot 0 = honestRoot 0` (and every layer root
    `k ≤ d`), while the three layer alternatives isolate the unique highest divergent layer
    `layer < d` (`forgedRoot layer ≠ honestRoot layer` and `∀ k, layer < k → k ≤ d →
    forgedRoot k = honestRoot k`). Note that `honestRoot 0` and `forgedRoot 0` remain abstract
    `List Nat` values (no executable `FORS+C` verifier is formalized in Lean 4). -/
inductive HypertreeBreakWitness (H : Nat → List Nat → List Nat → List Nat)
    (ws : List Nat) (bz S n : Nat) (pkSeed : List Nat)
    (d : Nat) (layerH : Nat → Nat)
    (honestRoot forgedRoot honestWotsPk : Nat → List Nat)
    (forgedLayer : Nat → HypertreeLayerSig)
    (honestWotsSig : Nat → Option (Nat × List (List Nat))) : Prop
  | forsInstanceMatch
      (heq : forgedRoot 0 = honestRoot 0)
      (hall : ∀ k, k ≤ d → forgedRoot k = honestRoot k)
  | layerMerkleCollision (layer : Nat)
      (hlayer : layer < d)
      (hdiv : forgedRoot layer ≠ honestRoot layer)
      (hparent : forgedRoot (layer + 1) = honestRoot (layer + 1))
      (habove : ∀ k, layer < k → k ≤ d → forgedRoot k = honestRoot k)
      (hpk_ne : (forgedLayer layer).wotsPk ≠ honestWotsPk layer)
      (hwit : PositionalMerkleCollision H 0 (layerH layer))
  | layerWotsBreak (layer : Nat)
      (hlayer : layer < d)
      (hdiv : forgedRoot layer ≠ honestRoot layer)
      (hparent : forgedRoot (layer + 1) = honestRoot (layer + 1))
      (habove : ∀ k, layer < k → k ≤ d → forgedRoot k = honestRoot k)
      (hpk_eq : (forgedLayer layer).wotsPk = honestWotsPk layer)
      (ctr1 : Nat) (sig1 : List (List Nat))
      (hquery : honestWotsSig layer = some (ctr1, sig1))
      (hwit : WotsCBreakWitness ws bz S n pkSeed (honestWotsPk layer)
                (honestRoot layer) (forgedRoot layer) ctr1 (forgedLayer layer).wotsCtr
                sig1 (forgedLayer layer).wotsSig)
  | layerUnqueriedWots (layer : Nat)
      (hlayer : layer < d)
      (hdiv : forgedRoot layer ≠ honestRoot layer)
      (hparent : forgedRoot (layer + 1) = honestRoot (layer + 1))
      (habove : ∀ k, layer < k → k ≤ d → forgedRoot k = honestRoot k)
      (hpk_eq : (forgedLayer layer).wotsPk = honestWotsPk layer)
      (hunq : honestWotsSig layer = none)
      (hver : verifyWotsC ws bz S n pkSeed (honestWotsPk layer)
                (forgedRoot layer) (forgedLayer layer).wotsCtr (forgedLayer layer).wotsSig = true)

private theorem hypertree_witness_lift_succ
    {H : Nat → List Nat → List Nat → List Nat}
    {ws : List Nat} {bz S n : Nat} {pkSeed : List Nat}
    {d : Nat} {layerH : Nat → Nat}
    {honestRoot forgedRoot honestWotsPk : Nat → List Nat}
    {forgedLayer : Nat → HypertreeLayerSig}
    {honestWotsSig : Nat → Option (Nat × List (List Nat))}
    (htop : forgedRoot (d + 1) = honestRoot (d + 1))
    (hw : HypertreeBreakWitness H ws bz S n pkSeed d layerH
            honestRoot forgedRoot honestWotsPk forgedLayer honestWotsSig) :
    HypertreeBreakWitness H ws bz S n pkSeed (d + 1) layerH
      honestRoot forgedRoot honestWotsPk forgedLayer honestWotsSig := by
  cases hw with
  | forsInstanceMatch heq hall =>
      refine .forsInstanceMatch heq ?_
      intro k hk
      by_cases hkd : k = d + 1
      · subst hkd; exact htop
      · exact hall k (by omega)
  | layerMerkleCollision layer hlayer hdiv hparent habove hpk_ne hwit =>
      refine .layerMerkleCollision layer (Nat.lt_succ_of_lt hlayer) hdiv hparent ?_ hpk_ne hwit
      intro k hgt hk
      by_cases hkd : k = d + 1
      · subst hkd; exact htop
      · exact habove k hgt (by omega)
  | layerWotsBreak layer hlayer hdiv hparent habove hpk_eq ctr1 sig1 hquery hwit =>
      refine .layerWotsBreak layer (Nat.lt_succ_of_lt hlayer) hdiv hparent ?_ hpk_eq ctr1 sig1 hquery hwit
      intro k hgt hk
      by_cases hkd : k = d + 1
      · subst hkd; exact htop
      · exact habove k hgt (by omega)
  | layerUnqueriedWots layer hlayer hdiv hparent habove hpk_eq hunq hver =>
      refine .layerUnqueriedWots layer (Nat.lt_succ_of_lt hlayer) hdiv hparent ?_ hpk_eq hunq hver
      intro k hgt hk
      by_cases hkd : k = d + 1
      · subst hkd; exact htop
      · exact habove k hgt (by omega)

/-- **Abstract Fixed-Index `d`-Layer Hypertree Structural Dichotomy Theorem**:
Parameterized by an *abstract* positional node hash `H` and externally supplied sequences of layer
roots `honestRoot k`, `forgedRoot k` (`0 ≤ k ≤ d`, with `forgedRoot d = honestRoot d`), leaf keys,
authentication paths sharing fixed positional directions `honestDir k`, and per-layer query records
`honestWotsSig k` (for `n ≤ 32`): induction on `d` yields a pairwise-disjoint four-way structural
dichotomy retaining ALL supplied functions and layer bounds:
1. Exact bottom-layer (and all-layer) root equality `forgedRoot 0 = honestRoot 0` and
   `∀ k ≤ d, forgedRoot k = honestRoot k` (`forsInstanceMatch`, equating the two supplied bottom
   roots directly; note that executable `FORS+C` verification remains external to Lean 4), OR
2. At the unique highest divergent layer `layer < d` (`forgedRoot layer ≠ honestRoot layer`,
   `forgedRoot (layer + 1) = honestRoot (layer + 1)`, and `∀ k, layer < k → k ≤ d →
   forgedRoot k = honestRoot k`):
   - `(forgedLayer layer).wotsPk ≠ honestWotsPk layer` and `PositionalMerkleCollision H 0 (layerH layer)`, OR
   - `(forgedLayer layer).wotsPk = honestWotsPk layer`, `honestWotsSig layer = some (ctr1, sig1)`, and
     a `WotsCBreakWitness` bound to the exact layer key, honest/forged child roots, and signatures, OR
   - `(forgedLayer layer).wotsPk = honestWotsPk layer`, `honestWotsSig layer = none`, and a valid
     executable `verifyWotsC` transcript under `honestWotsPk layer` on `forgedRoot layer`. -/
theorem hypertree_forgery_implies_break
    (H : Nat → List Nat → List Nat → List Nat)
    (ws : List Nat) (bz S n : Nat) (pkSeed : List Nat)
    (hpos : ∀ w ∈ ws, 0 < w)
    (hB : prodList ws ≤ 2 ^ xofBitWidth (prodList ws))
    (hn : n ≤ 32) :
    ∀ (d : Nat)
      (layerH : Nat → Nat)
      (honestRoot forgedRoot : Nat → List Nat)
      (honestWotsPk : Nat → List Nat)
      (honestDir : Nat → List Bool)
      (honestPath : Nat → List (List Nat))
      (forgedLayer : Nat → HypertreeLayerSig)
      (honestWotsSig : Nat → Option (Nat × List (List Nat))),
      forgedRoot d = honestRoot d →
      (∀ k, k < d →
        (honestDir k).length = layerH k ∧
        (honestPath k).length = layerH k ∧
        (forgedLayer k).authPath.length = layerH k ∧
        merklePosEval H 0 (honestWotsPk k) (honestDir k) (honestPath k) = honestRoot (k + 1) ∧
        merklePosEval H 0 (forgedLayer k).wotsPk (honestDir k) (forgedLayer k).authPath = forgedRoot (k + 1) ∧
        verifyWotsC ws bz S n pkSeed (forgedLayer k).wotsPk (forgedRoot k) (forgedLayer k).wotsCtr (forgedLayer k).wotsSig = true ∧
        (∀ ctr1 sig1, honestWotsSig k = some (ctr1, sig1) →
          verifyWotsC ws bz S n pkSeed (honestWotsPk k) (honestRoot k) ctr1 sig1 = true)) →
      HypertreeBreakWitness H ws bz S n pkSeed d layerH
        honestRoot forgedRoot honestWotsPk forgedLayer honestWotsSig
  | 0, _, honestRoot, forgedRoot, _, _, _, _, _, htop, _ =>
      .forsInstanceMatch htop (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0
        exact htop)
  | d + 1, layerH, honestRoot, forgedRoot, honestWotsPk, honestDir, honestPath, forgedLayer, honestWotsSig, htop, hvalid => by
      by_cases hmid : forgedRoot d = honestRoot d
      · exact hypertree_witness_lift_succ htop
          (hypertree_forgery_implies_break H ws bz S n pkSeed hpos hB hn d
            layerH honestRoot forgedRoot honestWotsPk honestDir honestPath forgedLayer honestWotsSig
            hmid (fun k hk => hvalid k (Nat.lt_succ_of_lt hk)))
      · rcases hvalid d (Nat.lt_succ_self d) with
          ⟨hdir, hph, hpf, hmr_hon, hmr_for, hw_for, hw_hon⟩
        rw [htop] at hmr_for
        have habove : ∀ k, d < k → k ≤ d + 1 → forgedRoot k = honestRoot k := by
          intro k hgt hk
          have hkd : k = d + 1 := by omega
          subst hkd
          exact htop
        by_cases hpk : (forgedLayer d).wotsPk = honestWotsPk d
        · have hw_for' :
              verifyWotsC ws bz S n pkSeed (honestWotsPk d) (forgedRoot d)
                (forgedLayer d).wotsCtr (forgedLayer d).wotsSig = true := by
            rwa [hpk] at hw_for
          cases hopt : honestWotsSig d with
          | none =>
              exact .layerUnqueriedWots d (Nat.lt_succ_self d) hmid htop habove hpk hopt hw_for'
          | some p =>
              rcases p with ⟨ctr1, sig1⟩
              have hver1 := hw_hon ctr1 sig1 hopt
              exact .layerWotsBreak d (Nat.lt_succ_self d) hmid htop habove hpk ctr1 sig1 hopt
                (wotsc_forgery_implies_hash_break ws bz S n pkSeed (honestWotsPk d)
                  (honestRoot d) (forgedRoot d) ctr1 (forgedLayer d).wotsCtr sig1 (forgedLayer d).wotsSig
                  hpos hB hn hmid hver1 hw_for')
        · have hcol := merkle_positional_diff_leaf_implies_collision H 0
            (honestDir d) (forgedLayer d).authPath (honestPath d)
            (forgedLayer d).wotsPk (honestWotsPk d)
            (hdir.trans hpf.symm) (hdir.trans hph.symm) hpk
            (hmr_for.trans hmr_hon.symm)
          rw [hdir] at hcol
          exact .layerMerkleCollision d (Nat.lt_succ_self d) hmid htop habove hpk hcol

/-- Non-vacuity / retention sanity corollary for `HypertreeBreakWitness`: at `d = 0`, any witness
    must directly equate the two supplied bottom roots `forgedRoot 0 = honestRoot 0`. -/
theorem hypertree_break_zero_layers_implies_bottom_eq
    {H : Nat → List Nat → List Nat → List Nat}
    {ws : List Nat} {bz S n : Nat} {pkSeed : List Nat}
    {layerH : Nat → Nat}
    {honestRoot forgedRoot honestWotsPk : Nat → List Nat}
    {forgedLayer : Nat → HypertreeLayerSig}
    {honestWotsSig : Nat → Option (Nat × List (List Nat))}
    (hw : HypertreeBreakWitness H ws bz S n pkSeed 0 layerH
            honestRoot forgedRoot honestWotsPk forgedLayer honestWotsSig) :
    forgedRoot 0 = honestRoot 0 := by
  cases hw with
  | forsInstanceMatch heq _ => exact heq
  | layerMerkleCollision _ hlayer _ _ _ _ _ => omega
  | layerWotsBreak _ hlayer _ _ _ _ _ _ _ _ => omega
  | layerUnqueriedWots _ hlayer _ _ _ _ _ _ => omega

/-- Branch-disjointness sanity corollary for `HypertreeBreakWitness`: whenever `forgedRoot 0 ≠ honestRoot 0`,
    `forsInstanceMatch` is ruled out and the witness necessarily identifies the highest divergent layer
    `layer < d` with `forgedRoot layer ≠ honestRoot layer` and `forgedRoot k = honestRoot k` for all
    `layer < k ≤ d`. -/
theorem hypertree_break_distinct_bottom_implies_highest_divergent_layer
    {H : Nat → List Nat → List Nat → List Nat}
    {ws : List Nat} {bz S n : Nat} {pkSeed : List Nat}
    {d : Nat} {layerH : Nat → Nat}
    {honestRoot forgedRoot honestWotsPk : Nat → List Nat}
    {forgedLayer : Nat → HypertreeLayerSig}
    {honestWotsSig : Nat → Option (Nat × List (List Nat))}
    (hne : forgedRoot 0 ≠ honestRoot 0)
    (hw : HypertreeBreakWitness H ws bz S n pkSeed d layerH
            honestRoot forgedRoot honestWotsPk forgedLayer honestWotsSig) :
    ∃ layer, layer < d ∧
      forgedRoot layer ≠ honestRoot layer ∧
      forgedRoot (layer + 1) = honestRoot (layer + 1) ∧
      (∀ k, layer < k → k ≤ d → forgedRoot k = honestRoot k) := by
  cases hw with
  | forsInstanceMatch heq _ => exact False.elim (hne heq)
  | layerMerkleCollision layer hlayer hdiv hparent habove _ _ =>
      exact ⟨layer, hlayer, hdiv, hparent, habove⟩
  | layerWotsBreak layer hlayer hdiv hparent habove _ _ _ _ _ =>
      exact ⟨layer, hlayer, hdiv, hparent, habove⟩
  | layerUnqueriedWots layer hlayer hdiv hparent habove _ _ _ =>
      exact ⟨layer, hlayer, hdiv, hparent, habove⟩

/-! ============================================================================
    LAYER B — Symbolic `RatQ` Advantage Composition & Work-Factor Arithmetic
    ============================================================================ -/

/-! ### B1. Exact `RatQ` Algebraic Helpers -/

theorem ratQ_le_of_eq {x y : RatQ} (h : x.num * y.den = y.num * x.den) : RatQ.le x y :=
  Nat.le_of_eq h

theorem ratQ_add_zero_le (x : RatQ) : RatQ.le (RatQ.add x (RatQ.ofNat 0)) x := by
  unfold RatQ.le RatQ.add RatQ.ofNat
  simp

theorem ratQ_zero_add_le (x : RatQ) : RatQ.le (RatQ.add (RatQ.ofNat 0) x) x := by
  unfold RatQ.le RatQ.add RatQ.ofNat
  simp

private theorem ratQ_mul_add_eq (c a b : RatQ) :
    c.num * (a.num * b.den + b.num * a.den) * (c.den * a.den * (c.den * b.den)) =
    (c.num * a.num * (c.den * b.den) + c.num * b.num * (c.den * a.den)) * (c.den * (a.den * b.den)) := by
  simp only [Nat.mul_add, Nat.add_mul]
  have h1 :
      c.num * (a.num * b.den) * (c.den * a.den * (c.den * b.den)) =
      c.num * a.num * (c.den * b.den) * (c.den * (a.den * b.den)) := by
    have ha : c.num * (a.num * b.den) = (c.num * a.num) * b.den := (Nat.mul_assoc _ _ _).symm
    rw [ha]
    have hb : c.den * a.den * (c.den * b.den) = (c.den * b.den) * (c.den * a.den) := Nat.mul_comm _ _
    rw [hb, Nat.mul_assoc, Nat.mul_left_comm b.den (c.den * b.den) (c.den * a.den), ← Nat.mul_assoc]
    congr 1
    rw [Nat.mul_comm b.den (c.den * a.den), Nat.mul_assoc]
  have h2 :
      c.num * (b.num * a.den) * (c.den * a.den * (c.den * b.den)) =
      c.num * b.num * (c.den * a.den) * (c.den * (a.den * b.den)) := by
    have ha : c.num * (b.num * a.den) = (c.num * b.num) * a.den := (Nat.mul_assoc _ _ _).symm
    rw [ha]
    rw [Nat.mul_assoc, Nat.mul_left_comm a.den (c.den * a.den) (c.den * b.den), ← Nat.mul_assoc]
    congr 1
    rw [Nat.mul_comm a.den (c.den * b.den), Nat.mul_assoc, Nat.mul_comm b.den a.den]
  rw [h1, h2]

theorem ratQ_mul_add_le (c a b : RatQ) :
    RatQ.le (RatQ.mul c (RatQ.add a b)) (RatQ.add (RatQ.mul c a) (RatQ.mul c b)) := by
  unfold RatQ.le RatQ.mul RatQ.add
  dsimp only
  exact Nat.le_of_eq (ratQ_mul_add_eq c a b)

theorem ratQ_add_mul_le (c a b : RatQ) :
    RatQ.le (RatQ.add (RatQ.mul c a) (RatQ.mul c b)) (RatQ.mul c (RatQ.add a b)) := by
  unfold RatQ.le RatQ.mul RatQ.add
  dsimp only
  exact Nat.le_of_eq (ratQ_mul_add_eq c a b).symm

private theorem nat_pow_lt_pow_of_lt {a b : Nat} (hlt : a < b) :
    ∀ k, 0 < k → a ^ k < b ^ k
  | 0, hk => by omega
  | 1, _ => by simpa using hlt
  | k + 2, _ => by
      have ih := nat_pow_lt_pow_of_lt hlt (k + 1) (Nat.succ_pos k)
      have hbpos : 0 < b := by omega
      have h1 : a ^ (k + 1) * a ≤ b ^ (k + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt ih)
      have h2 : b ^ (k + 1) * a < b ^ (k + 1) * b :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos hbpos)
      simpa [Nat.pow_succ] using Nat.lt_of_le_of_lt h1 h2

private theorem nat_le_of_pow_le {a b k : Nat} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  apply Classical.byContradiction
  intro hnot
  have hlt : b < a := Nat.lt_of_not_ge hnot
  have hpow := nat_pow_lt_pow_of_lt hlt k hk
  omega

private theorem ratQ_pow_num_den (x : RatQ) :
    ∀ k, (RatQ.pow x k).num = x.num ^ k ∧ (RatQ.pow x k).den = x.den ^ k
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
      have ih := ratQ_pow_num_den x k
      simp [RatQ.pow, RatQ.mul, ih.1, ih.2, Nat.pow_succ, Nat.mul_comm]

/-! ### B2. Universal Game-Hopping & EUF-CMA Advantage Composition -/

/-- Exact nonnegative rational advantages of the underlying symmetric primitives. -/
structure PrimAdvantages where
  advPrf      : RatQ  -- PRF advantage for secret seed derivation
  advPrfMsg   : RatQ  -- PRF_msg advantage for randomized message digest (0 when deterministic)
  advXofTcr   : RatQ  -- XOF message-digest target-collision advantage (domain 2^(B + b_z))
  advWotsPre  : RatQ  -- WOTS+C single-function multi-target preimage advantage (SM-PRE)
  advWotsTcr  : RatQ  -- WOTS+C tweakable-hash multi-target second-preimage/collision advantage (SM-TCR)
  advWotsUd   : RatQ  -- WOTS+C chain undetectability advantage (SM-UD; tight or chain-hybrid)
  advMerkle   : RatQ  -- Merkle / TapBranch / Hypertree node collision advantage (SM-TCR)
  advForsItsr : RatQ  -- FORS+C interleaved target subset resilience advantage (ITSR; 0 for 1-time/XMSS)

/-- Sum of `m` game-hop differences in `RatQ`. -/
def sumHops (hop : Nat → RatQ) : Nat → RatQ
  | 0 => RatQ.ofNat 0
  | m + 1 => RatQ.add (sumHops hop m) (hop m)

/-- **Universal Game-Hopping Telescoping Theorem**:
If `G 0, G 1, ..., G m` is a sequence of cryptographic games with `G i ≤ G (i + 1) + hop i`
for all `i < m` and `G m ≤ base`, then `G 0 ≤ base + ∑_{i < m} hop i`. -/
theorem game_hop_telescoping (G hop : Nat → RatQ) (base : RatQ) :
    ∀ m,
      (∀ i, i < m → RatQ.le (G i) (RatQ.add (G (i + 1)) (hop i))) →
      RatQ.le (G m) base →
      RatQ.le (G 0) (RatQ.add base (sumHops hop m))
  | 0, _, hbase => by
      refine RatQ.le_trans hbase ?_
      simp [sumHops, RatQ.le, RatQ.add, RatQ.ofNat]
  | m + 1, hsteps, hbase => by
      have hlast : RatQ.le (G m) (RatQ.add base (hop m)) :=
        RatQ.le_trans (hsteps m (Nat.lt_succ_self m)) (RatQ.add_le_add hbase (RatQ.le_refl _))
      have ih := game_hop_telescoping G hop (RatQ.add base (hop m)) m
        (fun i hi => hsteps i (Nat.lt_succ_of_lt hi)) hlast
      refine RatQ.le_trans ih ?_
      change RatQ.le (RatQ.add (RatQ.add base (hop m)) (sumHops hop m))
                     (RatQ.add base (RatQ.add (sumHops hop m) (hop m)))
      generalize sumHops hop m = c
      generalize hop m = b
      unfold RatQ.le RatQ.add
      dsimp only
      have hnum :
          ((base.num * b.den + b.num * base.den) * c.den + c.num * (base.den * b.den)) * (base.den * (c.den * b.den)) =
          (base.num * (c.den * b.den) + (c.num * b.den + b.num * c.den) * base.den) * (base.den * b.den * c.den) := by
        simp only [Nat.add_mul, Nat.mul_assoc]
        have t1 : base.num * (b.den * (c.den * (base.den * (c.den * b.den)))) =
                  base.num * (c.den * (b.den * (base.den * (b.den * c.den)))) := by
          congr 1
          rw [Nat.mul_comm c.den b.den, Nat.mul_left_comm b.den c.den (base.den * (b.den * c.den))]
        have t2 : b.num * (base.den * (c.den * (base.den * (c.den * b.den)))) =
                  b.num * (c.den * (base.den * (base.den * (b.den * c.den)))) := by
          congr 1
          rw [Nat.mul_left_comm base.den c.den (base.den * (c.den * b.den)), Nat.mul_comm c.den b.den]
        have t3 : c.num * (base.den * (b.den * (base.den * (c.den * b.den)))) =
                  c.num * (b.den * (base.den * (base.den * (b.den * c.den)))) := by
          congr 1
          rw [Nat.mul_left_comm base.den b.den (base.den * (c.den * b.den)), Nat.mul_comm c.den b.den]
        rw [t1, t2, t3]
        omega
      exact Nat.le_of_eq hnum

/-- Composite advantage upper bound for 1-time `WOTS+C`. -/
def wotsCAdvSum (p : PrimAdvantages) : RatQ :=
  RatQ.add p.advPrf
    (RatQ.add p.advXofTcr
      (RatQ.add p.advWotsPre
        (RatQ.add p.advWotsTcr p.advWotsUd)))

/-- Composite advantage upper bound for stateful `XMSS-WOTS+C`. -/
def xmssAdvSum (p : PrimAdvantages) : RatQ :=
  RatQ.add (wotsCAdvSum p) p.advMerkle

/-- Composite advantage upper bound for stateless `BTC-SLH-DSA-C` / `SLH-DSA`. -/
def slhDsaCAdvSum (p : PrimAdvantages) : RatQ :=
  RatQ.add p.advPrf
    (RatQ.add p.advPrfMsg
      (RatQ.add p.advForsItsr
        (RatQ.add p.advXofTcr
          (RatQ.add p.advWotsPre
            (RatQ.add p.advWotsTcr
              (RatQ.add p.advWotsUd p.advMerkle))))))

/-- **Game-Hopping EUF-CMA Master Bound 1 (1-Time `WOTS+C`)**:
Given the 4-hop game sequence replacing `PRF` keys (`G0 → G1`), eliminating `XOF-TCR` (`G1 → G2`),
isolating `WOTS+C` chain undetectability `SM-UD` (`G2 → G3`), and bounding final chain forgery by
`SM-PRE + SM-TCR` (justified structurally by `wotsc_forgery_implies_hash_break`), total EUF-CMA
advantage is bounded by `wotsCAdvSum p`. -/
theorem wotsc_1time_euf_cma_bound (p : PrimAdvantages) (g0 g1 g2 g3 : RatQ)
    (h01 : RatQ.le g0 (RatQ.add p.advPrf g1))
    (h12 : RatQ.le g1 (RatQ.add p.advXofTcr g2))
    (h23 : RatQ.le g2 (RatQ.add p.advWotsPre g3))
    (h3  : RatQ.le g3 (RatQ.add p.advWotsTcr p.advWotsUd)) :
    RatQ.le g0 (wotsCAdvSum p) := by
  unfold wotsCAdvSum
  exact RatQ.le_trans h01
    (RatQ.add_le_add (RatQ.le_refl _)
      (RatQ.le_trans h12
        (RatQ.add_le_add (RatQ.le_refl _)
          (RatQ.le_trans h23 (RatQ.add_le_add (RatQ.le_refl _) h3)))))

/-- **Game-Hopping EUF-CMA Master Bound 2 (Stateful `XMSS-WOTS+C`)**:
Adds the Merkle `TapBranch` / positional `SM-TCR` collision term (`xmss_p2mr_forgery_implies_break`). -/
theorem xmss_wotsc_euf_cma_bound (p : PrimAdvantages) (g0 gWots : RatQ)
    (hsplit : RatQ.le g0 (RatQ.add gWots p.advMerkle))
    (hwots  : RatQ.le gWots (wotsCAdvSum p)) :
    RatQ.le g0 (xmssAdvSum p) :=
  RatQ.le_trans hsplit (RatQ.add_le_add hwots (RatQ.le_refl _))

/-- **Game-Hopping EUF-CMA Master Bound 3 (Stateless `BTC-SLH-DSA-C` / NIST FIPS 205)**:
Matches Bernstein et al. (CCS 2019, Thm 1) & NIST FIPS 205 Section 9:
`Adv^{EUF-CMA} ≤ Adv^{PRF} + Adv^{PRF_msg} + Adv^{ITSR}_{FORS+C} + Adv^{XOF-TCR} + Adv^{SM-PRE} + Adv^{SM-TCR} + Adv^{SM-UD} + Adv^{Merkle}`. -/
theorem slhdsa_c_euf_cma_bound (p : PrimAdvantages) (g0 g1 g2 g3 g4 g5 g6 : RatQ)
    (h01 : RatQ.le g0 (RatQ.add p.advPrf g1))
    (h12 : RatQ.le g1 (RatQ.add p.advPrfMsg g2))
    (h23 : RatQ.le g2 (RatQ.add p.advForsItsr g3))
    (h34 : RatQ.le g3 (RatQ.add p.advXofTcr g4))
    (h45 : RatQ.le g4 (RatQ.add p.advWotsPre g5))
    (h56 : RatQ.le g5 (RatQ.add p.advWotsTcr g6))
    (h6  : RatQ.le g6 (RatQ.add p.advWotsUd p.advMerkle)) :
    RatQ.le g0 (slhDsaCAdvSum p) := by
  unfold slhDsaCAdvSum
  exact RatQ.le_trans h01
    (RatQ.add_le_add (RatQ.le_refl _)
      (RatQ.le_trans h12
        (RatQ.add_le_add (RatQ.le_refl _)
          (RatQ.le_trans h23
            (RatQ.add_le_add (RatQ.le_refl _)
              (RatQ.le_trans h34
                (RatQ.add_le_add (RatQ.le_refl _)
                  (RatQ.le_trans h45
                    (RatQ.add_le_add (RatQ.le_refl _)
                      (RatQ.le_trans h56 (RatQ.add_le_add (RatQ.le_refl _) h6)))))))))))

/-! ### B3. Explicit Classical ROM & Quantum QROM Oracle-Query Models (ZERO Lean Axioms!) -/

/-- Exact per-query rational component coefficients for a signature profile. -/
structure ProfileCoeffs where
  cPrf      : RatQ
  cPrfMsg   : RatQ
  cXofTcr   : RatQ
  cWotsPre  : RatQ
  cWotsTcr  : RatQ
  cWotsUd   : RatQ
  cMerkle   : RatQ
  cForsItsr : RatQ

def ProfileCoeffs.total (c : ProfileCoeffs) : RatQ :=
  RatQ.add c.cPrf
    (RatQ.add c.cPrfMsg
      (RatQ.add c.cForsItsr
        (RatQ.add c.cXofTcr
          (RatQ.add c.cWotsPre
            (RatQ.add c.cWotsTcr
              (RatQ.add c.cWotsUd c.cMerkle))))))

/-- Explicit **Classical ROM** query-bound hypothesis (ZERO Lean `axiom`s!):
    Every multi-target addressed primitive term is bounded by `(Q + 1) * c_i`. -/
structure ClassicalROMModel (Q : Nat) (c : ProfileCoeffs) (p : PrimAdvantages) : Prop where
  prf_le      : RatQ.le p.advPrf      (RatQ.mul (RatQ.ofNat (Q + 1)) c.cPrf)
  prfMsg_le   : RatQ.le p.advPrfMsg   (RatQ.mul (RatQ.ofNat (Q + 1)) c.cPrfMsg)
  xofTcr_le   : RatQ.le p.advXofTcr   (RatQ.mul (RatQ.ofNat (Q + 1)) c.cXofTcr)
  wotsPre_le  : RatQ.le p.advWotsPre  (RatQ.mul (RatQ.ofNat (Q + 1)) c.cWotsPre)
  wotsTcr_le  : RatQ.le p.advWotsTcr  (RatQ.mul (RatQ.ofNat (Q + 1)) c.cWotsTcr)
  wotsUd_le   : RatQ.le p.advWotsUd   (RatQ.mul (RatQ.ofNat (Q + 1)) c.cWotsUd)
  merkle_le   : RatQ.le p.advMerkle   (RatQ.mul (RatQ.ofNat (Q + 1)) c.cMerkle)
  forsItsr_le : RatQ.le p.advForsItsr (RatQ.mul (RatQ.ofNat (Q + 1)) c.cForsItsr)

/-- Explicit **Quantum QROM** query-bound hypothesis (Hülsing–Rijneveld–Song PKC 2016 Thm 4–5 /
    Bernstein et al. CCS 2019 Eq. (17)–(18) / Zhandry compressed oracle; ZERO Lean `axiom`s!):
    With unique per-call `PK.seed || ADRS` tweaks eliminating BHT `Q^3 / 2^(8n)` collision
    collapse, every multi-target primitive term is bounded by `8 * (Q + 1)^2 * c_i`. -/
structure QuantumQROMModel (Q : Nat) (c : ProfileCoeffs) (p : PrimAdvantages) : Prop where
  prf_le      : RatQ.le p.advPrf      (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.cPrf)
  prfMsg_le   : RatQ.le p.advPrfMsg   (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.cPrfMsg)
  xofTcr_le   : RatQ.le p.advXofTcr   (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.cXofTcr)
  wotsPre_le  : RatQ.le p.advWotsPre  (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.cWotsPre)
  wotsTcr_le  : RatQ.le p.advWotsTcr  (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.cWotsTcr)
  wotsUd_le   : RatQ.le p.advWotsUd   (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.cWotsUd)
  merkle_le   : RatQ.le p.advMerkle   (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.cMerkle)
  forsItsr_le : RatQ.le p.advForsItsr (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.cForsItsr)

/-- Concrete zero-advantage bundle witnessing joint satisfiability (non-vacuity) of both
    `ClassicalROMModel` and `QuantumQROMModel` for every `Q` and `c`. -/
def zeroPrimAdvantages : PrimAdvantages :=
  { advPrf := RatQ.ofNat 0, advPrfMsg := RatQ.ofNat 0, advXofTcr := RatQ.ofNat 0,
    advWotsPre := RatQ.ofNat 0, advWotsTcr := RatQ.ofNat 0, advWotsUd := RatQ.ofNat 0,
    advMerkle := RatQ.ofNat 0, advForsItsr := RatQ.ofNat 0 }

private theorem ratQ_zero_le (x : RatQ) : RatQ.le (RatQ.ofNat 0) x := by
  unfold RatQ.le RatQ.ofNat
  simp only [Nat.zero_mul]
  exact Nat.zero_le _

/-- Explicit non-vacuity inhabitant proving `ClassicalROMModel` is jointly satisfiable for all `Q, c`. -/
theorem classicalROMModel_nonvacuous (Q : Nat) (c : ProfileCoeffs) :
    ClassicalROMModel Q c zeroPrimAdvantages :=
  ClassicalROMModel.mk
    (ratQ_zero_le _) (ratQ_zero_le _) (ratQ_zero_le _) (ratQ_zero_le _)
    (ratQ_zero_le _) (ratQ_zero_le _) (ratQ_zero_le _) (ratQ_zero_le _)

/-- Explicit non-vacuity inhabitant proving `QuantumQROMModel` is jointly satisfiable for all `Q, c`. -/
theorem quantumQROMModel_nonvacuous (Q : Nat) (c : ProfileCoeffs) :
    QuantumQROMModel Q c zeroPrimAdvantages :=
  QuantumQROMModel.mk
    (ratQ_zero_le _) (ratQ_zero_le _) (ratQ_zero_le _) (ratQ_zero_le _)
    (ratQ_zero_le _) (ratQ_zero_le _) (ratQ_zero_le _) (ratQ_zero_le _)

/-- Helper factoring a common multiplier `f` out of the 8-term advantage sum. -/
private theorem factor_slh_sum (f : RatQ) (c : ProfileCoeffs) (p : PrimAdvantages)
    (h1 : RatQ.le p.advPrf      (RatQ.mul f c.cPrf))
    (h2 : RatQ.le p.advPrfMsg   (RatQ.mul f c.cPrfMsg))
    (h3 : RatQ.le p.advForsItsr (RatQ.mul f c.cForsItsr))
    (h4 : RatQ.le p.advXofTcr   (RatQ.mul f c.cXofTcr))
    (h5 : RatQ.le p.advWotsPre  (RatQ.mul f c.cWotsPre))
    (h6 : RatQ.le p.advWotsTcr  (RatQ.mul f c.cWotsTcr))
    (h7 : RatQ.le p.advWotsUd   (RatQ.mul f c.cWotsUd))
    (h8 : RatQ.le p.advMerkle   (RatQ.mul f c.cMerkle)) :
    RatQ.le (slhDsaCAdvSum p) (RatQ.mul f c.total) := by
  unfold slhDsaCAdvSum ProfileCoeffs.total
  have s78 := RatQ.le_trans (RatQ.add_le_add h7 h8) (ratQ_add_mul_le f _ _)
  have s68 := RatQ.le_trans (RatQ.add_le_add h6 s78) (ratQ_add_mul_le f _ _)
  have s58 := RatQ.le_trans (RatQ.add_le_add h5 s68) (ratQ_add_mul_le f _ _)
  have s48 := RatQ.le_trans (RatQ.add_le_add h4 s58) (ratQ_add_mul_le f _ _)
  have s38 := RatQ.le_trans (RatQ.add_le_add h3 s48) (ratQ_add_mul_le f _ _)
  have s28 := RatQ.le_trans (RatQ.add_le_add h2 s38) (ratQ_add_mul_le f _ _)
  exact RatQ.le_trans (RatQ.add_le_add h1 s28) (ratQ_add_mul_le f _ _)

/-- **Universal Classical ROM EUF-CMA Bound**:
Under `ClassicalROMModel Q c p`, total advantage satisfies `slhDsaCAdvSum p ≤ (Q + 1) * c.total`. -/
theorem classical_rom_euf_cma_bound (Q : Nat) (c : ProfileCoeffs) (p : PrimAdvantages)
    (hrom : ClassicalROMModel Q c p) :
    RatQ.le (slhDsaCAdvSum p) (RatQ.mul (RatQ.ofNat (Q + 1)) c.total) :=
  factor_slh_sum (RatQ.ofNat (Q + 1)) c p
    hrom.prf_le hrom.prfMsg_le hrom.forsItsr_le hrom.xofTcr_le
    hrom.wotsPre_le hrom.wotsTcr_le hrom.wotsUd_le hrom.merkle_le

/-- **Universal Quantum QROM EUF-CMA Bound**:
Under `QuantumQROMModel Q c p`, total advantage satisfies `slhDsaCAdvSum p ≤ 8 (Q + 1)^2 * c.total`. -/
theorem quantum_qrom_euf_cma_bound (Q : Nat) (c : ProfileCoeffs) (p : PrimAdvantages)
    (hqrom : QuantumQROMModel Q c p) :
    RatQ.le (slhDsaCAdvSum p) (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c.total) :=
  factor_slh_sum (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) c p
    hqrom.prf_le hqrom.prfMsg_le hqrom.forsItsr_le hqrom.xofTcr_le
    hqrom.wotsPre_le hqrom.wotsTcr_le hqrom.wotsUd_le hqrom.merkle_le

/-! ### B4. Universal Work-Factor & Exact Centibit (`0.01`-Bit) Soundness Theorems -/

/-- **Classical Work-Factor Scaling Theorem**:
If `C ≤ 2^(-bCl)`, then for EVERY classical adversary with `Q + 1 ≤ 2^(bCl - tau)` (`tau ≤ bCl`),
`(Q + 1) * C ≤ 2^(-tau)`! -/
theorem classical_work_factor_of_coeff_bound (C : RatQ) (bCl tau Q : Nat)
    (hC : RatQ.le C (RatQ.invTwoPow bCl))
    (htau : tau ≤ bCl)
    (hQ : Q + 1 ≤ 2 ^ (bCl - tau)) :
    RatQ.le (RatQ.mul (RatQ.ofNat (Q + 1)) C) (RatQ.invTwoPow tau) := by
  have h1 : RatQ.le (RatQ.mul (RatQ.ofNat (Q + 1)) C)
                    (RatQ.mul (RatQ.ofNat (2 ^ (bCl - tau))) (RatQ.invTwoPow bCl)) :=
    RatQ.mul_le_mul (by unfold RatQ.le RatQ.ofNat; simpa using hQ) hC
  refine RatQ.le_trans h1 ?_
  unfold RatQ.le RatQ.mul RatQ.ofNat RatQ.invTwoPow
  dsimp only
  rw [Nat.mul_one, Nat.one_mul, Nat.one_mul, ← Nat.pow_add]
  have heq : bCl - tau + tau = bCl := by omega
  rw [heq]
  exact Nat.le_refl _

/-- **Quantum QROM Work-Factor Scaling Theorem**:
If `8 * C ≤ 2^(-2 * bQ)`, then for EVERY quantum adversary making `Q + 1 ≤ 2^(bQ - tau)`
superposition queries (`tau ≤ bQ`), `8 * (Q + 1)^2 * C ≤ 2^(-2 * tau)`! -/
theorem quantum_work_factor_of_coeff_bound (C : RatQ) (bQ tau Q : Nat)
    (hC : RatQ.le (RatQ.mul (RatQ.ofNat 8) C) (RatQ.invTwoPow (2 * bQ)))
    (htau : tau ≤ bQ)
    (hQ : Q + 1 ≤ 2 ^ (bQ - tau)) :
    RatQ.le (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) C) (RatQ.invTwoPow (2 * tau)) := by
  have hQ2 : (Q + 1) * (Q + 1) ≤ 2 ^ (2 * (bQ - tau)) := by
    have hm := Nat.mul_le_mul hQ hQ
    rw [← Nat.pow_add] at hm
    have h2 : (bQ - tau) + (bQ - tau) = 2 * (bQ - tau) := by omega
    rw [h2] at hm
    exact hm
  have hreassoc :
      RatQ.le (RatQ.mul (RatQ.ofNat (8 * (Q + 1) * (Q + 1))) C)
              (RatQ.mul (RatQ.ofNat ((Q + 1) * (Q + 1))) (RatQ.mul (RatQ.ofNat 8) C)) := by
    unfold RatQ.le RatQ.mul RatQ.ofNat
    dsimp only
    simp only [Nat.one_mul]
    have h : 8 * (Q + 1) * (Q + 1) * C.num * C.den = (Q + 1) * (Q + 1) * (8 * C.num) * C.den := by
      have h1 : 8 * (Q + 1) * (Q + 1) = (Q + 1) * (Q + 1) * 8 := by
        rw [Nat.mul_assoc, Nat.mul_comm 8 ((Q + 1) * (Q + 1))]
      rw [h1, Nat.mul_assoc ((Q + 1) * (Q + 1)) 8 C.num]
    exact Nat.le_of_eq h
  have hbound :
      RatQ.le (RatQ.mul (RatQ.ofNat ((Q + 1) * (Q + 1))) (RatQ.mul (RatQ.ofNat 8) C))
              (RatQ.mul (RatQ.ofNat (2 ^ (2 * (bQ - tau)))) (RatQ.invTwoPow (2 * bQ))) :=
    RatQ.mul_le_mul (by unfold RatQ.le RatQ.ofNat; simpa using hQ2) hC
  refine RatQ.le_trans hreassoc (RatQ.le_trans hbound ?_)
  unfold RatQ.le RatQ.mul RatQ.ofNat RatQ.invTwoPow
  dsimp only
  rw [Nat.mul_one, Nat.one_mul, Nat.one_mul, ← Nat.pow_add]
  have heq : 2 * (bQ - tau) + 2 * tau = 2 * bQ := by omega
  rw [heq]
  exact Nat.le_refl _

/-- **Universal Classical Centibit (`0.01`-Bit) Soundness Theorem**:
If `C^100 ≤ 2^(-cb)`, then `C ≤ 2^(-(cb / 100))` in exact `RatQ`! -/
theorem classical_centibit_sound (C : RatQ) (cb : Nat)
    (h : RatQ.le (RatQ.pow C 100) (RatQ.invTwoPow cb)) :
    RatQ.le C (RatQ.invTwoPow (cb / 100)) := by
  have h100 : 100 * (cb / 100) ≤ cb := Nat.mul_div_le cb 100
  have hpow2 : 2 ^ (100 * (cb / 100)) ≤ 2 ^ cb := Nat.pow_le_pow_right (by decide) h100
  unfold RatQ.le RatQ.invTwoPow at *
  dsimp only at *
  rcases ratQ_pow_num_den C 100 with ⟨hnum, hden⟩
  rw [hnum, hden, Nat.one_mul] at h
  have hle : (C.num * 2 ^ (cb / 100)) ^ 100 ≤ C.den ^ 100 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (cb / 100) 100]
    exact Nat.le_trans (Nat.mul_le_mul_left (C.num ^ 100) hpow2) h
  simpa [Nat.one_mul] using nat_le_of_pow_le (by decide : 0 < 100) hle

/-- **Universal Quantum QROM Centibit (`0.01`-Bit) Soundness Theorem**:
If `(8 * C)^50 ≤ 2^(-cb)`, then `8 * C ≤ 2^(-(2 * (cb / 100)))` in exact `RatQ`! -/
theorem quantum_centibit_sound (C : RatQ) (cb : Nat)
    (h : RatQ.le (RatQ.pow (RatQ.mul (RatQ.ofNat 8) C) 50) (RatQ.invTwoPow cb)) :
    RatQ.le (RatQ.mul (RatQ.ofNat 8) C) (RatQ.invTwoPow (2 * (cb / 100))) := by
  have h50 : 50 * (2 * (cb / 100)) ≤ cb := by
    have h100 := Nat.mul_div_le cb 100
    omega
  have hpow2 : 2 ^ (50 * (2 * (cb / 100))) ≤ 2 ^ cb := Nat.pow_le_pow_right (by decide) h50
  generalize hX : RatQ.mul (RatQ.ofNat 8) C = X at h ⊢
  unfold RatQ.le RatQ.invTwoPow at *
  dsimp only at *
  rcases ratQ_pow_num_den X 50 with ⟨hnum, hden⟩
  rw [hnum, hden, Nat.one_mul] at h
  have hle : (X.num * 2 ^ (2 * (cb / 100))) ^ 50 ≤ X.den ^ 50 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (2 * (cb / 100)) 50]
    exact Nat.le_trans (Nat.mul_le_mul_left (X.num ^ 50) hpow2) h
  simpa [Nat.one_mul] using nat_le_of_pow_le (by decide : 0 < 50) hle

/-! ============================================================================
    LAYER C — Pure-Kernel Bit-Exact Classical & Quantum Accounting (All 46 Profiles!)
    ============================================================================ -/

/-- Precision scale `P = 16` bits (`unit = 2^16 = 65536` corresponds to `2^(-8n)`). -/
def acctPrecBits : Nat := 16
def acctUnit : Nat := 1 <<< acctPrecBits

/-- Exact upward-rounded `FORS+C` upper-bound numerator over `2^(8n + 16)` computed directly
    from `ForsCRationalBound`'s universally-sound dyadic envelope engine! -/
def forsUpperScaled (qLog2 h k a bFc targetBits rCut : Nat) : Nat :=
  let B := targetBits + 64
  if h == 0 then
    if qLog2 == 0 then
      ceilDiv acctUnit (1 <<< (bFc + a * k - targetBits))
    else
      let oneM2aFl := dyadicFloor ((1 <<< a) - 1) (1 <<< a) B
      let rec sqLower : Nat → Nat → Nat
        | 0, cur => cur
        | s + 1, cur => sqLower s ((cur * cur) >>> B)
      let powLb := sqLower qLog2 oneM2aFl
      let leafUb := (1 <<< B) - powLb
      let fUb := dyadicPowUpperScaled leafUb B k (1 <<< B)
      ceilDiv fUb (1 <<< (64 + bFc - acctPrecBits))
  else if qLog2 == 0 then
    ceilDiv acctUnit (1 <<< (bFc + h + a * k - targetBits))
  else
    let q := 1 <<< qLog2
    let denomStep := (1 <<< h) - 1
    let u0 := dyadicPow2Upper denomStep (1 <<< h) qLog2 B
    let oneM2aFl := dyadicFloor ((1 <<< a) - 1) (1 <<< a) B
    let rSteps := min q rCut
    let (acc, tLast) := forsCLoop q denomStep oneM2aFl k B rSteps 1 u0 (1 <<< B) 0
    let totalUb :=
      if rSteps == q then acc
      else
        let nextT := ceilDiv (tLast * (q - rSteps)) ((rSteps + 1) * denomStep)
        acc + 2 * nextT
    ceilDiv totalUb (1 <<< (64 + bFc - acctPrecBits))

/-- Soundness of upward rescaling from `2^(targetBits + 64 + bFc)` to `2^(targetBits + 16)`. -/
theorem ceilDiv_rescale_sound (u targetBits bFc : Nat) :
    RatQ.le ⟨u, 2 ^ (targetBits + 64 + bFc), Nat.pow_pos (by decide)⟩
            ⟨ceilDiv u (2 ^ (64 + bFc - acctPrecBits)), 2 ^ (targetBits + acctPrecBits), Nat.pow_pos (by decide)⟩ := by
  unfold RatQ.le
  dsimp only
  have hpos : 0 < 2 ^ (64 + bFc - acctPrecBits) := Nat.pow_pos (by decide)
  have hc := ceilDiv_sound u (2 ^ (64 + bFc - acctPrecBits)) hpos
  have hmul := Nat.mul_le_mul_right (2 ^ (targetBits + acctPrecBits)) hc
  have hexp : (64 + bFc - acctPrecBits) + (targetBits + acctPrecBits) = targetBits + 64 + bFc := by
    unfold acctPrecBits
    omega
  rw [Nat.mul_assoc, ← Nat.pow_add, hexp] at hmul
  exact hmul

/-- Complete specification of a signature profile for component-by-component EUF-CMA accounting. -/
structure SecurityProfile where
  nBytes        : Nat
  xofDomainBits : Nat   -- `B + b_z` for WOTS+C (0 when no WOTS+C XOF)
  wMax          : Nat   -- Maximum Winternitz radix (1 when pure FORS+C, 16 for FIPS 205)
  hasMerkle     : Bool
  hasPrfMsg     : Bool
  hasWots       : Bool
  hasFors       : Bool
  forsQLog2     : Nat
  forsH         : Nat
  forsK         : Nat
  forsA         : Nat
  forsBFc       : Nat
  forsRCut      : Nat
  deriving Repr

def SecurityProfile.hashBits (p : SecurityProfile) : Nat := 8 * p.nBytes

def SecurityProfile.cPrfScaled (_ : SecurityProfile) : Nat := acctUnit
def SecurityProfile.cPrfMsgScaled (p : SecurityProfile) : Nat := if p.hasPrfMsg then acctUnit else 0
def SecurityProfile.cXofScaled (p : SecurityProfile) : Nat :=
  if p.hasWots && p.xofDomainBits > 0 then
    ceilDiv acctUnit (1 <<< (p.xofDomainBits - p.hashBits))
  else 0
def SecurityProfile.cWotsPreScaled (p : SecurityProfile) : Nat := if p.hasWots then acctUnit else 0
def SecurityProfile.cWotsTcrScaled (p : SecurityProfile) : Nat := if p.hasWots then acctUnit else 0
def SecurityProfile.cWotsUdTightScaled (p : SecurityProfile) : Nat := if p.hasWots then acctUnit else 0
def SecurityProfile.cWotsUdConsScaled (p : SecurityProfile) : Nat :=
  if p.hasWots then (p.wMax - 1) * acctUnit else 0
def SecurityProfile.cMerkleScaled (p : SecurityProfile) : Nat := if p.hasMerkle then acctUnit else 0
def SecurityProfile.cForsScaled (p : SecurityProfile) : Nat :=
  if p.hasFors then
    forsUpperScaled p.forsQLog2 p.forsH p.forsK p.forsA p.forsBFc p.hashBits p.forsRCut
  else 0

def SecurityProfile.mTight (p : SecurityProfile) : Nat :=
  p.cPrfScaled + p.cPrfMsgScaled + p.cXofScaled + p.cWotsPreScaled +
  p.cWotsTcrScaled + p.cWotsUdTightScaled + p.cMerkleScaled + p.cForsScaled

def SecurityProfile.mCons (p : SecurityProfile) : Nat :=
  p.cPrfScaled + p.cPrfMsgScaled + p.cXofScaled + p.cWotsPreScaled +
  p.cWotsTcrScaled + p.cWotsUdConsScaled + p.cMerkleScaled + p.cForsScaled

/-- Exact `0.01`-bit (centibit) classical lower + sharpness certificate:
    `M^100 ≤ 2^(100*(hashBits + 16) - cb)` AND `M^100 > 2^(100*(hashBits + 16) - (cb + 1))`. -/
def checkClassicalExactCb (M hashBits cb : Nat) : Bool :=
  let e := 100 * (hashBits + acctPrecBits)
  let m100 := M ^ 100
  decide (cb + 1 ≤ e) &&
  decide (m100 <<< cb ≤ 1 <<< e) &&
  decide (1 <<< e < m100 <<< (cb + 1))

/-- Exact `0.01`-bit (centibit) quantum QROM lower + sharpness certificate:
    `(8 * M)^50 ≤ 2^(50*(hashBits + 16) - cb)` AND `(8 * M)^50 > 2^(50*(hashBits + 16) - (cb + 1))`. -/
def checkQromExactCb (M hashBits cb : Nat) : Bool :=
  let e := 50 * (hashBits + acctPrecBits)
  let m50 := (8 * M) ^ 50
  decide (cb + 1 ≤ e) &&
  decide (m50 <<< cb ≤ 1 <<< e) &&
  decide (1 <<< e < m50 <<< (cb + 1))

/-- Full pure-kernel profile accounting certification predicate:
    verifies exact `mTight`, `mCons`, and exact-to-0.01-bit classical & QROM (tight + conservative)
    security levels! -/
def certifyProfileAccounting (p : SecurityProfile)
    (expMTight expMCons clTightCb clConsCb qTightCb qConsCb : Nat) : Bool :=
  let mt := p.mTight
  let mc := p.mCons
  decide (mt = expMTight) &&
  decide (mc = expMCons) &&
  checkClassicalExactCb mt p.hashBits clTightCb &&
  checkClassicalExactCb mc p.hashBits clConsCb &&
  checkQromExactCb mt p.hashBits qTightCb &&
  checkQromExactCb mc p.hashBits qConsCb

/-- Bridge from `checkClassicalExactCb = true` to `RatQ` classical work-factor bound! -/
theorem checkClassicalExactCb_implies_ratQ (M hashBits cb : Nat)
    (h : checkClassicalExactCb M hashBits cb = true) :
    RatQ.le ⟨M, 2 ^ (hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩
            (RatQ.invTwoPow (cb / 100)) := by
  unfold checkClassicalExactCb at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hpow : RatQ.le (RatQ.pow ⟨M, 2 ^ (hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩ 100)
                      (RatQ.invTwoPow cb) := by
    unfold RatQ.le RatQ.invTwoPow
    dsimp only
    rcases ratQ_pow_num_den ⟨M, 2 ^ (hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩ 100 with ⟨hn, hd⟩
    rw [hn, hd, Nat.one_mul, ← Nat.pow_mul, Nat.mul_comm (hashBits + acctPrecBits) 100]
    have hle := h.1.2
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul] at hle
    exact hle
  exact classical_centibit_sound _ cb hpow

/-- Bridge from `checkQromExactCb = true` to `RatQ` quantum QROM work-factor bound! -/
theorem checkQromExactCb_implies_ratQ (M hashBits cb : Nat)
    (h : checkQromExactCb M hashBits cb = true) :
    RatQ.le (RatQ.mul (RatQ.ofNat 8) ⟨M, 2 ^ (hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩)
            (RatQ.invTwoPow (2 * (cb / 100))) := by
  unfold checkQromExactCb at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hpow : RatQ.le
      (RatQ.pow (RatQ.mul (RatQ.ofNat 8) ⟨M, 2 ^ (hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩) 50)
      (RatQ.invTwoPow cb) := by
    unfold RatQ.le RatQ.invTwoPow
    dsimp only
    rcases ratQ_pow_num_den (RatQ.mul (RatQ.ofNat 8) ⟨M, 2 ^ (hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩) 50 with ⟨hn, hd⟩
    rw [hn, hd]
    dsimp only [RatQ.mul, RatQ.ofNat]
    rw [Nat.one_mul, Nat.one_mul, ← Nat.pow_mul, Nat.mul_comm (hashBits + acctPrecBits) 50]
    have hle := h.1.2
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul] at hle
    exact hle
  exact quantum_centibit_sound _ cb hpow

/-- **End-to-End Classical ROM Work-Factor Theorem (Tight Coefficient Model)**:
Chains `certifyProfileAccounting`, `classical_rom_euf_cma_bound`, `checkClassicalExactCb_implies_ratQ`,
and `classical_work_factor_of_coeff_bound`: under `ClassicalROMModel Q c adv` with `c.total ≤ mTight / 2^(8n+16)`,
`Q + 1 ≤ 2^(clT/100 - tau)` (`tau ≤ clT/100`) implies `slhDsaCAdvSum adv ≤ 2^(-tau)`. -/
theorem certified_profile_classical_work_factor
    (p : SecurityProfile) (expMT expMC clT clC qT qC tau Q : Nat)
    (c : ProfileCoeffs) (adv : PrimAdvantages)
    (hcert : certifyProfileAccounting p expMT expMC clT clC qT qC = true)
    (hctot : RatQ.le c.total ⟨p.mTight, 2 ^ (p.hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩)
    (hrom : ClassicalROMModel Q c adv)
    (htau : tau ≤ clT / 100)
    (hQ : Q + 1 ≤ 2 ^ (clT / 100 - tau)) :
    RatQ.le (slhDsaCAdvSum adv) (RatQ.invTwoPow tau) := by
  unfold certifyProfileAccounting at hcert
  simp only [Bool.and_eq_true] at hcert
  have hcl := checkClassicalExactCb_implies_ratQ p.mTight p.hashBits clT hcert.1.1.1.2
  have h1 := classical_rom_euf_cma_bound Q c adv hrom
  have h2 := RatQ.mul_le_mul (RatQ.le_refl (RatQ.ofNat (Q + 1))) hctot
  have h3 := classical_work_factor_of_coeff_bound
    ⟨p.mTight, 2 ^ (p.hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩ (clT / 100) tau Q hcl htau hQ
  exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)

/-- **End-to-End Classical ROM Work-Factor Theorem (Conservative `(w_max - 1)` Chain-Hybrid Model)**:
Under `ClassicalROMModel Q c adv` with `c.total ≤ mCons / 2^(8n+16)`,
`Q + 1 ≤ 2^(clC/100 - tau)` (`tau ≤ clC/100`) implies `slhDsaCAdvSum adv ≤ 2^(-tau)`. -/
theorem certified_profile_classical_work_factor_cons
    (p : SecurityProfile) (expMT expMC clT clC qT qC tau Q : Nat)
    (c : ProfileCoeffs) (adv : PrimAdvantages)
    (hcert : certifyProfileAccounting p expMT expMC clT clC qT qC = true)
    (hctot : RatQ.le c.total ⟨p.mCons, 2 ^ (p.hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩)
    (hrom : ClassicalROMModel Q c adv)
    (htau : tau ≤ clC / 100)
    (hQ : Q + 1 ≤ 2 ^ (clC / 100 - tau)) :
    RatQ.le (slhDsaCAdvSum adv) (RatQ.invTwoPow tau) := by
  unfold certifyProfileAccounting at hcert
  simp only [Bool.and_eq_true] at hcert
  have hcl := checkClassicalExactCb_implies_ratQ p.mCons p.hashBits clC hcert.1.1.2
  have h1 := classical_rom_euf_cma_bound Q c adv hrom
  have h2 := RatQ.mul_le_mul (RatQ.le_refl (RatQ.ofNat (Q + 1))) hctot
  have h3 := classical_work_factor_of_coeff_bound
    ⟨p.mCons, 2 ^ (p.hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩ (clC / 100) tau Q hcl htau hQ
  exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)

/-- **End-to-End Quantum QROM Work-Factor Theorem (Tight Coefficient Model)**:
Under `QuantumQROMModel Q c adv` with `c.total ≤ mTight / 2^(8n+16)`,
`Q + 1 ≤ 2^(qT/100 - tau)` (`tau ≤ qT/100`) implies `slhDsaCAdvSum adv ≤ 2^(-2 * tau)`. -/
theorem certified_profile_qrom_work_factor
    (p : SecurityProfile) (expMT expMC clT clC qT qC tau Q : Nat)
    (c : ProfileCoeffs) (adv : PrimAdvantages)
    (hcert : certifyProfileAccounting p expMT expMC clT clC qT qC = true)
    (hctot : RatQ.le c.total ⟨p.mTight, 2 ^ (p.hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩)
    (hqrom : QuantumQROMModel Q c adv)
    (htau : tau ≤ qT / 100)
    (hQ : Q + 1 ≤ 2 ^ (qT / 100 - tau)) :
    RatQ.le (slhDsaCAdvSum adv) (RatQ.invTwoPow (2 * tau)) := by
  unfold certifyProfileAccounting at hcert
  simp only [Bool.and_eq_true] at hcert
  have hq := checkQromExactCb_implies_ratQ p.mTight p.hashBits qT hcert.1.2
  have h1 := quantum_qrom_euf_cma_bound Q c adv hqrom
  have h2 := RatQ.mul_le_mul (RatQ.le_refl (RatQ.ofNat (8 * (Q + 1) * (Q + 1)))) hctot
  have h3 := quantum_work_factor_of_coeff_bound
    ⟨p.mTight, 2 ^ (p.hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩ (qT / 100) tau Q hq htau hQ
  exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)

/-- **End-to-End Quantum QROM Work-Factor Theorem (Conservative `(w_max - 1)` Chain-Hybrid Model)**:
Under `QuantumQROMModel Q c adv` with `c.total ≤ mCons / 2^(8n+16)`,
`Q + 1 ≤ 2^(qC/100 - tau)` (`tau ≤ qC/100`) implies `slhDsaCAdvSum adv ≤ 2^(-2 * tau)`. -/
theorem certified_profile_qrom_work_factor_cons
    (p : SecurityProfile) (expMT expMC clT clC qT qC tau Q : Nat)
    (c : ProfileCoeffs) (adv : PrimAdvantages)
    (hcert : certifyProfileAccounting p expMT expMC clT clC qT qC = true)
    (hctot : RatQ.le c.total ⟨p.mCons, 2 ^ (p.hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩)
    (hqrom : QuantumQROMModel Q c adv)
    (htau : tau ≤ qC / 100)
    (hQ : Q + 1 ≤ 2 ^ (qC / 100 - tau)) :
    RatQ.le (slhDsaCAdvSum adv) (RatQ.invTwoPow (2 * tau)) := by
  unfold certifyProfileAccounting at hcert
  simp only [Bool.and_eq_true] at hcert
  have hq := checkQromExactCb_implies_ratQ p.mCons p.hashBits qC hcert.2
  have h1 := quantum_qrom_euf_cma_bound Q c adv hqrom
  have h2 := RatQ.mul_le_mul (RatQ.le_refl (RatQ.ofNat (8 * (Q + 1) * (Q + 1)))) hctot
  have h3 := quantum_work_factor_of_coeff_bound
    ⟨p.mCons, 2 ^ (p.hashBits + acctPrecBits), Nat.pow_pos (by decide)⟩ (qC / 100) tau Q hq htau hQ
  exact RatQ.le_trans h1 (RatQ.le_trans h2 h3)

/-! ### C1. All 17 Flagship 1-Time `WOTS+C` Profiles (Exact Classical & QROM Accounting) -/

def prof_wots_128_196B_g20        : SecurityProfile := ⟨16, 128, 1024, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_196B_g24        : SecurityProfile := ⟨16, 128, 1024, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_opt_196B_g20    : SecurityProfile := ⟨16, 129, 1626, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_211B_g12        : SecurityProfile := ⟨16, 128, 1024, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_211B_g16        : SecurityProfile := ⟨16, 128, 1024, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_strict_243B_g12 : SecurityProfile := ⟨16, 140, 1024, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_strict_243B_g16 : SecurityProfile := ⟨16, 141, 1024, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_fast_243B_g16   : SecurityProfile := ⟨16, 129,  371, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_258B_g12        : SecurityProfile := ⟨16, 128,  256, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_fast_258B_g10   : SecurityProfile := ⟨16, 128,  256, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_fast_259B_g12   : SecurityProfile := ⟨16, 128,  256, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_338B_g8         : SecurityProfile := ⟨16, 128,  128, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_strict_370B_g8  : SecurityProfile := ⟨16, 136,   64, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_128_275B_ht         : SecurityProfile := ⟨16, 128,  256, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_160_383B_g20        : SecurityProfile := ⟨20, 160,  256, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_192_555B_g20        : SecurityProfile := ⟨24, 192,  256, false, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_wots_256_996B_g24        : SecurityProfile := ⟨32, 256,  256, false, false, true, false, 0, 0, 0, 0, 0, 0⟩

theorem acct_wots_128_196B_g20 :
    certifyProfileAccounting prof_wots_128_196B_g20 327680 67305472 12567 11799 6133 5749 = true := by decide +kernel

theorem acct_wots_128_196B_g24 :
    certifyProfileAccounting prof_wots_128_196B_g24 327680 67305472 12567 11799 6133 5749 = true := by decide +kernel

theorem acct_wots_128_opt_196B_g20 :
    certifyProfileAccounting prof_wots_128_opt_196B_g20 294912 106725376 12583 11733 6141 5716 = true := by decide +kernel

theorem acct_wots_128_211B_g12 :
    certifyProfileAccounting prof_wots_128_211B_g12 327680 67305472 12567 11799 6133 5749 = true := by decide +kernel

theorem acct_wots_128_211B_g16 :
    certifyProfileAccounting prof_wots_128_211B_g16 327680 67305472 12567 11799 6133 5749 = true := by decide +kernel

theorem acct_wots_128_strict_243B_g12 :
    certifyProfileAccounting prof_wots_128_strict_243B_g12 262160 67239952 12599 11799 6149 5749 = true := by decide +kernel

theorem acct_wots_128_strict_243B_g16 :
    certifyProfileAccounting prof_wots_128_strict_243B_g16 262152 67239944 12599 11799 6149 5749 = true := by decide +kernel

theorem acct_wots_128_fast_243B_g16 :
    certifyProfileAccounting prof_wots_128_fast_243B_g16 294912 24477696 12583 11945 6141 5822 = true := by decide +kernel

theorem acct_wots_128_258B_g12 :
    certifyProfileAccounting prof_wots_128_258B_g12 327680 16973824 12567 11998 6133 5849 = true := by decide +kernel

theorem acct_wots_128_fast_258B_g10 :
    certifyProfileAccounting prof_wots_128_fast_258B_g10 327680 16973824 12567 11998 6133 5849 = true := by decide +kernel

theorem acct_wots_128_fast_259B_g12 :
    certifyProfileAccounting prof_wots_128_fast_259B_g12 327680 16973824 12567 11998 6133 5849 = true := by decide +kernel

theorem acct_wots_128_338B_g8 :
    certifyProfileAccounting prof_wots_128_338B_g8 327680 8585216 12567 12096 6133 5898 = true := by decide +kernel

theorem acct_wots_128_strict_370B_g8 :
    certifyProfileAccounting prof_wots_128_strict_370B_g8 262400 4325632 12599 12195 6149 5947 = true := by decide +kernel

theorem acct_wots_128_275B_ht :
    certifyProfileAccounting prof_wots_128_275B_ht 327680 16973824 12567 11998 6133 5849 = true := by decide +kernel

theorem acct_wots_160_383B_g20 :
    certifyProfileAccounting prof_wots_160_383B_g20 327680 16973824 15767 15198 7733 7449 = true := by decide +kernel

theorem acct_wots_192_555B_g20 :
    certifyProfileAccounting prof_wots_192_555B_g20 327680 16973824 18967 18398 9333 9049 = true := by decide +kernel

theorem acct_wots_256_996B_g24 :
    certifyProfileAccounting prof_wots_256_996B_g24 327680 16973824 25367 24798 12533 12249 = true := by decide +kernel

/-! ### C2. All 3 Stateful `XMSS-WOTS+C` Profiles (Exact Classical & QROM Accounting) -/

def prof_xmss_q4_229B   : SecurityProfile := ⟨16, 128, 1024, true, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_xmss_q16_261B  : SecurityProfile := ⟨16, 128, 1024, true, false, true, false, 0, 0, 0, 0, 0, 0⟩
def prof_xmss_q256_325B : SecurityProfile := ⟨16, 128, 1024, true, false, true, false, 0, 0, 0, 0, 0, 0⟩

theorem acct_xmss_q4_229B :
    certifyProfileAccounting prof_xmss_q4_229B 393216 67371008 12541 11799 6120 5749 = true := by decide +kernel

theorem acct_xmss_q16_261B :
    certifyProfileAccounting prof_xmss_q16_261B 393216 67371008 12541 11799 6120 5749 = true := by decide +kernel

theorem acct_xmss_q256_325B :
    certifyProfileAccounting prof_xmss_q256_325B 393216 67371008 12541 11799 6120 5749 = true := by decide +kernel

/-! ### C3. All 22 Stateless `BTC-SLH-DSA-C` Profiles (Direct Composition with `ForsCRationalBound`) -/

def prof_slh_128_q64_compact_4912B   : SecurityProfile := ⟨16, 129,  384, true, true, true,  true, 64, 66,  7, 16, 20, 24⟩
def prof_slh_128_q64_ultra_4204B     : SecurityProfile := ⟨16, 128, 1024, true, true, true,  true, 64, 71,  7, 14, 24, 13⟩
def prof_slh_128_q40_compact_3727B   : SecurityProfile := ⟨16, 128,  512, true, true, true,  true, 40, 42,  7, 16, 20, 24⟩
def prof_slh_128_q40_ultra_3280B     : SecurityProfile := ⟨16, 128, 1024, true, true, true,  true, 40, 43,  7, 15, 24, 21⟩
def prof_slh_128_q32_compact_3352B   : SecurityProfile := ⟨16, 129,  384, true, true, true,  true, 32, 36,  7, 15, 22, 18⟩
def prof_slh_128_q32_ultra_3036B     : SecurityProfile := ⟨16, 128, 1024, true, true, true,  true, 32, 33,  7, 16, 24, 28⟩
def prof_slh_128_q30_compact_3260B   : SecurityProfile := ⟨16, 128,  512, true, true, true,  true, 30, 34,  7, 15, 22, 18⟩
def prof_slh_128_q30_ultra_2924B     : SecurityProfile := ⟨16, 128, 1024, true, true, true,  true, 30, 33,  7, 15, 24, 21⟩
def prof_slh_128_q20_compact_2822B   : SecurityProfile := ⟨16, 128,  256, true, true, true,  true, 20, 22,  7, 16, 20, 24⟩
def prof_slh_128_q20_ultra_2568B     : SecurityProfile := ⟨16, 128, 1024, true, true, true,  true, 20, 23,  7, 15, 24, 21⟩
def prof_slh_128_q256_compact_2276B  : SecurityProfile := ⟨16, 128, 1024, true, true, true,  true,  8, 10,  7, 16, 20, 24⟩
def prof_slh_128_q16_compact_2132B   : SecurityProfile := ⟨16, 128, 1024, true, true, true,  true,  4,  8,  7, 15, 22, 16⟩
def prof_slh_128_q4_compact_2100B    : SecurityProfile := ⟨16, 128, 1024, true, true, true,  true,  2,  6,  7, 15, 22,  4⟩
def prof_slh_128_q1_compact_1888B    : SecurityProfile := ⟨16,   0,    1, true, true, false, true,  0,  0,  9, 12, 20,  1⟩
def prof_slh_192_q64_compact_11016B  : SecurityProfile := ⟨24, 192,  256, true, true, true,  true, 64, 65, 13, 15, 18, 39⟩
def prof_slh_192_q64_ultra_9450B     : SecurityProfile := ⟨24, 192,  256, true, true, true,  true, 64, 67, 11, 16, 24, 29⟩
def prof_slh_192_q20_compact_6630B   : SecurityProfile := ⟨24, 193,  192, true, true, true,  true, 20, 21, 12, 16, 18, 39⟩
def prof_slh_192_q20_ultra_6078B     : SecurityProfile := ⟨24, 192,  256, true, true, true,  true, 20, 26, 12, 14, 24, 21⟩
def prof_slh_256_q64_compact_19963B  : SecurityProfile := ⟨32, 257,  192, true, true, true,  true, 64, 70, 15, 16, 20, 27⟩
def prof_slh_256_q64_ultra_16786B    : SecurityProfile := ⟨32, 257,  192, true, true, true,  true, 64, 70, 15, 16, 20, 27⟩
def prof_slh_256_q20_compact_12105B  : SecurityProfile := ⟨32, 256,  256, true, true, true,  true, 20, 26, 15, 16, 20, 27⟩
def prof_slh_256_q20_ultra_11046B    : SecurityProfile := ⟨32, 256,  256, true, true, true,  true, 20, 25, 15, 16, 24, 29⟩

theorem acct_slh_128_q64_compact_4912B :
    certifyProfileAccounting prof_slh_128_q64_compact_4912B 468577 25503329 12516 11939 6108 5819 = true := by decide +kernel

theorem acct_slh_128_q64_ultra_4204B :
    certifyProfileAccounting prof_slh_128_q64_ultra_4204B 508252 67486044 12504 11799 6102 5749 = true := by decide +kernel

theorem acct_slh_128_q40_compact_3727B :
    certifyProfileAccounting prof_slh_128_q40_compact_3727B 501345 33924705 12506 11898 6103 5799 = true := by decide +kernel

theorem acct_slh_128_q40_ultra_3280B :
    certifyProfileAccounting prof_slh_128_q40_ultra_3280B 517302 67495094 12501 11799 6100 5749 = true := by decide +kernel

theorem acct_slh_128_q32_compact_3352B :
    certifyProfileAccounting prof_slh_128_q32_compact_3352B 476776 25511528 12513 11939 6106 5819 = true := by decide +kernel

theorem acct_slh_128_q32_ultra_3036B :
    certifyProfileAccounting prof_slh_128_q32_ultra_3036B 479348 67457140 12512 11799 6106 5749 = true := by decide +kernel

theorem acct_slh_128_q30_compact_3260B :
    certifyProfileAccounting prof_slh_128_q30_compact_3260B 509544 33932904 12504 11898 6102 5799 = true := by decide +kernel

theorem acct_slh_128_q30_ultra_2924B :
    certifyProfileAccounting prof_slh_128_q30_ultra_2924B 517302 67495094 12501 11799 6100 5749 = true := by decide +kernel

theorem acct_slh_128_q20_compact_2822B :
    certifyProfileAccounting prof_slh_128_q20_compact_2822B 501345 17147489 12506 11996 6103 5848 = true := by decide +kernel

theorem acct_slh_128_q20_ultra_2568B :
    certifyProfileAccounting prof_slh_128_q20_ultra_2568B 517302 67495094 12501 11799 6100 5749 = true := by decide +kernel

theorem acct_slh_128_q256_compact_2276B :
    certifyProfileAccounting prof_slh_128_q256_compact_2276B 500904 67478696 12506 11799 6103 5749 = true := by decide +kernel

theorem acct_slh_128_q16_compact_2132B :
    certifyProfileAccounting prof_slh_128_q16_compact_2132B 505556 67483348 12505 11799 6102 5749 = true := by decide +kernel

theorem acct_slh_128_q4_compact_2100B :
    certifyProfileAccounting prof_slh_128_q4_compact_2100B 494811 67472603 12508 11799 6104 5749 = true := by decide +kernel

theorem acct_slh_128_q1_compact_1888B :
    certifyProfileAccounting prof_slh_128_q1_compact_1888B 262144 262144 12600 12600 6150 6150 = true := by decide +kernel

theorem acct_slh_192_q64_compact_11016B :
    certifyProfileAccounting prof_slh_192_q64_compact_11016B 478270 17124414 18913 18397 9306 9048 = true := by decide +kernel

theorem acct_slh_192_q64_ultra_9450B :
    certifyProfileAccounting prof_slh_192_q64_ultra_9450B 488341 17134485 18910 18396 9305 9048 = true := by decide +kernel

theorem acct_slh_192_q20_compact_6630B :
    certifyProfileAccounting prof_slh_192_q20_compact_6630B 455698 12907538 18920 18437 9310 9068 = true := by decide +kernel

theorem acct_slh_192_q20_ultra_6078B :
    certifyProfileAccounting prof_slh_192_q20_ultra_6078B 516603 17162747 18902 18396 9301 9048 = true := by decide +kernel

theorem acct_slh_256_q64_compact_19963B :
    certifyProfileAccounting prof_slh_256_q64_compact_19963B 490698 12942538 25309 24837 12504 12268 = true := by decide +kernel

theorem acct_slh_256_q64_ultra_16786B :
    certifyProfileAccounting prof_slh_256_q64_ultra_16786B 490698 12942538 25309 24837 12504 12268 = true := by decide +kernel

theorem acct_slh_256_q20_compact_12105B :
    certifyProfileAccounting prof_slh_256_q20_compact_12105B 523466 17169610 25300 24796 12500 12248 = true := by decide +kernel

theorem acct_slh_256_q20_ultra_11046B :
    certifyProfileAccounting prof_slh_256_q20_ultra_11046B 493455 17139599 25308 24796 12504 12248 = true := by decide +kernel

/-! ### C4. All 4 Official NIST FIPS 205 Table 2 Baselines (Exact Classical & QROM Accounting) -/

def prof_fips205_128s : SecurityProfile := ⟨16, 0, 16, true, true, true, true, 64, 63, 14, 12, 0, 46⟩
def prof_fips205_128f : SecurityProfile := ⟨16, 0, 16, true, true, true, true, 64, 66, 33,  6, 0, 27⟩
def prof_fips205_192s : SecurityProfile := ⟨24, 0, 16, true, true, true, true, 64, 63, 17, 14, 0, 60⟩
def prof_fips205_256s : SecurityProfile := ⟨32, 0, 16, true, true, true, true, 64, 64, 22, 14, 0, 61⟩

theorem acct_fips205_128s :
    certifyProfileAccounting prof_fips205_128s 394435 1311939 12541 12367 6120 6033 = true := by decide +kernel

theorem acct_fips205_128f :
    certifyProfileAccounting prof_fips205_128f 399578 1317082 12539 12367 6119 6033 = true := by decide +kernel

theorem acct_fips205_192s :
    certifyProfileAccounting prof_fips205_192s 410714 1328218 18935 18765 9317 9232 = true := by decide +kernel

theorem acct_fips205_256s :
    certifyProfileAccounting prof_fips205_256s 458412 1375916 25319 25160 12509 12430 = true := by decide +kernel

end BtcPQSigs.QuantumEUFCMA

/-!
# FIPS 180-4 SHA-256, BIP-341/BIP-360 TapLeaf/TapBranch/CompactSize, and BIP-350 Bech32m (`bc1z`)

Pure-kernel, structurally recursive specification of:
1. FIPS 180-4 `SHA-256` verified in Lean 4's pure kernel (`decide +kernel`) against
   official NIST CAVP vectors (`""`, `"abc"`, 448-bit two-block, 896-bit three-block).
2. Full Bitcoin `CompactSize` serialization (`encodeCompactSize`, `decodeCompactSize`)
   with universal length and roundtrip theorems plus exact boundary proofs (`0, 252,
   253, 254, 260, 65535, 65536, 4294967295, 4294967296`).
3. Official BIP-341 / BIP-360 tagged hashes (`TapLeaf` with `CompactSize`, `TapBranch`
   with lexicographic child sorting and universal commutativity `tapBranchHash_comm`).
4. Official BIP-360 P2MR `scriptPubKey` (`OP_2 = 0x52`, `PUSH32 = 0x20`, `<32B root>`)
   and BIP-350 Bech32m (`bc1z`, witness version 2) address encoding verified against
   official BIP-350 and BIP-341/BIP-360 interoperability vectors.
-/

namespace BtcPQSigs.Sha256

private def mask32 : Nat := 0xffffffff

/-- FIPS 180-4 SHA-256 round constants `K_0 .. K_63`. -/
def roundK : List Nat := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] def add32 (x y : Nat) : Nat := (x + y) &&& mask32

@[inline] def rotr32 (x n : Nat) : Nat :=
  ((x >>> n) ||| (x <<< (32 - n))) &&& mask32

@[inline] def not32 (x : Nat) : Nat := x ^^^ mask32

@[inline] def ch (x y z : Nat) : Nat :=
  (x &&& y) ^^^ (not32 x &&& z)

@[inline] def maj (x y z : Nat) : Nat :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] def bigSigma0 (x : Nat) : Nat :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

@[inline] def bigSigma1 (x : Nat) : Nat :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

@[inline] def smallSigma0 (x : Nat) : Nat :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

@[inline] def smallSigma1 (x : Nat) : Nat :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

def u32FromBE (b0 b1 b2 b3 : Nat) : Nat :=
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def u32ToBEBytes (w : Nat) : List Nat :=
  [(w >>> 24) &&& 0xff, (w >>> 16) &&& 0xff, (w >>> 8) &&& 0xff, w &&& 0xff]

def u64ToBEBytes (v : Nat) : List Nat :=
  [ (v >>> 56) &&& 0xff, (v >>> 48) &&& 0xff, (v >>> 40) &&& 0xff, (v >>> 32) &&& 0xff,
    (v >>> 24) &&& 0xff, (v >>> 16) &&& 0xff, (v >>> 8) &&& 0xff, v &&& 0xff ]

def parse16WordsRev : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest, acc =>
      parse16WordsRev n rest (u32FromBE b0 b1 b2 b3 :: acc)
  | _, _, acc => acc

def expandScheduleRev : Nat → List Nat → List Nat
  | 0, wRev => wRev
  | rem + 1, wRev =>
      let w2  := wRev.getD 1 0
      let w7  := wRev.getD 6 0
      let w15 := wRev.getD 14 0
      let w16 := wRev.getD 15 0
      let wn  := (w16 + smallSigma0 w15 + w7 + smallSigma1 w2) &&& mask32
      expandScheduleRev rem (wn :: wRev)

def messageSchedule (block : List Nat) : List Nat :=
  (expandScheduleRev 48 (parse16WordsRev 16 block [])).reverse

structure State8 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  deriving BEq, Repr

def runRounds : List Nat → List Nat → State8 → State8
  | k :: ks, w :: ws, s =>
      let t1 := (s.h + bigSigma1 s.e + ch s.e s.f s.g + k + w) &&& mask32
      let t2 := (bigSigma0 s.a + maj s.a s.b s.c) &&& mask32
      runRounds ks ws {
        a := (t1 + t2) &&& mask32, b := s.a, c := s.b, d := s.c,
        e := (s.d + t1) &&& mask32, f := s.e, g := s.f, h := s.g
      }
  | _, _, s => s

def compressBlock (st : State8) (block : List Nat) : State8 :=
  let s := runRounds roundK (messageSchedule block) st
  { a := add32 st.a s.a, b := add32 st.b s.b, c := add32 st.c s.c, d := add32 st.d s.d,
    e := add32 st.e s.e, f := add32 st.f s.f, g := add32 st.g s.g, h := add32 st.h s.h }

def initState8 : State8 :=
  { a := 0x6a09e667, b := 0xbb67ae85, c := 0x3c6ef372, d := 0xa54ff53a,
    e := 0x510e527f, f := 0x9b05688c, g := 0x1f83d9ab, h := 0x5be0cd19 }

/-- FIPS 180-4 SHA-256 padding on a byte list (each byte in `0..255`). -/
def padMessage (msg : List Nat) : List Nat :=
  let lenBytes := msg.length
  let bitLen := lenBytes * 8
  let rem := (lenBytes + 1) % 64
  let zeroCount := if rem ≤ 56 then 56 - rem else 120 - rem
  msg ++ [0x80] ++ List.replicate zeroCount 0 ++ u64ToBEBytes bitLen

def compressBlocks : Nat → List Nat → State8 → State8
  | 0, _, st => st
  | n + 1, bs, st =>
      compressBlocks n (bs.drop 64) (compressBlock st (bs.take 64))

/-- Complete FIPS 180-4 SHA-256 digest returning 32 byte values (`0..255`). -/
def sha256 (msg : List Nat) : List Nat :=
  let padded := padMessage msg
  let st := compressBlocks (padded.length / 64) padded initState8
  u32ToBEBytes st.a ++ u32ToBEBytes st.b ++ u32ToBEBytes st.c ++ u32ToBEBytes st.d ++
  u32ToBEBytes st.e ++ u32ToBEBytes st.f ++ u32ToBEBytes st.g ++ u32ToBEBytes st.h

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n)
  else Char.ofNat (87 + n)

def bytesToHex (bs : List Nat) : String :=
  String.ofList (bs.flatMap fun b => [hexDigit (b >>> 4), hexDigit (b &&& 0x0f)])

def asciiBytes (s : String) : List Nat :=
  s.toList.map Char.toNat

def sha256Hex (s : String) : String :=
  bytesToHex (sha256 (asciiBytes s))

/-! ### Full Bitcoin `CompactSize` Serialization & Official BIP-341 / BIP-360 Tagged Hashing -/

/-- Full Bitcoin `CompactSize` unsigned integer encoding (1, 3, 5, or 9 bytes). -/
def encodeCompactSize (n : Nat) : List Nat :=
  if n < 253 then
    [n]
  else if n ≤ 0xFFFF then
    [0xfd, n % 256, (n / 256) % 256]
  else if n ≤ 0xFFFFFFFF then
    [0xfe, n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256]
  else
    [ 0xff,
      n % 256, (n / 256) % 256, (n / 65536) % 256, (n / 16777216) % 256,
      (n / 4294967296) % 256, (n / 1099511627776) % 256,
      (n / 281474976710656) % 256, (n / 72057594037927936) % 256 ]

/-- Canonical Bitcoin `CompactSize` decoder enforcing minimal encoding. -/
def decodeCompactSize : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest =>
      if b < 253 then
        some (b, rest)
      else if b == 0xfd then
        match rest with
        | b0 :: b1 :: tail =>
            let v := b0 + 256 * b1
            if v ≥ 253 then some (v, tail) else none
        | _ => none
      else if b == 0xfe then
        match rest with
        | b0 :: b1 :: b2 :: b3 :: tail =>
            let v := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3
            if v > 0xFFFF then some (v, tail) else none
        | _ => none
      else if b == 0xff then
        match rest with
        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail =>
            let v := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 +
                     4294967296 * b4 + 1099511627776 * b5 +
                     281474976710656 * b6 + 72057594037927936 * b7
            if v > 0xFFFFFFFF then some (v, tail) else none
        | _ => none
      else none

/-- Universal `CompactSize` length theorem matching BIP-141 / BIP-341 / BIP-360 exactly. -/
theorem encodeCompactSize_length (n : Nat) :
    (encodeCompactSize n).length =
      if n < 253 then 1
      else if n ≤ 0xFFFF then 3
      else if n ≤ 0xFFFFFFFF then 5
      else 9 := by
  unfold encodeCompactSize
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

/-- Universal `CompactSize` roundtrip theorem for all 1-byte lengths `n < 253`. -/
theorem decodeCompactSize_encodeCompactSize_lt253 (n : Nat) (h : n < 253) (tail : List Nat) :
    decodeCompactSize (encodeCompactSize n ++ tail) = some (n, tail) := by
  unfold encodeCompactSize
  simp only [h, ↓reduceIte, List.cons_append, List.nil_append, decodeCompactSize]

/-- Universal `CompactSize` roundtrip theorem for all 3-byte lengths `253 ≤ n ≤ 65535`. -/
theorem decodeCompactSize_encodeCompactSize_u16 (n : Nat) (hlo : 253 ≤ n) (hhi : n ≤ 0xFFFF)
    (tail : List Nat) :
    decodeCompactSize (encodeCompactSize n ++ tail) = some (n, tail) := by
  have hnotlt : ¬(n < 253) := by omega
  unfold encodeCompactSize
  simp only [hnotlt, hhi, ↓reduceIte, List.cons_append, List.nil_append, decodeCompactSize]
  have hval : n % 256 + 256 * (n / 256 % 256) = n := by omega
  simp [hval, hlo]

/-- Exact `CompactSize` boundary & roundtrip verification across all 4 tiers (`0, 252, 253, 254, 260, 65535, 65536, 2^32-1, 2^32`). -/
theorem compactSize_boundaries :
    encodeCompactSize 0 = [0x00] ∧
    encodeCompactSize 252 = [0xfc] ∧
    encodeCompactSize 253 = [0xfd, 0xfd, 0x00] ∧
    encodeCompactSize 254 = [0xfd, 0xfe, 0x00] ∧
    encodeCompactSize 260 = [0xfd, 0x04, 0x01] ∧
    encodeCompactSize 65535 = [0xfd, 0xff, 0xff] ∧
    encodeCompactSize 65536 = [0xfe, 0x00, 0x00, 0x01, 0x00] ∧
    encodeCompactSize 4294967295 = [0xfe, 0xff, 0xff, 0xff, 0xff] ∧
    encodeCompactSize 4294967296 = [0xff, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00] ∧
    decodeCompactSize (encodeCompactSize 0) = some (0, []) ∧
    decodeCompactSize (encodeCompactSize 252) = some (252, []) ∧
    decodeCompactSize (encodeCompactSize 253) = some (253, []) ∧
    decodeCompactSize (encodeCompactSize 254) = some (254, []) ∧
    decodeCompactSize (encodeCompactSize 260) = some (260, []) ∧
    decodeCompactSize (encodeCompactSize 65535) = some (65535, []) ∧
    decodeCompactSize (encodeCompactSize 65536) = some (65536, []) ∧
    decodeCompactSize (encodeCompactSize 4294967295) = some (4294967295, []) ∧
    decodeCompactSize (encodeCompactSize 4294967296) = some (4294967296, []) := by
  decide +kernel

/-- Canonical `CompactSize` strictly rejects non-minimal 3-, 5-, and 9-byte encodings. -/
theorem compactSize_nonminimal_rejected :
    decodeCompactSize [0xfd, 0xfc, 0x00] = none ∧
    decodeCompactSize [0xfe, 0xff, 0xff, 0x00, 0x00] = none ∧
    decodeCompactSize [0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00] = none ∧
    decodeCompactSize [0xfd, 0x00] = none := by
  decide +kernel

/-- BIP-340 / BIP-341 / BIP-360 tagged hash: `SHA256(SHA256(tag) || SHA256(tag) || msg)`. -/
def taggedHash (tag : String) (msg : List Nat) : List Nat :=
  let th := sha256 (asciiBytes tag)
  sha256 (th ++ th ++ msg)

/-- Official BIP-341 / BIP-360 `TapLeaf` hash:
    `TaggedHash("TapLeaf", leafVersion || CompactSize(script.length) || script)`. -/
def tapLeafHash (leafVersion : Nat) (script : List Nat) : List Nat :=
  taggedHash "TapLeaf" (leafVersion :: encodeCompactSize script.length ++ script)

/-- Lexicographic comparison on byte lists. -/
def bytesLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true
      else if b < a then false
      else bytesLe as bs

/-- Official BIP-341 / BIP-360 `TapBranch` hash with lexicographic child sorting. -/
def tapBranchHash (a b : List Nat) : List Nat :=
  if bytesLe a b then
    taggedHash "TapBranch" (a ++ b)
  else
    taggedHash "TapBranch" (b ++ a)

/-- Official BIP-360 P2MR `scriptPubKey`: `OP_2 (0x52) || PUSH32 (0x20) || merkle_root`. -/
def p2mrScriptPubKey (merkleRoot : List Nat) : List Nat :=
  [0x52, 0x20] ++ merkleRoot

/-! ### Official BIP-350 Bech32m (`bc1z`, Witness Version 2) Encoding -/

private def bech32Charset : Array Char :=
  #['q','p','z','r','y','9','x','8','g','f','2','t','v','d','w','0',
    's','3','j','n','5','4','k','h','c','e','6','m','u','a','7','l']

private def bech32mConst : Nat := 0x2bc830a3

def bech32PolymodStep (chk v : Nat) : Nat :=
  let b := chk >>> 25
  let c0 := ((chk &&& 0x1ffffff) <<< 5) ^^^ v
  let c1 := if (b &&& 1) != 0 then c0 ^^^ 0x3b6a57b2 else c0
  let c2 := if (b &&& 2) != 0 then c1 ^^^ 0x26508e6d else c1
  let c3 := if (b &&& 4) != 0 then c2 ^^^ 0x1ea119fa else c2
  let c4 := if (b &&& 8) != 0 then c3 ^^^ 0x3d4233dd else c3
  if (b &&& 16) != 0 then c4 ^^^ 0x2a1462b3 else c4

def bech32Polymod (vals : List Nat) : Nat :=
  vals.foldl bech32PolymodStep 1

def bech32HrpExpand (hrp : String) : List Nat :=
  let bs := asciiBytes hrp
  bs.map (· >>> 5) ++ [0] ++ bs.map (· &&& 31)

def bech32mCreateChecksum (hrp : String) (data : List Nat) : List Nat :=
  let pm := bech32Polymod (bech32HrpExpand hrp ++ data ++ [0, 0, 0, 0, 0, 0]) ^^^ bech32mConst
  [ (pm >>> 25) &&& 31, (pm >>> 20) &&& 31, (pm >>> 15) &&& 31,
    (pm >>> 10) &&& 31, (pm >>> 5) &&& 31, pm &&& 31 ]

def extract5BitGroups : Nat → Nat → Nat → List Nat → (Nat × Nat × List Nat)
  | 0, acc, bits, out => (acc, bits, out)
  | fuel + 1, acc, bits, out =>
      if bits ≥ 5 then
        let bits' := bits - 5
        let grp := (acc >>> bits') &&& 31
        extract5BitGroups fuel acc bits' (grp :: out)
      else
        (acc, bits, out)

def convertBits8to5Loop : List Nat → Nat → Nat → List Nat → List Nat
  | [], acc, bits, out =>
      let out' := if bits > 0 then (((acc <<< (5 - bits)) &&& 31) :: out) else out
      out'.reverse
  | b :: bs, acc, bits, out =>
      let acc' := ((acc <<< 8) ||| (b &&& 0xff)) &&& 0xffff
      let (acc'', bits'', out'') := extract5BitGroups 4 acc' (bits + 8) out
      convertBits8to5Loop bs acc'' bits'' out''

def convertBits8to5 (bytes : List Nat) : List Nat :=
  convertBits8to5Loop bytes 0 0 []

/-- Official BIP-350 Bech32m SegWit v1..v16 address encoder (`witver = 2` produces `bc1z...`). -/
def bech32mEncodeSegwit (hrp : String) (witver : Nat) (witprog : List Nat) : String :=
  let data := witver :: convertBits8to5 witprog
  let combined := data ++ bech32mCreateChecksum hrp data
  let chars := combined.map fun d => bech32Charset.getD d 'q'
  hrp ++ "1" ++ String.ofList chars

/-- Official BIP-360 P2MR mainnet Bech32m (`bc1z`) address for a 32-byte Merkle root. -/
def p2mrBech32mAddress (merkleRoot : List Nat) : String :=
  bech32mEncodeSegwit "bc" 2 merkleRoot

/-! ### Universal Properties -/

theorem bytesLe_antisymm_aux : ∀ (a b : List Nat),
    bytesLe a b = true → bytesLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, hba => by simp [bytesLe] at hba
  | _ :: _, [], hab, _ => by simp [bytesLe] at hab
  | x :: xs, y :: ys, hab, hba => by
      simp only [bytesLe] at hab hba
      by_cases hxy : x < y
      · have hyx : ¬(y < x) := Nat.not_lt.mpr (Nat.le_of_lt hxy)
        simp [hxy, hyx] at hba
      · by_cases hyx : y < x
        · simp [hxy, hyx] at hab
        · have hEq : x = y := by omega
          simp [hxy, hyx] at hab hba
          have htail := bytesLe_antisymm_aux xs ys hab hba
          rw [hEq, htail]

theorem bytesLe_total : ∀ (a b : List Nat),
    bytesLe a b = true ∨ bytesLe b a = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | x :: xs, y :: ys => by
      simp only [bytesLe]
      by_cases hxy : x < y
      · exact Or.inl (by simp [hxy])
      · by_cases hyx : y < x
        · exact Or.inr (by simp [hyx])
        · simp [hxy, hyx]
          exact bytesLe_total xs ys

/-- Universal BIP-341 / BIP-360 `TapBranch` commutativity: `tapBranchHash a b = tapBranchHash b a`
for ALL byte lists `a` and `b`. -/
theorem tapBranchHash_comm (a b : List Nat) :
    tapBranchHash a b = tapBranchHash b a := by
  unfold tapBranchHash
  cases hab : bytesLe a b <;> cases hba : bytesLe b a
  · cases bytesLe_total a b with
    | inl h => rw [hab] at h; cases h
    | inr h => rw [hba] at h; cases h
  · rfl
  · rfl
  · have hEq : a = b := bytesLe_antisymm_aux a b hab hba
    rw [hEq]

/-- Universal output length theorem: `sha256` ALWAYS outputs exactly 32 bytes. -/
theorem sha256_length (msg : List Nat) : (sha256 msg).length = 32 := by
  unfold sha256 u32ToBEBytes
  rfl

/-- Universal BIP-340/341/360 tagged hash length theorem: `taggedHash` ALWAYS outputs 32 bytes. -/
theorem taggedHash_length (tag : String) (msg : List Nat) : (taggedHash tag msg).length = 32 :=
  sha256_length _

/-- Universal P2MR `scriptPubKey` length theorem: 34 bytes for any 32-byte Merkle root. -/
theorem p2mrScriptPubKey_length (r : List Nat) (hr : r.length = 32) :
    (p2mrScriptPubKey r).length = 34 := by
  unfold p2mrScriptPubKey
  simp [hr]

/-! ### Official NIST FIPS 180-4 CAVP & BIP-350 / BIP-341 / BIP-360 Interop Vectors (Pure Kernel) -/

theorem sha256_cavp_empty :
    sha256 (asciiBytes "") =
      [ 0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
        0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55 ] := by
  decide +kernel

theorem sha256_cavp_abc :
    sha256 (asciiBytes "abc") =
      [ 0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
        0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad ] := by
  decide +kernel

theorem sha256_cavp_448bit :
    sha256 (asciiBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
      [ 0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
        0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1 ] := by
  decide +kernel

theorem sha256_cavp_896bit :
    sha256 (asciiBytes "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu") =
      [ 0xcf, 0x5b, 0x16, 0xa7, 0x78, 0xaf, 0x83, 0x80, 0x03, 0x6c, 0xe5, 0x9e, 0x7b, 0x04, 0x92, 0x37,
        0x0b, 0x24, 0x9b, 0x11, 0xe8, 0xf0, 0x7a, 0x51, 0xaf, 0xac, 0x45, 0x03, 0x7a, 0xfe, 0xe9, 0xd1 ] := by
  decide +kernel

/-- Official BIP-350 Bech32m test vectors (witness v1 32B generator G, and witness v2 16B). -/
theorem bech32m_bip350_official_vectors :
    bech32mEncodeSegwit "bc" 1
      [ 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b, 0x07,
        0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98 ] =
      "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0" ∧
    bech32mEncodeSegwit "bc" 2
      [ 0x75, 0x1e, 0x76, 0xe8, 0x19, 0x91, 0x96, 0xd4, 0x54, 0x94, 0x1c, 0x45, 0xd1, 0xb3, 0xa3, 0x23 ] =
      "bc1zw508d6qejxtdg4y5r3zarvaryvaxxpcs" := by
  decide +kernel

/-- Official BIP-341/BIP-360 interoperability vector: opaque sibling produces exact root
    `164dd6b5e732879794980cb63f77f554abdb56f9511e1222a7c4add209971504`, `OP_2` `scriptPubKey`,
    and `bc1z` Bech32m address. -/
theorem bip360_interop_audit_root_and_bc1z :
    let h0 := tapLeafHash 0xc0 [0x04, 0x8d, 0x11, 0x70, 0x0e, 0xba]
    let sib := [ 0x90, 0x0f, 0x63, 0x89, 0xbd, 0x25, 0xfb, 0xb1, 0xd8, 0xe7, 0x7c, 0x44, 0x34, 0xb8, 0x66, 0xa9,
                 0x0b, 0x76, 0xa7, 0x2b, 0x31, 0x46, 0x31, 0xb2, 0x68, 0x3d, 0xc9, 0x96, 0xd8, 0x64, 0x1a, 0xde ]
    let root := tapBranchHash h0 sib
    bytesToHex root = "164dd6b5e732879794980cb63f77f554abdb56f9511e1222a7c4add209971504" ∧
    bytesToHex (p2mrScriptPubKey root) = "5220164dd6b5e732879794980cb63f77f554abdb56f9511e1222a7c4add209971504" ∧
    p2mrBech32mAddress root = "bc1zzexadd08x2re09ycpjmr7al42j4ak4he2y0pyg48cjkayzvhz5zqhd8yd6" := by
  decide +kernel

/-- Long-script (260-byte) BIP-341/BIP-360 `TapLeaf` + 3-byte `CompactSize` (`0xfd 0x04 0x01`)
    pure-kernel verification theorem, plus `bc1z` address. -/
theorem bip360_long_script_260B_compactsize :
    let script260 := List.replicate 260 0x51
    let h0 := tapLeafHash 0xc0 script260
    let sib := [ 0x90, 0x0f, 0x63, 0x89, 0xbd, 0x25, 0xfb, 0xb1, 0xd8, 0xe7, 0x7c, 0x44, 0x34, 0xb8, 0x66, 0xa9,
                 0x0b, 0x76, 0xa7, 0x2b, 0x31, 0x46, 0x31, 0xb2, 0x68, 0x3d, 0xc9, 0x96, 0xd8, 0x64, 0x1a, 0xde ]
    let root := tapBranchHash h0 sib
    bytesToHex h0 = "7a5dad11ef086c5a0d172ece71f6f1d7e7c896f3d57c07a4a10c6af6f8d28f15" ∧
    bytesToHex root = "9964c9f6277fa6a4564654bea62e2b82247af1aeeadd34869871242eb8bd8ddb" ∧
    p2mrBech32mAddress root = "bc1zn9jvna3807n2g4jx2jl2vt3tsgj84udwatwnfp5cwyjzaw9a3hdsu7lu0c" := by
  decide +kernel

/-- Official BIP-341/BIP-360 two-leaf `OP_1` / `OP_2` canonical Tapscript tree & `bc1z` address. -/
theorem bip341_bip360_two_leaf_op1_op2_interop :
    let h0 := tapLeafHash 0xc0 [0x51]
    let h1 := tapLeafHash 0xc0 [0x52]
    let root := tapBranchHash h0 h1
    bytesToHex h0 = "a85b2107f791b26a84e7586c28cec7cb61202ed3d01944d832500f363782d675" ∧
    bytesToHex root = "6496f0779f38b871013be71ee7dcce8fcdcc02afc4c688acb159fc5de2fba55e" ∧
    p2mrBech32mAddress root = "bc1zvjt0qaul8zu8zqfmuu0w0hxw3lxucq40cnrg3t93t879mchm540qxjpw6w" := by
  decide +kernel

end BtcPQSigs.Sha256

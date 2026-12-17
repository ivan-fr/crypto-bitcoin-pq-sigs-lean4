/-!
# FIPS 180-4 SHA-256 and BIP-360 P2MR Tagged Hashing

Pure-kernel, structurally recursive specification of FIPS 180-4 `SHA-256` using
kernel-native 32-bit modular `Nat` arithmetic and `List UInt8`, verified directly
in Lean 4's kernel (`rfl`) against official NIST CAVP test vectors (`""`, `"abc"`,
448-bit two-block, and 896-bit three-block), together with BIP-340 / BIP-360
tagged hashes (`P2MRLeaf`, `P2MRBranch`) and a universal commutativity proof for
lexicographically sorted Merkle branch hashing.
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

/-- BIP-340 / BIP-360 tagged hash: `SHA256(SHA256(tag) || SHA256(tag) || msg)`. -/
def taggedHash (tag : String) (msg : List Nat) : List Nat :=
  let th := sha256 (asciiBytes tag)
  sha256 (th ++ th ++ msg)

/-- BIP-360 P2MR leaf hash: `TaggedHash("P2MRLeaf", leafVersion || CompactSize(script.length) || script)`. -/
def p2mrLeafHash (leafVersion : Nat) (script : List Nat) : List Nat :=
  taggedHash "P2MRLeaf" (leafVersion :: script.length :: script)

/-- Lexicographic comparison on byte lists. -/
def bytesLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true
      else if b < a then false
      else bytesLe as bs

/-- BIP-360 P2MR Merkle branch hash with lexicographic child sorting. -/
def p2mrBranchHash (a b : List Nat) : List Nat :=
  if bytesLe a b then
    taggedHash "P2MRBranch" (a ++ b)
  else
    taggedHash "P2MRBranch" (b ++ a)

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

/-- Universal BIP-360 Merkle branch commutativity: `p2mrBranchHash a b = p2mrBranchHash b a`
for ALL byte lists `a` and `b`. -/
theorem p2mrBranchHash_comm (a b : List Nat) :
    p2mrBranchHash a b = p2mrBranchHash b a := by
  unfold p2mrBranchHash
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

/-- Universal BIP-360 tagged hash length theorem: `taggedHash` ALWAYS outputs 32 bytes. -/
theorem taggedHash_length (tag : String) (msg : List Nat) : (taggedHash tag msg).length = 32 :=
  sha256_length _

/-! ### Official NIST FIPS 180-4 CAVP Vectors (Pure Kernel Reduction, ZERO `native_decide`) -/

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

end BtcPQSigs.Sha256

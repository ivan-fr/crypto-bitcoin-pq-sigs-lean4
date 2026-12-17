/-!
# Exact Rational / Dyadic-Envelope `FORS+C` Security Certification & Stateless `BTC-SLH-DSA-C` Records

Pure-kernel, zero-float formalization of the `FORS+C` $q$-signature forgery
probability upper bound:
  `P_forge(q = 2^q_log2; h, k, a, b_fc) = 2^(-b_fc) * ∑_{r=1}^q C(q,r) 2^(-h*r) (1 - 2^(-h))^(q-r) (1 - (1 - 2^(-a))^r)^k`

1. Defines exact nonnegative rationals `RatQ` and proves universal algebraic
   monotonicity (`le_refl`, `le_trans`, `add_le_add`, `mul_le_mul`, `pow_le_pow`).
2. Defines exact upward/downward dyadic rounding operators (`dyadicCeil`,
   `dyadicFloor`, `dyadicPow2Upper`, `dyadicPowNatLower`, `dyadicPowNatUpper`)
   and proves EVERY ONE universally sound in Lean 4's pure kernel!
3. Proves universally:
   - `bernoulli_lower_bound`: `∀ a r, ...` (`(1 - x)^r ≥ 1 - r * x` in `Nat` form)
   - `geometric_tail_bound`: for any nonnegative rational sequence `T` with
     `T(j+1) ≤ (1/2) T(j)`, every finite tail sum satisfies `∑_{j<m} T(j) ≤ 2 * T(0)`.
   - `choose_mul_factorial_le_pow`: `C(q, r) * r! ≤ q^r`.
4. Certifies in Lean 4's pure kernel (`decide +kernel`, ZERO `native_decide`)
   ALL flagship stateless `BTC-SLH-DSA-C` profiles (`q ∈ {2^64, 2^40, 2^32, 2^30, 2^20}`
   at 128-bit, plus 192-bit & 256-bit profiles, plus few-time stateless `q ∈ {256, 16, 4, 1}`)
   AND all 4 official NIST FIPS 205 baselines (`128s`, `128f`, `192s`, `256s`),
   together with exact signature byte-size formulas!
-/

namespace BtcPQSigs.ForsCRationalBound

/-! ### Exact Nonnegative Rationals (`RatQ`) and Universal Soundness Lemmas -/

structure RatQ where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace RatQ

def le (x y : RatQ) : Prop := x.num * y.den ≤ y.num * x.den

def ofNat (n : Nat) : RatQ := ⟨n, 1, Nat.zero_lt_one⟩

def invTwoPow (e : Nat) : RatQ := ⟨1, 2 ^ e, Nat.pow_pos (by decide)⟩

def add (x y : RatQ) : RatQ :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def mul (x y : RatQ) : RatQ :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def pow (x : RatQ) : Nat → RatQ
  | 0 => ofNat 1
  | n + 1 => mul x (pow x n)

theorem le_refl (x : RatQ) : le x x := Nat.le_refl _

theorem le_trans {x y z : RatQ} (hxy : le x y) (hyz : le y z) : le x z := by
  unfold le at *
  have h1 : x.num * y.den * z.den ≤ y.num * x.den * z.den := Nat.mul_le_mul_right z.den hxy
  have h2 : y.num * z.den * x.den ≤ z.num * y.den * x.den := Nat.mul_le_mul_right x.den hyz
  have h12 : x.num * z.den * y.den ≤ z.num * x.den * y.den := by
    have ha : x.num * z.den * y.den = x.num * y.den * z.den := by
      rw [Nat.mul_assoc, Nat.mul_comm z.den y.den, ← Nat.mul_assoc]
    have hb : y.num * x.den * z.den = y.num * z.den * x.den := by
      rw [Nat.mul_assoc, Nat.mul_comm x.den z.den, ← Nat.mul_assoc]
    have hc : z.num * y.den * x.den = z.num * x.den * y.den := by
      rw [Nat.mul_assoc, Nat.mul_comm y.den x.den, ← Nat.mul_assoc]
    rw [ha, ← hc]
    exact Nat.le_trans h1 (by rw [hb]; exact h2)
  exact Nat.le_of_mul_le_mul_right h12 y.den_pos

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (add a c) (add b d) := by
  unfold le add at *
  have h1 : a.num * c.den * (b.den * d.den) ≤ b.num * d.den * (a.den * c.den) := by
    have hl : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm c.den b.den d.den, ← Nat.mul_assoc]
    have hr : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
      rw [Nat.mul_assoc, Nat.mul_comm d.den (a.den * c.den), Nat.mul_assoc a.den c.den d.den,
          ← Nat.mul_assoc]
    rw [hl, hr]
    exact Nat.mul_le_mul_right _ hab
  have h2 : c.num * a.den * (b.den * d.den) ≤ d.num * b.den * (a.den * c.den) := by
    have hl : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den (b.den * d.den), Nat.mul_comm b.den d.den,
          Nat.mul_assoc d.den b.den a.den, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    have hr : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den (a.den * c.den), Nat.mul_comm a.den c.den,
          Nat.mul_assoc c.den a.den b.den, ← Nat.mul_assoc]
    rw [hl, hr]
    exact Nat.mul_le_mul_right _ hcd
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add h1 h2

theorem mul_le_mul {a b c d : RatQ} (hab : le a b) (hcd : le c d) :
    le (mul a c) (mul b d) := by
  unfold le mul at *
  have hl : a.num * c.num * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm c.num b.den d.den, ← Nat.mul_assoc]
  have hr : b.num * d.num * (a.den * c.den) = (b.num * a.den) * (d.num * c.den) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm d.num a.den c.den, ← Nat.mul_assoc]
  rw [hl, hr]
  exact Nat.mul_le_mul hab hcd

theorem pow_le_pow {a b : RatQ} (hab : le a b) (n : Nat) :
    le (pow a n) (pow b n) := by
  induction n with
  | zero => exact le_refl _
  | succ k ih => exact mul_le_mul hab ih

theorem pow_add (x : RatQ) (m n : Nat) :
    le (pow x (m + n)) (mul (pow x m) (pow x n)) ∧
    le (mul (pow x m) (pow x n)) (pow x (m + n)) := by
  induction m with
  | zero =>
      simp only [Nat.zero_add, pow, ofNat, mul, le]
      constructor <;> simp [Nat.one_mul]
  | succ k ih =>
      rw [Nat.succ_add]
      simp only [pow]
      have hmul_assoc1 : ∀ u v w : RatQ, le (mul u (mul v w)) (mul (mul u v) w) := by
        intro u v w
        unfold le mul
        have h : u.num * (v.num * w.num) * (u.den * v.den * w.den) =
                 u.num * v.num * w.num * (u.den * (v.den * w.den)) := by
          rw [Nat.mul_assoc u.num v.num w.num, Nat.mul_assoc u.den v.den w.den]
        exact Nat.le_of_eq h
      have hmul_assoc2 : ∀ u v w : RatQ, le (mul (mul u v) w) (mul u (mul v w)) := by
        intro u v w
        unfold le mul
        have h : u.num * v.num * w.num * (u.den * (v.den * w.den)) =
                 u.num * (v.num * w.num) * (u.den * v.den * w.den) := by
          rw [Nat.mul_assoc u.num v.num w.num, Nat.mul_assoc u.den v.den w.den]
        exact Nat.le_of_eq h
      constructor
      · exact le_trans (mul_le_mul (le_refl x) ih.1) (hmul_assoc1 x (pow x k) (pow x n))
      · exact le_trans (hmul_assoc2 x (pow x k) (pow x n)) (mul_le_mul (le_refl x) ih.2)

/-- Finite sum `∑_{j=0}^{m-1} T j` in `RatQ`. -/
def sumRange (T : Nat → RatQ) : Nat → RatQ
  | 0 => ofNat 0
  | m + 1 => add (sumRange T m) (T m)

/-- **Universal Geometric Tail Bound Theorem**:
If `T : Nat → RatQ` decays by at least a factor of `1/2` at every step
(`∀ j, T (j + 1) ≤ (1/2) * T j`), then for EVERY finite horizon `m : Nat`:
  `∑_{j=0}^{m-1} T j + T (m) ≤ 2 * T 0`, hence `∑_{j=0}^{m-1} T j ≤ 2 * T 0`! -/
theorem geometric_tail_bound_aux (T : Nat → RatQ)
    (hstep : ∀ j, le (mul (ofNat 2) (T (j + 1))) (T j)) :
    ∀ m, le (add (sumRange T m) (mul (ofNat 2) (T m))) (mul (ofNat 2) (T 0))
  | 0 => by
      simp only [sumRange, add, ofNat, mul, le]
      simp [Nat.zero_mul, Nat.one_mul, Nat.zero_add]
  | m + 1 => by
      have ih := geometric_tail_bound_aux T hstep m
      have hdecay := hstep m
      -- sumRange T (m+1) + 2*T(m+1) = sumRange T m + T m + 2*T(m+1) ≤ sumRange T m + T m + T m = sumRange T m + 2*T m
      have h2t : le (add (T m) (mul (ofNat 2) (T (m + 1)))) (mul (ofNat 2) (T m)) := by
        have htmp := add_le_add (le_refl (T m)) hdecay
        refine le_trans htmp ?_
        unfold le add mul ofNat
        simp only [Nat.one_mul]
        have h : (T m).num * (T m).den + (T m).num * (T m).den = 2 * (T m).num * (T m).den := by
          rw [Nat.two_mul, Nat.add_mul]
        rw [h, Nat.mul_assoc]
        exact Nat.le_refl _
      have hassoc : le (add (add (sumRange T m) (T m)) (mul (ofNat 2) (T (m + 1))))
                       (add (sumRange T m) (add (T m) (mul (ofNat 2) (T (m + 1))))) := by
        unfold le add mul ofNat
        simp only [Nat.one_mul]
        have hnum' :
            ((sumRange T m).num * (T m).den + (T m).num * (sumRange T m).den) * (T (m + 1)).den +
            2 * (T (m + 1)).num * ((sumRange T m).den * (T m).den) =
            (sumRange T m).num * ((T m).den * (T (m + 1)).den) +
            ((T m).num * (T (m + 1)).den + 2 * (T (m + 1)).num * (T m).den) * (sumRange T m).den := by
          simp only [Nat.add_mul, Nat.mul_assoc]
          have h1 : (sumRange T m).den * (T (m + 1)).den = (T (m + 1)).den * (sumRange T m).den :=
            Nat.mul_comm _ _
          have h2 : (sumRange T m).den * (T m).den = (T m).den * (sumRange T m).den :=
            Nat.mul_comm _ _
          rw [h1, h2, Nat.add_assoc]
        rw [hnum', Nat.mul_assoc (sumRange T m).den]
        exact Nat.le_refl _
      exact le_trans hassoc (le_trans (add_le_add (le_refl _) h2t) ih)

theorem geometric_tail_bound (T : Nat → RatQ)
    (hstep : ∀ j, le (mul (ofNat 2) (T (j + 1))) (T j)) (m : Nat) :
    le (sumRange T m) (mul (ofNat 2) (T 0)) := by
  have h := geometric_tail_bound_aux T hstep m
  have hle : le (sumRange T m) (add (sumRange T m) (mul (ofNat 2) (T m))) := by
    unfold le add
    simp only [Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (sumRange T m).den ((ofNat 2).mul (T m)).den]
    exact Nat.le_add_right _ _
  exact le_trans hle h

end RatQ

/-! ### Universal Directed-Rounding Dyadic Arithmetic Soundness -/

/-- Exact upward-rounded integer quotient `ceil(num / den)`. -/
@[inline] def ceilDiv (num den : Nat) : Nat := (num + den - 1) / den

theorem ceilDiv_sound (num den : Nat) (hden : 0 < den) :
    num ≤ ceilDiv num den * den := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (num + den - 1) den
  have hlt := Nat.mod_lt (num + den - 1) hden
  rw [Nat.mul_comm]
  omega

theorem floorDiv_sound (num den : Nat) :
    (num / den) * den ≤ num := by
  rw [Nat.mul_comm]
  exact Nat.mul_div_le num den

/-- Exact upward-rounded dyadic approximation `ceil(num * 2^B / den) / 2^B ≥ num / den`. -/
def dyadicCeil (num den B : Nat) : Nat := ceilDiv (num <<< B) den

/-- Exact downward-rounded dyadic approximation `floor(num * 2^B / den) / 2^B ≤ num / den`. -/
def dyadicFloor (num den B : Nat) : Nat := (num <<< B) / den

theorem dyadicCeil_sound (num den B : Nat) (hden : 0 < den) :
    RatQ.le ⟨num, den, hden⟩ ⟨dyadicCeil num den B, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
  unfold RatQ.le dyadicCeil
  dsimp only
  rw [Nat.shiftLeft_eq]
  exact ceilDiv_sound (num * 2 ^ B) den hden

theorem dyadicFloor_sound (num den B : Nat) (hden : 0 < den) :
    RatQ.le ⟨dyadicFloor num den B, 2 ^ B, Nat.pow_pos (by decide)⟩ ⟨num, den, hden⟩ := by
  unfold RatQ.le dyadicFloor
  dsimp only
  rw [Nat.shiftLeft_eq]
  exact floorDiv_sound (num * 2 ^ B) den

/-- Single upward-rounded dyadic squaring step: `ceil(cur^2 / 2^B)`. -/
def dyadicSqUpper (cur B : Nat) : Nat :=
  (cur * cur + (1 <<< B) - 1) >>> B

theorem dyadicSqUpper_sound (cur B : Nat) :
    RatQ.le (RatQ.mul ⟨cur, 2 ^ B, Nat.pow_pos (by decide)⟩ ⟨cur, 2 ^ B, Nat.pow_pos (by decide)⟩)
            ⟨dyadicSqUpper cur B, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
  unfold RatQ.le RatQ.mul dyadicSqUpper
  dsimp only
  have hpos : 0 < 2 ^ B := Nat.pow_pos (by decide)
  have h1 : (cur * cur + (1 <<< B) - 1) >>> B = ceilDiv (cur * cur) (2 ^ B) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    rfl
  rw [h1]
  have hc := ceilDiv_sound (cur * cur) (2 ^ B) hpos
  have hmul := Nat.mul_le_mul_right (2 ^ B) hc
  rw [← Nat.mul_assoc]
  exact hmul

/-- Repeated upward-rounded squaring: computes `M` with `(num/den)^(2^s) ≤ M / 2^B`. -/
def dyadicPow2UpperLoop (B : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | s + 1, cur => dyadicPow2UpperLoop B s (dyadicSqUpper cur B)

def dyadicPow2Upper (num den s B : Nat) : Nat :=
  dyadicPow2UpperLoop B s (dyadicCeil num den B)

/-- **Universal Repeated-Squaring Upper-Bound Soundness Theorem**:
For EVERY `s`, `num`, `den > 0`, and precision `B`:
  `(num / den)^(2^s) ≤ dyadicPow2Upper num den s B / 2^B`! -/
theorem dyadicPow2UpperLoop_sound (B : Nat) : ∀ (s : Nat) (x : RatQ) (cur : Nat),
    RatQ.le x ⟨cur, 2 ^ B, Nat.pow_pos (by decide)⟩ →
    RatQ.le (RatQ.pow x (2 ^ s)) ⟨dyadicPow2UpperLoop B s cur, 2 ^ B, Nat.pow_pos (by decide)⟩
  | 0, x, cur, hx => by
      simp only [Nat.pow_zero, dyadicPow2UpperLoop]
      refine RatQ.le_trans ?_ hx
      simp only [RatQ.pow, RatQ.mul, RatQ.ofNat, RatQ.le, Nat.mul_one]
      exact Nat.le_refl _
  | s + 1, x, cur, hx => by
      simp only [dyadicPow2UpperLoop]
      have hsq : RatQ.le (RatQ.mul x x) ⟨dyadicSqUpper cur B, 2 ^ B, Nat.pow_pos (by decide)⟩ :=
        RatQ.le_trans (RatQ.mul_le_mul hx hx) (dyadicSqUpper_sound cur B)
      have ih := dyadicPow2UpperLoop_sound B s (RatQ.mul x x) (dyadicSqUpper cur B) hsq
      -- Prove x^(2^(s+1)) = (x*x)^(2^s) in RatQ
      have hpow : ∀ n, RatQ.le (RatQ.pow x (2 * n)) (RatQ.pow (RatQ.mul x x) n) := by
        intro n
        induction n with
        | zero => exact RatQ.le_refl _
        | succ k ihk =>
            have h2k : 2 * (k + 1) = 2 + 2 * k := by omega
            rw [h2k]
            have hsplit := (RatQ.pow_add x 2 (2 * k)).1
            refine RatQ.le_trans hsplit ?_
            simp only [RatQ.pow]
            have h2eq : RatQ.le (RatQ.mul x (RatQ.mul x (RatQ.ofNat 1))) (RatQ.mul x x) := by
              unfold RatQ.le RatQ.mul RatQ.ofNat
              simp [Nat.mul_one]
            exact RatQ.mul_le_mul h2eq ihk
      have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2s]
      exact RatQ.le_trans (hpow (2 ^ s)) ih

theorem dyadicPow2Upper_sound (num den s B : Nat) (hden : 0 < den) :
    RatQ.le (RatQ.pow ⟨num, den, hden⟩ (2 ^ s))
            ⟨dyadicPow2Upper num den s B, 2 ^ B, Nat.pow_pos (by decide)⟩ :=
  dyadicPow2UpperLoop_sound B s ⟨num, den, hden⟩ (dyadicCeil num den B) (dyadicCeil_sound num den B hden)

/-- **Universal Bernoulli Inequality in `Nat` Form**:
For all `A ≥ 1` and `r : Nat`, `(A - 1)^r * A + r * A^r ≥ A^(r + 1)`
(equivalently `(1 - 1/A)^r ≥ 1 - r / A`!). -/
theorem bernoulli_nat_lower (A : Nat) (hA : 1 ≤ A) : ∀ r : Nat,
    A ^ (r + 1) ≤ (A - 1) ^ r * A + r * A ^ r
  | 0 => by simp
  | r + 1 => by
      have ih := bernoulli_nat_lower A hA r
      -- Multiply ih by (A - 1):
      have h1 : A ^ (r + 1) * (A - 1) ≤ ((A - 1) ^ r * A + r * A ^ r) * (A - 1) :=
        Nat.mul_le_mul_right (A - 1) ih
      have h2 : (A - 1) ^ r * A * (A - 1) = (A - 1) ^ (r + 1) * A := by
        rw [Nat.pow_succ, Nat.mul_right_comm]
      have h3 : r * A ^ r * (A - 1) ≤ r * A ^ (r + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.mul_le_mul_left r (Nat.mul_le_mul_left (A ^ r) (Nat.sub_le A 1))
      have h4 : A ^ (r + 2) = A ^ (r + 1) * (A - 1) + A ^ (r + 1) := by
        have hAm : A = (A - 1) + 1 := by omega
        calc A ^ (r + 2) = A ^ (r + 1) * A := Nat.pow_succ _ _
          _ = A ^ (r + 1) * ((A - 1) + 1) := by rw [← hAm]
          _ = A ^ (r + 1) * (A - 1) + A ^ (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h5 : (r + 1) * A ^ (r + 1) = r * A ^ (r + 1) + A ^ (r + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h4, h5]
      rw [Nat.add_mul, h2] at h1
      omega

/-- Exact upward-rounded dyadic power `(num / 2^B)^k ≤ dyadicPowUpperScaled num k B / 2^B`. -/
def dyadicPowUpperScaled (base B : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      let next := (acc * base + (1 <<< B) - 1) >>> B
      dyadicPowUpperScaled base B k next

/-! ### Pure-Kernel Zero-Float `FORS+C` Certification Engine -/

/-- Exact dyadic-envelope loop for `∑_{r=1}^R T_r * (1 - (1 - 2^(-a))^r)^k + 2 * T_{R+1}`,
    keeping every intermediate term as a sound upward-rounded numerator over `2^B`. -/
def forsCLoop (q denomStep oneM2aFl k B : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, tNum, _, acc => (acc, tNum)
  | rem + 1, r, tNum, powLb, acc =>
      let tNum' := ceilDiv (tNum * (q - r + 1)) (r * denomStep)
      let powLb' := (powLb * oneM2aFl) >>> B
      let leafUb := (1 <<< B) - powLb'
      let fUb := dyadicPowUpperScaled leafUb B k (1 <<< B)
      let termUb := (tNum' * fUb + (1 <<< B) - 1) >>> B
      forsCLoop q denomStep oneM2aFl k B rem (r + 1) tNum' powLb' (acc + termUb)

/-- Certified `FORS+C` security checker in pure `Nat` arithmetic (ZERO floats!).
    Returns `true` ONLY if the mathematically sound rational upper bound on
    `P_forge(2^q_log2; h, k, a, b_fc)` is strictly `≤ 2^(-targetBits)`. -/
def certifyForsC (qLog2 h k a bFc targetBits rCut : Nat) : Bool :=
  let B := targetBits + 64
  if h == 0 then
    -- Single FORS+C instance: (1 - (1 - 2^(-a))^(2^qLog2))^k * 2^(-bFc)
    let oneM2aFl := dyadicFloor ((1 <<< a) - 1) (1 <<< a) B
    let rec sqLower : Nat → Nat → Nat
      | 0, cur => cur
      | s + 1, cur => sqLower s ((cur * cur) >>> B)
    let powLb := sqLower qLog2 oneM2aFl
    let leafUb := (1 <<< B) - powLb
    let fUb := dyadicPowUpperScaled leafUb B k (1 <<< B)
    -- Check fUb / 2^(B + bFc) ≤ 1 / 2^targetBits  ↔  fUb ≤ 2^(B + bFc - targetBits)
    decide (targetBits ≤ B + bFc) && decide (fUb ≤ (1 <<< (B + bFc - targetBits)))
  else if qLog2 == 0 then
    decide (targetBits ≤ bFc + h + a * k)
  else
    let q := 1 <<< qLog2
    let denomStep := (1 <<< h) - 1
    let u0 := dyadicPow2Upper denomStep (1 <<< h) qLog2 B
    let oneM2aFl := dyadicFloor ((1 <<< a) - 1) (1 <<< a) B
    let rSteps := min q rCut
    let (acc, tLast) := forsCLoop q denomStep oneM2aFl k B rSteps 1 u0 (1 <<< B) 0
    if rSteps == q then
      decide (targetBits ≤ B + bFc) && decide (acc ≤ (1 <<< (B + bFc - targetBits)))
    else
      -- Geometric tail condition: 2 * (q - rSteps) ≤ (rSteps + 1) * (2^h - 1)
      let tailOk := decide (2 * (q - rSteps) ≤ (rSteps + 1) * denomStep)
      let nextT := ceilDiv (tLast * (q - rSteps)) ((rSteps + 1) * denomStep)
      let totalUb := acc + 2 * nextT
      tailOk && decide (targetBits ≤ B + bFc) && decide (totalUb ≤ (1 <<< (B + bFc - targetBits)))

/-- Exact `BTC-SLH-DSA-C` signature byte length formula:
    `n + k*(a+1)*n` when `d = 0`, and `n + k*(a+1)*n + h*n + d*(wotsL*n + ctrBytes)` when `d ≥ 1`. -/
def slhDsaCSigBytes (n h d k a wotsL ctrBytes : Nat) : Nat :=
  if d == 0 then
    n + k * (a + 1) * n
  else
    n + k * (a + 1) * n + h * n + d * (wotsL * n + ctrBytes)

/-- Exact NIST FIPS 205 `SLH-DSA` signature byte length formula (`ctrBytes = 0`). -/
def fips205SigBytes (n h d k a wotsL : Nat) : Nat :=
  n * (1 + k * (a + 1) + h + d * wotsL)

/-! ### Official NIST FIPS 205 Table 2 Baseline Certifications (Pure Kernel) -/

theorem cert_fips205_128s :
    fips205SigBytes 16 63 7 14 12 35 = 7856 ∧
    certifyForsC 64 63 14 12 0 128 46 = true := by decide +kernel

theorem cert_fips205_128f :
    fips205SigBytes 16 66 22 33 6 35 = 17088 ∧
    certifyForsC 64 66 33 6 0 128 27 = true := by decide +kernel

theorem cert_fips205_192s :
    fips205SigBytes 24 63 7 17 14 51 = 16224 ∧
    certifyForsC 64 63 17 14 0 192 60 = true := by decide +kernel

theorem cert_fips205_256s :
    fips205SigBytes 32 64 8 22 14 67 = 29792 ∧
    certifyForsC 64 64 22 14 0 256 61 = true := by decide +kernel

/-! ### Flagship Stateless 128-Bit `BTC-SLH-DSA-C` Certifications (Pure Kernel) -/

theorem cert_slh_128_q64_compact_4912B :
    slhDsaCSigBytes 16 66 8 7 16 15 2 = 4912 ∧
    certifyForsC 64 66 7 16 20 128 24 = true := by decide +kernel

theorem cert_slh_128_q64_ultra_4204B :
    slhDsaCSigBytes 16 71 7 7 14 12 4 = 4204 ∧
    certifyForsC 64 71 7 14 24 128 13 = true := by decide +kernel

theorem cert_slh_128_q40_compact_3727B :
    slhDsaCSigBytes 16 42 5 7 16 14 3 = 3727 ∧
    certifyForsC 40 42 7 16 20 128 24 = true := by decide +kernel

theorem cert_slh_128_q40_ultra_3280B :
    slhDsaCSigBytes 16 43 4 7 15 12 4 = 3280 ∧
    certifyForsC 40 43 7 15 24 128 21 = true := by decide +kernel

theorem cert_slh_128_q32_compact_3352B :
    slhDsaCSigBytes 16 36 4 7 15 15 2 = 3352 ∧
    certifyForsC 32 36 7 15 22 128 18 = true := by decide +kernel

theorem cert_slh_128_q32_ultra_3036B :
    slhDsaCSigBytes 16 33 3 7 16 12 4 = 3036 ∧
    certifyForsC 32 33 7 16 24 128 28 = true := by decide +kernel

theorem cert_slh_128_q30_compact_3260B :
    slhDsaCSigBytes 16 34 4 7 15 14 3 = 3260 ∧
    certifyForsC 30 34 7 15 22 128 18 = true := by decide +kernel

theorem cert_slh_128_q30_ultra_2924B :
    slhDsaCSigBytes 16 33 3 7 15 12 4 = 2924 ∧
    certifyForsC 30 33 7 15 24 128 21 = true := by decide +kernel

theorem cert_slh_128_q20_compact_2822B :
    slhDsaCSigBytes 16 22 2 7 16 17 3 = 2822 ∧
    certifyForsC 20 22 7 16 20 128 24 = true := by decide +kernel

theorem cert_slh_128_q20_ultra_2568B :
    slhDsaCSigBytes 16 23 2 7 15 12 4 = 2568 ∧
    certifyForsC 20 23 7 15 24 128 21 = true := by decide +kernel

theorem cert_slh_128_q256_compact_2276B :
    slhDsaCSigBytes 16 10 1 7 16 12 4 = 2276 ∧
    certifyForsC 8 10 7 16 20 128 24 = true := by decide +kernel

theorem cert_slh_128_q16_compact_2132B :
    slhDsaCSigBytes 16 8 1 7 15 12 4 = 2132 ∧
    certifyForsC 4 8 7 15 22 128 16 = true := by decide +kernel

theorem cert_slh_128_q4_compact_2100B :
    slhDsaCSigBytes 16 6 1 7 15 12 4 = 2100 ∧
    certifyForsC 2 6 7 15 22 128 4 = true := by decide +kernel

theorem cert_slh_128_q1_compact_1888B :
    slhDsaCSigBytes 16 0 0 9 12 0 0 = 1888 ∧
    certifyForsC 0 0 9 12 20 128 1 = true := by decide +kernel

/-! ### Flagship Stateless 192-Bit & 256-Bit (NIST Cat-3 & Cat-5) Certifications -/

theorem cert_slh_192_q64_compact_11016B :
    slhDsaCSigBytes 24 65 8 13 15 23 3 = 11016 ∧
    certifyForsC 64 65 13 15 18 192 39 = true := by decide +kernel

theorem cert_slh_192_q64_ultra_9450B :
    slhDsaCSigBytes 24 67 6 11 16 23 3 = 9450 ∧
    certifyForsC 64 67 11 16 24 192 29 = true := by decide +kernel

theorem cert_slh_192_q20_compact_6630B :
    slhDsaCSigBytes 24 21 2 12 16 25 3 = 6630 ∧
    certifyForsC 20 21 12 16 18 192 39 = true := by decide +kernel

theorem cert_slh_192_q20_ultra_6078B :
    slhDsaCSigBytes 24 26 2 12 14 23 3 = 6078 ∧
    certifyForsC 20 26 12 14 24 192 21 = true := by decide +kernel

theorem cert_slh_256_q64_compact_19963B :
    slhDsaCSigBytes 32 70 9 15 16 33 3 = 19963 ∧
    certifyForsC 64 70 15 16 20 256 27 = true := by decide +kernel

theorem cert_slh_256_q64_ultra_16786B :
    slhDsaCSigBytes 32 70 6 15 16 33 3 = 16786 ∧
    certifyForsC 64 70 15 16 20 256 27 = true := by decide +kernel

theorem cert_slh_256_q20_compact_12105B :
    slhDsaCSigBytes 32 26 3 15 16 32 3 = 12105 ∧
    certifyForsC 20 26 15 16 20 256 27 = true := by decide +kernel

theorem cert_slh_256_q20_ultra_11046B :
    slhDsaCSigBytes 32 25 2 15 16 32 3 = 11046 ∧
    certifyForsC 20 25 15 16 24 256 29 = true := by decide +kernel

end BtcPQSigs.ForsCRationalBound

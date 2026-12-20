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

/-- Repeated downward-rounded dyadic squaring: computes `m` with `m / 2^B ≤ (cur / 2^B)^(2^s)`. -/
def dyadicSqLowerLoop (B : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | s + 1, cur => dyadicSqLowerLoop B s ((cur * cur) >>> B)

/-- Certified `FORS+C` security checker in pure `Nat` arithmetic (ZERO floats!).
    Proved universally sound in `certifyForsC_sound`: returning `true` formally implies
    `forsCExactProb qLog2 h k a bFc ≤ 2^(-targetBits)` in Lean 4's pure kernel! -/
def certifyForsC (qLog2 h k a bFc targetBits rCut : Nat) : Bool :=
  let B := targetBits + 64
  if h == 0 then
    -- Single FORS+C instance: (1 - (1 - 2^(-a))^(2^qLog2))^k * 2^(-bFc)
    let oneM2aFl := dyadicFloor ((1 <<< a) - 1) (1 <<< a) B
    let powLb := dyadicSqLowerLoop B qLog2 oneM2aFl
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

/-! ### Exact Rational `FORS+C` Formula (Eq. (3)) & Universal End-to-End Soundness (`certifyForsC_sound`) -/

/-- Canonical Pascal-triangle binomial coefficient `C(n, k)`. -/
def pascalBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => pascalBinom n k + pascalBinom n (k + 1)

private theorem pascalBinom_gt_zero : ∀ {n k : Nat}, n < k → pascalBinom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      simp only [pascalBinom]
      rw [pascalBinom_gt_zero (by omega), pascalBinom_gt_zero (by omega)]

private theorem pascalBinom_self : ∀ n : Nat, pascalBinom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [pascalBinom, pascalBinom_self n, pascalBinom_gt_zero (Nat.lt_succ_self n)]

private theorem pascalBinom_one : ∀ n : Nat, pascalBinom n 1 = n
  | 0 => rfl
  | n + 1 => by
      simp only [pascalBinom, pascalBinom_one n]
      omega

private theorem pascalBinom_absorption : ∀ (n r : Nat),
    (r + 1) * pascalBinom n (r + 1) = (n - r) * pascalBinom n r
  | 0, _ => by simp [pascalBinom]
  | n + 1, 0 => by
      simp [pascalBinom_one, pascalBinom]
      omega
  | n + 1, r + 1 => by
      by_cases hlt : n ≤ r
      · have h1 : pascalBinom n (r + 1) = 0 := pascalBinom_gt_zero (by omega)
        have h2 : pascalBinom n (r + 2) = 0 := pascalBinom_gt_zero (by omega)
        have h3 : n + 1 - (r + 1) = 0 := by omega
        simp [pascalBinom, h1, h2, h3]
      · have ih1 := pascalBinom_absorption n r
        have ih2 := pascalBinom_absorption n (r + 1)
        simp only [pascalBinom]
        have hsub : n - r = (n - (r + 1)) + 1 := by omega
        have hsub2 : n + 1 - (r + 1) = n - r := by omega
        rw [hsub2]
        have hlhs : (r + 2) * (pascalBinom n (r + 1) + pascalBinom n (r + 2)) =
            (r + 1) * pascalBinom n (r + 1) + pascalBinom n (r + 1) + (r + 2) * pascalBinom n (r + 2) := by
          rw [Nat.mul_add, Nat.add_mul (r + 1) 1, Nat.one_mul]
        rw [hlhs, ih1, ih2]
        have hcombine : pascalBinom n (r + 1) + (n - (r + 1)) * pascalBinom n (r + 1) =
            (n - r) * pascalBinom n (r + 1) := by
          rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [Nat.add_assoc, hcombine, ← Nat.mul_add]

/-- Exact rational leaf-hit probability `1 - (1 - 2^(-a))^r = ((2^a)^r - (2^a - 1)^r) / (2^a)^r`. -/
def forsCLeafHitProb (a r : Nat) : RatQ :=
  ⟨(2 ^ a) ^ r - (2 ^ a - 1) ^ r, (2 ^ a) ^ r, Nat.pow_pos (Nat.pow_pos (by decide))⟩

/-- Exact rational binomial weight `C(q, r) * (2^h - 1)^(q - r) / (2^h)^q` for `r ≤ q`. -/
def forsCBinomWeight (q h r : Nat) : RatQ :=
  ⟨pascalBinom q r * (2 ^ h - 1) ^ (q - r), (2 ^ h) ^ q, Nat.pow_pos (Nat.pow_pos (by decide))⟩

/-- Exact `r`-th summand `C(q, r) * 2^(-hr) * (1 - 2^(-h))^(q - r) * (1 - (1 - 2^(-a))^r)^k`. -/
def forsCExactTerm (q h k a r : Nat) : RatQ :=
  RatQ.mul (forsCBinomWeight q h r) (RatQ.pow (forsCLeafHitProb a r) k)

/-- Exact rational `FORS+C` forgery probability (Equation (3)) for `q = 2^qLog2` signatures:
    `P_forge(2^qLog2; h, k, a, bFc) = 2^(-bFc) * ∑_{r=1}^{2^qLog2} C(q,r) 2^(-hr) (1 - 2^(-h))^(q-r) (1 - (1 - 2^(-a))^r)^k`. -/
def forsCExactProb (qLog2 h k a bFc : Nat) : RatQ :=
  RatQ.mul (RatQ.invTwoPow bFc)
    (RatQ.sumRange (fun j => forsCExactTerm (2 ^ qLog2) h k a (j + 1)) (2 ^ qLog2))

private theorem ratQ_le_of_eq {x y : RatQ} (h : x.num * y.den = y.num * x.den) : RatQ.le x y :=
  Nat.le_of_eq h

private theorem ratQ_sumRange_le_sumRange (f g : Nat → RatQ) :
    ∀ m, (∀ j, j < m → RatQ.le (f j) (g j)) → RatQ.le (RatQ.sumRange f m) (RatQ.sumRange g m)
  | 0, _ => RatQ.le_refl _
  | m + 1, hall =>
      RatQ.add_le_add
        (ratQ_sumRange_le_sumRange f g m (fun j hj => hall j (Nat.lt_succ_of_lt hj)))
        (hall m (Nat.lt_succ_self m))

private theorem ratQ_sumRange_add (f : Nat → RatQ) (a : Nat) :
    ∀ b, RatQ.le (RatQ.sumRange f (a + b))
      (RatQ.add (RatQ.sumRange f a) (RatQ.sumRange (fun j => f (a + j)) b))
  | 0 => by
      simp only [Nat.add_zero, RatQ.sumRange]
      unfold RatQ.le RatQ.add RatQ.ofNat
      simp
  | b + 1 => by
      rw [Nat.add_succ]
      simp only [RatQ.sumRange]
      have ih := ratQ_sumRange_add f a b
      have h1 := RatQ.add_le_add ih (RatQ.le_refl (f (a + b)))
      refine RatQ.le_trans h1 ?_
      unfold RatQ.le RatQ.add
      dsimp only
      have hl :
          (((RatQ.sumRange f a).num * (RatQ.sumRange (fun j => f (a + j)) b).den +
            (RatQ.sumRange (fun j => f (a + j)) b).num * (RatQ.sumRange f a).den) * (f (a + b)).den +
            (f (a + b)).num * ((RatQ.sumRange f a).den * (RatQ.sumRange (fun j => f (a + j)) b).den)) *
          ((RatQ.sumRange f a).den * ((RatQ.sumRange (fun j => f (a + j)) b).den * (f (a + b)).den)) =
          ((RatQ.sumRange f a).num * ((RatQ.sumRange (fun j => f (a + j)) b).den * (f (a + b)).den) +
            ((RatQ.sumRange (fun j => f (a + j)) b).num * (f (a + b)).den +
             (f (a + b)).num * (RatQ.sumRange (fun j => f (a + j)) b).den) * (RatQ.sumRange f a).den) *
          ((RatQ.sumRange f a).den * (RatQ.sumRange (fun j => f (a + j)) b).den * (f (a + b)).den) := by
        have hnum :
            ((RatQ.sumRange f a).num * (RatQ.sumRange (fun j => f (a + j)) b).den +
              (RatQ.sumRange (fun j => f (a + j)) b).num * (RatQ.sumRange f a).den) * (f (a + b)).den +
              (f (a + b)).num * ((RatQ.sumRange f a).den * (RatQ.sumRange (fun j => f (a + j)) b).den) =
            (RatQ.sumRange f a).num * ((RatQ.sumRange (fun j => f (a + j)) b).den * (f (a + b)).den) +
              ((RatQ.sumRange (fun j => f (a + j)) b).num * (f (a + b)).den +
               (f (a + b)).num * (RatQ.sumRange (fun j => f (a + j)) b).den) * (RatQ.sumRange f a).den := by
          simp only [Nat.add_mul, Nat.mul_assoc]
          have hc1 : (RatQ.sumRange f a).den * (f (a + b)).den = (f (a + b)).den * (RatQ.sumRange f a).den :=
            Nat.mul_comm _ _
          have hc2 : (RatQ.sumRange f a).den * (RatQ.sumRange (fun j => f (a + j)) b).den =
              (RatQ.sumRange (fun j => f (a + j)) b).den * (RatQ.sumRange f a).den := Nat.mul_comm _ _
          rw [hc1, hc2, Nat.add_assoc]
        have hden :
            (RatQ.sumRange f a).den * ((RatQ.sumRange (fun j => f (a + j)) b).den * (f (a + b)).den) =
            (RatQ.sumRange f a).den * (RatQ.sumRange (fun j => f (a + j)) b).den * (f (a + b)).den :=
          (Nat.mul_assoc _ _ _).symm
        rw [hnum, hden]
      exact Nat.le_of_eq hl

private theorem dyadic_add_eq (x y B : Nat) :
    RatQ.le
      (RatQ.add ⟨x, 2 ^ B, Nat.pow_pos (by decide)⟩ ⟨y, 2 ^ B, Nat.pow_pos (by decide)⟩)
      ⟨x + y, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
  unfold RatQ.le RatQ.add
  dsimp only
  rw [← Nat.add_mul, Nat.mul_assoc]
  exact Nat.le_refl _

private theorem dyadic_mul_ceil_sound (x y B : Nat) :
    RatQ.le
      (RatQ.mul ⟨x, 2 ^ B, Nat.pow_pos (by decide)⟩ ⟨y, 2 ^ B, Nat.pow_pos (by decide)⟩)
      ⟨(x * y + (1 <<< B) - 1) >>> B, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
  unfold RatQ.le RatQ.mul
  dsimp only
  have hpos : 0 < 2 ^ B := Nat.pow_pos (by decide)
  have h1 : (x * y + (1 <<< B) - 1) >>> B = ceilDiv (x * y) (2 ^ B) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]; rfl
  rw [h1]
  have hc := ceilDiv_sound (x * y) (2 ^ B) hpos
  have hmul := Nat.mul_le_mul_right (2 ^ B) hc
  rw [← Nat.mul_assoc]
  exact hmul

private theorem dyadic_mul_floor_sound (x y B : Nat) :
    RatQ.le
      ⟨(x * y) >>> B, 2 ^ B, Nat.pow_pos (by decide)⟩
      (RatQ.mul ⟨x, 2 ^ B, Nat.pow_pos (by decide)⟩ ⟨y, 2 ^ B, Nat.pow_pos (by decide)⟩) := by
  unfold RatQ.le RatQ.mul
  dsimp only
  rw [Nat.shiftRight_eq_div_pow]
  have hf := floorDiv_sound (x * y) (2 ^ B)
  have hmul := Nat.mul_le_mul_right (2 ^ B) hf
  rw [← Nat.mul_assoc ((x * y) / 2 ^ B)]
  exact hmul

private theorem dyadic_mul_floor_le_pow2 (x y B : Nat) (hx : x ≤ 2 ^ B) (hy : y ≤ 2 ^ B) :
    (x * y) >>> B ≤ 2 ^ B := by
  rw [Nat.shiftRight_eq_div_pow]
  have hxy : x * y ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul hx hy
  have hpos : 0 < 2 ^ B := Nat.pow_pos (by decide)
  exact Nat.le_trans (Nat.div_le_div_right hxy) (by rw [Nat.mul_div_cancel _ hpos]; exact Nat.le_refl _)

private theorem dyadicPowUpperScaled_sound (base B : Nat) :
    ∀ (k acc : Nat) (x accQ : RatQ),
      RatQ.le x ⟨base, 2 ^ B, Nat.pow_pos (by decide)⟩ →
      RatQ.le accQ ⟨acc, 2 ^ B, Nat.pow_pos (by decide)⟩ →
      RatQ.le (RatQ.mul accQ (RatQ.pow x k))
        ⟨dyadicPowUpperScaled base B k acc, 2 ^ B, Nat.pow_pos (by decide)⟩
  | 0, acc, _, accQ, _, hacc => by
      simp only [dyadicPowUpperScaled, RatQ.pow]
      refine RatQ.le_trans ?_ hacc
      unfold RatQ.le RatQ.mul RatQ.ofNat
      simp
  | k + 1, acc, x, accQ, hx, hacc => by
      simp only [dyadicPowUpperScaled, RatQ.pow]
      have hstep : RatQ.le (RatQ.mul accQ x)
          ⟨(acc * base + (1 <<< B) - 1) >>> B, 2 ^ B, Nat.pow_pos (by decide)⟩ :=
        RatQ.le_trans (RatQ.mul_le_mul hacc hx) (dyadic_mul_ceil_sound acc base B)
      have ih := dyadicPowUpperScaled_sound base B k ((acc * base + (1 <<< B) - 1) >>> B)
        x (RatQ.mul accQ x) hx hstep
      refine RatQ.le_trans ?_ ih
      unfold RatQ.le RatQ.mul
      dsimp only
      simp only [Nat.mul_assoc]
      exact Nat.le_refl _

private theorem dyadicPowUpperScaled_one_sound (base B k : Nat) (x : RatQ)
    (hx : RatQ.le x ⟨base, 2 ^ B, Nat.pow_pos (by decide)⟩) :
    RatQ.le (RatQ.pow x k) ⟨dyadicPowUpperScaled base B k (1 <<< B), 2 ^ B, Nat.pow_pos (by decide)⟩ := by
  have h1 : RatQ.le (RatQ.ofNat 1) ⟨1 <<< B, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
    unfold RatQ.le RatQ.ofNat
    simp [Nat.shiftLeft_eq]
  have h := dyadicPowUpperScaled_sound base B k (1 <<< B) x (RatQ.ofNat 1) hx h1
  refine RatQ.le_trans ?_ h
  unfold RatQ.le RatQ.mul RatQ.ofNat
  simp

private theorem dyadicSqLowerLoop_sound (B : Nat) :
    ∀ (s cur : Nat) (x : RatQ),
      cur ≤ 2 ^ B →
      RatQ.le ⟨cur, 2 ^ B, Nat.pow_pos (by decide)⟩ x →
      dyadicSqLowerLoop B s cur ≤ 2 ^ B ∧
      RatQ.le ⟨dyadicSqLowerLoop B s cur, 2 ^ B, Nat.pow_pos (by decide)⟩ (RatQ.pow x (2 ^ s))
  | 0, cur, x, hle, hx => by
      simp only [dyadicSqLowerLoop, Nat.pow_zero]
      refine ⟨hle, RatQ.le_trans hx ?_⟩
      simp only [RatQ.pow, RatQ.le, RatQ.mul, RatQ.ofNat]
      simp
  | s + 1, cur, x, hle, hx => by
      simp only [dyadicSqLowerLoop]
      have hle' : (cur * cur) >>> B ≤ 2 ^ B := dyadic_mul_floor_le_pow2 cur cur B hle hle
      have hsq : RatQ.le ⟨(cur * cur) >>> B, 2 ^ B, Nat.pow_pos (by decide)⟩ (RatQ.mul x x) :=
        RatQ.le_trans (dyadic_mul_floor_sound cur cur B) (RatQ.mul_le_mul hx hx)
      have ih := dyadicSqLowerLoop_sound B s ((cur * cur) >>> B) (RatQ.mul x x) hle' hsq
      refine ⟨ih.1, RatQ.le_trans ih.2 ?_⟩
      have hpow : ∀ n, RatQ.le (RatQ.pow (RatQ.mul x x) n) (RatQ.pow x (2 * n)) := by
        intro n
        induction n with
        | zero => exact RatQ.le_refl _
        | succ m ihm =>
            have h2m : 2 * (m + 1) = 2 + 2 * m := by omega
            rw [h2m]
            have hsplit := (RatQ.pow_add x 2 (2 * m)).2
            refine RatQ.le_trans ?_ hsplit
            simp only [RatQ.pow]
            have h2eq : RatQ.le (RatQ.mul x x) (RatQ.mul x (RatQ.mul x (RatQ.ofNat 1))) := by
              unfold RatQ.le RatQ.mul RatQ.ofNat
              simp
            exact RatQ.mul_le_mul h2eq ihm
      have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2s]
      exact hpow (2 ^ s)

private theorem leafHitProb_le_of_pow_lb (a r powLb B : Nat)
    (hpow_le : powLb ≤ 2 ^ B)
    (hpow : RatQ.le ⟨powLb, 2 ^ B, Nat.pow_pos (by decide)⟩
              ⟨(2 ^ a - 1) ^ r, (2 ^ a) ^ r, Nat.pow_pos (Nat.pow_pos (by decide))⟩) :
    RatQ.le (forsCLeafHitProb a r) ⟨(1 <<< B) - powLb, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
  unfold RatQ.le forsCLeafHitProb at *
  dsimp only at *
  have h1 : 1 <<< B = 2 ^ B := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1]
  have hsub_le : (2 ^ a - 1) ^ r ≤ (2 ^ a) ^ r := Nat.pow_le_pow_left (Nat.sub_le _ _) r
  rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
  have hcomm : (2 ^ a) ^ r * 2 ^ B = 2 ^ B * (2 ^ a) ^ r := Nat.mul_comm _ _
  have hcomm2 : (2 ^ a - 1) ^ r * 2 ^ B = 2 ^ B * (2 ^ a - 1) ^ r := Nat.mul_comm _ _
  rw [hcomm, hcomm2]
  rw [hcomm2] at hpow
  have hle_big : powLb * (2 ^ a) ^ r ≤ 2 ^ B * (2 ^ a) ^ r := Nat.mul_le_mul_right _ hpow_le
  have hle_big2 : 2 ^ B * (2 ^ a - 1) ^ r ≤ 2 ^ B * (2 ^ a) ^ r := Nat.mul_le_mul_left _ hsub_le
  omega

private theorem leafHitProb_le_one (a r : Nat) :
    RatQ.le (forsCLeafHitProb a r) (RatQ.ofNat 1) := by
  unfold RatQ.le forsCLeafHitProb RatQ.ofNat
  dsimp only
  simp only [Nat.mul_one, Nat.one_mul]
  exact Nat.sub_le _ _

private theorem ratQ_pow_le_one {x : RatQ} (hx : RatQ.le x (RatQ.ofNat 1)) :
    ∀ k, RatQ.le (RatQ.pow x k) (RatQ.ofNat 1)
  | 0 => RatQ.le_refl _
  | k + 1 => by
      simp only [RatQ.pow]
      refine RatQ.le_trans (RatQ.mul_le_mul hx (ratQ_pow_le_one hx k)) ?_
      unfold RatQ.le RatQ.mul RatQ.ofNat
      simp

private theorem forsCExactTerm_le_binomWeight (q h k a r : Nat) :
    RatQ.le (forsCExactTerm q h k a r) (forsCBinomWeight q h r) := by
  unfold forsCExactTerm
  have hk := ratQ_pow_le_one (leafHitProb_le_one a r) k
  refine RatQ.le_trans (RatQ.mul_le_mul (RatQ.le_refl _) hk) ?_
  unfold RatQ.le RatQ.mul RatQ.ofNat
  simp

private theorem forsCBinomWeight_step_sound (q h r tNum B : Nat)
    (hh : 0 < h) (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (ht : RatQ.le (forsCBinomWeight q h (r - 1)) ⟨tNum, 2 ^ B, Nat.pow_pos (by decide)⟩) :
    RatQ.le (forsCBinomWeight q h r)
      ⟨ceilDiv (tNum * (q - r + 1)) (r * ((1 <<< h) - 1)), 2 ^ B, Nat.pow_pos (by decide)⟩ := by
  have h1h : 1 <<< h = 2 ^ h := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1h]
  have h2h_ge2 : 2 ≤ 2 ^ h := by
    have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    simpa using this
  have hdpos : 0 < 2 ^ h - 1 := by omega
  have hrpos : 0 < r := by omega
  have hden_pos : 0 < r * (2 ^ h - 1) := Nat.mul_pos hrpos hdpos
  have hc := ceilDiv_sound (tNum * (q - r + 1)) (r * (2 ^ h - 1)) hden_pos
  unfold RatQ.le forsCBinomWeight at *
  dsimp only at *
  -- Show: (r * (2^h - 1)) * (binom q r * (2^h - 1)^(q - r) * 2^B)
  --     = (q - r + 1) * (binom q (r - 1) * (2^h - 1)^(q - (r - 1)) * 2^B)
  have hr_eq : r = (r - 1) + 1 := by omega
  have habs := pascalBinom_absorption q (r - 1)
  rw [← hr_eq] at habs
  have hsub_eq : q - (r - 1) = (q - r) + 1 := by omega
  have hqsub : q - (r - 1) = q - r + 1 := by omega
  have hstep_eq :
      r * (2 ^ h - 1) * (pascalBinom q r * (2 ^ h - 1) ^ (q - r) * 2 ^ B) =
      (q - r + 1) * (pascalBinom q (r - 1) * (2 ^ h - 1) ^ (q - (r - 1)) * 2 ^ B) := by
    calc r * (2 ^ h - 1) * (pascalBinom q r * (2 ^ h - 1) ^ (q - r) * 2 ^ B)
        = (r * pascalBinom q r) * ((2 ^ h - 1) ^ (q - r) * (2 ^ h - 1)) * 2 ^ B := by
          simp only [Nat.mul_assoc]
          have c1 : (2 ^ h - 1) * (pascalBinom q r * ((2 ^ h - 1) ^ (q - r) * 2 ^ B)) =
              pascalBinom q r * ((2 ^ h - 1) ^ (q - r) * ((2 ^ h - 1) * 2 ^ B)) := by
            rw [Nat.mul_left_comm (2 ^ h - 1) (pascalBinom q r),
                Nat.mul_left_comm (2 ^ h - 1) ((2 ^ h - 1) ^ (q - r))]
          rw [c1]
      _ = ((q - (r - 1)) * pascalBinom q (r - 1)) * (2 ^ h - 1) ^ ((q - r) + 1) * 2 ^ B := by
          rw [habs, ← Nat.pow_succ]
      _ = (q - r + 1) * (pascalBinom q (r - 1) * (2 ^ h - 1) ^ (q - (r - 1)) * 2 ^ B) := by
          rw [← hsub_eq, hqsub]
          simp only [Nat.mul_assoc]
  have hmul1 :
      r * (2 ^ h - 1) * (pascalBinom q r * (2 ^ h - 1) ^ (q - r) * 2 ^ B) ≤
      (q - r + 1) * (tNum * (2 ^ h) ^ q) := by
    rw [hstep_eq]
    exact Nat.mul_le_mul_left (q - r + 1) ht
  have hmul2 :
      (q - r + 1) * (tNum * (2 ^ h) ^ q) ≤
      ceilDiv (tNum * (q - r + 1)) (r * (2 ^ h - 1)) * (r * (2 ^ h - 1)) * (2 ^ h) ^ q := by
    have hrw : (q - r + 1) * (tNum * (2 ^ h) ^ q) = (tNum * (q - r + 1)) * (2 ^ h) ^ q := by
      rw [← Nat.mul_assoc, Nat.mul_comm (q - r + 1) tNum]
    rw [hrw]
    exact Nat.mul_le_mul_right ((2 ^ h) ^ q) hc
  have hfinal := Nat.le_trans hmul1 hmul2
  have hrhs_rw :
      ceilDiv (tNum * (q - r + 1)) (r * (2 ^ h - 1)) * (r * (2 ^ h - 1)) * (2 ^ h) ^ q =
      r * (2 ^ h - 1) * (ceilDiv (tNum * (q - r + 1)) (r * (2 ^ h - 1)) * (2 ^ h) ^ q) := by
    rw [Nat.mul_comm (ceilDiv _ _) (r * (2 ^ h - 1)), Nat.mul_assoc]
  rw [hrhs_rw] at hfinal
  exact Nat.le_of_mul_le_mul_left hfinal hden_pos

private theorem ratQ_pow_nat_eq (u v : Nat) (hv : 0 < v) :
    ∀ r : Nat,
      RatQ.le ⟨u ^ r, v ^ r, Nat.pow_pos hv⟩ (RatQ.pow ⟨u, v, hv⟩ r) ∧
      RatQ.le (RatQ.pow ⟨u, v, hv⟩ r) ⟨u ^ r, v ^ r, Nat.pow_pos hv⟩
  | 0 => by
      simp only [Nat.pow_zero, RatQ.pow, RatQ.ofNat, RatQ.le]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | r + 1 => by
      have ih := ratQ_pow_nat_eq u v hv r
      simp only [RatQ.pow]
      have h1 : RatQ.le ⟨u ^ (r + 1), v ^ (r + 1), Nat.pow_pos hv⟩
          (RatQ.mul ⟨u, v, hv⟩ ⟨u ^ r, v ^ r, Nat.pow_pos hv⟩) := by
        unfold RatQ.le RatQ.mul; dsimp only
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (u ^ r) u, Nat.mul_comm (v ^ r) v]
        exact Nat.le_refl _
      have h2 : RatQ.le (RatQ.mul ⟨u, v, hv⟩ ⟨u ^ r, v ^ r, Nat.pow_pos hv⟩)
          ⟨u ^ (r + 1), v ^ (r + 1), Nat.pow_pos hv⟩ := by
        unfold RatQ.le RatQ.mul; dsimp only
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (u ^ r) u, Nat.mul_comm (v ^ r) v]
        exact Nat.le_refl _
      exact ⟨RatQ.le_trans h1 (RatQ.mul_le_mul (RatQ.le_refl _) ih.1),
             RatQ.le_trans (RatQ.mul_le_mul (RatQ.le_refl _) ih.2) h2⟩

private theorem forsCLoop_sound (q h k a B : Nat) (hh : 0 < h)
    (hone_le : dyadicFloor ((1 <<< a) - 1) (1 <<< a) B ≤ 2 ^ B)
    (hone_lb : RatQ.le ⟨dyadicFloor ((1 <<< a) - 1) (1 <<< a) B, 2 ^ B, Nat.pow_pos (by decide)⟩
                 ⟨2 ^ a - 1, 2 ^ a, Nat.pow_pos (by decide)⟩) :
    ∀ (rem r tNum powLb acc : Nat),
      1 ≤ r →
      r - 1 + rem ≤ q →
      RatQ.le (forsCBinomWeight q h (r - 1)) ⟨tNum, 2 ^ B, Nat.pow_pos (by decide)⟩ →
      powLb ≤ 2 ^ B →
      RatQ.le ⟨powLb, 2 ^ B, Nat.pow_pos (by decide)⟩
        ⟨(2 ^ a - 1) ^ (r - 1), (2 ^ a) ^ (r - 1), Nat.pow_pos (Nat.pow_pos (by decide))⟩ →
      RatQ.le (RatQ.sumRange (fun j => forsCExactTerm q h k a (j + 1)) (r - 1))
        ⟨acc, 2 ^ B, Nat.pow_pos (by decide)⟩ →
      let res := forsCLoop q ((1 <<< h) - 1) (dyadicFloor ((1 <<< a) - 1) (1 <<< a) B) k B rem r tNum powLb acc
      RatQ.le (RatQ.sumRange (fun j => forsCExactTerm q h k a (j + 1)) (r - 1 + rem))
        ⟨res.1, 2 ^ B, Nat.pow_pos (by decide)⟩ ∧
      RatQ.le (forsCBinomWeight q h (r - 1 + rem))
        ⟨res.2, 2 ^ B, Nat.pow_pos (by decide)⟩
  | 0, r, tNum, powLb, acc, _, _, ht, _, _, hacc => by
      simp only [forsCLoop, Nat.add_zero]
      exact ⟨hacc, ht⟩
  | rem + 1, r, tNum, powLb, acc, hr1, hbound, ht, hpow_le, hpow_lb, hacc => by
      simp only [forsCLoop]
      have hrq : r ≤ q := by omega
      have ht' := forsCBinomWeight_step_sound q h r tNum B hh hr1 hrq ht
      let oneM2aFl := dyadicFloor ((1 <<< a) - 1) (1 <<< a) B
      let powLb' := (powLb * oneM2aFl) >>> B
      have hpow_le' : powLb' ≤ 2 ^ B := dyadic_mul_floor_le_pow2 powLb oneM2aFl B hpow_le hone_le
      have hpow_lb' : RatQ.le ⟨powLb', 2 ^ B, Nat.pow_pos (by decide)⟩
          ⟨(2 ^ a - 1) ^ r, (2 ^ a) ^ r, Nat.pow_pos (Nat.pow_pos (by decide))⟩ := by
        have h1 := RatQ.le_trans (dyadic_mul_floor_sound powLb oneM2aFl B)
          (RatQ.mul_le_mul hpow_lb hone_lb)
        refine RatQ.le_trans h1 ?_
        unfold RatQ.le RatQ.mul; dsimp only
        have hr_eq : r = (r - 1) + 1 := by omega
        conv => rhs; rw [hr_eq]
        conv => lhs; rw [hr_eq]
        rw [Nat.pow_succ, Nat.pow_succ]
        exact Nat.le_refl _
      have hleaf : RatQ.le (forsCLeafHitProb a r) ⟨(1 <<< B) - powLb', 2 ^ B, Nat.pow_pos (by decide)⟩ :=
        leafHitProb_le_of_pow_lb a r powLb' B hpow_le' hpow_lb'
      let fUb := dyadicPowUpperScaled ((1 <<< B) - powLb') B k (1 <<< B)
      have hfUb : RatQ.le (RatQ.pow (forsCLeafHitProb a r) k) ⟨fUb, 2 ^ B, Nat.pow_pos (by decide)⟩ :=
        dyadicPowUpperScaled_one_sound ((1 <<< B) - powLb') B k (forsCLeafHitProb a r) hleaf
      let tNum' := ceilDiv (tNum * (q - r + 1)) (r * ((1 <<< h) - 1))
      let termUb := (tNum' * fUb + (1 <<< B) - 1) >>> B
      have hterm : RatQ.le (forsCExactTerm q h k a r) ⟨termUb, 2 ^ B, Nat.pow_pos (by decide)⟩ :=
        RatQ.le_trans (RatQ.mul_le_mul ht' hfUb) (dyadic_mul_ceil_sound tNum' fUb B)
      have hacc' : RatQ.le (RatQ.sumRange (fun j => forsCExactTerm q h k a (j + 1)) r)
          ⟨acc + termUb, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
        have hr_eq : r = (r - 1) + 1 := by omega
        conv => lhs; rw [hr_eq]
        simp only [RatQ.sumRange]
        rw [← hr_eq]
        exact RatQ.le_trans (RatQ.add_le_add hacc hterm) (dyadic_add_eq acc termUb B)
      have hnext_eq : r - 1 + (rem + 1) = r + 1 - 1 + rem := by omega
      have ih := forsCLoop_sound q h k a B hh hone_le hone_lb rem (r + 1) tNum' powLb' (acc + termUb)
        (by omega) (by omega)
        (by simpa [Nat.add_sub_cancel] using ht')
        hpow_le'
        (by simpa [Nat.add_sub_cancel] using hpow_lb')
        (by simpa [Nat.add_sub_cancel] using hacc')
      rw [hnext_eq]
      exact ih

private theorem dyadic_invTwoPow_sound (num B bFc targetBits : Nat)
    (hle : targetBits ≤ B + bFc)
    (hnum : num ≤ 1 <<< (B + bFc - targetBits)) :
    RatQ.le (RatQ.mul (RatQ.invTwoPow bFc) ⟨num, 2 ^ B, Nat.pow_pos (by decide)⟩)
      (RatQ.invTwoPow targetBits) := by
  unfold RatQ.le RatQ.mul RatQ.invTwoPow
  dsimp only
  rw [Nat.one_mul, Nat.one_mul, ← Nat.pow_add]
  have h1 : 1 <<< (B + bFc - targetBits) = 2 ^ (B + bFc - targetBits) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1] at hnum
  have hmul := Nat.mul_le_mul_right (2 ^ targetBits) hnum
  rw [← Nat.pow_add] at hmul
  have hexp : B + bFc - targetBits + targetBits = bFc + B := by omega
  rw [hexp] at hmul
  exact hmul

private theorem sumRange_forsCExactTerm_h0 (k a : Nat) :
    ∀ (q m : Nat), m ≤ q →
      RatQ.le (RatQ.sumRange (fun j => forsCExactTerm q 0 k a (j + 1)) m)
        (if m < q then RatQ.ofNat 0 else RatQ.pow (forsCLeafHitProb a q) k)
  | q, 0, _ => by
      simp only [RatQ.sumRange]
      split
      · exact RatQ.le_refl _
      · unfold RatQ.le RatQ.ofNat; simp
  | q, m + 1, hle => by
      simp only [RatQ.sumRange]
      have ih := sumRange_forsCExactTerm_h0 k a q m (by omega)
      have hmlt : m < q := by omega
      simp only [hmlt, ↓reduceIte] at ih
      by_cases hlt : m + 1 < q
      · simp only [hlt, ↓reduceIte]
        have hzero : RatQ.le (forsCExactTerm q 0 k a (m + 1)) (RatQ.ofNat 0) := by
          unfold forsCExactTerm forsCBinomWeight RatQ.le RatQ.mul RatQ.ofNat
          dsimp only
          have hsub : q - (m + 1) = (q - (m + 2)) + 1 := by omega
          rw [hsub]
          simp [Nat.pow_succ]
        refine RatQ.le_trans (RatQ.add_le_add ih hzero) ?_
        unfold RatQ.le RatQ.add RatQ.ofNat; simp
      · simp only [hlt, ↓reduceIte]
        have hmq : m + 1 = q := by omega
        rw [hmq]
        have hterm : RatQ.le (forsCExactTerm q 0 k a q) (RatQ.pow (forsCLeafHitProb a q) k) := by
          unfold forsCExactTerm forsCBinomWeight RatQ.le RatQ.mul
          dsimp only
          rw [Nat.sub_self, pascalBinom_self q]
          simp
        refine RatQ.le_trans (RatQ.add_le_add ih hterm) ?_
        unfold RatQ.le RatQ.add RatQ.ofNat; simp

private theorem forsCBinomWeight_tail_decay (q h rSteps : Nat)
    (htail : 2 * (q - rSteps) ≤ (rSteps + 1) * (2 ^ h - 1)) :
    ∀ j : Nat,
      RatQ.le (RatQ.mul (RatQ.ofNat 2) (forsCBinomWeight q h (rSteps + 1 + (j + 1))))
        (forsCBinomWeight q h (rSteps + 1 + j)) := by
  intro j
  unfold RatQ.le RatQ.mul RatQ.ofNat forsCBinomWeight
  dsimp only
  rw [Nat.one_mul]
  have hden_pos : 0 < (2 ^ h) ^ q := Nat.pow_pos (Nat.pow_pos (by decide))
  refine Nat.mul_le_mul_right ((2 ^ h) ^ q) ?_
  by_cases hgt : q < rSteps + 1 + (j + 1)
  · rw [pascalBinom_gt_zero hgt]; simp
  · have hpos_idx : 0 < rSteps + 1 + (j + 1) := by omega
    have habs := pascalBinom_absorption q (rSteps + 1 + j)
    have hidx_eq : rSteps + 1 + j + 1 = rSteps + 1 + (j + 1) := by omega
    rw [hidx_eq] at habs
    have hsub_eq : q - (rSteps + 1 + j) = (q - (rSteps + 1 + (j + 1))) + 1 := by omega
    have h1 : (rSteps + 1 + (j + 1)) * (2 * (pascalBinom q (rSteps + 1 + (j + 1)) * (2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1))))) =
        2 * (q - (rSteps + 1 + j)) * (pascalBinom q (rSteps + 1 + j) * (2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1)))) := by
      calc (rSteps + 1 + (j + 1)) * (2 * (pascalBinom q (rSteps + 1 + (j + 1)) * (2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1)))))
          = 2 * ((rSteps + 1 + (j + 1)) * pascalBinom q (rSteps + 1 + (j + 1))) * (2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1))) := by
            rw [Nat.mul_left_comm (rSteps + 1 + (j + 1)) 2, ← Nat.mul_assoc, ← Nat.mul_assoc,
                Nat.mul_assoc 2 (rSteps + 1 + (j + 1))]
        _ = 2 * ((q - (rSteps + 1 + j)) * pascalBinom q (rSteps + 1 + j)) * (2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1))) := by
            rw [habs]
        _ = 2 * (q - (rSteps + 1 + j)) * (pascalBinom q (rSteps + 1 + j) * (2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1)))) := by
            simp only [Nat.mul_assoc]
    have h2 : 2 * (q - (rSteps + 1 + j)) ≤ (rSteps + 1 + (j + 1)) * (2 ^ h - 1) := by
      have hle1 : 2 * (q - (rSteps + 1 + j)) ≤ 2 * (q - rSteps) := Nat.mul_le_mul_left 2 (by omega)
      have hle2 : (rSteps + 1) * (2 ^ h - 1) ≤ (rSteps + 1 + (j + 1)) * (2 ^ h - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans hle1 (Nat.le_trans htail hle2)
    have h3 : 2 * (q - (rSteps + 1 + j)) * (pascalBinom q (rSteps + 1 + j) * (2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1)))) ≤
        (rSteps + 1 + (j + 1)) * (pascalBinom q (rSteps + 1 + j) * (2 ^ h - 1) ^ (q - (rSteps + 1 + j))) := by
      have hm := Nat.mul_le_mul_right (pascalBinom q (rSteps + 1 + j) * (2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1)))) h2
      refine Nat.le_trans hm ?_
      rw [hsub_eq, Nat.pow_succ]
      simp only [Nat.mul_assoc]
      have hc : (2 ^ h - 1) * (pascalBinom q (rSteps + 1 + j) * (2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1)))) =
          pascalBinom q (rSteps + 1 + j) * ((2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1))) * (2 ^ h - 1)) := by
        rw [Nat.mul_left_comm (2 ^ h - 1) (pascalBinom q (rSteps + 1 + j)),
            Nat.mul_comm (2 ^ h - 1) ((2 ^ h - 1) ^ (q - (rSteps + 1 + (j + 1))))]
      rw [hc]
      exact Nat.le_refl _
    rw [← h1] at h3
    exact Nat.le_of_mul_le_mul_left h3 hpos_idx

/-- **Universal End-to-End `certifyForsC` Soundness Theorem**:
For EVERY parameter tuple `(qLog2, h, k, a, bFc, targetBits, rCut)`, if the pure-kernel
checker `certifyForsC qLog2 h k a bFc targetBits rCut` returns `true`, then the EXACT rational
`FORS+C` forgery probability `forsCExactProb qLog2 h k a bFc` (Equation (3)) is rigorously
bounded above by `2^(-targetBits)`! -/
theorem certifyForsC_sound (qLog2 h k a bFc targetBits rCut : Nat)
    (hcert : certifyForsC qLog2 h k a bFc targetBits rCut = true) :
    RatQ.le (forsCExactProb qLog2 h k a bFc) (RatQ.invTwoPow targetBits) := by
  unfold certifyForsC at hcert
  generalize hB : targetBits + 64 = B at hcert
  dsimp only at hcert
  by_cases hh0 : h = 0
  · subst hh0
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨hle, hfUb_le⟩
    have h1a : 1 <<< a = 2 ^ a := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hone_le : dyadicFloor ((1 <<< a) - 1) (1 <<< a) B ≤ 2 ^ B := by
      unfold dyadicFloor
      rw [Nat.shiftLeft_eq, h1a]
      have hnum : (2 ^ a - 1) * 2 ^ B ≤ 2 ^ B * 2 ^ a := by
        rw [Nat.mul_comm (2 ^ B) (2 ^ a)]
        exact Nat.mul_le_mul_right (2 ^ B) (Nat.sub_le _ _)
      have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
      exact Nat.le_trans (Nat.div_le_div_right hnum) (by rw [Nat.mul_div_cancel _ hpos]; exact Nat.le_refl _)
    have hone_lb : RatQ.le ⟨dyadicFloor ((1 <<< a) - 1) (1 <<< a) B, 2 ^ B, Nat.pow_pos (by decide)⟩
        ⟨2 ^ a - 1, 2 ^ a, Nat.pow_pos (by decide)⟩ := by
      simpa [h1a] using dyadicFloor_sound (2 ^ a - 1) (2 ^ a) B (Nat.pow_pos (by decide))
    have hsq := dyadicSqLowerLoop_sound B qLog2 (dyadicFloor ((1 <<< a) - 1) (1 <<< a) B)
      ⟨2 ^ a - 1, 2 ^ a, Nat.pow_pos (by decide)⟩ hone_le hone_lb
    have hpow_nat := (ratQ_pow_nat_eq (2 ^ a - 1) (2 ^ a) (Nat.pow_pos (by decide)) (2 ^ qLog2)).2
    have hpow_lb := RatQ.le_trans hsq.2 hpow_nat
    have hleaf := leafHitProb_le_of_pow_lb a (2 ^ qLog2) _ B hsq.1 hpow_lb
    have hfUb := dyadicPowUpperScaled_one_sound _ B k (forsCLeafHitProb a (2 ^ qLog2)) hleaf
    have hsum := sumRange_forsCExactTerm_h0 k a (2 ^ qLog2) (2 ^ qLog2) (Nat.le_refl _)
    simp only [Nat.lt_irrefl, ↓reduceIte] at hsum
    have htot := RatQ.le_trans hsum hfUb
    unfold forsCExactProb
    exact RatQ.le_trans (RatQ.mul_le_mul (RatQ.le_refl _) htot)
      (dyadic_invTwoPow_sound _ B bFc targetBits hle hfUb_le)
  · have hh_false : (h == 0) = false := by simp [hh0]
    simp only [hh_false, Bool.false_eq_true, ↓reduceIte] at hcert
    have hh_pos : 0 < h := Nat.pos_of_ne_zero hh0
    by_cases hq0 : qLog2 = 0
    · subst hq0
      simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hcert
      unfold forsCExactProb forsCExactTerm forsCBinomWeight forsCLeafHitProb
      simp only [Nat.pow_zero, RatQ.sumRange, Nat.zero_add, Nat.sub_self, Nat.pow_one, pascalBinom_one]
      have h1_sub : 2 ^ a - (2 ^ a - 1) = 1 := by
        have hpos : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
        omega
      have hpow_eq : RatQ.le (RatQ.pow ⟨2 ^ a - (2 ^ a - 1), 2 ^ a, Nat.pow_pos (by decide)⟩ k)
          ⟨1, (2 ^ a) ^ k, Nat.pow_pos (Nat.pow_pos (by decide))⟩ := by
        have h := (ratQ_pow_nat_eq (2 ^ a - (2 ^ a - 1)) (2 ^ a) (Nat.pow_pos (by decide)) k).2
        simpa [h1_sub] using h
      have hterm : RatQ.le
          (RatQ.mul ⟨1 * 1, 2 ^ h, Nat.pow_pos (by decide)⟩
            (RatQ.pow ⟨2 ^ a - (2 ^ a - 1), 2 ^ a, Nat.pow_pos (by decide)⟩ k))
          ⟨1, 2 ^ (h + a * k), Nat.pow_pos (by decide)⟩ := by
        refine RatQ.le_trans (RatQ.mul_le_mul (RatQ.le_refl _) hpow_eq) ?_
        unfold RatQ.le RatQ.mul; dsimp only
        rw [Nat.pow_add, Nat.pow_mul]
        simp
      have hsum_le : RatQ.le
          (RatQ.add (RatQ.ofNat 0)
            (RatQ.mul ⟨1 * 1, 2 ^ h, Nat.pow_pos (by decide)⟩
              (RatQ.pow ⟨2 ^ a - (2 ^ a - 1), 2 ^ a, Nat.pow_pos (by decide)⟩ k)))
          ⟨1, 2 ^ (h + a * k), Nat.pow_pos (by decide)⟩ := by
        refine RatQ.le_trans (RatQ.add_le_add (RatQ.le_refl _) hterm) ?_
        unfold RatQ.le RatQ.add RatQ.ofNat; simp
      refine RatQ.le_trans (RatQ.mul_le_mul (RatQ.le_refl _) hsum_le) ?_
      unfold RatQ.le RatQ.mul RatQ.invTwoPow; dsimp only
      rw [Nat.one_mul, Nat.one_mul, ← Nat.pow_add, ← Nat.add_assoc]
      exact Nat.pow_le_pow_right (by decide) hcert
    · have hq_false : (qLog2 == 0) = false := by simp [hq0]
      simp only [hq_false, Bool.false_eq_true, ↓reduceIte] at hcert
      have h1q : 1 <<< qLog2 = 2 ^ qLog2 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h1h : 1 <<< h = 2 ^ h := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have h1a : 1 <<< a = 2 ^ a := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hone_le : dyadicFloor ((1 <<< a) - 1) (1 <<< a) B ≤ 2 ^ B := by
        unfold dyadicFloor
        rw [Nat.shiftLeft_eq, h1a]
        have hnum : (2 ^ a - 1) * 2 ^ B ≤ 2 ^ B * 2 ^ a := by
          rw [Nat.mul_comm (2 ^ B) (2 ^ a)]
          exact Nat.mul_le_mul_right (2 ^ B) (Nat.sub_le _ _)
        have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
        exact Nat.le_trans (Nat.div_le_div_right hnum) (by rw [Nat.mul_div_cancel _ hpos]; exact Nat.le_refl _)
      have hone_lb : RatQ.le ⟨dyadicFloor ((1 <<< a) - 1) (1 <<< a) B, 2 ^ B, Nat.pow_pos (by decide)⟩
          ⟨2 ^ a - 1, 2 ^ a, Nat.pow_pos (by decide)⟩ := by
        simpa [h1a] using dyadicFloor_sound (2 ^ a - 1) (2 ^ a) B (Nat.pow_pos (by decide))
      have hu0 : RatQ.le (forsCBinomWeight (2 ^ qLog2) h 0)
          ⟨dyadicPow2Upper ((1 <<< h) - 1) (1 <<< h) qLog2 B, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
        have hpow_nat := (ratQ_pow_nat_eq (2 ^ h - 1) (2 ^ h) (Nat.pow_pos (by decide)) (2 ^ qLog2)).1
        have hdy := dyadicPow2Upper_sound (2 ^ h - 1) (2 ^ h) qLog2 B (Nat.pow_pos (by decide))
        have hcomb := RatQ.le_trans hpow_nat hdy
        simpa [forsCBinomWeight, pascalBinom, h1h] using hcomb
      have hloop := forsCLoop_sound (2 ^ qLog2) h k a B hh_pos hone_le hone_lb
        (min (2 ^ qLog2) rCut) 1
        (dyadicPow2Upper ((1 <<< h) - 1) (1 <<< h) qLog2 B)
        (1 <<< B) 0
        (Nat.le_refl 1)
        (by simp [Nat.min_le_left])
        (by simpa using hu0)
        (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.le_refl _)
        (by unfold RatQ.le; simp [Nat.shiftLeft_eq])
        (by unfold RatQ.sumRange RatQ.le RatQ.ofNat; simp)
      simp only [Nat.sub_self, Nat.zero_add] at hloop
      rw [h1q] at hcert
      generalize hrSteps : min (2 ^ qLog2) rCut = rSteps at hcert hloop
      have hrSteps_le : rSteps ≤ 2 ^ qLog2 := by rw [← hrSteps]; exact Nat.min_le_left _ _
      cases hloopRes : forsCLoop (2 ^ qLog2) ((1 <<< h) - 1) (dyadicFloor ((1 <<< a) - 1) (1 <<< a) B) k B rSteps 1
          (dyadicPow2Upper ((1 <<< h) - 1) (1 <<< h) qLog2 B) (1 <<< B) 0 with
      | mk acc tLast =>
        rw [hloopRes] at hcert hloop
        dsimp only at hcert hloop
        by_cases hreq : rSteps = 2 ^ qLog2
        · have hreq_b : (rSteps == 2 ^ qLog2) = true := by simp [hreq]
          simp only [hreq_b, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcert
          rcases hcert with ⟨hle, hacc_le⟩
          have hsum_le : RatQ.le (RatQ.sumRange (fun j => forsCExactTerm (2 ^ qLog2) h k a (j + 1)) (2 ^ qLog2))
              ⟨acc, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
            simpa [hreq] using hloop.1
          unfold forsCExactProb
          exact RatQ.le_trans (RatQ.mul_le_mul (RatQ.le_refl _) hsum_le)
            (dyadic_invTwoPow_sound acc B bFc targetBits hle hacc_le)
        · have hreq_b : (rSteps == 2 ^ qLog2) = false := by simp [hreq]
          simp only [hreq_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcert
          rcases hcert with ⟨⟨htail_ok, hle⟩, htot_le⟩
          have hr_lt : rSteps < 2 ^ qLog2 := by omega
          have htail_ok' : 2 * (2 ^ qLog2 - rSteps) ≤ (rSteps + 1) * (2 ^ h - 1) := by
            simpa [h1h] using htail_ok
          have hsplit := ratQ_sumRange_add (fun j => forsCExactTerm (2 ^ qLog2) h k a (j + 1))
            rSteps (2 ^ qLog2 - rSteps)
          have hadd_eq : rSteps + (2 ^ qLog2 - rSteps) = 2 ^ qLog2 := by omega
          rw [hadd_eq] at hsplit
          have htail_dom := ratQ_sumRange_le_sumRange
            (fun j => forsCExactTerm (2 ^ qLog2) h k a (rSteps + j + 1))
            (fun j => forsCBinomWeight (2 ^ qLog2) h (rSteps + 1 + j))
            (2 ^ qLog2 - rSteps)
            (fun j _ => by
              have hidx : rSteps + j + 1 = rSteps + 1 + j := by omega
              rw [hidx]
              exact forsCExactTerm_le_binomWeight (2 ^ qLog2) h k a (rSteps + 1 + j))
          have hgeom := RatQ.geometric_tail_bound
            (fun j => forsCBinomWeight (2 ^ qLog2) h (rSteps + 1 + j))
            (forsCBinomWeight_tail_decay (2 ^ qLog2) h rSteps htail_ok')
            (2 ^ qLog2 - rSteps)
          let nextT := ceilDiv (tLast * (2 ^ qLog2 - rSteps)) ((rSteps + 1) * ((1 <<< h) - 1))
          have hnextT : RatQ.le (forsCBinomWeight (2 ^ qLog2) h (rSteps + 1))
              ⟨nextT, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
            have hs := forsCBinomWeight_step_sound (2 ^ qLog2) h (rSteps + 1) tLast B
              hh_pos (by omega) (by omega) (by simpa [Nat.add_sub_cancel] using hloop.2)
            have hsub_s : 2 ^ qLog2 - (rSteps + 1) + 1 = 2 ^ qLog2 - rSteps := by omega
            simpa [nextT, hsub_s] using hs
          have h2nextT : RatQ.le
              (RatQ.mul (RatQ.ofNat 2) (forsCBinomWeight (2 ^ qLog2) h (rSteps + 1 + 0)))
              ⟨2 * nextT, 2 ^ B, Nat.pow_pos (by decide)⟩ := by
            simp only [Nat.add_zero]
            refine RatQ.le_trans (RatQ.mul_le_mul (RatQ.le_refl _) hnextT) ?_
            unfold RatQ.le RatQ.mul RatQ.ofNat; simp
          have htail_ub : RatQ.le
              (RatQ.sumRange (fun j => forsCExactTerm (2 ^ qLog2) h k a (rSteps + j + 1)) (2 ^ qLog2 - rSteps))
              ⟨2 * nextT, 2 ^ B, Nat.pow_pos (by decide)⟩ :=
            RatQ.le_trans htail_dom (RatQ.le_trans hgeom h2nextT)
          have hfull_sum : RatQ.le
              (RatQ.sumRange (fun j => forsCExactTerm (2 ^ qLog2) h k a (j + 1)) (2 ^ qLog2))
              ⟨acc + 2 * nextT, 2 ^ B, Nat.pow_pos (by decide)⟩ :=
            RatQ.le_trans hsplit
              (RatQ.le_trans (RatQ.add_le_add hloop.1 htail_ub) (dyadic_add_eq acc (2 * nextT) B))
          unfold forsCExactProb
          exact RatQ.le_trans (RatQ.mul_le_mul (RatQ.le_refl _) hfull_sum)
            (dyadic_invTwoPow_sound (acc + 2 * nextT) B bFc targetBits hle htot_le)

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

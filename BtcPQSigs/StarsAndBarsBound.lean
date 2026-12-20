import BtcPQSigs.WotsCExactDP

/-!
# Universal Information-Theoretic Stars-and-Bars Lower Bound for Mixed-Radix `WOTS+C`

Proves in Lean 4.37.0's pure kernel (zero Mathlib, zero `sorry`, zero `axiom`,
zero `native_decide`):
1. **Exact Binomial Equivalence (`choose_eq_binom`)**: The fast loop binomial
   `WotsCExactDP.choose n k` equals the canonical Pascal-triangle binomial `binom n k`
   universally for all `n, k : Nat`.
2. **Mixed-Radix Palindrome Symmetry (`dpCount_symm`)**: For EVERY positive mixed-radix
   vector `ws` and `S ≤ maxSum ws`, `dpCount ws S = dpCount ws (maxSum ws - S)`.
3. **Universal Stars-and-Bars Cardinality Upper Bound (`stars_and_bars_cardinality_bound`)**:
   By structural coefficient domination `[x^V] ∏_{i=1}^ℓ (1 + x + ... + x^{w_i-1}) ≤
   [x^V] (1 - x)^{-ℓ} = C(V + ℓ - 1, ℓ - 1)`, EVERY mixed-radix `WOTS+C` scheme of length
   `ℓ = ws.length > 0` with verification chain-hash budget `V = maxSum ws - S` satisfies
   `N(ws, S) ≤ choose (V + ℓ - 1) (ℓ - 1)`.
4. **Universal Impossibility Corollaries for 128-bit `196 B` (`ℓ = 12`)**:
   - At grinding `G ≤ 2^20`: sharp relaxed binomial lower-bound threshold `V_SB = 4,426`
     (`C(4425 + 11, 11) * 2^20 < 2^128 ≤ C(4426 + 11, 11) * 2^20`, forcing `V ≥ 4,426` universally;
     not claimed to be attained by finite mixed radices).
   - At grinding `G ≤ 2^24`: sharp relaxed binomial lower-bound threshold `V_SB = 3,439`
     (`C(3438 + 11, 11) * 2^24 < 2^128 ≤ C(3439 + 11, 11) * 2^24`, forcing `V ≥ 3,439` universally).
   - At AvilaLabs's verification budget `V = 2,060`: `C(2060 + 11, 11) * 2^32 < 2^128`,
     proving NO 12-chain 128-bit fixed-sum `WOTS+C` scheme can achieve `V ≤ 2,060` with `G ≤ 2^32`!
-/

namespace BtcPQSigs.StarsAndBarsBound

open BtcPQSigs.WotsCAntichain
open BtcPQSigs.WotsCExactDP

/-! ### Canonical Pascal Binomial Coefficient & Universal Identities -/

/-- Canonical Pascal-triangle binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_gt_zero : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      simp only [binom]
      rw [binom_gt_zero (by omega), binom_gt_zero (by omega)]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [binom, binom_self n, binom_gt_zero (Nat.lt_succ_self n)]

/-- Monotonicity of `binom n k` in its upper argument `n`. -/
theorem binom_mono_left : ∀ {n m k : Nat}, n ≤ m → binom n k ≤ binom m k := by
  intro n m k h
  induction h with
  | refl => exact Nat.le_refl _
  | @step m' _ ih =>
      cases k with
      | zero => simp [binom_zero_right]
      | succ k' =>
          simp only [binom]
          omega

/-- Unconditional absorption identity: `(k + 1) * binom n (k + 1) = (n - k) * binom n k`. -/
theorem binom_absorption : ∀ (n k : Nat), (k + 1) * binom n (k + 1) = (n - k) * binom n k
  | 0, _ => by simp [binom]
  | n + 1, 0 => by
      induction n with
      | zero => rfl
      | succ m ih =>
          simp only [binom, binom_zero_right] at ih ⊢
          omega
  | n + 1, k + 1 => by
      simp only [binom]
      have h1 := binom_absorption n k
      have h2 := binom_absorption n (k + 1)
      by_cases hkn : k < n
      · have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        have hmul : (k + 2) * (binom n (k + 1) + binom n (k + 2)) =
            ((k + 1) * binom n (k + 1) + binom n (k + 1)) + (k + 2) * binom n (k + 2) := by
          rw [Nat.mul_add]
          have : (k + 2) * binom n (k + 1) = (k + 1) * binom n (k + 1) + binom n (k + 1) := by
            rw [Nat.succ_mul]
          omega
        rw [hmul, h1, h2]
        have hdist : (n - k) * (binom n k + binom n (k + 1)) =
            (n - k) * binom n k + (n - k) * binom n (k + 1) := Nat.mul_add _ _ _
        have hstep : (n - k) * binom n (k + 1) =
            (n - (k + 1)) * binom n (k + 1) + binom n (k + 1) := by
          rw [hsub2, Nat.succ_mul]
        omega
      · have hgt1 : n < k + 1 := by omega
        have hgt2 : n < k + 2 := by omega
        rw [binom_gt_zero hgt1, binom_gt_zero hgt2]
        have hsub : n + 1 - (k + 1) = 0 := by omega
        rw [hsub]
        simp

/-- Binomial symmetry `binom n (n - k) = binom n k` for `k ≤ n`. -/
theorem binom_symm : ∀ (n k : Nat), k ≤ n → binom n (n - k) = binom n k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by
      simp [binom_self, binom_zero_right]
  | n + 1, k + 1, h => by
      by_cases hkn : k + 1 = n + 1
      · have hk_eq : k = n := by omega
        subst hk_eq
        simp [binom_self, binom_zero_right]
      · have hlt : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        simp only [binom]
        have ih1 := binom_symm n (k + 1) hlt
        have ih2 := binom_symm n k (by omega)
        rw [hsub2] at ih2
        rw [ih1, ih2, Nat.add_comm]

private theorem chooseLoop_eq_binom : ∀ (rem n i : Nat), i + rem ≤ n →
    chooseLoop rem n i (binom n i) = binom n (i + rem)
  | 0, _, _, _ => rfl
  | rem + 1, n, i, hle => by
      simp only [chooseLoop]
      have habs : (i + 1) * binom n (i + 1) = (n - i) * binom n i := binom_absorption n i
      have hmul : binom n i * (n - i) = binom n (i + 1) * (i + 1) := by
        rw [Nat.mul_comm (binom n i), ← habs, Nat.mul_comm]
      rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos i)]
      have ih := chooseLoop_eq_binom rem n (i + 1) (by omega)
      have hidx : i + 1 + rem = i + (rem + 1) := by omega
      rw [hidx] at ih
      exact ih

/-- **Universal Binomial Equivalence**: `WotsCExactDP.choose n k = binom n k` for all `n, k : Nat`. -/
theorem choose_eq_binom (n k : Nat) : choose n k = binom n k := by
  unfold choose
  split
  · rename_i hgt
    exact (binom_gt_zero (by omega)).symm
  · rename_i hnot
    have hle : k ≤ n := by omega
    have hloop := chooseLoop_eq_binom (min k (n - k)) n 0 (by omega)
    rw [binom_zero_right] at hloop
    simp only [Nat.zero_add] at hloop
    rw [hloop]
    by_cases hmin : k ≤ n - k
    · have : min k (n - k) = k := Nat.min_eq_left hmin
      rw [this]
    · have : min k (n - k) = n - k := Nat.min_eq_right (by omega)
      rw [this]
      exact binom_symm n k hle

/-! ### Hockey-Stick Identity & Universal Coefficient Domination -/

/-- Exact hockey-stick identity: `∑_{d=0}^V C(V - d + k, k) = C(V + k + 1, k + 1)`. -/
theorem binom_hockey_stick (k : Nat) : ∀ V : Nat,
    sumList ((List.range (V + 1)).map fun d => binom (V - d + k) k) = binom (V + k + 1) (k + 1)
  | 0 => by
      simp [sumList, binom_self]
  | V + 1 => by
      rw [List.range_succ_eq_map, List.map_cons, sumList, List.map_map]
      simp only [Nat.sub_zero]
      have hshift : ((List.range (V + 1)).map ((fun d => binom (V + 1 - d + k) k) ∘ Nat.succ)) =
                    ((List.range (V + 1)).map fun d => binom (V - d + k) k) := by
        apply List.map_congr_left
        intro d _
        simp only [Function.comp_apply, Nat.succ_sub_succ_eq_sub]
      rw [hshift, binom_hockey_stick k V]
      have hidx : V + 1 + k + 1 = (V + k + 1) + 1 := by omega
      have hidx2 : V + 1 + k = V + k + 1 := by omega
      rw [hidx, hidx2]
      rfl

/-! ### Exact Length & Palindrome Symmetry of `dpPoly` / `dpCount` -/

private theorem getD_map_range_local {α : Type} (n : Nat) (f : Nat → α) (s : Nat) (defVal : α) :
    ((List.range n).map f).getD s defVal = if s < n then f s else defVal := by
  by_cases h : s < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

private theorem windowSum_zero_of_ge_local (poly : List Nat) (w s : Nat) (hw : 0 < w)
    (hs : poly.length + w - 1 ≤ s) :
    windowSum poly w s = 0 := by
  unfold windowSum
  suffices ∀ l : List Nat, (∀ d ∈ l, d < w) →
      sumList (l.map fun d => if d ≤ s then poly.getD (s - d) 0 else 0) = 0 by
    exact this (List.range w) (fun d hd => List.mem_range.mp hd)
  intro l hl
  induction l with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.map_cons, sumList]
      have hd : d < w := hl d (List.Mem.head _)
      have htail := ih (fun x hx => hl x (List.Mem.tail _ hx))
      have hge : poly.length ≤ s - d := by omega
      have hget : poly.getD (s - d) 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      by_cases hle : d ≤ s
      · simp only [hle, ↓reduceIte]; rw [hget, htail]
      · simp only [hle, ↓reduceIte]; rw [htail]

private theorem convolveStep_getD_local (poly : List Nat) (w s : Nat) (hw : 0 < w) :
    (convolveStep poly w).getD s 0 = windowSum poly w s := by
  unfold convolveStep
  have hw0 : (w == 0) = false := by
    cases w with
    | zero => omega
    | succ _ => rfl
  simp only [hw0, Bool.false_eq_true, ↓reduceIte, getD_map_range_local]
  split
  · rfl
  · rename_i hnot
    exact (windowSum_zero_of_ge_local poly w s hw (by omega)).symm

private theorem dpPoly_length_of_pos : ∀ (ws : List Nat),
    (∀ w ∈ ws, 0 < w) → (dpPoly ws).length = maxSum ws + 1
  | [], _ => rfl
  | w :: ws, hpos => by
      have hw : 0 < w := hpos w (List.Mem.head _)
      have htail : ∀ x ∈ ws, 0 < x := fun x hx => hpos x (List.Mem.tail _ hx)
      have ih := dpPoly_length_of_pos ws htail
      simp only [dpPoly, convolveStep, maxSum]
      have hw0 : (w == 0) = false := by
        cases w with
        | zero => omega
        | succ _ => rfl
      simp only [hw0, Bool.false_eq_true, ↓reduceIte, List.length_map, List.length_range]
      omega

private theorem dpCount_zero_of_gt_maxSum (ws : List Nat) (hpos : ∀ w ∈ ws, 0 < w)
    (s : Nat) (hgt : maxSum ws < s) : dpCount ws s = 0 := by
  unfold dpCount
  have hlen := dpPoly_length_of_pos ws hpos
  have hge : (dpPoly ws).length ≤ s := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem sumList_reverse : ∀ (l : List Nat), sumList l.reverse = sumList l
  | [] => rfl
  | x :: xs => by
      rw [List.reverse_cons, sumList_append, sumList_reverse xs]
      simp only [sumList, Nat.add_zero, Nat.add_comm]

private theorem range_reverse_map (n : Nat) (f : Nat → Nat) :
    sumList ((List.range n).map f) = sumList ((List.range n).map fun d => f (n - 1 - d)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      conv => lhs; rw [List.range_succ, List.map_append, sumList_append]
      simp only [List.map_cons, List.map_nil, sumList, Nat.add_zero]
      conv => rhs; rw [List.range_succ_eq_map, List.map_cons, sumList, List.map_map]
      simp only [Nat.sub_zero, Nat.add_sub_cancel]
      have hshift : ((List.range k).map ((fun d => f (k - d)) ∘ Nat.succ)) =
                    ((List.range k).map fun d => f (k - 1 - d)) := by
        apply List.map_congr_left
        intro d _
        simp only [Function.comp_apply]
        have : k - (d + 1) = k - 1 - d := by omega
        rw [this]
      rw [hshift, ← ih, Nat.add_comm]

/-- **Universal Mixed-Radix Palindrome Symmetry**:
For EVERY positive radix vector `ws` and EVERY `S ≤ maxSum ws`, `dpCount ws S = dpCount ws (maxSum ws - S)`. -/
theorem dpCount_symm : ∀ (ws : List Nat) (S : Nat),
    (∀ w ∈ ws, 0 < w) → S ≤ maxSum ws → dpCount ws S = dpCount ws (maxSum ws - S)
  | [], S, _, hle => by
      have : S = 0 := by simp [maxSum] at hle; omega
      subst this
      rfl
  | w :: ws, S, hpos, hle => by
      have hw : 0 < w := hpos w (List.Mem.head _)
      have htail : ∀ x ∈ ws, 0 < x := fun x hx => hpos x (List.Mem.tail _ hx)
      let V := maxSum (w :: ws) - S
      change dpCount (w :: ws) S = dpCount (w :: ws) V
      unfold dpCount
      simp only [dpPoly]
      rw [convolveStep_getD_local (dpPoly ws) w S hw,
          convolveStep_getD_local (dpPoly ws) w V hw]
      unfold windowSum
      rw [range_reverse_map w (fun d => if d ≤ S then (dpPoly ws).getD (S - d) 0 else 0)]
      congr 1
      apply List.map_congr_left
      intro d hd
      have hdw : d < w := List.mem_range.mp hd
      have hV : V = (w - 1) + maxSum ws - S := by simp [V, maxSum]
      have hSle : S ≤ (w - 1) + maxSum ws := by simp [maxSum] at hle; exact hle
      by_cases h1 : w - 1 - d ≤ S
      · by_cases h2 : S - (w - 1 - d) ≤ maxSum ws
        · have hdV : d ≤ V := by omega
          have heq : V - d = maxSum ws - (S - (w - 1 - d)) := by omega
          simp only [h1, hdV, ↓reduceIte]
          rw [heq]
          exact dpCount_symm ws (S - (w - 1 - d)) htail h2
        · have hgt : maxSum ws < S - (w - 1 - d) := by omega
          have hnotdV : ¬(d ≤ V) := by omega
          simp only [h1, hnotdV, ↓reduceIte]
          exact dpCount_zero_of_gt_maxSum ws htail (S - (w - 1 - d)) hgt
      · simp only [h1, ↓reduceIte]
        by_cases hdV : d ≤ V
        · simp only [hdV, ↓reduceIte]
          have hgt : maxSum ws < V - d := by omega
          exact (dpCount_zero_of_gt_maxSum ws htail (V - d) hgt).symm
        · simp only [hdV, ↓reduceIte]

/-! ### Universal Stars-and-Bars Coefficient Domination -/

private theorem sumList_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumList (l.map f) ≤ sumList (l.map g) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      simp only [List.map_cons, sumList]
      exact Nat.add_le_add (h a (List.Mem.head _)) (ih fun x hx => h x (List.Mem.tail _ hx))

private theorem sumList_range_le_of_le (n m : Nat) (hnm : n ≤ m) (f : Nat → Nat) :
    sumList ((List.range n).map f) ≤ sumList ((List.range m).map f) := by
  induction hnm with
  | refl => exact Nat.le_refl _
  | @step m' _ ih =>
      rw [List.range_succ, List.map_append, sumList_append]
      omega

private theorem sumList_range_if_le (w V : Nat) (f : Nat → Nat) :
    sumList ((List.range w).map fun d => if d ≤ V then f d else 0) ≤
    sumList ((List.range (V + 1)).map f) := by
  by_cases hwV : w ≤ V + 1
  · have hstep1 :
        sumList ((List.range w).map fun d => if d ≤ V then f d else 0) ≤
        sumList ((List.range w).map f) := by
      apply sumList_map_le
      intro d _
      split <;> omega
    exact Nat.le_trans hstep1 (sumList_range_le_of_le w (V + 1) hwV f)
  · have hsplit : List.range w = List.range (V + 1) ++ (List.range (w - (V + 1))).map ((V + 1) + ·) := by
      have hadd : (V + 1) + (w - (V + 1)) = w := by omega
      conv => lhs; rw [← hadd]
      exact List.range_add
    rw [hsplit, List.map_append, sumList_append]
    have hleft :
        ((List.range (V + 1)).map fun d => if d ≤ V then f d else 0) =
        ((List.range (V + 1)).map f) := by
      apply List.map_congr_left
      intro d hd
      have : d ≤ V := by have := List.mem_range.mp hd; omega
      simp [this]
    have hright :
        sumList (((List.range (w - (V + 1))).map ((V + 1) + ·)).map fun d => if d ≤ V then f d else 0) = 0 := by
      rw [List.map_map]
      suffices ∀ l : List Nat, sumList (l.map fun x => if V + 1 + x ≤ V then f (V + 1 + x) else 0) = 0 by
        exact this _
      intro l
      induction l with
      | nil => rfl
      | cons a as ih =>
          simp only [List.map_cons, sumList]
          have hnot : ¬(V + 1 + a ≤ V) := by omega
          simp only [hnot, ↓reduceIte]
          omega
    rw [hleft, hright, Nat.add_zero]
    exact Nat.le_refl _

/-- **Universal Coefficient Domination (`(1 + x + ... + x^{w_i-1}) ≤ (1 - x)^{-1}`)**:
For EVERY non-empty radix list `ws` and EVERY `V : Nat`,
`dpCount ws V ≤ binom (V + ws.length - 1) (ws.length - 1)`. -/
theorem dpCount_le_starsBars : ∀ (ws : List Nat) (V : Nat),
    ws ≠ [] → dpCount ws V ≤ binom (V + ws.length - 1) (ws.length - 1)
  | [], _, hne => absurd rfl hne
  | [w], V, _ => by
      simp only [List.length_singleton, Nat.sub_self, binom_zero_right]
      cases w with
      | zero => simp [dpCount, dpPoly, convolveStep]
      | succ w' =>
          unfold dpCount
          simp only [dpPoly]
          rw [convolveStep_getD_local [1] (w' + 1) V (Nat.succ_pos w')]
          unfold windowSum
          have hle := sumList_range_if_le (w' + 1) V (fun d => ([1] : List Nat).getD (V - d) 0)
          have hsum : sumList ((List.range (V + 1)).map fun d => ([1] : List Nat).getD (V - d) 0) = 1 := by
            rw [List.range_succ, List.map_append, sumList_append]
            have hprefix : sumList ((List.range V).map fun d => ([1] : List Nat).getD (V - d) 0) = 0 := by
              suffices ∀ l : List Nat, (∀ d ∈ l, d < V) →
                  sumList (l.map fun d => ([1] : List Nat).getD (V - d) 0) = 0 by
                exact this (List.range V) (fun d hd => List.mem_range.mp hd)
              intro l hl
              induction l with
              | nil => rfl
              | cons a as ih =>
                  simp only [List.map_cons, sumList]
                  have ha : a < V := hl a (List.Mem.head _)
                  have hsub : ([1] : List Nat).length ≤ V - a := by simp; omega
                  have hget : ([1] : List Nat).getD (V - a) 0 = 0 := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hsub]
                  rw [hget, ih (fun x hx => hl x (List.Mem.tail _ hx))]
            rw [hprefix]
            simp [sumList]
          omega
  | w :: w2 :: ws, V, _ => by
      cases w with
      | zero =>
          simp [dpCount, dpPoly, convolveStep]
      | succ w' =>
          change (convolveStep (dpPoly (w2 :: ws)) (w' + 1)).getD V 0 ≤ _
          rw [convolveStep_getD_local (dpPoly (w2 :: ws)) (w' + 1) V (Nat.succ_pos w')]
          unfold windowSum
          have h1 := sumList_range_if_le (w' + 1) V (fun d => dpCount (w2 :: ws) (V - d))
          have h2 : sumList ((List.range (V + 1)).map fun d => dpCount (w2 :: ws) (V - d)) ≤
                    sumList ((List.range (V + 1)).map fun d =>
                      binom (V - d + (w2 :: ws).length - 1) ((w2 :: ws).length - 1)) := by
            apply sumList_map_le
            intro d _
            exact dpCount_le_starsBars (w2 :: ws) (V - d) (by simp)
          let k := (w2 :: ws).length - 1
          have hk : (w2 :: ws).length = k + 1 := by simp [k]
          have h3 : ((List.range (V + 1)).map fun d =>
                      binom (V - d + (w2 :: ws).length - 1) ((w2 :: ws).length - 1)) =
                    ((List.range (V + 1)).map fun d => binom (V - d + k) k) := by
            apply List.map_congr_left
            intro d _
            have : V - d + (w2 :: ws).length - 1 = V - d + k := by omega
            rw [this]
          have hhs := binom_hockey_stick k V
          have hgoal : binom (V + k + 1) (k + 1) =
                       binom (V + ((w' + 1) :: w2 :: ws).length - 1) (((w' + 1) :: w2 :: ws).length - 1) := by
            have hlen : ((w' + 1) :: w2 :: ws).length - 1 = k + 1 := by simp [k]
            have harg : V + ((w' + 1) :: w2 :: ws).length - 1 = V + k + 1 := by simp [k]; omega
            rw [hlen, harg]
          rw [h3, hhs, hgoal] at h2
          exact Nat.le_trans h1 h2

/-- **Universal Stars-and-Bars Information-Theoretic Cardinality Upper Bound**:
For EVERY positive mixed-radix vector `ws` of length `ℓ = ws.length > 0` and EVERY target sum
`S ≤ maxSum ws` with verification chain-hash budget `V = maxSum ws - S`, the exact number of
valid fixed-sum digit vectors `N(ws, S) = countValidSum ws S` satisfies
`N(ws, S) ≤ choose (V + ℓ - 1) (ℓ - 1)`. -/
theorem stars_and_bars_cardinality_bound (ws : List Nat) (S : Nat)
    (hne : ws ≠ []) (hpos : ∀ w ∈ ws, 0 < w) (hle : S ≤ maxSum ws) :
    countValidSum ws S ≤ choose (maxSum ws - S + ws.length - 1) (ws.length - 1) := by
  rw [← dpCount_eq_countValidSum ws S,
      dpCount_symm ws S hpos hle,
      choose_eq_binom]
  exact dpCount_le_starsBars ws (maxSum ws - S) hne

/-- **Universal Verification-Budget Impossibility Bridge**:
If ANY `ℓ`-chain mixed-radix fixed-sum `WOTS+C` scheme meets `secBits`-bit security under
grinding budget `2^G` (i.e., `2^secBits ≤ 2^G * N(ws, S)`), and `C(V₀ + ℓ - 1, ℓ - 1) * 2^G < 2^secBits`,
then its verification chain-hash budget MUST strictly exceed `V₀` (`V₀ < maxSum ws - S`). -/
theorem stars_and_bars_verify_budget_lower_bound
    (ws : List Nat) (S secBits G V0 : Nat)
    (hl : 0 < ws.length) (hpos : ∀ w ∈ ws, 0 < w) (hle : S ≤ maxSum ws)
    (hsec : 2 ^ secBits ≤ 2 ^ G * countValidSum ws S)
    (hcap : choose (V0 + ws.length - 1) (ws.length - 1) * 2 ^ G < 2 ^ secBits) :
    V0 < maxSum ws - S := by
  have hne : ws ≠ [] := by
    cases ws with
    | nil => simp at hl
    | cons _ _ => simp
  have hub := stars_and_bars_cardinality_bound ws S hne hpos hle
  match Nat.lt_or_ge V0 (maxSum ws - S) with
  | Or.inl hlt => exact hlt
  | Or.inr hVle =>
      have hmono : choose (maxSum ws - S + ws.length - 1) (ws.length - 1) ≤
                   choose (V0 + ws.length - 1) (ws.length - 1) := by
        rw [choose_eq_binom, choose_eq_binom]
        exact binom_mono_left (by omega)
      have hNle : countValidSum ws S ≤ choose (V0 + ws.length - 1) (ws.length - 1) :=
        Nat.le_trans hub hmono
      have hmul : 2 ^ G * countValidSum ws S ≤ choose (V0 + ws.length - 1) (ws.length - 1) * 2 ^ G := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right (2 ^ G) hNle
      omega

/-! ### Exact Concrete Impossibility Corollaries for 128-bit `196 B` (`ℓ = 12`) -/

private theorem sb_thresh_g20 :
    choose (4425 + 11) 11 * 2 ^ 20 < 2 ^ 128 ∧
    2 ^ 128 ≤ choose (4426 + 11) 11 * 2 ^ 20 := by decide +kernel

private theorem sb_thresh_g24 :
    choose (3438 + 11) 11 * 2 ^ 24 < 2 ^ 128 ∧
    2 ^ 128 ≤ choose (3439 + 11) 11 * 2 ^ 24 := by decide +kernel

private theorem sb_thresh_avilalabs_2060_g32 :
    choose (2060 + 11) 11 * 2 ^ 32 < 2 ^ 128 := by decide +kernel

/-- **Universal 128-bit `196 B` (`ℓ = 12`) Lower Bound at `G ≤ 2^20`**:
`C(4425 + 11, 11) * 2^20 < 2^128 ≤ C(4426 + 11, 11) * 2^20`, hence EVERY 12-chain 128-bit
fixed-sum `WOTS+C` scheme with grinding `G ≤ 2^20` requires at least `V ≥ V_SB = 4,426` chain hashes
(sharp threshold of the relaxed binomial lower bound, not claimed attained by finite radices). -/
theorem impossibility_128bit_l12_g20 :
    choose (4425 + 11) 11 * 2 ^ 20 < 2 ^ 128 ∧
    2 ^ 128 ≤ choose (4426 + 11) 11 * 2 ^ 20 ∧
    (∀ (ws : List Nat) (S : Nat),
      ws.length = 12 → (∀ w ∈ ws, 0 < w) → S ≤ maxSum ws →
      2 ^ 128 ≤ 2 ^ 20 * countValidSum ws S → 4426 ≤ maxSum ws - S) := by
  refine ⟨sb_thresh_g20.1, sb_thresh_g20.2, ?_⟩
  intro ws S hlen hpos hle hsec
  have hlt := stars_and_bars_verify_budget_lower_bound ws S 128 20 4425
    (by omega) hpos hle hsec (by rw [hlen]; exact sb_thresh_g20.1)
  omega

/-- **Universal 128-bit `196 B` (`ℓ = 12`) Lower Bound at `G ≤ 2^24`**:
`C(3438 + 11, 11) * 2^24 < 2^128 ≤ C(3439 + 11, 11) * 2^24`, hence EVERY 12-chain 128-bit
fixed-sum `WOTS+C` scheme with grinding `G ≤ 2^24` requires at least `V ≥ V_SB = 3,439` chain hashes
(sharp threshold of the relaxed binomial lower bound, not claimed attained by finite radices). -/
theorem impossibility_128bit_l12_g24 :
    choose (3438 + 11) 11 * 2 ^ 24 < 2 ^ 128 ∧
    2 ^ 128 ≤ choose (3439 + 11) 11 * 2 ^ 24 ∧
    (∀ (ws : List Nat) (S : Nat),
      ws.length = 12 → (∀ w ∈ ws, 0 < w) → S ≤ maxSum ws →
      2 ^ 128 ≤ 2 ^ 24 * countValidSum ws S → 3439 ≤ maxSum ws - S) := by
  refine ⟨sb_thresh_g24.1, sb_thresh_g24.2, ?_⟩
  intro ws S hlen hpos hle hsec
  have hlt := stars_and_bars_verify_budget_lower_bound ws S 128 24 3438
    (by omega) hpos hle hsec (by rw [hlen]; exact sb_thresh_g24.1)
  omega

/-- **Exact 128-bit `196 B` (`ℓ = 12`) Impossibility at AvilaLabs's Budget `V = 2,060` (`G ≤ 2^32`)**:
`C(2060 + 11, 11) * 2^32 < 2^128`, hence NO 12-chain 128-bit fixed-sum `WOTS+C` scheme
(for ANY mixed radices `ws` and ANY `b_z`) can achieve `V ≤ 2,060` with grinding `G ≤ 2^32`! -/
theorem impossibility_128bit_l12_avilalabs_2060_g32 :
    choose (2060 + 11) 11 * 2 ^ 32 < 2 ^ 128 ∧
    (∀ (ws : List Nat) (S : Nat),
      ws.length = 12 → (∀ w ∈ ws, 0 < w) → S ≤ maxSum ws →
      2 ^ 128 ≤ 2 ^ 32 * countValidSum ws S → 2060 < maxSum ws - S) := by
  refine ⟨sb_thresh_avilalabs_2060_g32, ?_⟩
  intro ws S hlen hpos hle hsec
  exact stars_and_bars_verify_budget_lower_bound ws S 128 32 2060
    (by omega) hpos hle hsec (by rw [hlen]; exact sb_thresh_avilalabs_2060_g32)

end BtcPQSigs.StarsAndBarsBound

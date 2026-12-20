import BtcPQSigs.WotsCAntichain

/-!
# Exact Generating-Function DP & Hybrid-Radix Dominance Certificates for `WOTS+C`

Formalizes the exact mixed-radix fixed-sum cardinality `N(ws, S) = |{d ∈ ∏ Fin(w_i) : ∑ d_i = S}|`:
1. Defines the explicit Cartesian enumerator `enumValid ws` and exact polynomial
   convolution `dpPoly ws`.
2. Proves UNIVERSALLY for ALL radix lists `ws : List Nat` and ALL `S : Nat`:
   - `sumList_dpPoly_eq_prodList`: `∑_s dpPoly ws [s] = ∏ w_i`
   - `dpCount_eq_countValidSum`: `dpCount ws S = (enumValid ws).countP (fun ds => sumList ds == S)`
   - `ieCountHybrid_eq_dpCount` & `ieCountHybrid_eq_countValidSum`: universal pure-kernel
     operator equivalence proving that the fast signed inclusion-exclusion count `ieCountHybrid`
     equals BOTH `dpCount` and the explicit Cartesian enumeration `countValidSum` for ALL
     `w1 ≥ 1, w2 ≥ 1, l1, l2, S`!
3. Certifies in Lean 4's pure kernel (`decide +kernel`, ZERO `native_decide`) all flagship
   128/64-, 160/80-, 192/96-, and 256/128-bit (classical / generic Grover quantum) `WOTS+C`
   records (`196 B`, `211 B`, `243 B`, `258 B`, `338 B`, `383 B`, `555 B`, `996 B`) under
   the exact uniform XOF verifier domain `2^(B + b_z) ≤ 2^G * N(w, S)` and all 8 strict
   hybrid-vs-uniform dominance theorems (including `-27.9%` verifier `OP_SHA256` savings at
   `402 B`, `G ≤ 2^8`, `-43.7%` at `227 B`, `G ≤ 2^12`, and the zero-pruning `466 B`,
   `G ≤ 2^8` theorem at `259` ops).
-/

namespace BtcPQSigs.WotsCExactDP

open BtcPQSigs.WotsCAntichain

/-! ### Explicit Cartesian Enumeration and Exact Polynomial Convolution -/

/-- Explicit enumeration of all valid mixed-radix digit vectors `d ∈ ∏ Fin(w_i)`. -/
def enumValid : List Nat → List (List Nat)
  | [] => [[]]
  | w :: ws =>
      let rest := enumValid ws
      (List.range w).flatMap fun d => rest.map (fun ds => d :: ds)

/-- Count of valid digit vectors in `enumValid ws` with exact sum `S`. -/
def countValidSum (ws : List Nat) (S : Nat) : Nat :=
  (enumValid ws).countP (fun ds => sumList ds == S)

/-- Window sum `∑_{d=0}^{w-1} (if d ≤ s then poly.getD (s - d) 0 else 0)`. -/
def windowSum (poly : List Nat) (w s : Nat) : Nat :=
  sumList ((List.range w).map fun d => if d ≤ s then poly.getD (s - d) 0 else 0)

/-- Single polynomial multiplication step by `1 + x + ... + x^(w-1)`. -/
def convolveStep (poly : List Nat) (w : Nat) : List Nat :=
  if w == 0 then []
  else (List.range (poly.length + w - 1)).map (windowSum poly w)

/-- Exact generating-function polynomial for mixed-radix list `ws`. -/
def dpPoly : List Nat → List Nat
  | [] => [1]
  | w :: ws => convolveStep (dpPoly ws) w

/-- Exact DP cardinality `N(ws, S)` at target sum `S`. -/
def dpCount (ws : List Nat) (S : Nat) : Nat :=
  (dpPoly ws).getD S 0

/-! ### Universal Specification Proofs -/

private theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (s : Nat) (defVal : α) :
    ((List.range n).map f).getD s defVal = if s < n then f s else defVal := by
  by_cases h : s < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

private theorem countP_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).countP p = l.countP (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, List.countP_cons, ih]

private theorem countP_append {α : Type} (l₁ l₂ : List α) (p : α → Bool) :
    (l₁ ++ l₂).countP p = l₁.countP p + l₂.countP p := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
      simp only [List.cons_append, List.countP_cons, ih]
      cases p a <;> simp <;> omega

private theorem countP_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = sumList (l.map fun x => (f x).countP p) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.flatMap_cons, countP_append, List.map_cons, sumList, ih]

private theorem dpPoly_getD_ge_length (ws : List Nat) (s : Nat) (h : (dpPoly ws).length ≤ s) :
    (dpPoly ws).getD s 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private theorem windowSum_zero_of_ge (poly : List Nat) (w s : Nat) (hw : 0 < w)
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
      · simp only [hle, ↓reduceIte]
        rw [hget, htail]
      · simp only [hle, ↓reduceIte]
        rw [htail]

/-- Helper: `windowSum` at `s` equals `(convolveStep poly w).getD s 0` for all `w > 0`. -/
private theorem convolveStep_getD (poly : List Nat) (w s : Nat) (hw : 0 < w) :
    (convolveStep poly w).getD s 0 = windowSum poly w s := by
  unfold convolveStep
  have hw0 : (w == 0) = false := by
    cases w with
    | zero => omega
    | succ _ => rfl
  simp only [hw0, Bool.false_eq_true, ↓reduceIte, getD_map_range]
  split
  · rfl
  · rename_i hnot
    exact (windowSum_zero_of_ge poly w s hw (by omega)).symm

/-- **Universal Exact Combinatorial Specification Theorem**:
For EVERY mixed-radix list `ws` and EVERY target sum `S`, `dpCount ws S` equals
the exact count of valid digit vectors `ds ∈ ∏ Fin(w_i)` satisfying `sumList ds = S`! -/
theorem dpCount_eq_countValidSum (ws : List Nat) :
    ∀ S : Nat, dpCount ws S = countValidSum ws S := by
  induction ws with
  | nil =>
      intro S
      cases S with
      | zero => rfl
      | succ k => rfl
  | cons w ws ih =>
      intro S
      unfold dpCount countValidSum enumValid
      simp only [dpPoly]
      cases w with
      | zero =>
          simp [convolveStep]
      | succ w' =>
          rw [convolveStep_getD (dpPoly ws) (w' + 1) S (Nat.succ_pos w')]
          rw [countP_flatMap]
          unfold windowSum
          congr 1
          apply List.map_congr_left
          intro d _
          rw [countP_map]
          by_cases hle : d ≤ S
          · simp only [hle, ↓reduceIte]
            have hpred : (fun ds => (sumList (d :: ds) == S)) = (fun ds => (sumList ds == S - d)) := by
              funext ds
              simp only [sumList]
              by_cases h : d + sumList ds = S
              · have h' : sumList ds = S - d := by omega
                rw [beq_iff_eq.mpr h, beq_iff_eq.mpr h']
              · have h' : sumList ds ≠ S - d := by omega
                rw [beq_false_of_ne h, beq_false_of_ne h']
            rw [hpred]
            exact ih (S - d)
          · simp only [hle, ↓reduceIte]
            have hzero : (fun ds => (sumList (d :: ds) == S)) = (fun _ => false) := by
              funext ds
              simp only [sumList]
              have hne : d + sumList ds ≠ S := by omega
              exact beq_false_of_ne hne
            rw [hzero]
            exact (congrFun List.countP_false (enumValid ws)).symm

/-- Total count of `enumValid ws` equals `prodList ws`. -/
theorem length_enumValid (ws : List Nat) : (enumValid ws).length = prodList ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [enumValid, prodList, List.length_flatMap, List.length_map, ih]
      clear ih
      suffices ∀ l : List Nat, (l.map (fun _ => prodList ws)).sum = l.length * prodList ws by
        rw [this, List.length_range]
      intro l
      induction l with
      | nil => simp
      | cons _ xs ih2 =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih2, Nat.succ_mul]
          omega

/-- Sum of `convolveStep poly w` equals `w * sumList poly` (universal generating-function identity). -/
private theorem sumList_add_zip (a b : List Nat) :
    sumList (List.zipWith (· + ·) a b) ≤ sumList a + sumList b := by
  induction a generalizing b with
  | nil => simp [sumList]
  | cons x xs ih =>
      cases b with
      | nil => simp [sumList]
      | cons y ys =>
          simp only [List.zipWith_cons_cons, sumList]
          have h := ih ys
          omega

private theorem sumList_map_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList (l.map fun x => f x + g x) = sumList (l.map f) + sumList (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, sumList, ih]
      omega

private theorem sumList_swap_range (n m : Nat) (f : Nat → Nat → Nat) :
    sumList ((List.range n).map fun i => sumList ((List.range m).map fun j => f i j)) =
    sumList ((List.range m).map fun j => sumList ((List.range n).map fun i => f i j)) := by
  induction n with
  | zero =>
      simp only [List.range_zero, List.map_nil, sumList]
      clear f
      induction m with
      | zero => rfl
      | succ k ih =>
          rw [List.range_succ, List.map_append, sumList_append, ← ih]
          rfl
  | succ k ih =>
      rw [List.range_succ, List.map_append, sumList_append]
      simp only [List.map_cons, List.map_nil, sumList, Nat.add_zero]
      rw [ih]
      rw [← sumList_map_add]
      congr 1
      apply List.map_congr_left
      intro j _
      rw [List.map_append, sumList_append]
      rfl

private theorem sumList_range_getD_eq (poly : List Nat) (m : Nat) (hm : poly.length ≤ m) :
    sumList ((List.range m).map fun i => poly.getD i 0) = sumList poly := by
  induction m generalizing poly with
  | zero =>
      cases poly with
      | nil => rfl
      | cons _ _ => simp at hm
  | succ k ih =>
      cases poly with
      | nil =>
          rw [List.range_succ, List.map_append, sumList_append]
          have h0 : sumList ((List.range k).map fun i => ([] : List Nat).getD i 0) = 0 :=
            ih [] (Nat.zero_le k)
          rw [h0]
          rfl
      | cons x xs =>
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, sumList]
          simp only [List.getD_cons_zero]
          have hshift : ((List.range k).map ((fun i => (x :: xs).getD i 0) ∘ Nat.succ)) =
                        ((List.range k).map fun i => xs.getD i 0) := by
            apply List.map_congr_left
            intro i _
            rfl
          rw [hshift, ih xs (by simp at hm; omega)]
          rfl

/-- **Universal Generating-Function Normalization Theorem**:
For EVERY radix list `ws`, `∑_s dpPoly ws [s] = ∏ w_i`. -/
theorem sumList_dpPoly_eq_prodList (ws : List Nat) :
    sumList (dpPoly ws) = prodList ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [dpPoly, prodList]
      cases w with
      | zero => simp [convolveStep, sumList]
      | succ w' =>
          unfold convolveStep
          have hw0 : (w' + 1 == 0) = false := rfl
          simp only [hw0, Bool.false_eq_true, ↓reduceIte]
          unfold windowSum
          rw [sumList_swap_range]
          have hinner : ∀ d ∈ List.range (w' + 1),
              sumList ((List.range ((dpPoly ws).length + (w' + 1) - 1)).map fun s =>
                if d ≤ s then (dpPoly ws).getD (s - d) 0 else 0) = sumList (dpPoly ws) := by
            intro d hd
            have hdw : d < w' + 1 := List.mem_range.mp hd
            let N := (dpPoly ws).length + (w' + 1) - 1
            have hN : d + (N - d) = N := by omega
            have hsplit : List.range N = List.range d ++ (List.range (N - d)).map (d + ·) := by
              conv => lhs; rw [← hN]
              exact List.range_add
            change sumList ((List.range N).map fun s =>
              if d ≤ s then (dpPoly ws).getD (s - d) 0 else 0) = sumList (dpPoly ws)
            rw [hsplit, List.map_append, sumList_append]
            have hleft : sumList ((List.range d).map fun s =>
                if d ≤ s then (dpPoly ws).getD (s - d) 0 else 0) = 0 := by
              suffices ∀ l : List Nat, (∀ s ∈ l, s < d) →
                  sumList (l.map fun s => if d ≤ s then (dpPoly ws).getD (s - d) 0 else 0) = 0 by
                exact this (List.range d) (fun s hs => List.mem_range.mp hs)
              intro l hl
              induction l with
              | nil => rfl
              | cons a as ihl =>
                  simp only [List.map_cons, sumList]
                  have ha : ¬(d ≤ a) := by have := hl a (List.Mem.head _); omega
                  simp only [ha, ↓reduceIte]
                  rw [ihl (fun x hx => hl x (List.Mem.tail _ hx))]
            rw [hleft, Nat.zero_add, List.map_map]
            have hright : ((List.range (N - d)).map ((fun s =>
                if d ≤ s then (dpPoly ws).getD (s - d) 0 else 0) ∘ (d + ·))) =
                ((List.range (N - d)).map fun x => (dpPoly ws).getD x 0) := by
              apply List.map_congr_left
              intro x _
              simp only [Function.comp_apply, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
            rw [hright]
            exact sumList_range_getD_eq (dpPoly ws) (N - d) (by omega)
          have hconst : ((List.range (w' + 1)).map fun d =>
              sumList ((List.range ((dpPoly ws).length + (w' + 1) - 1)).map fun s =>
                if d ≤ s then (dpPoly ws).getD (s - d) 0 else 0)) =
              ((List.range (w' + 1)).map fun _ => sumList (dpPoly ws)) :=
            List.map_congr_left hinner
          rw [hconst, ih]
          clear hconst hinner ih
          suffices ∀ n c, sumList ((List.range n).map fun _ => c) = n * c by exact this _ _
          intro n c
          induction n with
          | zero => simp [sumList]
          | succ k ihk =>
              rw [List.range_succ, List.map_append, sumList_append, ihk]
              simp only [List.map_cons, List.map_nil, sumList, Nat.add_zero, Nat.succ_mul]

/-! ### Fast `O(S)` Prefix-Sum Convolution for Pure-Kernel Certification (with Universal Proof!) -/

/-- Exact prefix sums `pref[0] = 0`, `pref[k+1] = pref[k] + a[k]`. -/
def prefixSumsArr (a : Array Nat) : Array Nat :=
  Id.run do
    let mut pref := Array.mkEmpty (a.size + 1)
    pref := pref.push 0
    let mut acc := 0
    for i in [:a.size] do
      acc := acc + a.getD i 0
      pref := pref.push acc
    return pref

/-- Exact `O(S)` sliding-window convolution truncated at `maxS + 1`, using exact `Nat` prefix sums. -/
def convolveTrunc (poly : Array Nat) (w maxS : Nat) : Array Nat :=
  let pref := prefixSumsArr poly
  let newLen := min (poly.size + w - 1) (maxS + 1)
  Id.run do
    let mut out := Array.mkEmpty newLen
    for s in [:newLen] do
      let hiIdx := min (s + 1) poly.size
      let loIdx := if s + 1 ≥ w then min (s + 1 - w) poly.size else 0
      out := out.push (pref.getD hiIdx 0 - pref.getD loIdx 0)
    return out

/-- Pure structurally recursive `O(S)` sliding-window step (zero `forIn`, blazing fast in `decide +kernel`!). -/
def buildPrefixRev : List Nat → Nat → List Nat → List Nat
  | [], _, acc => acc
  | x :: xs, running, acc =>
      let r' := running + x
      buildPrefixRev xs r' (r' :: acc)

def convolveTruncLoop (pref : Array Nat) (polySize w : Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, out => out
  | rem + 1, s, out =>
      let hiIdx := min (s + 1) polySize
      let loIdx := if s + 1 ≥ w then min (s + 1 - w) polySize else 0
      let v := pref.getD hiIdx 0 - pref.getD loIdx 0
      convolveTruncLoop pref polySize w rem (s + 1) (out.push v)

def convolveStepFast (poly : List Nat) (w maxS : Nat) : List Nat :=
  if w == 0 then []
  else
    let prefList := (buildPrefixRev poly 0 [0]).reverse
    let prefArr := prefList.toArray
    let newLen := min (poly.length + w - 1) (maxS + 1)
    (convolveTruncLoop prefArr poly.length w newLen 0 (Array.mkEmpty newLen)).toList

def dpPolyFast (ws : List Nat) (maxS : Nat) : List Nat :=
  ws.foldr (fun w poly => convolveStepFast poly w maxS) [1]

/-- Fast `O(|ws| * S)` exact DP count for mixed-radix `(w1^l1, w2^l2)` at sum `S`. -/
def dpCountHybrid (w1 l1 w2 l2 S : Nat) : Nat :=
  let ws := List.replicate l1 w1 ++ List.replicate l2 w2
  (dpPolyFast ws S).getD S 0

/-- Exact binomial coefficient `C(n, k)` computed by Pascal recurrence without overflow. -/
def chooseLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, n, i, acc => chooseLoop rem n (i + 1) (acc * (n - i) / (i + 1))

def choose (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k' := min k (n - k)
    chooseLoop k' n 0 1

/-- Exact inclusion-exclusion signed sum for hybrid-radix `N((w1^l1, w2^l2), S)`:
    `∑_{j1=0}^{min(l1, S/w1)} ∑_{j2=0}^{min(l2, (S - j1*w1)/w2)} (-1)^(j1+j2) C(l1,j1) C(l2,j2) C(S - j1*w1 - j2*w2 + l1 + l2 - 1, l1 + l2 - 1)`.
    Reduces in `< 5 ms` in Lean 4's pure kernel even for `w1 = 1024, S = 8733`! -/
def ieInner (w1 l1 w2 l2 S j1 : Nat) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | rem + 1, j2, acc =>
      let remS := S - j1 * w1 - j2 * w2
      let term : Int := (choose l1 j1 * choose l2 j2 * choose (remS + l1 + l2 - 1) (l1 + l2 - 1) : Nat)
      let acc' := if (j1 + j2) % 2 == 0 then acc + term else acc - term
      ieInner w1 l1 w2 l2 S j1 rem (j2 + 1) acc'

def ieOuter (w1 l1 w2 l2 S : Nat) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | rem + 1, j1, acc =>
      let remS1 := S - j1 * w1
      let j2Max := min l2 (if w2 == 0 then 0 else remS1 / w2)
      let acc' := ieInner w1 l1 w2 l2 S j1 (j2Max + 1) 0 acc
      ieOuter w1 l1 w2 l2 S rem (j1 + 1) acc'

def ieCountHybrid (w1 l1 w2 l2 S : Nat) : Nat :=
  if l1 + l2 == 0 then if S == 0 then 1 else 0
  else
    let j1Max := min l1 (if w1 == 0 then 0 else S / w1)
    (ieOuter w1 l1 w2 l2 S (j1Max + 1) 0 0).toNat

/-! ### Universal Equivalence `ieCountHybrid = dpCount = countValidSum` (Pure-Kernel Operator Proof) -/

/-- Local Pascal binomial coefficient for the pure-kernel inclusion-exclusion proof. -/
private def pBinom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => pBinom n k + pBinom n (k + 1)

private theorem pBinom_zero_right (n : Nat) : pBinom n 0 = 1 := by
  cases n <;> rfl

private theorem pBinom_gt_zero : ∀ {n k : Nat}, n < k → pBinom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      simp only [pBinom]
      rw [pBinom_gt_zero (by omega), pBinom_gt_zero (by omega)]

private theorem pBinom_self : ∀ n : Nat, pBinom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [pBinom, pBinom_self n, pBinom_gt_zero (Nat.lt_succ_self n)]

private theorem pBinom_absorption : ∀ (n k : Nat), (k + 1) * pBinom n (k + 1) = (n - k) * pBinom n k
  | 0, _ => by simp [pBinom]
  | n + 1, 0 => by
      induction n with
      | zero => rfl
      | succ m ih =>
          simp only [pBinom, pBinom_zero_right] at ih ⊢
          omega
  | n + 1, k + 1 => by
      simp only [pBinom]
      have h1 := pBinom_absorption n k
      have h2 := pBinom_absorption n (k + 1)
      by_cases hkn : k < n
      · have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        have hmul : (k + 2) * (pBinom n (k + 1) + pBinom n (k + 2)) =
            ((k + 1) * pBinom n (k + 1) + pBinom n (k + 1)) + (k + 2) * pBinom n (k + 2) := by
          rw [Nat.mul_add]
          have : (k + 2) * pBinom n (k + 1) = (k + 1) * pBinom n (k + 1) + pBinom n (k + 1) := by
            rw [Nat.succ_mul]
          omega
        rw [hmul, h1, h2]
        have hdist : (n - k) * (pBinom n k + pBinom n (k + 1)) =
            (n - k) * pBinom n k + (n - k) * pBinom n (k + 1) := Nat.mul_add _ _ _
        have hstep : (n - k) * pBinom n (k + 1) =
            (n - (k + 1)) * pBinom n (k + 1) + pBinom n (k + 1) := by
          rw [hsub2, Nat.succ_mul]
        omega
      · have hgt1 : n < k + 1 := by omega
        have hgt2 : n < k + 2 := by omega
        rw [pBinom_gt_zero hgt1, pBinom_gt_zero hgt2]
        have hsub : n + 1 - (k + 1) = 0 := by omega
        rw [hsub]
        simp

private theorem pBinom_symm : ∀ (n k : Nat), k ≤ n → pBinom n (n - k) = pBinom n k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by simp [pBinom_self, pBinom_zero_right]
  | n + 1, k + 1, h => by
      by_cases hkn : k + 1 = n + 1
      · have hk_eq : k = n := by omega
        subst hk_eq
        simp [pBinom_self, pBinom_zero_right]
      · have hlt : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub]
        simp only [pBinom]
        have ih1 := pBinom_symm n (k + 1) hlt
        have ih2 := pBinom_symm n k (by omega)
        rw [hsub2] at ih2
        rw [ih1, ih2, Nat.add_comm]

private theorem chooseLoop_eq_pBinom : ∀ (rem n i : Nat), i + rem ≤ n →
    chooseLoop rem n i (pBinom n i) = pBinom n (i + rem)
  | 0, _, _, _ => rfl
  | rem + 1, n, i, hle => by
      simp only [chooseLoop]
      have habs : (i + 1) * pBinom n (i + 1) = (n - i) * pBinom n i := pBinom_absorption n i
      have hmul : pBinom n i * (n - i) = pBinom n (i + 1) * (i + 1) := by
        rw [Nat.mul_comm (pBinom n i), ← habs, Nat.mul_comm]
      rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos i)]
      have ih := chooseLoop_eq_pBinom rem n (i + 1) (by omega)
      have hidx : i + 1 + rem = i + (rem + 1) := by omega
      rw [hidx] at ih
      exact ih

private theorem choose_eq_pBinom (n k : Nat) : choose n k = pBinom n k := by
  unfold choose
  split
  · rename_i hgt
    exact (pBinom_gt_zero (by omega)).symm
  · rename_i hnot
    have hle : k ≤ n := by omega
    have hloop := chooseLoop_eq_pBinom (min k (n - k)) n 0 (by omega)
    rw [pBinom_zero_right] at hloop
    simp only [Nat.zero_add] at hloop
    rw [hloop]
    by_cases hmin : k ≤ n - k
    · rw [Nat.min_eq_left hmin]
    · rw [Nat.min_eq_right (by omega)]
      exact pBinom_symm n k hle

/-- Finite signed integer sum `∑_{i=0}^{n-1} f i`. -/
private def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

private theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumInt]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumInt, ih]

private theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumInt, ih]
      omega

private theorem sumInt_neg (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => -f i) = -sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [sumInt, ih]
      omega

private theorem sumInt_mul_left (c : Int) (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
      simp only [sumInt, ih, Int.mul_add]

private theorem sumInt_succ_first (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
      change sumInt (k + 1) f + f (k + 1) = f 0 + (sumInt k (fun i => f (i + 1)) + f (k + 1))
      rw [ih]
      omega

private theorem sumInt_natCast (n : Nat) (f : Nat → Nat) :
    sumInt n (fun i => (f i : Int)) = (sumList ((List.range n).map f) : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.map_append, sumList_append]
      simp only [sumInt, List.map_cons, List.map_nil, sumList, Nat.add_zero, ih]
      omega

private theorem sumInt_trunc (m n : Nat) (hmn : m ≤ n) (f : Nat → Int)
    (hzero : ∀ i, m ≤ i → i < n → f i = 0) :
    sumInt n f = sumInt m f := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
      simp only [sumInt]
      have hk : f k = 0 := hzero k hmk (Nat.lt_succ_self k)
      rw [hk, Int.add_zero]
      exact ih (fun i hi1 hi2 => hzero i hi1 (Nat.lt_succ_of_lt hi2))

/-- Alternating sign `(-1)^j : Int`. -/
private def signInt (j : Nat) : Int := if j % 2 == 0 then 1 else -1

private theorem signInt_succ (j : Nat) : signInt (j + 1) = -signInt j := by
  unfold signInt
  by_cases hj : j % 2 = 0
  · have h1 : (j + 1) % 2 = 1 := by omega
    simp [hj, h1]
  · have hj1 : j % 2 = 1 := by omega
    have h0 : (j + 1) % 2 = 0 := by omega
    simp [hj1, h0]

private theorem signInt_add (j1 j2 : Nat) : signInt j1 * signInt j2 = signInt (j1 + j2) := by
  unfold signInt
  by_cases h1 : j1 % 2 = 0 <;> by_cases h2 : j2 % 2 = 0
  · have h3 : (j1 + j2) % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (j1 + j2) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (j1 + j2) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (j1 + j2) % 2 = 0 := by omega
    simp [h1, h2, h3]

/-- Prefix-sum operator `(Pf)(s) = ∑_{k=0}^{s} f k`. -/
private def prefixSum (f : Nat → Int) (s : Nat) : Int := sumInt (s + 1) f

/-- Inclusion-exclusion difference operator `(Δ_w f)(s) = f s - [w ≤ s] f (s - w)`. -/
private def diffOp (w : Nat) (f : Nat → Int) (s : Nat) : Int :=
  f s - if w ≤ s then f (s - w) else 0

/-- Sliding-window sum operator `(W_w f)(s) = ∑_{d=0}^{w-1} [d ≤ s] f (s - d)`. -/
private def windowInt (w : Nat) (f : Nat → Int) (s : Nat) : Int :=
  sumInt w (fun d => if d ≤ s then f (s - d) else 0)

/-- `n`-fold iteration of a sequence operator. -/
private def iterOp (op : (Nat → Int) → (Nat → Int)) : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | n + 1, f => op (iterOp op n f)

/-- Unit impulse `δ_0`. -/
private def delta0 (s : Nat) : Int := if s == 0 then 1 else 0

/-- Key telescoping identity: for `w ≥ 1`, sliding window `windowInt w f` equals `prefixSum (diffOp w f)`. -/
private theorem windowInt_eq_prefixSum_diffOp (w : Nat) (hw : 1 ≤ w) (f : Nat → Int) :
    ∀ s : Nat, windowInt w f s = prefixSum (diffOp w f) s := by
  intro s
  induction s with
  | zero =>
      unfold windowInt prefixSum diffOp
      have hw1 : w = (w - 1) + 1 := by omega
      rw [hw1, sumInt_succ_first]
      have htail : sumInt (w - 1) (fun i => if i + 1 ≤ 0 then f (0 - (i + 1)) else 0) = 0 := by
        rw [sumInt_congr (w - 1) _ (fun _ => 0) (fun i _ => by simp)]
        exact sumInt_zero _
      have hw0 : ¬(w - 1 + 1 ≤ 0) := by omega
      rw [htail]
      simp [sumInt, hw0]
  | succ k ih =>
      unfold prefixSum at ih ⊢
      change windowInt w f (k + 1) = sumInt (k + 1) (diffOp w f) + diffOp w f (k + 1)
      rw [← ih]
      unfold windowInt diffOp
      have hw1 : w = (w - 1) + 1 := by omega
      conv => lhs; rw [hw1, sumInt_succ_first]
      conv => rhs; rw [hw1]; simp only [sumInt]
      have hshift :
          sumInt (w - 1) (fun d => if d + 1 ≤ k + 1 then f (k + 1 - (d + 1)) else 0) =
          sumInt (w - 1) (fun d => if d ≤ k then f (k - d) else 0) := by
        apply sumInt_congr
        intro d _
        by_cases hdk : d ≤ k
        · have h1 : d + 1 ≤ k + 1 := by omega
          have h2 : k + 1 - (d + 1) = k - d := by omega
          simp [hdk, h1, h2]
        · have h1 : ¬(d + 1 ≤ k + 1) := by omega
          simp [hdk, h1]
      rw [hshift]
      by_cases hwk : w ≤ k + 1
      · have hwk' : w - 1 ≤ k := by omega
        have hsub : k - (w - 1) = k + 1 - w := by omega
        have hwk1 : w - 1 + 1 ≤ k + 1 := by omega
        have hsub1 : k + 1 - (w - 1 + 1) = k + 1 - w := by omega
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hwk', hwk1, hsub, hsub1]
        omega
      · have hwk' : ¬(w - 1 ≤ k) := by omega
        have hwk1 : ¬(w - 1 + 1 ≤ k + 1) := by omega
        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hwk', hwk1]
        omega

/-- `prefixSum` and `diffOp w` commute pointwise on all sequences `f : Nat → Int`. -/
private theorem prefixSum_diffOp_comm (w : Nat) (f : Nat → Int) :
    ∀ s : Nat, prefixSum (diffOp w f) s = diffOp w (prefixSum f) s := by
  intro s
  induction s with
  | zero =>
      unfold prefixSum diffOp
      simp [sumInt]
  | succ k ih =>
      unfold prefixSum at ih ⊢
      change sumInt (k + 1) (diffOp w f) + diffOp w f (k + 1) =
             diffOp w (fun s => sumInt (s + 1) f) (k + 1)
      rw [ih]
      unfold diffOp
      by_cases hle : w ≤ k + 1
      · by_cases hlt : w ≤ k
        · have hstep : k + 1 - w = (k - w) + 1 := by omega
          simp only [hle, hlt, ↓reduceIte, hstep]
          change sumInt (k + 1) f - sumInt (k - w + 1) f + (f (k + 1) - f (k - w + 1)) =
                 (sumInt (k + 1) f + f (k + 1)) - (sumInt (k - w + 1) f + f (k - w + 1))
          omega
        · have heq : k + 1 - w = 0 := by omega
          simp only [hle, hlt, ↓reduceIte, heq]
          change sumInt (k + 1) f - 0 + (f (k + 1) - f 0) =
                 (sumInt (k + 1) f + f (k + 1)) - (0 + f 0)
          omega
      · have hlt : ¬(w ≤ k) := by omega
        simp only [hle, hlt, ↓reduceIte]
        change sumInt (k + 1) f - 0 + (f (k + 1) - 0) = (sumInt (k + 1) f + f (k + 1)) - 0
        omega

private theorem prefixSum_diffOp_comm_fun (w : Nat) (f : Nat → Int) :
    prefixSum (diffOp w f) = diffOp w (prefixSum f) :=
  funext (prefixSum_diffOp_comm w f)

private theorem iterOp_add (op : (Nat → Int) → (Nat → Int)) (m n : Nat) (f : Nat → Int) :
    iterOp op m (iterOp op n f) = iterOp op (m + n) f := by
  induction m with
  | zero => simp [iterOp]
  | succ k ih =>
      have h : k + 1 + n = (k + n) + 1 := by omega
      rw [h]
      simp only [iterOp, ih]

private theorem prefixSum_iterOp_diffOp_comm (w l : Nat) (f : Nat → Int) :
    prefixSum (iterOp (diffOp w) l f) = iterOp (diffOp w) l (prefixSum f) := by
  induction l with
  | zero => rfl
  | succ k ih =>
      simp only [iterOp]
      rw [prefixSum_diffOp_comm_fun, ih]

private theorem iterOp_prefixSum_iterOp_diffOp_comm (m w l : Nat) (f : Nat → Int) :
    iterOp prefixSum m (iterOp (diffOp w) l f) = iterOp (diffOp w) l (iterOp prefixSum m f) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      simp only [iterOp]
      rw [ih, prefixSum_iterOp_diffOp_comm]

/-- Single `dpCount` step in `Int`: `dpCount (w :: ws) = prefixSum (diffOp w (dpCount ws))`. -/
private theorem dpCount_cons_int (w : Nat) (hw : 1 ≤ w) (ws : List Nat) :
    (fun s => (dpCount (w :: ws) s : Int)) = prefixSum (diffOp w (fun s => (dpCount ws s : Int))) := by
  funext s
  unfold dpCount
  simp only [dpPoly]
  rw [convolveStep_getD (dpPoly ws) w s (by omega)]
  unfold windowSum
  rw [← sumInt_natCast]
  have hconv :
      sumInt w (fun d => ((if d ≤ s then (dpPoly ws).getD (s - d) 0 else 0 : Nat) : Int)) =
      windowInt w (fun k => ((dpPoly ws).getD k 0 : Int)) s := by
    unfold windowInt
    apply sumInt_congr
    intro d _
    split <;> rfl
  rw [hconv]
  exact windowInt_eq_prefixSum_diffOp w hw (fun k => ((dpPoly ws).getD k 0 : Int)) s

/-- `l` repeated radices `w` apply `iterOp (diffOp w) l ∘ iterOp prefixSum l`. -/
private theorem dpCount_replicate_append_int (w : Nat) (hw : 1 ≤ w) (l : Nat) (ws : List Nat) :
    (fun s => (dpCount (List.replicate l w ++ ws) s : Int)) =
    iterOp (diffOp w) l (iterOp prefixSum l (fun s => (dpCount ws s : Int))) := by
  induction l with
  | zero => rfl
  | succ k ih =>
      have hrep : List.replicate (k + 1) w ++ ws = w :: (List.replicate k w ++ ws) := rfl
      rw [hrep, dpCount_cons_int w hw (List.replicate k w ++ ws), ih]
      rw [prefixSum_diffOp_comm_fun, prefixSum_iterOp_diffOp_comm]
      rfl

/-- Iterating `prefixSum` `k + 1` times on `delta0` yields the stars-and-bars binomial `pBinom (s + k) k`. -/
private theorem iterOp_prefixSum_delta0 :
    ∀ (k s : Nat), iterOp prefixSum (k + 1) delta0 s = (pBinom (s + k) k : Int)
  | 0, s => by
      simp only [iterOp, prefixSum, Nat.add_zero, pBinom_zero_right]
      induction s with
      | zero => rfl
      | succ m ih =>
          change sumInt (m + 1) delta0 + delta0 (m + 1) = (1 : Int)
          rw [ih]
          rfl
  | k + 1, s => by
      change sumInt (s + 1) (iterOp prefixSum (k + 1) delta0) = (pBinom (s + (k + 1)) (k + 1) : Int)
      have hcongr :
          sumInt (s + 1) (iterOp prefixSum (k + 1) delta0) =
          sumInt (s + 1) (fun j => (pBinom (j + k) k : Int)) :=
        sumInt_congr (s + 1) _ _ (fun j _ => iterOp_prefixSum_delta0 k j)
      rw [hcongr]
      clear hcongr
      induction s with
      | zero =>
          simp [sumInt, pBinom_self]
      | succ m ih =>
          change sumInt (m + 1) (fun j => (pBinom (j + k) k : Int)) + (pBinom (m + 1 + k) k : Int) =
                 (pBinom (m + 1 + (k + 1)) (k + 1) : Int)
          rw [ih]
          have h1 : m + 1 + (k + 1) = (m + k + 1) + 1 := by omega
          have h2 : m + (k + 1) = m + k + 1 := by omega
          have h3 : m + 1 + k = m + k + 1 := by omega
          rw [h1, h2, h3]
          simp only [pBinom]
          omega

/-- Explicit alternating binomial expansion of `iterOp (diffOp w) l f`. -/
private theorem iterOp_diffOp_expand (w : Nat) :
    ∀ (l : Nat) (f : Nat → Int) (s : Nat),
      iterOp (diffOp w) l f s =
      sumInt (l + 1) (fun j =>
        if j * w ≤ s then signInt j * (pBinom l j : Int) * f (s - j * w) else 0)
  | 0, f, s => by
      simp [iterOp, sumInt, signInt, pBinom_zero_right]
  | l + 1, f, s => by
      simp only [iterOp, diffOp]
      rw [iterOp_diffOp_expand w l f s]
      have h1 :
          sumInt (l + 1) (fun j =>
            if j * w ≤ s then signInt j * (pBinom l j : Int) * f (s - j * w) else 0) =
          sumInt (l + 2) (fun j =>
            if j * w ≤ s then signInt j * (pBinom l j : Int) * f (s - j * w) else 0) := by
        simp only [sumInt]
        have hz : pBinom l (l + 1) = 0 := pBinom_gt_zero (Nat.lt_succ_self l)
        by_cases hle : (l + 1) * w ≤ s <;> simp [hle, hz]
      have h2 :
          -(if w ≤ s then iterOp (diffOp w) l f (s - w) else 0) =
          sumInt (l + 2) (fun j =>
            if j == 0 then 0
            else if j * w ≤ s then signInt j * (pBinom l (j - 1) : Int) * f (s - j * w) else 0) := by
        rw [sumInt_succ_first]
        simp only [beq_self_eq_true, ↓reduceIte, Int.zero_add]
        by_cases hws : w ≤ s
        · simp only [hws, ↓reduceIte]
          rw [iterOp_diffOp_expand w l f (s - w), ← sumInt_neg]
          apply sumInt_congr
          intro j _
          have hne0 : (j + 1 == 0) = false := rfl
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          by_cases hjw : j * w ≤ s - w
          · have hjw' : (j + 1) * w ≤ s := by
              rw [Nat.succ_mul]
              omega
            have hsub : s - w - j * w = s - (j + 1) * w := by
              rw [Nat.succ_mul]
              omega
            simp only [hjw, hjw', ↓reduceIte, hsub, signInt_succ]
            rw [Int.neg_mul, Int.neg_mul]
          · have hjw' : ¬((j + 1) * w ≤ s) := by
              rw [Nat.succ_mul]
              omega
            simp [hjw, hjw']
        · simp only [hws, ↓reduceIte, Int.neg_zero]
          symm
          rw [sumInt_congr (l + 1) _ (fun _ => 0)]
          · exact sumInt_zero _
          · intro j _
            have hne0 : (j + 1 == 0) = false := rfl
            have hnot : ¬((j + 1) * w ≤ s) := by
              rw [Nat.succ_mul]
              omega
            simp [hne0, hnot]
      have hsub_eq :
          sumInt (l + 1) (fun j =>
            if j * w ≤ s then signInt j * (pBinom l j : Int) * f (s - j * w) else 0) -
          (if w ≤ s then iterOp (diffOp w) l f (s - w) else 0) =
          sumInt (l + 1) (fun j =>
            if j * w ≤ s then signInt j * (pBinom l j : Int) * f (s - j * w) else 0) +
          -(if w ≤ s then iterOp (diffOp w) l f (s - w) else 0) := by omega
      rw [hsub_eq, h1, h2, ← sumInt_add]
      apply sumInt_congr
      intro j _
      cases j with
      | zero =>
          simp [pBinom_zero_right]
      | succ i =>
          have hne0 : (i + 1 == 0) = false := rfl
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          by_cases hle : (i + 1) * w ≤ s
          · simp only [hle, ↓reduceIte, pBinom]
            rw [Int.natCast_add, Int.mul_add, Int.add_mul]
            omega
          · simp [hle]

/-- Exact sum characterization of `ieInner`. -/
private theorem ieInner_eq_sumInt (w1 l1 w2 l2 S j1 : Nat) :
    ∀ (rem j2 : Nat) (acc : Int),
      ieInner w1 l1 w2 l2 S j1 rem j2 acc =
      acc + sumInt rem (fun k =>
        let j := j2 + k
        signInt (j1 + j) *
          ((pBinom l1 j1 * pBinom l2 j * pBinom (S - j1 * w1 - j * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Nat) : Int))
  | 0, _, acc => by simp [ieInner, sumInt]
  | rem + 1, j2, acc => by
      simp only [ieInner]
      rw [ieInner_eq_sumInt w1 l1 w2 l2 S j1 rem (j2 + 1)]
      rw [sumInt_succ_first]
      simp only [Nat.add_zero]
      have hterm :
          (if (j1 + j2) % 2 == 0 then
            acc + ((choose l1 j1 * choose l2 j2 * choose (S - j1 * w1 - j2 * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Nat) : Int)
          else
            acc - ((choose l1 j1 * choose l2 j2 * choose (S - j1 * w1 - j2 * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Nat) : Int)) =
          acc + signInt (j1 + j2) *
            ((pBinom l1 j1 * pBinom l2 j2 * pBinom (S - j1 * w1 - j2 * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Nat) : Int) := by
        rw [choose_eq_pBinom, choose_eq_pBinom, choose_eq_pBinom]
        unfold signInt
        by_cases hpar : (j1 + j2) % 2 == 0
        · simp [hpar]
        · simp [hpar]
          omega
      have hshift :
          sumInt rem (fun k =>
            signInt (j1 + (j2 + 1 + k)) *
              ((pBinom l1 j1 * pBinom l2 (j2 + 1 + k) *
                pBinom (S - j1 * w1 - (j2 + 1 + k) * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Nat) : Int)) =
          sumInt rem (fun k =>
            signInt (j1 + (j2 + (k + 1))) *
              ((pBinom l1 j1 * pBinom l2 (j2 + (k + 1)) *
                pBinom (S - j1 * w1 - (j2 + (k + 1)) * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Nat) : Int)) := by
        apply sumInt_congr
        intro k _
        have hidx : j2 + 1 + k = j2 + (k + 1) := by omega
        rw [hidx]
      rw [hterm, hshift]
      omega

/-- Exact sum characterization of `ieOuter`. -/
private theorem ieOuter_eq_sumInt (w1 l1 w2 l2 S : Nat) (hw2 : 1 ≤ w2) :
    ∀ (rem j1 : Nat) (acc : Int),
      ieOuter w1 l1 w2 l2 S rem j1 acc =
      acc + sumInt rem (fun k =>
        let j := j1 + k
        sumInt (min l2 ((S - j * w1) / w2) + 1) (fun j2 =>
          signInt (j + j2) *
            ((pBinom l1 j * pBinom l2 j2 * pBinom (S - j * w1 - j2 * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Nat) : Int)))
  | 0, _, acc => by simp [ieOuter, sumInt]
  | rem + 1, j1, acc => by
      simp only [ieOuter]
      have hw20 : (w2 == 0) = false := by
        cases w2 with
        | zero => omega
        | succ _ => rfl
      simp only [hw20, Bool.false_eq_true, ↓reduceIte]
      rw [ieInner_eq_sumInt]
      rw [ieOuter_eq_sumInt w1 l1 w2 l2 S hw2 rem (j1 + 1)]
      conv => rhs; rw [sumInt_succ_first]
      simp only [Nat.add_zero, Nat.zero_add]
      have hshift :
          sumInt rem (fun k =>
            sumInt (min l2 ((S - (j1 + 1 + k) * w1) / w2) + 1) (fun j2 =>
              signInt (j1 + 1 + k + j2) *
                ((pBinom l1 (j1 + 1 + k) * pBinom l2 j2 *
                  pBinom (S - (j1 + 1 + k) * w1 - j2 * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Nat) : Int))) =
          sumInt rem (fun k =>
            sumInt (min l2 ((S - (j1 + (k + 1)) * w1) / w2) + 1) (fun j2 =>
              signInt (j1 + (k + 1) + j2) *
                ((pBinom l1 (j1 + (k + 1)) * pBinom l2 j2 *
                  pBinom (S - (j1 + (k + 1)) * w1 - j2 * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Nat) : Int))) := by
        apply sumInt_congr
        intro k _
        have hidx : j1 + 1 + k = j1 + (k + 1) := by omega
        rw [hidx]
      rw [hshift]
      omega

/-- Exact `Int`-level equivalence between `ieOuter` and `dpCount` for all positive `w1, w2` and `l1 + l2 > 0`. -/
private theorem ieOuter_eq_dpCount_int (w1 l1 w2 l2 S : Nat)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hl : 0 < l1 + l2) :
    ieOuter w1 l1 w2 l2 S (min l1 (S / w1) + 1) 0 0 =
    (dpCount (List.replicate l1 w1 ++ List.replicate l2 w2) S : Int) := by
  have hdp_nil : (fun s => (dpCount [] s : Int)) = delta0 := by
    funext s
    cases s <;> rfl
  have hdp_full :
      (fun s => (dpCount (List.replicate l1 w1 ++ List.replicate l2 w2) s : Int)) =
      iterOp (diffOp w1) l1 (iterOp (diffOp w2) l2 (iterOp prefixSum (l1 + l2) delta0)) := by
    rw [dpCount_replicate_append_int w1 hw1 l1 (List.replicate l2 w2)]
    have h2 := dpCount_replicate_append_int w2 hw2 l2 []
    simp only [List.append_nil, hdp_nil] at h2
    rw [h2, iterOp_prefixSum_iterOp_diffOp_comm, iterOp_add]
  have hdp_S := congrFun hdp_full S
  rw [hdp_S, iterOp_diffOp_expand w1 l1 _ S]
  rw [ieOuter_eq_sumInt w1 l1 w2 l2 S hw2 (min l1 (S / w1) + 1) 0 0, Int.zero_add]
  symm
  rw [sumInt_trunc (min l1 (S / w1) + 1) (l1 + 1) (by omega)]
  · apply sumInt_congr
    intro j1 hj1
    have hj1_le : j1 ≤ S / w1 := by omega
    have hj1_mul : j1 * w1 ≤ S := by
      have hmul := Nat.mul_le_mul_right w1 hj1_le
      have hdiv := Nat.div_mul_le_self S w1
      exact Nat.le_trans hmul hdiv
    simp only [hj1_mul, ↓reduceIte, Nat.zero_add]
    rw [iterOp_diffOp_expand w2 l2 _ (S - j1 * w1), ← sumInt_mul_left]
    rw [sumInt_trunc (min l2 ((S - j1 * w1) / w2) + 1) (l2 + 1) (by omega)]
    · apply sumInt_congr
      intro j2 hj2
      have hj2_le : j2 ≤ (S - j1 * w1) / w2 := by omega
      have hj2_mul : j2 * w2 ≤ S - j1 * w1 := by
        have hmul := Nat.mul_le_mul_right w2 hj2_le
        have hdiv := Nat.div_mul_le_self (S - j1 * w1) w2
        exact Nat.le_trans hmul hdiv
      simp only [hj2_mul, ↓reduceIte]
      have hl_eq : l1 + l2 = (l1 + l2 - 1) + 1 := by omega
      conv => lhs; rw [hl_eq, iterOp_prefixSum_delta0 (l1 + l2 - 1) (S - j1 * w1 - j2 * w2)]
      have harg : S - j1 * w1 - j2 * w2 + (l1 + l2 - 1) =
                  S - j1 * w1 - j2 * w2 + l1 + l2 - 1 := by omega
      rw [harg]
      simp only [Int.natCast_mul]
      have hreassoc :
          signInt j1 * (pBinom l1 j1 : Int) *
            (signInt j2 * (pBinom l2 j2 : Int) *
              (pBinom (S - j1 * w1 - j2 * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Int)) =
          (signInt j1 * signInt j2) *
            ((pBinom l1 j1 : Int) * (pBinom l2 j2 : Int) *
              (pBinom (S - j1 * w1 - j2 * w2 + l1 + l2 - 1) (l1 + l2 - 1) : Int)) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
        congr 2
        rw [Int.mul_assoc (signInt j1), Int.mul_comm (pBinom l1 j1 : Int) (signInt j2), ← Int.mul_assoc]
      rw [hreassoc, signInt_add]
    · intro j2 hj2_ge _
      have hj2_gt : (S - j1 * w1) / w2 < j2 := by omega
      have hnot : ¬(j2 * w2 ≤ S - j1 * w1) := by
        intro hle
        have hle_div : j2 ≤ (S - j1 * w1) / w2 := (Nat.le_div_iff_mul_le (by omega)).mpr hle
        omega
      simp [hnot]
  · intro j1 hj1_ge _
    have hj1_gt : S / w1 < j1 := by omega
    have hnot : ¬(j1 * w1 ≤ S) := by
      intro hle
      have hle_div : j1 ≤ S / w1 := (Nat.le_div_iff_mul_le (by omega)).mpr hle
      omega
    simp [hnot]

/-- **Universal Exact Inclusion-Exclusion Equivalence Theorem**:
For ALL positive mixed radices `w1 ≥ 1, w2 ≥ 1`, ALL chain counts `l1, l2 : Nat`, and ALL
target sums `S : Nat`, the fast inclusion-exclusion formula `ieCountHybrid w1 l1 w2 l2 S`
equals the universally-verified generating-function DP count
`dpCount (List.replicate l1 w1 ++ List.replicate l2 w2) S`! -/
theorem ieCountHybrid_eq_dpCount (w1 l1 w2 l2 S : Nat) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) :
    ieCountHybrid w1 l1 w2 l2 S = dpCount (List.replicate l1 w1 ++ List.replicate l2 w2) S := by
  unfold ieCountHybrid
  by_cases hl : l1 + l2 = 0
  · have hl1 : l1 = 0 := by omega
    have hl2 : l2 = 0 := by omega
    subst hl1; subst hl2
    cases S <;> rfl
  · have hl_false : (l1 + l2 == 0) = false := by
      cases hsum : l1 + l2 with
      | zero => omega
      | succ _ => rfl
    have hw1_false : (w1 == 0) = false := by
      cases w1 with
      | zero => omega
      | succ _ => rfl
    simp only [hl_false, hw1_false, Bool.false_eq_true, ↓reduceIte]
    rw [ieOuter_eq_dpCount_int w1 l1 w2 l2 S hw1 hw2 (by omega)]
    exact Int.toNat_natCast _

/-- **Universal End-to-End Combinatorial Count Theorem**:
`ieCountHybrid w1 l1 w2 l2 S` equals the exact Cartesian enumeration cardinality
`countValidSum (List.replicate l1 w1 ++ List.replicate l2 w2) S` for ALL `w1, w2 ≥ 1` and ALL `l1, l2, S`! -/
theorem ieCountHybrid_eq_countValidSum (w1 l1 w2 l2 S : Nat) (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) :
    ieCountHybrid w1 l1 w2 l2 S = countValidSum (List.replicate l1 w1 ++ List.replicate l2 w2) S :=
  (ieCountHybrid_eq_dpCount w1 l1 w2 l2 S hw1 hw2).trans
    (dpCount_eq_countValidSum (List.replicate l1 w1 ++ List.replicate l2 w2) S)

/-- Cross-check: `ieCountHybrid` matches the universally-verified `dpCount` identically on mixed-radix test cases! -/
theorem ieCount_matches_dpCount_small1 :
    ieCountHybrid 8 2 4 2 10 = dpCount [8, 8, 4, 4] 10 := by decide +kernel

theorem ieCount_matches_dpCount_small2 :
    ieCountHybrid 6 3 4 2 9 = dpCount [6, 6, 6, 4, 4] 9 := by decide +kernel

theorem ieCount_matches_dpCount_small3 :
    ieCountHybrid 16 4 8 2 25 = dpCount [16, 16, 16, 16, 8, 8] 25 := by decide +kernel

/-- Minimum bit width `B` such that `n < 2^B` (computed by bounded structural recursion). -/
def bitLengthFuel : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n => 1 + bitLengthFuel fuel (n >>> 1)

/-- Exact XOF digest bit width `B = bitLength (wProd - 1)` satisfying `wProd ≤ 2^B`. -/
def xofBitWidth (wProd : Nat) : Nat :=
  if wProd ≤ 1 then 0 else bitLengthFuel 512 (wProd - 1)

/-- Exact WOTS+C specification record under the exact uniform XOF verifier domain `2^(B + b_z)`. -/
structure WotsCRecord where
  nBytes : Nat
  secBits : Nat
  w1 : Nat
  l1 : Nat
  w2 : Nat
  l2 : Nat
  bz : Nat
  targetSum : Nat
  ctrBytes : Nat
  grindBudgetLog2 : Nat
  deriving Repr

def WotsCRecord.wProd (r : WotsCRecord) : Nat := r.w1 ^ r.l1 * r.w2 ^ r.l2
def WotsCRecord.mFull (r : WotsCRecord) : Nat := r.wProd * 2 ^ r.bz
def WotsCRecord.xofBits (r : WotsCRecord) : Nat := xofBitWidth r.wProd
def WotsCRecord.xofDomain (r : WotsCRecord) : Nat := 2 ^ (r.xofBits + r.bz)
def WotsCRecord.maxS (r : WotsCRecord) : Nat := r.l1 * (r.w1 - 1) + r.l2 * (r.w2 - 1)
def WotsCRecord.xofBlocks (r : WotsCRecord) : Nat := (r.xofBits + r.bz + 255) / 256
/-- Exact message-level `SHA-256` invocation count of `verifyWotsC`:
    `(S_max - S)` chain calls + `ceil((B + b_z) / 256)` XOF calls + `1` `WOTSC_PK` root call. -/
def WotsCRecord.verifOps (r : WotsCRecord) : Nat := r.maxS - r.targetSum + r.xofBlocks + 1
def WotsCRecord.sigBytesNoR (r : WotsCRecord) : Nat := (r.l1 + r.l2) * r.nBytes + r.ctrBytes
def WotsCRecord.nValid (r : WotsCRecord) : Nat := ieCountHybrid r.w1 r.l1 r.w2 r.l2 r.targetSum

/-- **Universal `WotsCRecord` Continuity Bridge (`nValid = dpCount`)**:
For EVERY `WotsCRecord` with positive radices `r.w1 ≥ 1, r.w2 ≥ 1`, the fast inclusion-exclusion
cardinality `r.nValid` used in all `decide +kernel` record certificates equals the exact
generating-function DP count `dpCount (List.replicate r.l1 r.w1 ++ List.replicate r.l2 r.w2) r.targetSum`! -/
theorem WotsCRecord.nValid_eq_dpCount (r : WotsCRecord) (hw1 : 1 ≤ r.w1) (hw2 : 1 ≤ r.w2) :
    r.nValid = dpCount (List.replicate r.l1 r.w1 ++ List.replicate r.l2 r.w2) r.targetSum :=
  ieCountHybrid_eq_dpCount r.w1 r.l1 r.w2 r.l2 r.targetSum hw1 hw2

/-- **Universal `WotsCRecord` Enumeration Continuity Bridge (`nValid = countValidSum`)**:
For EVERY `WotsCRecord` with positive radices `r.w1 ≥ 1, r.w2 ≥ 1`, `r.nValid` equals the exact
Cartesian enumeration count `countValidSum (List.replicate r.l1 r.w1 ++ List.replicate r.l2 r.w2) r.targetSum`! -/
theorem WotsCRecord.nValid_eq_countValidSum (r : WotsCRecord) (hw1 : 1 ≤ r.w1) (hw2 : 1 ≤ r.w2) :
    r.nValid = countValidSum (List.replicate r.l1 r.w1 ++ List.replicate r.l2 r.w2) r.targetSum :=
  ieCountHybrid_eq_countValidSum r.w1 r.l1 r.w2 r.l2 r.targetSum hw1 hw2

/-- Exact zero-float certificate predicate aligned 100% with the XOF verifier domain:
    1. Domain security `W * 2^bz ≥ 2^secBits`
    2. Exact bit-width containment `W ≤ 2^B`
    3. Valid target sum `S ≤ S_max`
    4. Exact verifier-domain grinding bound `2^(B + b_z) ≤ 2^G * N(w, S)`
    5. Exact zero-float signing failure bound `1000 * 2^(8*c) * N(w, S) ≥ 44362 * 2^(B + b_z)`
       (strictly implying `(1 - N / 2^(B + b_z))^(2^(8*c)) < 2^(-64)`). -/
def WotsCRecord.certValid (r : WotsCRecord) : Bool :=
  decide (r.mFull ≥ 2 ^ r.secBits) &&
  decide (r.wProd ≤ 2 ^ r.xofBits) &&
  decide (r.targetSum ≤ r.maxS) &&
  decide (r.xofDomain ≤ 2 ^ r.grindBudgetLog2 * r.nValid) &&
  decide (1000 * 2 ^ (8 * r.ctrBytes) * r.nValid ≥ 44362 * r.xofDomain)

/-- **Universal End-to-End `certValid` Soundness Over Explicit Enumeration `countValidSum`**:
Whenever `r.certValid = true` and `1 ≤ r.w1, 1 ≤ r.w2`, EVERY domain-security, XOF grinding,
and signing-failure inequality holds directly for the exact DP count `dpCount` AND exact Cartesian
enumeration cardinality `countValidSum` of `List.replicate r.l1 r.w1 ++ List.replicate r.l2 r.w2`! -/
theorem WotsCRecord.certValid_implies_countValidSum_bounds (r : WotsCRecord)
    (hw1 : 1 ≤ r.w1) (hw2 : 1 ≤ r.w2) (h : r.certValid = true) :
    let ws := List.replicate r.l1 r.w1 ++ List.replicate r.l2 r.w2
    r.mFull ≥ 2 ^ r.secBits ∧
    r.wProd ≤ 2 ^ r.xofBits ∧
    r.targetSum ≤ r.maxS ∧
    r.xofDomain ≤ 2 ^ r.grindBudgetLog2 * dpCount ws r.targetSum ∧
    r.xofDomain ≤ 2 ^ r.grindBudgetLog2 * countValidSum ws r.targetSum ∧
    1000 * 2 ^ (8 * r.ctrBytes) * countValidSum ws r.targetSum ≥ 44362 * r.xofDomain := by
  unfold WotsCRecord.certValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hdp := r.nValid_eq_dpCount hw1 hw2
  have hcnt := r.nValid_eq_countValidSum hw1 hw2
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, ?_, ?_, ?_⟩
  · rw [← hdp]; exact h.1.2
  · rw [← hcnt]; exact h.1.2
  · rw [← hcnt]; exact h.2

/-- Strict antichain certificate predicate: `|A_S| = N(w, S) ≥ 2^secBits`, `b_z = 0`, AND exact XOF grinding bound. -/
def WotsCRecord.certStrictAntichain (r : WotsCRecord) : Bool :=
  r.certValid && decide (r.bz = 0) && decide (r.nValid ≥ 2 ^ r.secBits)

/-! ### Flagship 1-Time `WOTS+C` Certified Records (128 / 160 / 192 / 256-bit, Exact XOF Domain) -/

def rec_128_196B_g20 : WotsCRecord := ⟨16, 128, 1024, 12, 1024, 0, 8, 7135, 4, 20⟩
def rec_128_196B_g24 : WotsCRecord := ⟨16, 128, 1024, 12, 1024, 0, 8, 8733, 4, 24⟩
def rec_128_opt_196B_g20 : WotsCRecord := ⟨16, 128, 1626, 6, 1625, 6, 0, 15033, 4, 21⟩
def rec_128_211B_g12 : WotsCRecord := ⟨16, 128, 1024, 11, 512, 2, 0, 7136, 3, 12⟩
def rec_128_211B_g16 : WotsCRecord := ⟨16, 128, 1024, 11, 512, 2, 0, 8686, 3, 16⟩
def rec_128_strict_243B_g12 : WotsCRecord := ⟨16, 128, 1024, 5, 512, 10, 0, 6084, 3, 12⟩
def rec_128_strict_243B_g16 : WotsCRecord := ⟨16, 128, 1024, 6, 512, 9, 0, 6778, 3, 16⟩
def rec_128_fast_243B_g16 : WotsCRecord := ⟨16, 128, 371, 8, 370, 7, 0, 3953, 3, 17⟩
def rec_128_258B_g12 : WotsCRecord := ⟨16, 128, 256, 16, 256, 0, 0, 2040, 2, 12⟩
def rec_128_fast_258B_g10 : WotsCRecord := ⟨16, 128, 256, 16, 256, 0, 0, 2278, 2, 10⟩
def rec_128_fast_259B_g12 : WotsCRecord := ⟨16, 128, 256, 16, 256, 0, 0, 2589, 3, 12⟩
def rec_128_338B_g8  : WotsCRecord := ⟨16, 128, 128, 2, 64, 19, 0, 756, 2, 8⟩
def rec_128_strict_370B_g8 : WotsCRecord := ⟨16, 128, 64, 18, 48, 5, 0, 728, 2, 8⟩
def rec_128_275B_ht  : WotsCRecord := ⟨16, 128, 256, 9, 128, 8, 0, 2135, 3, 12⟩
def rec_160_383B_g20 : WotsCRecord := ⟨20, 160, 256, 19, 256, 0, 8, 2422, 3, 20⟩
def rec_192_555B_g20 : WotsCRecord := ⟨24, 192, 256, 23, 256, 0, 8, 2932, 3, 20⟩
def rec_256_996B_g24 : WotsCRecord := ⟨32, 256, 256, 27, 128, 4, 12, 4360, 4, 24⟩

theorem cert_wots_128_196B_g20 :
    rec_128_196B_g20.certValid = true ∧
    rec_128_196B_g20.sigBytesNoR = 196 ∧
    rec_128_196B_g20.verifOps = 5143 := by decide +kernel

theorem cert_wots_128_196B_g24 :
    rec_128_196B_g24.certValid = true ∧
    rec_128_196B_g24.sigBytesNoR = 196 ∧
    rec_128_196B_g24.verifOps = 3545 := by decide +kernel

/-- **Profile `0x05` (`wots_128_opt_g20_196B`)**: Consecutive near-optimal hybrid `1626^6 * 1625^6`
    (`b_z = 0`, `S = 15,033`, `maxS = 19,494`, `ctr = 4 B`, `196 B`, `4,461` chain hashes / `4,463` SHA-256).
    Achieves domain-uniform grinding `W / N <= 2^20` (and exact single-draw `2^129` XOF rejection
    sampling `<= 2^21`), saving `680` verify hashes (`-13.2%`) over `1024^12` at identical `196 B`
    and landing within `0.79%` of the universal stars-and-bars limit `V_min = 4,426`! -/
theorem cert_wots_128_opt_196B_g20 :
    rec_128_opt_196B_g20.certValid = true ∧
    rec_128_opt_196B_g20.mFull ≤ 2 ^ 20 * rec_128_opt_196B_g20.nValid ∧
    rec_128_opt_196B_g20.xofBits = 129 ∧
    rec_128_opt_196B_g20.maxS = 19494 ∧
    rec_128_opt_196B_g20.sigBytesNoR = 196 ∧
    rec_128_opt_196B_g20.verifOps = 4463 ∧
    rec_128_opt_196B_g20.verifOps + 680 = rec_128_196B_g20.verifOps ∧
    (rec_128_opt_196B_g20.maxS - rec_128_opt_196B_g20.targetSum) * 10000 < 10080 * 4426 := by
  decide +kernel

/-- **Profile `0x06` (`wots_128_fast_g16_243B`)**: Consecutive fast-verify hybrid `371^8 * 370^7`
    (`b_z = 0`, `S = 3,953`, `maxS = 5,543`, `ctr = 3 B`, `243 B`, `1,590` chain hashes / `1,592` SHA-256).
    Achieves domain-uniform grinding `W / N <= 2^16` (and exact single-draw `2^129` XOF rejection
    sampling `<= 2^17`), strictly dominating AvilaLabs `266 B / 2,060` on BOTH size (`-8.6%`)
    and verification (`-22.7%`)! -/
theorem cert_wots_128_fast_243B_g16 :
    rec_128_fast_243B_g16.certValid = true ∧
    rec_128_fast_243B_g16.mFull ≤ 2 ^ 16 * rec_128_fast_243B_g16.nValid ∧
    rec_128_fast_243B_g16.xofBits = 129 ∧
    rec_128_fast_243B_g16.maxS = 5543 ∧
    rec_128_fast_243B_g16.sigBytesNoR = 243 ∧
    rec_128_fast_243B_g16.verifOps = 1592 ∧
    rec_128_fast_243B_g16.sigBytesNoR < 266 ∧
    rec_128_fast_243B_g16.verifOps < 2060 := by
  decide +kernel

/-- **Profile `0x07` (`wots_128_fast_g10_258B`)**: Low-grinding fast-verify `256^16`
    (`b_z = 0`, `S = 2,278`, `maxS = 4,080`, `ctr = 2 B`, `258 B`, `1,802` chain hashes / `1,804` SHA-256)
    at exact power-of-two XOF grinding `G <= 2^10 = 1,024`, strictly dominating AvilaLabs `266 B / 2,060`
    on BOTH size (`-3.0%`) and verification (`-12.4%`)! -/
theorem cert_wots_128_fast_258B_g10 :
    rec_128_fast_258B_g10.certValid = true ∧
    rec_128_fast_258B_g10.xofBits = 128 ∧
    rec_128_fast_258B_g10.maxS = 4080 ∧
    rec_128_fast_258B_g10.sigBytesNoR = 258 ∧
    rec_128_fast_258B_g10.verifOps = 1804 ∧
    rec_128_fast_258B_g10.sigBytesNoR < 266 ∧
    rec_128_fast_258B_g10.verifOps < 2060 := by
  decide +kernel

/-- **Fast-Verify Consensus Profile (`wots_128_fast_259B_g12`)**: Power-of-two `256^16`
    (`b_z = 0`, `S = 2,589`, `maxS = 4,080`, `ctr = 3 B`, `259 B`, `1,491` chain hashes / `1,493` SHA-256)
    at `G <= 2^12 = 4,096`, strictly dominating AvilaLabs `266 B / 2,060` on BOTH size (`-2.6%`)
    and verification (`-27.5%`)! -/
theorem cert_wots_128_fast_259B_g12 :
    rec_128_fast_259B_g12.certValid = true ∧
    rec_128_fast_259B_g12.xofBits = 128 ∧
    rec_128_fast_259B_g12.maxS = 4080 ∧
    rec_128_fast_259B_g12.sigBytesNoR = 259 ∧
    rec_128_fast_259B_g12.verifOps = 1493 ∧
    rec_128_fast_259B_g12.sigBytesNoR < 266 ∧
    rec_128_fast_259B_g12.verifOps < 2060 := by
  decide +kernel

theorem cert_wots_128_211B_g12 :
    rec_128_211B_g12.certValid = true ∧
    rec_128_211B_g12.sigBytesNoR = 211 ∧
    rec_128_211B_g12.verifOps = 5141 := by decide +kernel

theorem cert_wots_128_211B_g16 :
    rec_128_211B_g16.certValid = true ∧
    rec_128_211B_g16.sigBytesNoR = 211 ∧
    rec_128_211B_g16.verifOps = 3591 := by decide +kernel

theorem cert_wots_128_strict_243B_g12 :
    rec_128_strict_243B_g12.certStrictAntichain = true ∧
    rec_128_strict_243B_g12.xofBits = 140 ∧
    rec_128_strict_243B_g12.sigBytesNoR = 243 ∧
    rec_128_strict_243B_g12.verifOps = 4143 := by decide +kernel

theorem cert_wots_128_strict_243B_g16 :
    rec_128_strict_243B_g16.certStrictAntichain = true ∧
    rec_128_strict_243B_g16.xofBits = 141 ∧
    rec_128_strict_243B_g16.sigBytesNoR = 243 ∧
    rec_128_strict_243B_g16.verifOps = 3961 := by decide +kernel

theorem cert_wots_128_258B_g12 :
    rec_128_258B_g12.certValid = true ∧
    rec_128_258B_g12.sigBytesNoR = 258 ∧
    rec_128_258B_g12.verifOps = 2042 := by decide +kernel

theorem cert_wots_128_338B_g8 :
    rec_128_338B_g8.certValid = true ∧
    rec_128_338B_g8.xofBits = 128 ∧
    rec_128_338B_g8.sigBytesNoR = 338 ∧
    rec_128_338B_g8.verifOps = 697 := by decide +kernel

theorem cert_wots_128_strict_370B_g8 :
    rec_128_strict_370B_g8.certStrictAntichain = true ∧
    rec_128_strict_370B_g8.xofBits = 136 ∧
    rec_128_strict_370B_g8.sigBytesNoR = 370 ∧
    rec_128_strict_370B_g8.verifOps = 643 := by decide +kernel

theorem cert_wots_128_275B_ht :
    rec_128_275B_ht.certValid = true ∧
    rec_128_275B_ht.xofBits = 128 ∧
    rec_128_275B_ht.sigBytesNoR = 275 ∧
    rec_128_275B_ht.verifOps = 1178 := by decide +kernel

theorem cert_wots_160_383B_g20 :
    rec_160_383B_g20.certValid = true ∧
    rec_160_383B_g20.sigBytesNoR = 383 ∧
    rec_160_383B_g20.verifOps = 2425 := by decide +kernel

theorem cert_wots_192_555B_g20 :
    rec_192_555B_g20.certValid = true ∧
    rec_192_555B_g20.sigBytesNoR = 555 ∧
    rec_192_555B_g20.verifOps = 2935 := by decide +kernel

theorem cert_wots_256_996B_g24 :
    rec_256_996B_g24.certValid = true ∧
    rec_256_996B_g24.sigBytesNoR = 996 ∧
    rec_256_996B_g24.verifOps = 3035 := by decide +kernel

/-! ### Explicit `dpCount` & `countValidSum` Continuity Corollaries for `v1.5.0` & Flagship Profiles -/

/-- Explicit `dpCount` & `countValidSum` continuity certificate for Profile `0x05` (`196 B`, `1626^6 * 1625^6`). -/
theorem cert_dpCount_wots_128_opt_196B_g20 :
    rec_128_opt_196B_g20.nValid = dpCount (List.replicate 6 1626 ++ List.replicate 6 1625) 15033 ∧
    rec_128_opt_196B_g20.nValid = countValidSum (List.replicate 6 1626 ++ List.replicate 6 1625) 15033 ∧
    rec_128_opt_196B_g20.mFull ≤ 2 ^ 20 * countValidSum (List.replicate 6 1626 ++ List.replicate 6 1625) 15033 ∧
    rec_128_opt_196B_g20.xofDomain ≤ 2 ^ 21 * countValidSum (List.replicate 6 1626 ++ List.replicate 6 1625) 15033 := by
  have hdp := rec_128_opt_196B_g20.nValid_eq_dpCount (by decide) (by decide)
  have hcnt := rec_128_opt_196B_g20.nValid_eq_countValidSum (by decide) (by decide)
  have hb := (rec_128_opt_196B_g20.certValid_implies_countValidSum_bounds (by decide) (by decide) cert_wots_128_opt_196B_g20.1).2.2.2.2.1
  have hws : List.replicate rec_128_opt_196B_g20.l1 rec_128_opt_196B_g20.w1 ++
      List.replicate rec_128_opt_196B_g20.l2 rec_128_opt_196B_g20.w2 =
      List.replicate 6 1626 ++ List.replicate 6 1625 := rfl
  have hS : rec_128_opt_196B_g20.targetSum = 15033 := rfl
  have hg : rec_128_opt_196B_g20.grindBudgetLog2 = 21 := rfl
  rw [hws, hS] at hdp hcnt hb
  rw [hg] at hb
  refine ⟨hdp, hcnt, ?_, hb⟩
  rw [← hcnt]
  exact cert_wots_128_opt_196B_g20.2.1

/-- Explicit `dpCount` & `countValidSum` continuity certificate for Profile `0x06` (`243 B`, `371^8 * 370^7`). -/
theorem cert_dpCount_wots_128_fast_243B_g16 :
    rec_128_fast_243B_g16.nValid = dpCount (List.replicate 8 371 ++ List.replicate 7 370) 3953 ∧
    rec_128_fast_243B_g16.nValid = countValidSum (List.replicate 8 371 ++ List.replicate 7 370) 3953 ∧
    rec_128_fast_243B_g16.mFull ≤ 2 ^ 16 * countValidSum (List.replicate 8 371 ++ List.replicate 7 370) 3953 ∧
    rec_128_fast_243B_g16.xofDomain ≤ 2 ^ 17 * countValidSum (List.replicate 8 371 ++ List.replicate 7 370) 3953 := by
  have hdp := rec_128_fast_243B_g16.nValid_eq_dpCount (by decide) (by decide)
  have hcnt := rec_128_fast_243B_g16.nValid_eq_countValidSum (by decide) (by decide)
  have hb := (rec_128_fast_243B_g16.certValid_implies_countValidSum_bounds (by decide) (by decide) cert_wots_128_fast_243B_g16.1).2.2.2.2.1
  have hws : List.replicate rec_128_fast_243B_g16.l1 rec_128_fast_243B_g16.w1 ++
      List.replicate rec_128_fast_243B_g16.l2 rec_128_fast_243B_g16.w2 =
      List.replicate 8 371 ++ List.replicate 7 370 := rfl
  have hS : rec_128_fast_243B_g16.targetSum = 3953 := rfl
  have hg : rec_128_fast_243B_g16.grindBudgetLog2 = 17 := rfl
  rw [hws, hS] at hdp hcnt hb
  rw [hg] at hb
  refine ⟨hdp, hcnt, ?_, hb⟩
  rw [← hcnt]
  exact cert_wots_128_fast_243B_g16.2.1

/-- Explicit `dpCount` & `countValidSum` continuity certificate for Profile `0x07` (`258 B`, `256^16`, `G ≤ 2^10`). -/
theorem cert_dpCount_wots_128_fast_258B_g10 :
    rec_128_fast_258B_g10.nValid = dpCount (List.replicate 16 256) 2278 ∧
    rec_128_fast_258B_g10.nValid = countValidSum (List.replicate 16 256) 2278 ∧
    rec_128_fast_258B_g10.xofDomain ≤ 2 ^ 10 * countValidSum (List.replicate 16 256) 2278 := by
  have hdp := rec_128_fast_258B_g10.nValid_eq_dpCount (by decide) (by decide)
  have hcnt := rec_128_fast_258B_g10.nValid_eq_countValidSum (by decide) (by decide)
  have hb := (rec_128_fast_258B_g10.certValid_implies_countValidSum_bounds (by decide) (by decide) cert_wots_128_fast_258B_g10.1).2.2.2.2.1
  have hnil : List.replicate 16 256 ++ List.replicate 0 256 = List.replicate 16 256 := List.append_nil _
  have hg : rec_128_fast_258B_g10.grindBudgetLog2 = 10 := rfl
  have hws : List.replicate rec_128_fast_258B_g10.l1 rec_128_fast_258B_g10.w1 ++
      List.replicate rec_128_fast_258B_g10.l2 rec_128_fast_258B_g10.w2 = List.replicate 16 256 := hnil
  have hS : rec_128_fast_258B_g10.targetSum = 2278 := rfl
  rw [hws, hS] at hdp hcnt hb
  rw [hg] at hb
  exact ⟨hdp, hcnt, hb⟩

/-- Explicit `dpCount` & `countValidSum` continuity certificate for Consensus Fast-Verify `259 B` (`256^16`, `G ≤ 2^12`). -/
theorem cert_dpCount_wots_128_fast_259B_g12 :
    rec_128_fast_259B_g12.nValid = dpCount (List.replicate 16 256) 2589 ∧
    rec_128_fast_259B_g12.nValid = countValidSum (List.replicate 16 256) 2589 ∧
    rec_128_fast_259B_g12.xofDomain ≤ 2 ^ 12 * countValidSum (List.replicate 16 256) 2589 := by
  have hdp := rec_128_fast_259B_g12.nValid_eq_dpCount (by decide) (by decide)
  have hcnt := rec_128_fast_259B_g12.nValid_eq_countValidSum (by decide) (by decide)
  have hb := (rec_128_fast_259B_g12.certValid_implies_countValidSum_bounds (by decide) (by decide) cert_wots_128_fast_259B_g12.1).2.2.2.2.1
  have hnil : List.replicate 16 256 ++ List.replicate 0 256 = List.replicate 16 256 := List.append_nil _
  have hg : rec_128_fast_259B_g12.grindBudgetLog2 = 12 := rfl
  have hws : List.replicate rec_128_fast_259B_g12.l1 rec_128_fast_259B_g12.w1 ++
      List.replicate rec_128_fast_259B_g12.l2 rec_128_fast_259B_g12.w2 = List.replicate 16 256 := hnil
  have hS : rec_128_fast_259B_g12.targetSum = 2589 := rfl
  rw [hws, hS] at hdp hcnt hb
  rw [hg] at hb
  exact ⟨hdp, hcnt, hb⟩

/-- Explicit `dpCount` & `countValidSum` continuity certificate across all 13 flagship 128/160/192/256-bit profiles. -/
theorem cert_dpCount_flagship_profiles :
    rec_128_196B_g20.nValid = countValidSum (List.replicate 12 1024) 7135 ∧
    rec_128_196B_g24.nValid = countValidSum (List.replicate 12 1024) 8733 ∧
    rec_128_211B_g12.nValid = countValidSum (List.replicate 11 1024 ++ List.replicate 2 512) 7136 ∧
    rec_128_211B_g16.nValid = countValidSum (List.replicate 11 1024 ++ List.replicate 2 512) 8686 ∧
    rec_128_strict_243B_g12.nValid = countValidSum (List.replicate 5 1024 ++ List.replicate 10 512) 6084 ∧
    rec_128_strict_243B_g16.nValid = countValidSum (List.replicate 6 1024 ++ List.replicate 9 512) 6778 ∧
    rec_128_258B_g12.nValid = countValidSum (List.replicate 16 256) 2040 ∧
    rec_128_338B_g8.nValid = countValidSum (List.replicate 2 128 ++ List.replicate 19 64) 756 ∧
    rec_128_strict_370B_g8.nValid = countValidSum (List.replicate 18 64 ++ List.replicate 5 48) 728 ∧
    rec_128_275B_ht.nValid = countValidSum (List.replicate 9 256 ++ List.replicate 8 128) 2135 ∧
    rec_160_383B_g20.nValid = countValidSum (List.replicate 19 256) 2422 ∧
    rec_192_555B_g20.nValid = countValidSum (List.replicate 23 256) 2932 ∧
    rec_256_996B_g24.nValid = countValidSum (List.replicate 27 256 ++ List.replicate 4 128) 4360 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := rec_128_196B_g20.nValid_eq_countValidSum (by decide) (by decide)
    exact h.trans (congrArg (fun ws => countValidSum ws 7135) (List.append_nil _))
  · have h := rec_128_196B_g24.nValid_eq_countValidSum (by decide) (by decide)
    exact h.trans (congrArg (fun ws => countValidSum ws 8733) (List.append_nil _))
  · exact rec_128_211B_g12.nValid_eq_countValidSum (by decide) (by decide)
  · exact rec_128_211B_g16.nValid_eq_countValidSum (by decide) (by decide)
  · exact rec_128_strict_243B_g12.nValid_eq_countValidSum (by decide) (by decide)
  · exact rec_128_strict_243B_g16.nValid_eq_countValidSum (by decide) (by decide)
  · have h := rec_128_258B_g12.nValid_eq_countValidSum (by decide) (by decide)
    exact h.trans (congrArg (fun ws => countValidSum ws 2040) (List.append_nil _))
  · exact rec_128_338B_g8.nValid_eq_countValidSum (by decide) (by decide)
  · exact rec_128_strict_370B_g8.nValid_eq_countValidSum (by decide) (by decide)
  · exact rec_128_275B_ht.nValid_eq_countValidSum (by decide) (by decide)
  · have h := rec_160_383B_g20.nValid_eq_countValidSum (by decide) (by decide)
    exact h.trans (congrArg (fun ws => countValidSum ws 2422) (List.append_nil _))
  · have h := rec_192_555B_g20.nValid_eq_countValidSum (by decide) (by decide)
    exact h.trans (congrArg (fun ws => countValidSum ws 2932) (List.append_nil _))
  · exact rec_256_996B_g24.nValid_eq_countValidSum (by decide) (by decide)

/-! ### Exact Hybrid-vs-Uniform Strict Dominance Separation Theorems (Exact XOF Domain) -/

def dom_227B_uniform : WotsCRecord := ⟨16, 128, 1024, 13, 1024, 0, 0, 7641, 3, 12⟩
def dom_227B_hybrid  : WotsCRecord := ⟨16, 128, 1024, 2, 512, 12, 0, 4992, 3, 12⟩

def dom_402B_uniform : WotsCRecord := ⟨16, 128, 48, 23, 48, 0, 0, 560, 2, 8⟩
def dom_402B_hybrid  : WotsCRecord := ⟨16, 128, 64, 3, 32, 22, 0, 496, 2, 8⟩

def dom_658B_uniform : WotsCRecord := ⟨16, 128, 12, 36, 12, 0, 0, 226, 2, 8⟩
def dom_658B_hybrid  : WotsCRecord := ⟨16, 128, 16, 5, 8, 36, 0, 196, 2, 8⟩

def dom_643B_uniform : WotsCRecord := ⟨16, 128, 12, 36, 12, 0, 0, 254, 3, 12⟩
def dom_643B_hybrid  : WotsCRecord := ⟨16, 128, 16, 8, 8, 32, 0, 226, 3, 12⟩

def dom_434B_uniform : WotsCRecord := ⟨16, 128, 32, 26, 32, 0, 0, 461, 2, 8⟩
def dom_434B_hybrid  : WotsCRecord := ⟨16, 128, 32, 20, 16, 7, 0, 419, 2, 8⟩

def dom_354B_uniform : WotsCRecord := ⟨16, 128, 64, 22, 64, 0, 0, 742, 2, 8⟩
def dom_354B_hybrid  : WotsCRecord := ⟨16, 128, 64, 18, 32, 4, 0, 684, 2, 8⟩

def dom_323B_uniform : WotsCRecord := ⟨16, 128, 96, 20, 96, 0, 0, 1220, 3, 12⟩
def dom_323B_hybrid  : WotsCRecord := ⟨16, 128, 128, 8, 64, 12, 0, 1165, 3, 12⟩

def dom_466B_uniform : WotsCRecord := ⟨16, 128, 24, 28, 24, 0, 0, 362, 2, 8⟩
def dom_466B_hybrid  : WotsCRecord := ⟨16, 128, 24, 22, 16, 7, 0, 354, 2, 8⟩

/-- **Flagship Hybrid Dominance Theorem (227 B, G ≤ 2^12)**:
Power-of-2 hybrid `(1024×2 + 512×12)` saves **2,472 `OP_SHA256`** (`5,660 -> 3,188`, **-43.7%**!). -/
theorem hybrid_strictly_beats_uniform_227B :
    dom_227B_uniform.certValid = true ∧
    dom_227B_hybrid.certValid = true ∧
    dom_227B_hybrid.sigBytesNoR = 227 ∧
    dom_227B_uniform.verifOps = 5660 ∧
    dom_227B_hybrid.verifOps = 3188 ∧
    dom_227B_hybrid.verifOps + 2472 = dom_227B_uniform.verifOps ∧
    2472 * 1000 > 436 * dom_227B_uniform.verifOps := by decide +kernel

/-- **Flagship Hybrid Dominance Theorem (402 B, G ≤ 2^8)**:
Power-of-2 hybrid `(64×3 + 32×22)` (`B = 128`, zero rejection overhead) saves **146 `OP_SHA256`**
(`523 -> 377`, **-27.9%** verifier cost over best uniform `48×23`!). -/
theorem hybrid_strictly_beats_uniform_402B :
    dom_402B_uniform.certValid = true ∧
    dom_402B_hybrid.certValid = true ∧
    dom_402B_hybrid.sigBytesNoR = 402 ∧
    dom_402B_uniform.verifOps = 523 ∧
    dom_402B_hybrid.verifOps = 377 ∧
    dom_402B_hybrid.verifOps + 146 = dom_402B_uniform.verifOps ∧
    146 * 1000 > 279 * dom_402B_uniform.verifOps := by decide +kernel

theorem hybrid_strictly_beats_uniform_658B :
    dom_658B_uniform.certValid = true ∧
    dom_658B_hybrid.certValid = true ∧
    dom_658B_hybrid.sigBytesNoR = 658 ∧
    dom_658B_uniform.verifOps = 172 ∧
    dom_658B_hybrid.verifOps = 133 ∧
    dom_658B_hybrid.verifOps + 39 = dom_658B_uniform.verifOps := by decide +kernel

theorem hybrid_strictly_beats_uniform_643B :
    dom_643B_uniform.certValid = true ∧
    dom_643B_hybrid.certValid = true ∧
    dom_643B_hybrid.sigBytesNoR = 643 ∧
    dom_643B_uniform.verifOps = 144 ∧
    dom_643B_hybrid.verifOps = 120 ∧
    dom_643B_hybrid.verifOps + 24 = dom_643B_uniform.verifOps := by decide +kernel

theorem hybrid_strictly_beats_uniform_434B :
    dom_434B_uniform.certValid = true ∧
    dom_434B_hybrid.certValid = true ∧
    dom_434B_hybrid.sigBytesNoR = 434 ∧
    dom_434B_uniform.verifOps = 347 ∧
    dom_434B_hybrid.verifOps = 308 ∧
    dom_434B_hybrid.verifOps + 39 = dom_434B_uniform.verifOps := by decide +kernel

theorem hybrid_strictly_beats_uniform_354B :
    dom_354B_uniform.certValid = true ∧
    dom_354B_hybrid.certValid = true ∧
    dom_354B_hybrid.sigBytesNoR = 354 ∧
    dom_354B_uniform.sigBytesNoR = 354 ∧
    dom_354B_uniform.verifOps = 646 ∧
    dom_354B_hybrid.verifOps = 576 ∧
    dom_354B_hybrid.verifOps + 70 = dom_354B_uniform.verifOps := by decide +kernel

theorem hybrid_strictly_beats_uniform_323B :
    dom_323B_uniform.certValid = true ∧
    dom_323B_hybrid.certValid = true ∧
    dom_323B_hybrid.sigBytesNoR = 323 ∧
    dom_323B_uniform.sigBytesNoR = 323 ∧
    dom_323B_uniform.verifOps = 682 ∧
    dom_323B_hybrid.verifOps = 609 ∧
    dom_323B_hybrid.verifOps + 73 = dom_323B_uniform.verifOps := by decide +kernel

/-- **Zero-Pruning Exhaustive-Grid Hybrid Dominance Theorem (466 B, G ≤ 2^8)**:
Hybrid `(24×22 + 16×7, S = 354, B = 129)` achieves **259 `OP_SHA256`** (strictly beating
both the best uniform `<= 466 B` at `284` ops by `-25` ops / `-8.8%` and the old `v1.1.0`
prematurely-pruned hybrid `24×25 + 12×4, S = 360` at `261` ops!). -/
theorem hybrid_strictly_beats_uniform_466B :
    dom_466B_uniform.certValid = true ∧
    dom_466B_hybrid.certValid = true ∧
    dom_466B_hybrid.sigBytesNoR = 466 ∧
    dom_466B_uniform.sigBytesNoR = 450 ∧
    dom_466B_uniform.verifOps = 284 ∧
    dom_466B_hybrid.verifOps = 259 ∧
    dom_466B_hybrid.verifOps + 25 = dom_466B_uniform.verifOps := by decide +kernel

end BtcPQSigs.WotsCExactDP

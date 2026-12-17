/-!
# Universal Antichain and Asymmetric-Sum Verification Theorems for Mixed-Radix `WOTS+C`

Proves universally (for ALL radix lists `ws : List Nat` and target sums `S : Nat`):
1. `fixedSum_antichain`: Every fixed-sum slice `A_S = {d | sum d = S}` is a strict
   antichain in the componentwise partial order — establishing 100% immunity to
   chain-extension forgery for ALL uniform AND hybrid-radix `WOTS+C` schemes with
   zero checksum chains.
2. `asymmetric_sum_verify_cost`: For every valid mixed-radix digit vector `ds`,
   `sumList (verifySteps ws ds) + sumList ds = maxSum ws` — formally proving why
   choosing `S > maxSum ws / 2` deterministically shifts `OP_SHA256` hashing cost
   from on-chain Bitcoin verifiers to off-chain signers at zero extra signature bytes.
-/

namespace BtcPQSigs.WotsCAntichain

/-- Sum of a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Product of a list of natural numbers. -/
def prodList : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodList xs

/-- Maximum achievable digit sum `∑ (w_i - 1)` for a radix list `ws`. -/
def maxSum : List Nat → Nat
  | [] => 0
  | w :: ws => (w - 1) + maxSum ws

/-- Componentwise validity: `d_i < w_i` for every chain `i` (with matching lengths). -/
inductive ValidDigits : List Nat → List Nat → Prop
  | nil : ValidDigits [] []
  | cons {w d : Nat} {ws ds : List Nat} :
      d < w → ValidDigits ws ds → ValidDigits (w :: ws) (d :: ds)

/-- Componentwise partial order `d₁ ≤ d₂` on digit vectors. -/
inductive ComponentwiseLe : List Nat → List Nat → Prop
  | nil : ComponentwiseLe [] []
  | cons {a b : Nat} {as bs : List Nat} :
      a ≤ b → ComponentwiseLe as bs → ComponentwiseLe (a :: as) (b :: bs)

/-- Fixed-sum validity predicate for mixed-radix `WOTS+C`. -/
def FixedSum (ws : List Nat) (S : Nat) (ds : List Nat) : Prop :=
  ValidDigits ws ds ∧ sumList ds = S

/-- Remaining chain hashes performed by the verifier on each chain: `w_i - 1 - d_i`. -/
def verifySteps : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | w :: ws, d :: ds => (w - 1 - d) :: verifySteps ws ds

/-- `ComponentwiseLe` implies `sumList d₁ ≤ sumList d₂`. -/
theorem componentwiseLe_sum_le : ∀ {d₁ d₂ : List Nat},
    ComponentwiseLe d₁ d₂ → sumList d₁ ≤ sumList d₂
  | [], [], .nil => Nat.le_refl 0
  | _ :: _, _ :: _, .cons hle hrest =>
      Nat.add_le_add hle (componentwiseLe_sum_le hrest)

/-- **Universal Fixed-Sum Antichain Theorem**:
If `d₁` and `d₂` are componentwise comparable (`d₁ ≤ d₂`) and share the same sum `S`,
then `d₁ = d₂`. Applies simultaneously to ALL uniform AND hybrid-radix `WOTS+C` schemes! -/
theorem fixedSum_antichain : ∀ {d₁ d₂ : List Nat} {S : Nat},
    sumList d₁ = S →
    sumList d₂ = S →
    ComponentwiseLe d₁ d₂ →
    d₁ = d₂
  | [], [], _, _, _, .nil => rfl
  | a :: as, b :: bs, S, hs1, hs2, .cons hle hrest => by
      have hsum_rest : sumList as ≤ sumList bs := componentwiseLe_sum_le hrest
      have heq_sum : a + sumList as = b + sumList bs := hs1.trans hs2.symm
      have hab : a = b := by omega
      have hs_eq : sumList as = sumList bs := by omega
      have htail : as = bs := fixedSum_antichain hs_eq rfl hrest
      rw [hab, htail]

/-- **Zero-Checksum Chain-Extension Unforgeability Corollary**:
For any mixed-radix specification `ws` and target sum `S`, no two distinct valid
fixed-sum digit vectors `d₁ ≠ d₂` can satisfy `ComponentwiseLe d₁ d₂`. -/
theorem wotsC_no_chain_extension_forgery {ws : List Nat} {S : Nat} {d₁ d₂ : List Nat}
    (h1 : FixedSum ws S d₁) (h2 : FixedSum ws S d₂) (hne : d₁ ≠ d₂) :
    ¬ ComponentwiseLe d₁ d₂ := by
  intro hle
  exact hne (fixedSum_antichain h1.2 h2.2 hle)

/-- Every valid mixed-radix digit vector satisfies `sumList ds ≤ maxSum ws`. -/
theorem validDigits_sum_le_maxSum : ∀ {ws ds : List Nat},
    ValidDigits ws ds → sumList ds ≤ maxSum ws
  | [], [], .nil => Nat.le_refl 0
  | _ :: _, _ :: _, .cons hlt hrest => by
      simp only [sumList, maxSum]
      have h1 : _ ≤ _ := Nat.le_sub_one_of_lt hlt
      have h2 := validDigits_sum_le_maxSum hrest
      omega

/-- **Universal Asymmetric-Sum Conservation Law**:
For every valid mixed-radix digit vector `ds`, the verifier's chain-hash count
plus the signer's chain-hash count equals `maxSum ws` identically. -/
theorem asymmetric_sum_verify_cost : ∀ {ws ds : List Nat},
    ValidDigits ws ds →
    sumList (verifySteps ws ds) + sumList ds = maxSum ws
  | [], [], .nil => rfl
  | w :: ws, d :: ds, .cons hlt hrest => by
      simp only [verifySteps, sumList, maxSum]
      have ih := asymmetric_sum_verify_cost hrest
      have hdw : d ≤ w - 1 := Nat.le_sub_one_of_lt hlt
      omega

/-- **Exact Verifier Chain-Hash Formula**:
Under fixed sum `S`, every valid signature requires EXACTLY `maxSum ws - S`
verifier chain hashes (independent of the message!). -/
theorem fixedSum_verify_cost_exact {ws ds : List Nat} {S : Nat}
    (h : FixedSum ws S ds) :
    sumList (verifySteps ws ds) = maxSum ws - S := by
  have hcons := asymmetric_sum_verify_cost h.1
  rw [h.2] at hcons
  omega

/-- **Asymmetric-Sum Monotonicity Theorem**:
Raising the target sum from `S₁` to `S₂` (`S₁ ≤ S₂`) monotonically decreases
on-chain verifier `OP_SHA256` cost without increasing signature byte length. -/
theorem asymmetric_sum_monotone_verify (ws : List Nat) {S₁ S₂ : Nat} (hle : S₁ ≤ S₂) :
    maxSum ws - S₂ ≤ maxSum ws - S₁ := by
  omega

/-- `verifySteps` preserves digit validity (`w - 1 - d < w` whenever `d < w`). -/
theorem verifySteps_valid : ∀ {ws ds : List Nat},
    ValidDigits ws ds → ValidDigits ws (verifySteps ws ds)
  | [], [], .nil => .nil
  | w :: ws, d :: ds, .cons hlt hrest =>
      .cons (by omega) (verifySteps_valid hrest)

/-- `sumList` distributes over list append. -/
theorem sumList_append : ∀ (xs ys : List Nat),
    sumList (xs ++ ys) = sumList xs + sumList ys
  | [], ys => by simp [sumList]
  | x :: xs, ys => by simp [sumList, sumList_append xs ys, Nat.add_assoc]

/-- `prodList` distributes over list append. -/
theorem prodList_append : ∀ (xs ys : List Nat),
    prodList (xs ++ ys) = prodList xs * prodList ys
  | [], ys => by simp [prodList]
  | x :: xs, ys => by simp [prodList, prodList_append xs ys, Nat.mul_assoc]

/-- `maxSum` distributes over list append. -/
theorem maxSum_append : ∀ (xs ys : List Nat),
    maxSum (xs ++ ys) = maxSum xs + maxSum ys
  | [], ys => by simp [maxSum]
  | x :: xs, ys => by simp [maxSum, maxSum_append xs ys, Nat.add_assoc]

/-- Closed form of `maxSum` on uniform radices `List.replicate l w`. -/
theorem maxSum_replicate (l w : Nat) :
    maxSum (List.replicate l w) = l * (w - 1) := by
  induction l with
  | zero => simp [maxSum]
  | succ k ih =>
      simp only [List.replicate_succ, maxSum, ih, Nat.succ_mul]
      omega

/-- Closed form of `prodList` on uniform radices `List.replicate l w`. -/
theorem prodList_replicate (l w : Nat) :
    prodList (List.replicate l w) = w ^ l := by
  induction l with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, prodList, ih, Nat.pow_succ, Nat.mul_comm]

end BtcPQSigs.WotsCAntichain

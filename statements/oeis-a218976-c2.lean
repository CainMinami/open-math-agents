-- corrects: oeis-a218976
import Mathlib

/-!
# A greedy lower bound for the trailing zeros of factorials (OEIS A218976)

Source: OEIS A218976, name: "a(n) is the smallest positive integer such that 10^(2 + floor(k/a(1)) +
floor(k/a(2)) + ... + floor(k/a(n))) divides (k+9)! for all k > 0." Comments: "This sequence is
infinite and increasing, with 1/a(1) + 1/a(2) + ... = 1/4. Conjecture: All terms except a(5) are 1
mod 5."

**What was wrong.** The earlier file did not ask that the sequence increases. The program of the
entry looks for a(n) only above a(n-1). Without this condition the number 241 is taken twice, so the
fifth term is 241 and not 242, and all later terms are changed.

**What changed.** a(n) is the smallest admissible integer that is larger than a(n-1).

Notes.
* `Admissible l` says that the divisibility holds for the terms in the list l. The list `f m` holds
  the first m terms.
* If no admissible integer existed, `sInf` would give 0. The entry says that the sequence is
  infinite, so this does not happen.
* The first nine terms of this definition were recomputed (for k < 30000): 6, 16, 116, 241, 242,
  491, 991, 2491, 3331, as in the entry. All 33 terms of the entry except a(5) = 242 are 1 mod 5.
-/

namespace OMA.S_oeis_a218976_c2

/-- `10^(2 + ∑ ⌊k/d⌋)`, with the sum over `d` in `l`, divides `(k+9)!` for all `k > 0`. -/
def Admissible (l : List ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → 10 ^ (2 + (l.map fun d => k / d).sum) ∣ (k + 9).factorial

/-- The list of the first `m` terms. Each new term is the smallest integer that is larger than
all earlier terms and keeps the list admissible. -/
noncomputable def f : ℕ → List ℕ
  | 0 => []
  | m + 1 => f m ++ [sInf {x : ℕ | 0 < x ∧ (∀ y ∈ f m, y < x) ∧ Admissible (f m ++ [x])}]

/-- A218976, counted from `n = 1`. -/
noncomputable def a (n : ℕ) : ℕ := (f n).getD (n - 1) 0

/-- **Conjecture (A218976).** Every term except `a(5)` is `1` modulo `5`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 5 → a n % 5 = 1 := by
  sorry

end OMA.S_oeis_a218976_c2

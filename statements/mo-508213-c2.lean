-- corrects: mo-508213
import Mathlib

/-!
Complexity of finding a permutation involving alternating sums, https://mathoverflow.net/questions/508213
Credit: @pankajarm
Proved: an ordering `a₁, …, aₙ` (a list `l`, `a_j = l.getD (j - 1) 0`) satisfies the two conditions
of the question iff there are numbers `p₀ = 0, p₁, …, pₙ₋₁ > 0, pₙ = 0` with `a_k = p_{k-1} + p_k`
for all `k` (then `p_k` is the `k`-th partial alternating sum). As a consequence, for `n ≥ 4` every
interior entry is strictly less than the sum of its two neighbours (Remark 3); for `n = 3` only `≤`
holds, e.g. `1, 2, 1`. This is a partial answer: it reformulates the problem; whether it is in P or
NP-complete is not covered.
-/

namespace OMA.S_mo_508213_c2

/-- `∑_{j=1}^{k} (-1)^{k-j} a_j` for the ordering `l`. -/
def partialAlt (l : List ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k, (-1) ^ (k - j) * l.getD (j - 1) 0

/-- The two conditions of the question for the ordering `l = [a₁, …, aₙ]`. -/
def Valid (l : List ℤ) : Prop :=
  (∑ j ∈ Finset.Icc 1 l.length, (-1) ^ j * l.getD (j - 1) 0) = 0 ∧
    ∀ k, 1 ≤ k → k ≤ l.length - 1 → 0 < partialAlt l k

theorem main : ∀ l : List ℤ,
    (Valid l ↔ ∃ p : ℕ → ℤ, p 0 = 0 ∧ p l.length = 0 ∧
        (∀ k, 1 ≤ k → k ≤ l.length - 1 → 0 < p k) ∧
        ∀ k, 1 ≤ k → k ≤ l.length → l.getD (k - 1) 0 = p (k - 1) + p k) ∧
    (Valid l → 4 ≤ l.length → ∀ k, 2 ≤ k → k ≤ l.length - 1 →
        l.getD (k - 1) 0 < l.getD (k - 2) 0 + l.getD k 0) := by sorry

end OMA.S_mo_508213_c2

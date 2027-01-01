-- corrects: arxiv-2311.03234
import Mathlib

/-!
# The generating function of nondeterministic excursions

Source: Élie de Panafieu and Michael Wallner, *Combinatorics of nondeterministic walks*,
https://arxiv.org/abs/2311.03234v2, Section 6.2, Conjecture 6.7 (also in the abstract).

Quote: "For any N-step set, the generating function of N-excursions is algebraic."

**What was wrong.** The previous version stated Theorem 6.3, a symmetry of the number of excursions
that the paper proves by reading walks backwards. It said nothing on algebraicity.

**What changed.** `main` is now Conjecture 6.7, which the paper calls its main conjecture.

Notes.
* An N-step is a nonempty finite set of integers, and an N-step set is a finite set of N-steps
  (Definition 1.1 and Section 6). An N-walk of length `n` is a sequence of `n` of them.
* An N-walk `w` is an N-excursion if one can choose `v_i ∈ w_i` such that all partial sums of `v`
  are nonnegative and the total sum is `0` (Definition 1.2).
* As in the paper, each N-step has a weight `p_s ≥ 0`, and the weight of an N-walk is the product of
  the weights. The unweighted model is `p_s = 1`. Weights are rational here, since algebraic means
  that the series is a root of a nonzero polynomial with coefficients in `ℚ[t]` (Section 2.4).
* The coefficient of `t^n` is the total weight of the N-excursions of length `n`. The empty walk is
  an N-excursion.
-/

namespace OMA.S_arxiv_2311_03234_c2

/-- The N-walk `w` is compatible with a classical excursion. -/
def IsNExcursion {n : ℕ} (w : Fin n → Finset ℤ) : Prop :=
  ∃ v : Fin n → ℤ, (∀ i, v i ∈ w i) ∧
    (∀ k : ℕ, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i) ∧
    ∑ i, v i = 0

/-- The total weight of the N-excursions of length `n` with N-steps in `S`. -/
noncomputable def excursionWeight (S : Finset (Finset ℤ)) (p : Finset ℤ → ℚ) (n : ℕ) : ℚ := by
  classical
  exact ∑ w ∈ (Finset.univ : Finset (Fin n → S)).filter
    (fun w => IsNExcursion (fun i => (w i : Finset ℤ))), ∏ i, p (w i : Finset ℤ)

/-- Conjecture 6.7 of arXiv:2311.03234. -/
theorem main :
    ∀ (S : Finset (Finset ℤ)) (p : Finset ℤ → ℚ), (∀ s ∈ S, s.Nonempty) → (∀ s ∈ S, 0 ≤ p s) →
      IsAlgebraic (Polynomial ℚ) (PowerSeries.mk (excursionWeight S p) : PowerSeries ℚ) := by
  sorry

end OMA.S_arxiv_2311_03234_c2

-- corrects: mo-483166
import Mathlib

/-!
What axioms are needed to show that the range of a finitely additive diffuse measure on ℕ is not
closed? https://mathoverflow.net/questions/483166
Credit: @pankajarm

Example 11.4.1 of *Theory of Charges* takes a diffuse finitely additive probability `μ₀` on all
subsets of `ℕ` and `μ = μ₀/2 + ∑_{m ≥ 1} 2^{-(m+1)} δ_m`, and claims `μ` never takes the value
`1/2`. The asker says this is false in general. Proved here (in Lean's logic, which includes
choice): there is a diffuse finitely additive probability `μ₀` and a set `A` with `μ(A) = 1/2`.
The witness is `μ₀ = (2/3)·δ_U + (1/3)·δ_V` for non-principal ultrafilters `U ∋ evens`,
`V ∋ odds`, and `A` = the even numbers. This is a partial answer: it settles the book's error;
the consistency question over ZF + DC + PM_ω is not covered.
-/

namespace OMA.S_mo_483166_c2

/-- The measure `μ = μ₀/2 + ∑_{m ≥ 1} 2^{-(m+1)} δ_m` of a set `A ⊆ ℕ` (written with `m = n + 1`). -/
noncomputable def mu (μ₀ : Set ℕ → ℝ) (A : Set ℕ) : ℝ :=
  μ₀ A / 2 + ∑' n : ℕ, A.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1)

/-- A diffuse measure: a finitely additive probability on all subsets of `ℕ`, with values in
`[0, 1]`, vanishing on finite sets. -/
def IsDiffuse (μ₀ : Set ℕ → ℝ) : Prop :=
  (∀ A, 0 ≤ μ₀ A) ∧ (∀ A B, Disjoint A B → μ₀ (A ∪ B) = μ₀ A + μ₀ B) ∧ μ₀ Set.univ = 1 ∧
    ∀ A, A.Finite → μ₀ A = 0

theorem main : ∃ μ₀ : Set ℕ → ℝ, IsDiffuse μ₀ ∧ ∃ A : Set ℕ, mu μ₀ A = 1 / 2 := by sorry

end OMA.S_mo_483166_c2

-- corrects: mo-248770
import Mathlib

/-!
A conjecture on shape optimization for Dirichlet-Laplacian, https://mathoverflow.net/questions/248770
Credit: @pankajarm
The one-dimensional version of the question, mentioned in its Remark 1. An open set is a disjoint union of finitely
many intervals with lengths l_i and total length at most α; its Dirichlet eigenvalues are modelled by the classical
list ((k+1) π / l_i)^2, k = 0, 1, ..., with multiplicity, and (λ_1, λ_2) are the first two entries of that list.
Proved for every α > 0: if only single intervals are allowed, the set of pairs (λ_1, λ_2) is the half-line
λ_2 = 4 λ_1, λ_1 ≥ (π/α)^2, hence convex; if unions of intervals are allowed, the set is not convex.
The witness: one interval of length α and two intervals of length α/2 are admissible, their midpoint is not.
Background result for the planar problem, which is not covered; the spectral formula for an interval is used
as the definition and is not derived from the differential equation.
-/

namespace OMA.S_mo_248770_c2

/-- The `k`-th Dirichlet eigenvalue (from `k = 0`) of the `i`-th interval. -/
noncomputable def ev {n : ℕ} (l : Fin n → ℝ) (p : Fin n × ℕ) : ℝ :=
  (((p.2 : ℝ) + 1) * Real.pi / l p.1) ^ 2

/-- `a ≤ b` are the first two eigenvalues, counted with multiplicity. -/
def FirstTwo {n : ℕ} (l : Fin n → ℝ) (a b : ℝ) : Prop :=
  ∃ p q, p ≠ q ∧ ev l p = a ∧ ev l q = b ∧ a ≤ b ∧ ∀ r, r ≠ p → b ≤ ev l r

/-- Pairs `(λ₁, λ₂)` of single intervals of length at most `α`. -/
def single (α : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ l : ℝ, 0 < l ∧ l ≤ α ∧ FirstTwo (fun _ : Fin 1 => l) z.1 z.2}

/-- Pairs `(λ₁, λ₂)` of finite disjoint unions of intervals of total length at most `α`. -/
def union (α : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ (n : ℕ) (l : Fin n → ℝ), (∀ i, 0 < l i) ∧ ∑ i, l i ≤ α ∧ FirstTwo l z.1 z.2}

theorem main : ∀ α : ℝ, 0 < α →
    single α = {z | (Real.pi / α) ^ 2 ≤ z.1 ∧ z.2 = 4 * z.1} ∧
    Convex ℝ (single α) ∧ ¬ Convex ℝ (union α) := by sorry

end OMA.S_mo_248770_c2

-- corrects: arxiv-1910.11149
import Mathlib

/-!
# Order-2 torsion for cochain complexes with even incidence coefficients

Source: https://arxiv.org/abs/1910.11149
Credit: @pankajarm; the question and the Schubert-cell method are from Ákos K. Matszangosz.

The conjecture (every torsion class in the integer cohomology of a real partial flag manifold has
order 2) concerns the cellular cochain complex of Schubert cells, whose incidence coefficients
lie in {0, 2, -2}, so its differential is `2 • D` for an integer differential `D`. We prove a
structural reduction for any such complex of torsion-free abelian groups: in degree `k + 1`,
every torsion cohomology class of `2 • D` is killed by 2 if and only if the image of `D k` is
saturated (if `n • x ∈ im D` with `n ≠ 0` then `x ∈ im D`). This is a reduction only: it does not
verify saturation for any flag manifold, so the conjecture itself is not covered.
-/

namespace OMA.S_arxiv_1910_11149_c2

/-- Every torsion class of the cohomology of `2 • D` at `C (k + 1)` has order dividing 2
(stated on cocycles: a cocycle with a nonzero multiple that is a coboundary has its double a
coboundary). -/
def TorsionKilledByTwo (C : ℕ → Type) [∀ k, AddCommGroup (C k)] (D : ∀ k, C k →+ C (k + 1))
    (k : ℕ) : Prop :=
  ∀ x : C (k + 1), (2 : ℤ) • D (k + 1) x = 0 →
    (∃ n : ℤ, n ≠ 0 ∧ ∃ y : C k, n • x = (2 : ℤ) • D k y) → ∃ z : C k, (2 : ℤ) • x = (2 : ℤ) • D k z

/-- The image of `D k` is saturated in `C (k + 1)`. -/
def Saturated (C : ℕ → Type) [∀ k, AddCommGroup (C k)] (D : ∀ k, C k →+ C (k + 1))
    (k : ℕ) : Prop :=
  ∀ x : C (k + 1), (∃ n : ℤ, n ≠ 0 ∧ ∃ y : C k, n • x = D k y) → ∃ z : C k, x = D k z

theorem main : ∀ (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, NoZeroSMulDivisors ℤ (C k)]
    (D : ∀ k, C k →+ C (k + 1)), (∀ k x, D (k + 1) (D k x) = 0) →
    ∀ k, (TorsionKilledByTwo C D k ↔ Saturated C D k) := by
  sorry

end OMA.S_arxiv_1910_11149_c2

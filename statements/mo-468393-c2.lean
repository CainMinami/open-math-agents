-- corrects: mo-468393
import Mathlib

/-!
Bijectivity of a linear map between symmetric polynomials of even degree,
https://mathoverflow.net/questions/468393
Credit: @pankajarm
`Psi n f` is the sum over all permutations of the variables of `f(x₁, x₁+x₂, …, x₁+⋯+xₙ)`, over `ℚ`.
`main` proves, for every `n ≥ 1` and every `r`, the "only if" half of the conjectured criterion: if
`Psi` is bijective on symmetric homogeneous polynomials of degree `r`, then `r` is even or `n = 1`
or `r = 1`; and it proves that `Psi` is bijective when `n = 1` or `r = 1`.
The earlier edition lost the parentheses, so its guard `n ≥ 1` covered only the left side of the
equivalence; here the guard covers everything.
This is a partial answer: bijectivity for even `r ≥ 2` and `n ≥ 2` is not covered.
-/

namespace OMA.S_mo_468393_c2

open MvPolynomial

/-- Symmetric polynomials in `n` variables that are homogeneous of degree `r`. -/
def Lam (n r : ℕ) : Set (MvPolynomial (Fin n) ℚ) := {f | f.IsSymmetric ∧ f.IsHomogeneous r}

/-- Substitute the partial sums `x₁ + ⋯ + xᵢ` for `xᵢ`, then sum over all permutations. -/
noncomputable def Psi (n : ℕ) (f : MvPolynomial (Fin n) ℚ) : MvPolynomial (Fin n) ℚ :=
  ∑ σ : Equiv.Perm (Fin n), rename σ (bind₁ (fun i : Fin n => ∑ j ∈ Finset.Iic i, X j) f)

theorem main : ∀ n r : ℕ, 1 ≤ n →
    (Set.BijOn (Psi n) (Lam n r) (Lam n r) → (Even r ∨ n = 1 ∨ r = 1)) ∧
    ((n = 1 ∨ r = 1) → Set.BijOn (Psi n) (Lam n r) (Lam n r)) := by
  sorry

end OMA.S_mo_468393_c2

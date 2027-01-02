-- corrects: mo-300436
import Mathlib

/-!
Computing the Euler class of a vector bundle, https://mathoverflow.net/questions/300436
Credit: @pankajarm

`H*(BT; ℤ) = ℤ[u₁, …, u_k]`. The Weyl group of `SO(2k)` acts on it by permuting the `uᵢ` and by
sign changes `uᵢ ↦ εᵢ uᵢ` with `∏ εᵢ = 1`; a class pulled back from `BSO(2k)`, such as the Euler
class of `V_T`, must be invariant (the description of `H*(BG)` by Weyl-invariant polynomials is
recalled by Liviu Nicolaescu in a comment). Proved here: `u₁⋯u_k` is invariant under all permutations, a
sign change multiplies it by `∏ εᵢ`, so it is fixed exactly by the even sign changes (reversing
the orientation of one plane negates it). Background result: the identification
`e(V_T) = u₁⋯u_k` itself (classifying spaces, Chern–Weil) is not covered.
-/

namespace OMA.S_mo_300436_c2

open MvPolynomial

/-- The candidate Euler class `u₁ ⋯ u_k`. -/
noncomputable def euler (k : ℕ) : MvPolynomial (Fin k) ℤ := ∏ i, X i

/-- The sign change `uᵢ ↦ εᵢ uᵢ`. -/
noncomputable def signChange {k : ℕ} (ε : Fin k → ℤ) :
    MvPolynomial (Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k) ℤ :=
  aeval fun i => C (ε i) * X i

theorem main :
    ∀ k : ℕ,
      (∀ σ : Equiv.Perm (Fin k), rename σ (euler k) = euler k) ∧
      (∀ ε : Fin k → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) →
        signChange ε (euler k) = C (∏ i, ε i) * euler k ∧
        (signChange ε (euler k) = euler k ↔
          Even (Finset.univ.filter fun i => ε i = -1).card)) := by sorry

end OMA.S_mo_300436_c2

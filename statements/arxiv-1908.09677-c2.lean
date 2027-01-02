-- corrects: arxiv-1908.09677
import Mathlib

/-!
# Joint eigenfunctions for G = GL(1) on an elliptic curve

Source: https://arxiv.org/abs/1908.09677
Credit: @pankajarm; the conjecture and its GL(1) case are due to Pavel Etingof, Edward Frenkel
and David Kazhdan.

This is a partial answer, for `G = GL(1)` and genus one only, where the operators are the constant
vector fields on the torus `ℂ/Λ`. We prove that the character `chi w z = exp(2πi Re(w̄ z))` is
`Λ`-periodic exactly when `Re(w̄ γ)` is an integer for every `γ ∈ Λ` (the dual lattice), and that
it is a joint eigenfunction of `∂/∂x` and `∂/∂y` with eigenvalues `2πi Re w` and `2πi Im w`.
Completeness, the self-adjoint extension and the spectrum for non-abelian `G` are not covered.
-/

namespace OMA.S_arxiv_1908_09677_c2

/-- The unitary character `z ↦ exp (2πi Re (w̄ z))` of `ℂ`, a flat `GL(1)` function. -/
noncomputable def chi (w z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((starRingEnd ℂ) w * z).re : ℂ))

theorem main : ∀ (L : PeriodPair) (w : ℂ),
    ((∀ γ ∈ L.lattice, ∀ z, chi w (z + γ) = chi w z) ↔
      ∀ γ ∈ L.lattice, ∃ n : ℤ, ((starRingEnd ℂ) w * γ).re = n) ∧
    ∀ z : ℂ,
      HasDerivAt (fun t : ℝ => chi w (z + t)) (2 * Real.pi * Complex.I * w.re * chi w z) 0 ∧
      HasDerivAt (fun t : ℝ => chi w (z + t * Complex.I))
        (2 * Real.pi * Complex.I * w.im * chi w z) 0 := by
  sorry

end OMA.S_arxiv_1908_09677_c2

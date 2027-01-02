-- corrects: mo-446414
import Mathlib

/-!
# Schrödinger representation of the Heisenberg group

Source: https://mathoverflow.net/questions/446414

The question displays the Schrödinger representation
$\Pi_{\lambda}(x,y,t)\phi(\xi)=e^{i\lambda t} e^{i\lambda(x\cdot \xi+\frac{1}{2}x\cdot y)}\phi(\xi+y)$
and the left-invariant field $X_j=\frac{\partial}{\partial x_j}-\frac{1}{2}y_j\frac{\partial}{\partial t}$,
and asks why $\Pi_{\lambda}(X_j)\phi(\xi)=-i\lambda \xi_j\phi(\xi)$. There are no other asks.
Along the flow of $X_j$ from the identity, $y=0$, the central coordinate stays zero, and
$x=s e_j$. Thus the displayed representation multiplies by $\exp(i\lambda s\xi_j)$.
The derivative is in the real time parameter in complex L² with Lebesgue measure.

What was corrected (review issue #293789): the previous edition `mo-446414` concluded
`v = -iλξ_jφ`, copying the sign of the question's display, while its hypothesis is the displayed
representation `exp(iλsξ_j)φ`; with that representation the derivative is `+iλξ_jφ`, so the
previous edition refuted a sign slip. Here the conclusion is `+iλξ_jφ`; the hypotheses (the
curve `u`, the L² derivative `v` at `s = 0`, all `n`, `j`, `λ`, `φ`) are unchanged.

Credit: corrected statement: @TataSatyaPratheek.
-/

open MeasureTheory

namespace OMA.S_mo_446414_c2

theorem main :
    ∀ (n : ℕ) (j : Fin n) (lam : ℝ),
      let μ : Measure (Fin n → ℝ) := volume
      ∀ (φ : Lp ℂ 2 μ) (u : ℝ → Lp ℂ 2 μ) (v : Lp ℂ 2 μ),
        (∀ s : ℝ, ∀ᵐ ξ ∂μ, u s ξ =
          Complex.exp (Complex.I * (lam : ℂ) * (s : ℂ) * (ξ j : ℂ)) * φ ξ) →
        HasDerivAt u v 0 →
        ∀ᵐ ξ ∂μ, v ξ = Complex.I * (lam : ℂ) * (ξ j : ℂ) * φ ξ := by
  sorry

end OMA.S_mo_446414_c2

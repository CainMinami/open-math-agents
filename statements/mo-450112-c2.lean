-- corrects: mo-450112
import Mathlib

/-!
Hilbert's 13th Problem and series solutions for the reduced sextic, septic, and octic?,
https://mathoverflow.net/questions/450112
Credit: @pankajarm
Background result on question 1 (which class of functions): a root function of the reduced sextic
x^6 + (x+p)(x+q) = 0 over ℂ exists, and if no regularity is asked, every function r(p,q), in
particular every root function, is g(φ(p) + ψ(q)) with fixed additive φ, ψ : ℂ → ℂ and one-variable g.
Proof idea (classical remark behind Hilbert's 13th): ℂ × ℂ ≅ ℂ as ℚ-vector spaces (both have rank
continuum). This holds for all r, so it says nothing specific about the sextic; the continuous,
analytic or algebraic versions of question 1 and question 2 on the series are not covered.
-/

namespace OMA.S_mo_450112_c2

/-- `x` is a root of the reduced sextic with parameters `p`, `q`. -/
def IsSexticRoot (p q x : ℂ) : Prop := x ^ 6 + (x + p) * (x + q) = 0

theorem main :
    (∃ r : ℂ → ℂ → ℂ, ∀ p q, IsSexticRoot p q (r p q)) ∧
    ∃ φ ψ : ℂ → ℂ, (∀ a b, φ (a + b) = φ a + φ b) ∧ (∀ a b, ψ (a + b) = ψ a + ψ b) ∧
      ∀ r : ℂ → ℂ → ℂ, ∃ g : ℂ → ℂ, ∀ p q, r p q = g (φ p + ψ q) := by sorry

end OMA.S_mo_450112_c2

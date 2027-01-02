-- corrects: mo-47778
import Mathlib

/-!
MathOverflow 47778, Question 1 (Wang Tao).
We ask for a nonconstant u to exclude the constant representations,
and require ordinary division everywhere. Both derivative inequalities
remain weak. A negative answer also rules out a general exact construction.
-/
namespace OMA.S_mo_47778_c2

theorem main :
    ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f →
      ∃ (Ψ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (u : ℝ → ℝ),
        ContDiff ℝ 1 Ψ ∧ ContDiff ℝ 1 w ∧ ContDiff ℝ 1 u ∧
        (∀ x, u x ≠ 0) ∧ (∃ a b, u a ≠ u b) ∧
        (∀ x y : ℝ, u (f (x,y)) = u x * Ψ (w (x,y) / u x)) ∧
        (∀ x : ℝ, 0 ≤ deriv u x) ∧
        (∀ x y : ℝ, 0 ≤ deriv (fun z : ℝ => w (x,z)) y) := by sorry

end OMA.S_mo_47778_c2

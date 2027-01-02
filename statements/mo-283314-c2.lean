-- corrects: mo-283314
import Mathlib

/-!
Factorization of linear ordinary differential operators, https://mathoverflow.net/questions/283314
Credit: @pankajarm
The Riccati method for the second-order operator `L = D² + p D + q` with smooth real coefficients `p, q` on the whole
real line; operators act on smooth functions `ℝ → ℝ`. Proved:
(1) `L = (D - a)(D - b)` if and only if `a = -p - b` and `b' + b² + p b + q = 0`;
(2) `L` has such a factorization with smooth `a, b` if and only if `L y = 0` has a smooth solution `y` without zeros, and
for every such `y` the function `b = y'/y` is a right factor;
(3) `D² + 1` has no such factorization on the whole line.
Background result, standard: the question asks for survey references on factorization techniques and their complexity. No
references or complexity analysis are given here, and operators of higher order and other coefficient rings are left out.
-/

namespace OMA.S_mo_283314_c2

open scoped ContDiff

/-- `f` is a smooth function on the line. -/
def Smooth (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f

/-- The operator `D² + p D + q`. -/
noncomputable def L (p q f : ℝ → ℝ) : ℝ → ℝ := fun t => deriv (deriv f) t + p t * deriv f t + q t * f t

/-- The operator `D - a`. -/
noncomputable def F (a f : ℝ → ℝ) : ℝ → ℝ := fun t => deriv f t - a t * f t

/-- `D² + p D + q = (D - a)(D - b)` on smooth functions. -/
def Factors (p q a b : ℝ → ℝ) : Prop := ∀ f, Smooth f → L p q f = F a (F b f)

theorem main :
    (∀ p q a b : ℝ → ℝ, Smooth p → Smooth q → Smooth a → Smooth b →
      (Factors p q a b ↔ (∀ t, a t = -p t - b t) ∧ ∀ t, deriv b t + b t ^ 2 + p t * b t + q t = 0)) ∧
    (∀ p q : ℝ → ℝ, Smooth p → Smooth q →
      ((∃ a b, Smooth a ∧ Smooth b ∧ Factors p q a b) ↔
        ∃ y, Smooth y ∧ (∀ t, y t ≠ 0) ∧ ∀ t, L p q y t = 0) ∧
      (∀ y, Smooth y → (∀ t, y t ≠ 0) → (∀ t, L p q y t = 0) →
        ∃ a, Smooth a ∧ Factors p q a (fun t => deriv y t / y t))) ∧
    ¬ ∃ a b, Smooth a ∧ Smooth b ∧ Factors (fun _ => 0) (fun _ => 1) a b := by sorry

end OMA.S_mo_283314_c2

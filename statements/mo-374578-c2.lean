-- corrects: mo-374578
import Mathlib.Init

/-!
Vertical vectors and fundamental fields, https://mathoverflow.net/questions/374578
Credit: @pankajarm
Partial answer following Dmitri Pavlov's distinction between a fibre and its
sections. Given pointwise trivializations of the vertical fibres by A, every
set-theoretic section has a unique coefficient function into A. For a total
space with two distinct points, all sections come from constant coefficients
exactly when A has at most one element. This concerns arbitrary sections
and makes no claim about smoothness or Lie brackets.
-/

namespace OMA.S_mo_374578_c2

theorem main : ∀ (P A : Type) (V : P → Type) (e : ∀ p, A → V p)
    (d : ∀ p, V p → A),
    (∀ p a, d p (e p a) = a) → (∀ p v, e p (d p v) = v) →
    (∀ s : ∀ p, V p, ∃ f : P → A,
      (∀ p, s p = e p (f p)) ∧ ∀ g : P → A, (∀ p, s p = e p (g p)) → g = f) ∧
    (∀ x y : P, x ≠ y →
      ((∀ s : ∀ p, V p, ∃ a, ∀ p, s p = e p a) ↔ ∀ a b : A, a = b)) := by sorry

end OMA.S_mo_374578_c2

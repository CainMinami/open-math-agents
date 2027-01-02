-- corrects: mo-212334
import Mathlib.Init

/-!
An exceptional ray in the cone of curves, https://mathoverflow.net/questions/212334
Credit: @pankajarm
Background for Jason Starr's observation in a rank-two rational numerical
model. Use pulled-back ample degree x and negative exceptional degree y.
Assume generators of nonnegative x, with y nonnegative at x = 0, including
the fiber line (0,1). The vertical face is an extremal ray, negative off zero
for canonical degree κx − (r−1)y when r > 1. This finite-combination argument
does not prove the geometric inputs or deal with the closed real cone.
-/

namespace OMA.S_mo_212334_c2

inductive Cone (G : Rat → Rat → Prop) : Rat → Rat → Prop where
  | zero : Cone G 0 0
  | step (x y u v t : Rat) : Cone G x y → G u v → 0 ≤ t →
      Cone G (x + t*u) (y + t*v)

theorem main : ∀ (G : Rat → Rat → Prop), G 0 1 →
    (∀ x y, G x y → 0 ≤ x ∧ (x = 0 → 0 ≤ y)) →
    (∀ y, Cone G 0 y ↔ 0 ≤ y) ∧
    (∀ x y u v, Cone G x y → Cone G u v → x + u = 0 →
      x = 0 ∧ u = 0 ∧ 0 ≤ y ∧ 0 ≤ v) ∧
    (∀ κ r x y : Rat, 1 < r → Cone G x y → x = 0 → y ≠ 0 →
      κ*x - (r-1)*y < 0) := by sorry

end OMA.S_mo_212334_c2

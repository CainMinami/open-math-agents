-- corrects: mo-280912
import Mathlib

/-!
For finite joint laws written as marginal times conditional kernel, the
quantity is a mixed ℓ¹(Y; ℓ²(X)) norm after square-root weighting.
Kernels specify versions even on null rows. The zero criterion explains
the failure of separation for joint laws. The two bounds use unhalved
total variation and reduce to L ≤ D and D² ≤ |Y| L for a common marginal.
https://mathoverflow.net/questions/280912
-/
namespace OMA.S_mo_280912_c2
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y]

def Law (a : X → ℝ) : Prop := (∀ x, 0 ≤ a x) ∧ ∑ x, a x = 1

noncomputable def D (a : X → ℝ) (p q : X → Y → ℝ) : ℝ :=
  ∑ y, Real.sqrt (∑ x, a x * (p x y - q x y)^2)

noncomputable def jointL1 (a b : X → ℝ) (p q : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, |a x * p x y - b x * q x y|

theorem main : ∀ {X Y : Type} [Fintype X] [Fintype Y] (a b : X → ℝ) (p q : X → Y → ℝ)
    (ha : Law a) (hb : Law b) (hp : ∀ x, Law (p x)) (hq : ∀ x, Law (q x)),
    D a p q = (∑ y, ‖(WithLp.toLp 2 (fun x => Real.sqrt (a x) * (p x y - q x y)) :
      EuclideanSpace ℝ X)‖) ∧
    (D a p q = 0 ↔ ∀ x, 0 < a x → p x = q x) ∧
    jointL1 a b p q ≤ D a p q + ∑ x, |a x - b x| ∧
    D a p q ^ 2 ≤ Fintype.card Y * (jointL1 a b p q + ∑ x, |a x - b x|) := by sorry

end OMA.S_mo_280912_c2

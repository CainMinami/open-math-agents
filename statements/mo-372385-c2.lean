-- corrects: mo-372385
import Mathlib

/-!
https://mathoverflow.net/questions/372385
The two coefficients a and 1-a let us test a sum separately in each ideal.
Only pairs for which such coefficients do not exist can obstruct preservation.
-/

namespace OMA.S_mo_372385_c2

def SeparablePair {R : Type} [CommRing R] (I J : Ideal R) (i j : R) : Prop :=
  ∃ a : R, a * j ∈ I ∧ (1 - a) * i ∈ J

theorem main : ∀ (R : Type) [CommRing R] (I J : Ideal R),
    (I.IsPrime → J.IsPrime →
      ((I ⊔ J).IsPrime ↔ (I ⊔ J) ≠ ⊤ ∧
        ∀ i ∈ I, ∀ j ∈ J, ¬ SeparablePair I J i j →
          ∀ x y : R, x * y = i + j → x ∈ I ⊔ J ∨ y ∈ I ⊔ J)) ∧
    (I.IsRadical → J.IsRadical →
      ((I ⊔ J).IsRadical ↔
        ∀ i ∈ I, ∀ j ∈ J, ¬ SeparablePair I J i j →
          ∀ x : R, x ^ 2 = i + j → x ∈ I ⊔ J)) ∧
    ((∀ i ∈ I, ∀ j ∈ J, SeparablePair I J i j) →
      (I.IsPrime → J.IsPrime → I ⊔ J ≠ ⊤ → (I ⊔ J).IsPrime) ∧
      (I.IsRadical → J.IsRadical → (I ⊔ J).IsRadical)) := by sorry

end OMA.S_mo_372385_c2

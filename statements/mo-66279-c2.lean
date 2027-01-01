-- corrects: mo-66279
import Mathlib

/-!
# Regular monomorphisms of schemes

原题 https://mathoverflow.net/questions/66279 询问每个局部闭浸入是否都能
在概形范畴中表示为一对态射的等化子。`IsImmersion` 允许先闭浸入任意
开子概形，再经开浸入映到目标概形，无拟紧性或分离性假设。
-/

namespace OMA.S_mo_66279_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem main : ∀ (Z X : Scheme.{0}) (i : Z ⟶ X), IsImmersion i →
    ∃ (Y : Scheme.{0}) (f g : X ⟶ Y) (w : i ≫ f = i ≫ g),
      Nonempty (IsLimit (Fork.ofι i w)) := by
  sorry

end OMA.S_mo_66279_c2

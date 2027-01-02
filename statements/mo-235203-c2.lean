-- corrects: mo-235203
import Mathlib

/-!
取原问题中附加有限性要求的版本。给出这样的扩环也就回答了不加限制的存在性问题。
其中 R 是有限生成的复代数，A 是 R 关于乘法集 M 的局部化。
原题 https://mathoverflow.net/questions/235203
-/

namespace OMA.S_mo_235203_c2

theorem main :
    ∃ (R A B : Type) (_ : CommRing R) (_ : CommRing A) (_ : CommRing B)
      (_ : Algebra ℂ R) (_ : Algebra R A) (_ : Algebra A B) (M : Submonoid R),
      Algebra.FiniteType ℂ R ∧ IsLocalization M A ∧
      Function.Injective (algebraMap A B) ∧ Algebra.FiniteType A B ∧ IsJacobsonRing B ∧
      ∃ b : B, (∀ (a : A) (u : B), IsUnit u → IsUnit (u + algebraMap A B a * b)) ∧
        b ∉ Ideal.jacobson (⊥ : Ideal B) := by sorry

end OMA.S_mo_235203_c2

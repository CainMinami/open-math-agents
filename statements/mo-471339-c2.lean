-- corrects: mo-471339
import Mathlib

/-!
# MathOverflow 471339

原题 https://mathoverflow.net/questions/471339

保留原题开头写明的原 Drinfeld 元素的中心性。这里没有对扭曲后的
Drinfeld 元素作中心性假设。R 和 J 都是单位，R 还必须交织 Δ 和 Δᵒᵖ。
按原题约定，u 使用 R₂₁，而 w 使用 J 本身。逆元使用原题给出的显式公式。
-/

open HopfAlgebra Bialgebra TensorProduct

namespace OMA.S_mo_471339_c2

noncomputable section

variable {A : Type} [Ring A] [HopfAlgebra ℂ A]

def flip : A ⊗[ℂ] A →ₗ[ℂ] A ⊗[ℂ] A :=
  (TensorProduct.comm ℂ A A).toLinearMap

def comulLeft : A ⊗[ℂ] A →ₗ[ℂ] (A ⊗[ℂ] A) ⊗[ℂ] A :=
  (Coalgebra.comul (R := ℂ)).rTensor A

def comulRight : A ⊗[ℂ] A →ₗ[ℂ] (A ⊗[ℂ] A) ⊗[ℂ] A :=
  (TensorProduct.assoc ℂ A A A).symm.toLinearMap ∘ₗ (Coalgebra.comul (R := ℂ)).lTensor A

def r12 : A ⊗[ℂ] A →ₗ[ℂ] (A ⊗[ℂ] A) ⊗[ℂ] A :=
  (TensorProduct.mk ℂ _ _).flip 1

def r23 : A ⊗[ℂ] A →ₗ[ℂ] (A ⊗[ℂ] A) ⊗[ℂ] A :=
  (TensorProduct.assoc ℂ A A A).symm.toLinearMap ∘ₗ TensorProduct.mk ℂ A _ 1

def r13 : A ⊗[ℂ] A →ₗ[ℂ] (A ⊗[ℂ] A) ⊗[ℂ] A :=
  ((TensorProduct.mk ℂ A A).flip 1).rTensor A

def IsQuasitriangular (R : A ⊗[ℂ] A) : Prop :=
  (∀ a : A, R * Coalgebra.comul a = flip (Coalgebra.comul a) * R) ∧
  comulLeft R = r13 R * r23 R ∧
  comulRight R = r13 R * r12 R

def IsDrinfeldTwist (J : A ⊗[ℂ] A) : Prop :=
  comulLeft J * r12 J = comulRight J * r23 J ∧
  TensorProduct.lid ℂ A ((Coalgebra.counit (R := ℂ)).rTensor A J) = 1 ∧
  TensorProduct.rid ℂ A ((Coalgebra.counit (R := ℂ)).lTensor A J) = 1

def twistElement : A ⊗[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mul' ℂ A ∘ₗ (antipode ℂ).rTensor A

def drinfeldElement : A ⊗[ℂ] A →ₗ[ℂ] A :=
  twistElement ∘ₗ flip

def twistInverse (J : (A ⊗[ℂ] A)ˣ) : A :=
  LinearMap.mul' ℂ A ((antipode ℂ).lTensor A (↑J⁻¹ : A ⊗[ℂ] A))

def twistedAntipode (J : (A ⊗[ℂ] A)ˣ) : A →ₗ[ℂ] A :=
  LinearMap.mulLeft ℂ (twistInverse J) ∘ₗ
    LinearMap.mulRight ℂ (twistElement J.val) ∘ₗ antipode ℂ

def twistedR (R J : (A ⊗[ℂ] A)ˣ) : A ⊗[ℂ] A :=
  flip (↑J⁻¹) * R.val * J.val

def twistedDrinfeldElement (R J : (A ⊗[ℂ] A)ˣ) : A :=
  LinearMap.mul' ℂ A ((twistedAntipode J).rTensor A (flip (twistedR R J)))

theorem main :
    ∀ (A : Type) [Ring A] [HopfAlgebra ℂ A]
      [Module.Finite ℂ A] [IsSemisimpleRing A]
      (R : (A ⊗[ℂ] A)ˣ),
      IsQuasitriangular R.val →
      (∀ x : A, drinfeldElement R.val * x = x * drinfeldElement R.val) →
      ∀ (J : (A ⊗[ℂ] A)ˣ), IsDrinfeldTwist J.val →
        twistedDrinfeldElement R J = drinfeldElement R.val := by
  sorry

end

end OMA.S_mo_471339_c2

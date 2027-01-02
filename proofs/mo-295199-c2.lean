import OMAStatements.S_mo_295199_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Equiv.Basic

open OMA.S_mo_295199_c2

theorem OMA.solution : type_of% @OMA.S_mo_295199_c2.main := by
  intro G V _ _ _ χ h0 ha hu
  have ident (F : G → ℂ) : twist χ (1 : G) 0 F = F := by
    funext B
    simp only [twist, smul_zero, h0, inv_one, one_mul]
  have law (A C : G) (z w : V) (F : G → ℂ) :
      twist χ A z (twist χ C w F) = twist χ (A * C) (z + A • w) F := by
    funext B
    simp only [twist, mul_inv_rev, inv_inv, smul_add, mul_smul, ha, mul_assoc]
  let R (A : G) (z : V) : (G → ℂ) ≃ₗ[ℂ] (G → ℂ) :=
    { toFun := twist χ A z
      invFun := twist χ A⁻¹ (-(A⁻¹ • z))
      left_inv := by
        intro F
        rw [law, inv_mul_cancel, neg_add_cancel, ident]
      right_inv := by
        intro F
        rw [law, mul_inv_cancel, smul_neg, smul_inv_smul, add_neg_cancel, ident]
      map_add' := by
        intro F H
        funext B
        simp only [twist, Pi.add_apply, mul_add]
      map_smul' := by
        intro c F
        funext B
        change χ (B⁻¹ • z) * (c * F (A⁻¹ * B)) = c * (χ (B⁻¹ • z) * F (A⁻¹ * B))
        exact mul_left_comm _ _ _ }
  refine ⟨R, fun _ _ _ => rfl, ident, law, fun _ _ _ => rfl, ?_, ?_⟩
  · intro A z F B
    change Complex.normSq (χ (B⁻¹ • z) * F (A⁻¹ * B)) = _
    rw [Complex.normSq_mul, hu, one_mul]
  · intro A z F B C
    change twist χ A z F (B * C) = _
    simp only [twist, mul_inv_rev, mul_smul, mul_assoc]

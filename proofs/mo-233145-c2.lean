import OMAStatements.S_mo_233145_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-233145-c2.lean (declaration OMA.S_mo_233145_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof (Maschke's averaging argument, as noted in the comments on review issue #301086). Let W be
-- a G-invariant subspace of a representation M, and p a k-linear projection of M onto W along some
-- complement. Since |G| ≠ 0 in a field of characteristic zero, P = |G|⁻¹ Σ_g ρ(g) p ρ(g⁻¹) is
-- defined; it maps M into W, fixes W pointwise and commutes with every ρ(h). So W is complemented by
-- ker P, which is G-invariant. Applied to M = V ⊗ V this gives the claim.

namespace W73mo233145

open OMA.S_mo_233145_c2

theorem semisimple_of_charZero (k : Type) [Field k] [CharZero k] (G : Type) [Group G] [Fintype G]
    (M : Type) [AddCommGroup M] [Module k M] (ρ : G →* (M →ₗ[k] M)) :
    IsSemisimpleRep k G M ρ := by
  intro W hW
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  set π : M →ₗ[k] M := W.projection C hC with hπ
  set P : M →ₗ[k] M := (Fintype.card G : k)⁻¹ • ∑ g : G, ρ g ∘ₗ π ∘ₗ ρ g⁻¹ with hP
  have hPapp : ∀ x, P x = (Fintype.card G : k)⁻¹ • ∑ g : G, ρ g (π (ρ g⁻¹ x)) := by
    intro x
    simp [hP, LinearMap.sum_apply]
  have hPW : ∀ x, P x ∈ W := by
    intro x
    rw [hPapp]
    exact W.smul_mem _ (W.sum_mem fun g _ => hW g _ (Submodule.projection_apply_mem hC _))
  have hρinv : ∀ (g : G) (x : M), ρ g (ρ g⁻¹ x) = x := by
    intro g x
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hPfix : ∀ w ∈ W, P w = w := by
    intro w hw
    rw [hPapp]
    have : ∀ g : G, ρ g (π (ρ g⁻¹ w)) = w := by
      intro g
      rw [hπ, Submodule.projection_apply_of_mem_left hC (hW _ _ hw), hρinv]
    simp only [this, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
  have hPcomm : ∀ (h : G) (x : M), P (ρ h x) = ρ h (P x) := by
    intro h x
    rw [hPapp, hPapp, map_smul, map_sum]
    congr 1
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_).symm
    simp only [Equiv.coe_mulLeft, mul_inv_rev, map_mul, Module.End.mul_apply]
    rw [← Module.End.mul_apply (ρ h⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  let f : M →ₗ[k] W := P.codRestrict W hPW
  have hf : ∀ x : W, f x = x := fun x => Subtype.ext (hPfix x x.2)
  refine ⟨LinearMap.ker f, ?_, LinearMap.isCompl_of_proj hf⟩
  intro g v hv
  rw [LinearMap.mem_ker] at hv ⊢
  apply Subtype.ext
  have hv' : P v = 0 := congrArg Subtype.val hv
  show P (ρ g v) = 0
  rw [hPcomm, hv', map_zero]

end W73mo233145

theorem OMA.solution : type_of% @OMA.S_mo_233145_c2.main := by
  intro k _ _ G _ _ V _ _ _ ρ _
  exact W73mo233145.semisimple_of_charZero k G _ _

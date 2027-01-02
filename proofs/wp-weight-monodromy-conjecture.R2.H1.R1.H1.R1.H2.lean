import OMAReductions.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

open OMA.S_wp_weight_monodromy_conjecture CategoryTheory in

theorem OMA.solution : OMA.R_wp_weight_monodromy_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro X ℓ i _
  let m (r : ℤ_[ℓ]) : IntegralCoefficient X ℓ ⟶ IntegralCoefficient X ℓ :=
    ⟨⟨fun U => AddCommGrpCat.ofHom (smulAddHom _ (ULift.{1} C(U.unop.left, ℤ_[ℓ])) r),
      fun _ _ _ => rfl⟩⟩
  let S : ℤ_[ℓ] →+* AddMonoid.End (X.EllAdicCohomology ℓ i) :=
    RingHom.mk' ⟨⟨fun r => Sheaf.H.map (m r) i, AddMonoidHom.ext fun x =>
      (show m 1 = 𝟙 _ by ext; exact congrArg ULift.up (one_smul ℤ_[ℓ] _)) ▸ Sheaf.H.map_id_apply x⟩,
      fun r t => AddMonoidHom.ext fun x => by
      simp only [show m (r * t) = m t ≫ m r by ext; exact congrArg ULift.up (mul_smul r t _)]
      exact Sheaf.H.map_comp_apply _ _ x⟩
      fun r t => AddMonoidHom.ext fun x => by
      show Sheaf.H.map (m (r + t)) i x = _
      rw [show m (r + t) = m r + m t by ext; exact congrArg ULift.up (add_smul r t _)]
      exact Sheaf.H.map_add_apply _ _ x
  refine ⟨S, fun r => ⟨m r, fun _ _ _ => rfl, fun _ => rfl⟩, fun T h => RingHom.ext fun r => ?_⟩
  obtain ⟨n, hn, h⟩ := h r
  obtain rfl : n = m r := by
    ext U s
    exact ULift.ext _ _ (ContinuousMap.ext (hn _ _))
  exact AddMonoidHom.ext h

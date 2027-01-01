import OMAStatements.S_mo_412231_c2
import Mathlib

open Matrix OMA.S_mo_412231_c2

namespace KBOut

variable {G K : Type} [Group G] [Field K] {n : ℕ} (ρ : G →* GL (Fin n) K)

/-- Automorphisms realized by conjugation with a matrix. -/
def realized : Subgroup (MulAut G) where
  carrier := {a | ∃ M : GL (Fin n) K, ∀ x, ρ (a x) = M * ρ x * M⁻¹}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M * N, fun x => by rw [MulAut.mul_apply, hM, hN]; group⟩
  inv_mem' := by
    rintro a ⟨M, hM⟩
    refine ⟨M⁻¹, fun x => ?_⟩
    have := hM (a⁻¹ x)
    rw [MulAut.apply_inv_self] at this
    rw [this]; group

lemma class_eq (a b : MulAut G) :
    twistClass ρ a⁻¹ = twistClass ρ b⁻¹ ↔ a⁻¹ * b ∈ realized ρ := by
  constructor
  · intro h
    have : ρ.comp (a⁻¹ : MulAut G).toMonoidHom ∈ twistClass ρ a⁻¹ := ⟨1, by simp⟩
    rw [h] at this
    obtain ⟨M, hM⟩ := this
    refine ⟨M, fun x => ?_⟩
    have := hM (b x)
    simpa using this
  · rintro ⟨M, hM⟩
    have key : ∀ y, ρ (a⁻¹ y) = M * ρ (b⁻¹ y) * M⁻¹ := fun y => by
      have := hM (b⁻¹ y); simpa using this
    ext σ; constructor
    · rintro ⟨N, hN⟩; exact ⟨N * M, fun x => by rw [hN, key]; group⟩
    · rintro ⟨N, hN⟩; exact ⟨N * M⁻¹, fun x => by rw [hN, key]; group⟩

lemma index_iff : (realized ρ).FiniteIndex ↔ (Set.range (twistClass ρ)).Finite := by
  let f : MulAut G ⧸ realized ρ → Set.range (twistClass ρ) :=
    Quotient.lift (fun a => (⟨twistClass ρ a⁻¹, a⁻¹, rfl⟩ : Set.range (twistClass ρ))) (by
      intro a b h
      exact Subtype.ext ((class_eq ρ a b).mpr (QuotientGroup.leftRel_apply.mp h)))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ h
      exact QuotientGroup.eq.mpr ((class_eq ρ a b).mp (congrArg Subtype.val h))
    · rintro ⟨_, a, rfl⟩
      exact ⟨QuotientGroup.mk a⁻¹, Subtype.ext (by change twistClass ρ (a⁻¹)⁻¹ = _; rw [inv_inv])⟩
  rw [Subgroup.finiteIndex_iff_finite_quotient, (Equiv.ofBijective f hf).finite_iff]
  exact Set.finite_coe_iff

end KBOut
open KBOut

theorem OMA.solution : type_of% @OMA.S_mo_412231_c2.main := by
  intro G K _ _ n ρ hρ
  let e := MonoidHom.ofInjective hρ
  let ψ : Subgroup.normalizer (ρ.range : Set (GL (Fin n) K)) →* MulAut G :=
    (MulAut.congr e.symm).toMonoidHom.comp ρ.range.normalizerMonoidHom
  have hψ : ∀ M x, ρ (ψ M x) = M.1 * ρ x * M.1⁻¹ := by
    intro M x
    have h : e (ψ M x) = ρ.range.normalizerMonoidHom M (e x) := by
      change e (e.symm _) = _
      rw [MulEquiv.apply_symm_apply]; rfl
    exact congrArg Subtype.val h
  have uniq : ∀ M (a : MulAut G), (∀ x, ρ (a x) = M.1 * ρ x * M.1⁻¹) → ψ M = a := by
    intro M a h; ext x; exact hρ (by rw [hψ, h])
  refine ⟨(QuotientGroup.mk' _).comp ψ, ?_, ?_, ?_⟩
  · intro M a h
    change QuotientGroup.mk (ψ M) = _
    rw [uniq M a h]
  · intro M
    change (QuotientGroup.mk (ψ M) : Out G) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, (ρ g)⁻¹ * M.1, ?_, by group⟩
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨x, rfl⟩
      have h := hψ M x
      rw [← hg, MulAut.conj_apply, map_mul, map_mul, map_inv] at h
      have h2 : ρ x = (ρ g)⁻¹ * (M.1 * ρ x * M.1⁻¹) * ρ g := by rw [← h]; group
      calc ρ x * ((ρ g)⁻¹ * M.1) = ((ρ g)⁻¹ * (M.1 * ρ x * M.1⁻¹) * ρ g) * ((ρ g)⁻¹ * M.1) := by
            rw [← h2]
        _ = _ := by group
    · rintro ⟨g, z, hz, hM⟩
      refine ⟨g, (uniq M _ fun x => ?_).symm⟩
      have := Subgroup.mem_centralizer_iff.mp hz (ρ x) ⟨x, rfl⟩
      rw [MulAut.conj_apply, map_mul, map_mul, map_inv, hM]
      calc ρ g * ρ x * (ρ g)⁻¹ = ρ g * (ρ x * z) * z⁻¹ * (ρ g)⁻¹ := by group
        _ = _ := by rw [this]; group
  · rw [← index_iff ρ]
    have hc : (((QuotientGroup.mk' (MulAut.conj (G := G)).range).comp ψ).range).comap
        (QuotientGroup.mk' _) = realized ρ := by
      ext a
      rw [Subgroup.mem_comap]
      constructor
      · rintro ⟨M, hM⟩
        have hM' : (QuotientGroup.mk (ψ M) : Out G) = QuotientGroup.mk a := hM
        obtain ⟨g, hg⟩ := QuotientGroup.eq.mp hM'
        have ha : a = ψ M * MulAut.conj g := by rw [hg]; group
        exact ⟨M.1 * ρ g, fun x => by
          rw [ha, MulAut.mul_apply, hψ, MulAut.conj_apply]; simp only [map_mul, map_inv]; group⟩
      · rintro ⟨M, hM⟩
        have hN : M ∈ Subgroup.normalizer (ρ.range : Set (GL (Fin n) K)) := by
          rw [Subgroup.mem_normalizer_iff]
          intro h
          constructor
          · rintro ⟨x, rfl⟩; exact ⟨a x, hM x⟩
          · rintro ⟨y, hy⟩
            refine ⟨a⁻¹ y, ?_⟩
            have := hM (a⁻¹ y)
            rw [MulAut.apply_inv_self, hy] at this
            exact (mul_left_cancel (mul_right_cancel this)).symm
        exact ⟨⟨M, hN⟩, congrArg _ (uniq ⟨M, hN⟩ a hM)⟩
    rw [← hc, Subgroup.finiteIndex_iff, Subgroup.finiteIndex_iff,
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]

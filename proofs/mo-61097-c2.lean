import OMAStatements.S_mo_61097_c2
import Mathlib

namespace Aux61097

open OMA.S_mo_61097_c2

lemma map_primeCompl {K : Type} [Field K] (I : Ideal (P K)) [I.IsPrime]
    (φ : P K ≃ₐ[K] P K) (h : I.comap φ = I) :
    I.primeCompl.map (φ : P K ≃+* P K).toMonoidHom = I.primeCompl := by
  have key : ∀ x, φ x ∈ I ↔ x ∈ I := by
    intro x
    conv_rhs => rw [← h]
    rfl
  ext t
  simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk,
    Set.mem_compl_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨s, hs, rfl⟩
    intro ht
    exact hs ((key s).1 ht)
  · intro ht
    refine ⟨φ.symm t, ?_, ?_⟩
    · intro hs
      apply ht
      have := (key (φ.symm t)).2 hs
      simpa using this
    · simp

end Aux61097

open Aux61097 OMA.S_mo_61097_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_61097_c2.main := by
  intro K _ I _
  · intro φ h
    let e := IsLocalization.ringEquivOfRingEquiv (M := I.primeCompl) (T := I.primeCompl)
      (Localization.AtPrime I) (Localization.AtPrime I) (φ : P K ≃+* P K) (map_primeCompl I φ h)
    have he : ∀ p : P K, e (algebraMap (P K) _ p) = algebraMap (P K) _ (φ p) := fun p =>
      IsLocalization.ringEquivOfRingEquiv_eq _ p
    let σ : Localization.AtPrime I ≃ₐ[K] Localization.AtPrime I :=
      { e with
        commutes' := fun c => by
          rw [IsScalarTower.algebraMap_apply K (P K) (Localization.AtPrime I)]
          show e _ = _
          rw [he, AlgEquiv.commutes] }
    refine ⟨σ, he, ?_⟩
    intro τ hτ
    apply AlgEquiv.coe_ringEquiv_injective
    apply RingEquiv.toRingHom_injective
    apply IsLocalization.ringHom_ext I.primeCompl
    ext p
    · simp only [RingHom.coe_comp, Function.comp_apply]
      show τ _ = e _
      rw [hτ, he]
    · simp only [RingHom.coe_comp, Function.comp_apply]
      show τ _ = e _
      rw [hτ, he]

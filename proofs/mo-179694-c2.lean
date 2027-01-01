import OMAStatements.S_mo_179694_c2
import Mathlib

namespace SubFGW3
open OMA.S_mo_179694_c2

variable {A : Type} [CommRing A]

private lemma subquot_of {M : Type} [AddCommGroup M] [Module A M] (h : SubFG A M) :
    ∃ (n : ℕ) (K L : Submodule A (Fin n → A)), K ≤ L ∧ Nonempty (M ≃ₗ[A] L ⧸ K.submoduleOf L) := by
  obtain ⟨F, _, _, hF, f, hf⟩ := h
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' A F
  let L : Submodule A (Fin n → A) := (LinearMap.range f).comap g
  have hKL : LinearMap.ker g ≤ L := fun x hx => by
    simp only [L, Submodule.mem_comap, LinearMap.mem_ker.1 hx]; exact zero_mem _
  refine ⟨n, LinearMap.ker g, L, hKL, ⟨?_⟩⟩
  let q : L →ₗ[A] LinearMap.range f := g.restrict (fun x hx => hx)
  have hq : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hk : LinearMap.ker q = (LinearMap.ker g).submoduleOf L := by
    ext x
    simp only [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  exact (LinearEquiv.ofInjective f hf).trans
    ((Submodule.quotEquivOfEq _ _ hk.symm).trans (q.quotKerEquivOfSurjective hq)).symm

private lemma sub_quot {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (hf : Function.Surjective f) (h : SubFG A M) : SubFG A N := by
  obtain ⟨F, _, _, hF, g, hg⟩ := h
  let K := (LinearMap.ker f).map g
  have hle : LinearMap.ker f ≤ LinearMap.ker (K.mkQ.comp g) := fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_map_of_mem hx
  refine ⟨F ⧸ K, inferInstance, inferInstance, inferInstance,
    ((LinearMap.ker f).liftQ (K.mkQ.comp g) hle).comp
      (f.quotKerEquivOfSurjective hf).symm.toLinearMap, ?_⟩
  rw [LinearMap.coe_comp]
  refine Function.Injective.comp ?_ (LinearEquiv.injective _)
  rw [← LinearMap.ker_eq_bot]
  refine Submodule.ker_liftQ_eq_bot _ _ hle (fun x hx => ?_)
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨y, hy, e⟩ := hx
  exact hg e ▸ hy

private lemma closed : IsClosedClass A (fun M [AddCommGroup M] [Module A M] => SubFG A M) where
  self := ⟨A, inferInstance, inferInstance, inferInstance, LinearMap.id, Function.injective_id⟩
  sub := by
    rintro M N _ _ _ _ f hf ⟨F, _, _, hF, g, hg⟩
    exact ⟨F, inferInstance, inferInstance, hF, g.comp f, hg.comp hf⟩
  quot := by
    intro M N _ _ _ _ f hf h
    exact sub_quot f hf h
  sum := by
    rintro M N _ _ _ _ ⟨F, _, _, hF, f, hf⟩ ⟨F', _, _, hF', f', hf'⟩
    exact ⟨F × F', inferInstance, inferInstance, inferInstance, f.prodMap f', hf.prodMap hf'⟩

private lemma closed_pow (P : ∀ (M : Type) [AddCommGroup M] [Module A M], Prop) (h : IsClosedClass A P)
    (n : ℕ) : P (Fin n → A) := by
  induction n with
  | zero => exact h.quot A _ 0 (fun y => ⟨0, Subsingleton.elim _ _⟩) h.self
  | succ n ih =>
    exact h.quot (A × (Fin n → A)) _ (Fin.consLinearEquiv A (fun _ : Fin (n + 1) => A)).toLinearMap
      (LinearEquiv.surjective _) (h.sum _ _ h.self ih)

end SubFGW3

open SubFGW3 OMA.S_mo_179694_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_179694_c2.main := by
  intro A _
  refine ⟨?_, ⟨closed, ?_⟩, ?_, ?_⟩
  · intro M _ _
    refine ⟨subquot_of, ?_⟩
    rintro ⟨n, K, L, _, ⟨e⟩⟩
    have h1 : SubFG A L := ⟨Fin n → A, inferInstance, inferInstance, inferInstance, L.subtype,
      L.injective_subtype⟩
    exact closed.sub _ _ e.toLinearMap e.injective (sub_quot (K.submoduleOf L).mkQ
      (Submodule.mkQ_surjective _) h1)
  · intro P hP M _ _ h
    obtain ⟨F, _, _, hF, g, hg⟩ := h
    obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' A F
    exact hP.sub _ _ g hg (hP.quot _ _ q hq (closed_pow P hP n))
  · intro hA M _ _
    constructor
    · rintro ⟨F, _, _, hF, g, hg⟩
      exact Module.Finite.of_injective g hg
    · intro h
      exact ⟨M, inferInstance, inferInstance, h, LinearMap.id, Function.injective_id⟩
  · intro h
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    have : Module.Finite A I := (h I).1 ⟨A, inferInstance, inferInstance, inferInstance, I.subtype,
      I.injective_subtype⟩
    exact Module.Finite.iff_fg.1 this

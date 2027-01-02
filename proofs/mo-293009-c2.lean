import OMAStatements.S_mo_293009_c2
import Mathlib

namespace SchurStep

variable {A V : Type} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Module A V]
  [IsScalarTower ℂ A V] [IsSimpleModule A V] [FiniteDimensional ℂ V]

lemma of_comm (h : ∀ (a b : A) (v : V), a • b • v = b • a • v) : Module.finrank ℂ V = 1 := by
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v, v_nz⟩ := exists_ne (0 : V)
  have scal : ∀ a : A, ∃ t : ℂ, ∀ w : V, a • w = t • w := by
    intro a
    let f : Module.End A V :=
      { toFun := fun w => a • w
        map_add' := fun x y => smul_add a x y
        map_smul' := fun b w => h a b w }
    obtain ⟨t, ht⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := A) (V := V) ℂ).2 f
    refine ⟨t, fun w => ?_⟩
    have := congrArg (fun g : Module.End A V => g w) ht
    exact this.symm.trans (by simp [Algebra.algebraMap_eq_smul_one])
  let U : Submodule A V :=
    { Submodule.span ℂ {v} with
      smul_mem' := fun a w hw => by
        obtain ⟨t, ht⟩ := scal a
        rw [ht]
        exact (Submodule.span ℂ {v}).smul_mem t hw }
  obtain hU | hU := eq_bot_or_eq_top U
  · have : v ∈ (⊥ : Submodule A V) := hU ▸ (Submodule.mem_span_singleton_self v : v ∈ U)
    exact (v_nz ((Submodule.mem_bot A).1 this)).elim
  · rw [finrank_eq_one_iff_of_nonzero v v_nz]
    rw [eq_top_iff] at hU ⊢
    intro w _
    exact hU (Submodule.mem_top : w ∈ (⊤ : Submodule A V))

omit [IsSimpleModule A V] [FiniteDimensional ℂ V] in
lemma to_comm (h : Module.finrank ℂ V = 1) (a b : A) (w : V) : a • b • w = b • a • w := by
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
    by_contra hc
    push Not at hc
    have : Subsingleton V := ⟨fun x y => by rw [hc x, hc y]⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  have hsp := (finrank_eq_one_iff_of_nonzero' v hv).1 h
  have sc : ∀ c : A, ∃ t : ℂ, ∀ u : V, c • u = t • u := by
    intro c
    obtain ⟨t, ht⟩ := hsp (c • v)
    refine ⟨t, fun u => ?_⟩
    obtain ⟨s, rfl⟩ := hsp u
    rw [smul_comm c s v, ← ht, smul_comm s t]
  obtain ⟨s, hs⟩ := sc a
  obtain ⟨t, ht⟩ := sc b
  rw [hs, ht, hs, ht, smul_comm]

end SchurStep

open SchurStep in
theorem OMA.solution : type_of% @OMA.S_mo_293009_c2.main := by
  refine ⟨fun A V _ _ _ _ _ _ _ _ => ⟨fun h => to_comm h, fun h => of_comm h⟩, inferInstance, ?_⟩
  simp

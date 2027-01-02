import OMAStatements.S_mo_60164_c2
import Mathlib

namespace W60164
open OMA.S_mo_60164_c2

private lemma order (X : Type) [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [CompactSpace X]
    [ConnectedSpace X] : FPP X := by
  intro f hf
  obtain ⟨a, -, ha⟩ := (isCompact_univ (X := X)).exists_isLeast Set.univ_nonempty
  obtain ⟨b, -, hb⟩ := (isCompact_univ (X := X)).exists_isGreatest Set.univ_nonempty
  obtain ⟨x, hx⟩ := intermediate_value_univ₂ (a := a) (b := b) continuous_id hf (ha (Set.mem_univ _))
    (hb (Set.mem_univ _))
  exact ⟨x, hx.symm⟩

private lemma half (X : Type) [TopologicalSpace X] (A B : Set X) (p : X) (hA : IsClosed A) (hB : IsClosed B)
    (hU : A ∪ B = Set.univ) (hI : A ∩ B = {p}) (h : FPP A) (f : X → X) (hf : Continuous f) (hp : f p ∈ A) :
    ∃ x, f x = x := by
  classical
  have hpA : p ∈ A := (hI.symm ▸ rfl : p ∈ A ∩ B).1
  have hr : Continuous (fun x => if x ∈ A then x else p) := by
    rw [← continuousOn_univ, ← hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact continuousOn_id.congr fun x hx => by simp [hx]
    · refine (continuousOn_const (c := p)).congr fun x hx => ?_
      by_cases hxA : x ∈ A
      · have : x ∈ A ∩ B := ⟨hxA, hx⟩
        rw [hI] at this
        simpa [hxA] using this
      · simp [hxA]
  have hm : ∀ x, (if x ∈ A then x else p) ∈ A := fun x => by split_ifs <;> assumption
  obtain ⟨⟨a, haA⟩, ha⟩ := h (fun a => ⟨if f a ∈ A then f a else p, hm _⟩)
    ((hr.comp (hf.comp continuous_subtype_val)).subtype_mk _)
  have ha' : (if f a ∈ A then f a else p) = a := congrArg Subtype.val ha
  by_cases hfa : f a ∈ A
  · exact ⟨a, by simpa [hfa] using ha'⟩
  · rw [if_neg hfa] at ha'
    exact absurd (ha' ▸ hp) hfa

end W60164

open OMA.S_mo_60164_c2 W60164 in
theorem OMA.solution : type_of% @OMA.S_mo_60164_c2.main := by
  refine ⟨fun X _ _ _ _ _ => order X, ?_, ?_, ⟨inferInstance, ?_, ?_⟩, inferInstance, ?_⟩
  · intro X Y _ _ i r hi hr hri h f hf
    obtain ⟨x, hx⟩ := h (fun x => i (f (r x))) (hi.comp (hf.comp hr))
    refine ⟨r x, ?_⟩
    have := congrArg r hx
    simpa [hri] using this
  · intro X _ A B p hA hB hU hI h1 h2 f hf
    have : f p ∈ A ∪ B := hU ▸ Set.mem_univ _
    rcases this with h | h
    · exact half X A B p hA hB hU hI h1 f hf h
    · exact half X B A p hB hA (by rwa [Set.union_comm]) (by rwa [Set.inter_comm]) h2 f hf h
  · exact Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  · intro h
    obtain ⟨z, hz⟩ := h (fun z => Circle.exp Real.pi * z) (by fun_prop)
    have h1 : Circle.exp Real.pi = 1 := by simpa using hz
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
    norm_num [Circle.coe_exp] at h2
  · intro h
    obtain ⟨x, hx⟩ := h (fun x => x + 1) (by fun_prop)
    simp at hx

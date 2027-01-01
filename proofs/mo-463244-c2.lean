import OMAStatements.S_mo_463244_c2
import Mathlib

namespace X2_463244
open OMA.S_mo_463244_c2

lemma found_imp {D : Type} (mem : D → D → Prop) (hF : Foundation mem) (A : D) : FoundationA' mem A := by
  intro x hx hall
  exfalso
  obtain ⟨y, hy, hmin⟩ := hF x hx
  obtain ⟨z, hz1, hz2⟩ := hall y hy
  exact hmin z hz1 hz2

lemma empty_iff {D : Type} (mem : D → D → Prop) (A : D) (hA : ∀ y, ¬ mem y A) :
    FoundationA' mem A ↔ Foundation mem := by
  refine ⟨fun h x hx => ?_, fun h => found_imp mem h A⟩
  by_contra hno
  push Not at hno
  obtain ⟨y, hy, _⟩ := h x hx (fun y hy => by
    obtain ⟨z, hz1, hz2⟩ := hno y hy
    exact ⟨z, hz1, hz2⟩)
  exact hA y hy

end X2_463244

open OMA.S_mo_463244_c2 X2_463244 in
theorem OMA.solution : type_of% @OMA.S_mo_463244_c2.main := by
  refine ⟨fun D mem he A hA => ?_, fun D mem A hA => empty_iff mem A hA, fun D mem h A => found_imp mem h A, ?_⟩
  · obtain ⟨e, he⟩ := he
    obtain ⟨y, _, hy⟩ := hA e (fun y hy => absurd hy (he y))
    exact he y hy
  · refine ⟨Bool, fun y x => x = true ∧ y = true, true, false, ?_, ?_, ?_, ?_⟩
    · intro y; simp
    · intro y; simp
    · intro x hx _
      obtain ⟨y, hx1, _⟩ := hx
      exact ⟨true, by simp, by simp [hx1]⟩
    · intro hF
      obtain ⟨y, ⟨_, hy⟩, hmin⟩ := hF true ⟨true, rfl, rfl⟩
      exact hmin true ⟨hy, rfl⟩ ⟨rfl, rfl⟩

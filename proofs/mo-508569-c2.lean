import OMAStatements.S_mo_508569_c2
import Mathlib

namespace P508569
open OMA.S_mo_508569_c2 Finset

private lemma push_sub {α β : Type} [Fintype α] [DecidableEq β] (φ : α → β) (x y : α → ℝ) (b : β) :
    push φ x b - push φ y b = ∑ a ∈ univ.filter (fun a => φ a = b), (x a - y a) := by
  unfold push; rw [sum_sub_distrib]

end P508569

open P508569 OMA.S_mo_508569_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_508569_c2.main := by
  intro α β γ _ _ _ _ _ _ φ ψ x y
  refine ⟨fun hx hs => ⟨fun b => sum_nonneg fun a _ => hx a, ?_⟩, ?_, ?_, ?_, fun hinj => ?_⟩
  · unfold push; rw [sum_fiberwise]; exact hs
  · funext a
    unfold push
    rw [sum_filter]
    simp
  · funext c
    unfold push
    simp only [Function.comp_apply]
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun a => ψ (φ a) = c)
      (t := univ.filter fun b => ψ b = c) (g := φ) (fun a ha => by simpa using ha)]
    refine sum_congr rfl fun b hb => sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by rw [h, hb], h⟩
  · unfold l1
    simp_rw [push_sub]
    calc ∑ b, |∑ a ∈ univ.filter (fun a => φ a = b), (x a - y a)|
        ≤ ∑ b, ∑ a ∈ univ.filter (fun a => φ a = b), |x a - y a| :=
          sum_le_sum fun b _ => abs_sum_le_sum_abs _ _
      _ = ∑ a, |x a - y a| := sum_fiberwise _ _ _
  · unfold l1
    simp_rw [push_sub]
    rw [← sum_fiberwise univ φ (fun a => |x a - y a|)]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : ∃ a, φ a = b
    · obtain ⟨a, rfl⟩ := h
      have : univ.filter (fun a' => φ a' = φ a) = {a} := by
        ext a'
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
      rw [this, sum_singleton, sum_singleton]
    · have : univ.filter (fun a' => φ a' = b) = ∅ := by
        ext a'
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h' => h ⟨a', h'⟩
      rw [this, sum_empty, sum_empty, abs_zero]

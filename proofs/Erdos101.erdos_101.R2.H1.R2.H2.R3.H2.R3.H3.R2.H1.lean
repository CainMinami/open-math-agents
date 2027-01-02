import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2
import Mathlib

-- Credit: @dogaozden

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R3_H3_R2.H1 := by
  intro S A d hd
  let c := fun C : Finset (AffineSubspace ℝ ℝ²) => (S.filter fun p => ∃ L ∈ C, p ∈ L).card
  obtain ⟨C, hC, hmax⟩ := A.powerset.exists_max_image
    (fun C => (C.card : ℝ) - d * c C) ⟨A, Finset.mem_powerset_self A⟩
  rw [Finset.mem_powerset] at hC
  refine ⟨C, hC, ?_, fun p hp hpos => ?_⟩
  · have h := hmax A (Finset.mem_powerset_self A)
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 (show c A ≤ S.card from Finset.card_filter_le _ _)) hd
    have := mul_nonneg hd (Nat.cast_nonneg (α := ℝ) (c C))
    linarith
  · have h := hmax _ (Finset.mem_powerset.2 ((Finset.filter_subset (p ∉ ·) C).trans hC))
    obtain ⟨L, hL⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hL
    have hlt : c (C.filter (p ∉ ·)) < c C := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2 ⟨p, Finset.mem_filter.2 ⟨hp, L, hL⟩, by simp +contextual⟩)
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.imp fun M hM => ⟨hM.1.1, hM.2⟩⟩
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt hlt)) hd
    have e : ((C.filter (p ∈ ·)).card : ℝ) + (C.filter (p ∉ ·)).card = C.card :=
      mod_cast Finset.card_filter_add_card_filter_not (s := C) (p ∈ ·)
    push_cast at this
    linarith

import OMAStatements.S_wp_covering_problem_of_rado_c2
import Mathlib

namespace V5Rado
open OMA.S_wp_covering_problem_of_rado_c2 MeasureTheory

private noncomputable def q (a b : ℝ) : Square := ⟨(a, b), 1/2, by norm_num⟩

private noncomputable def fam : Finset Square := by
  classical exact {q 0 0, q (-1/2) 0, q (-1/2) (-1/2), q 0 (-1/2)}

private lemma mem_fam (s : Square) (h : s ∈ fam) :
    s = q 0 0 ∨ s = q (-1/2) 0 ∨ s = q (-1/2) (-1/2) ∨ s = q 0 (-1/2) := by
  classical
  simpa [fam] using h

private lemma pts_eq (s : Square) : s.points =
    Set.Icc s.corner.1 (s.corner.1 + s.side) ×ˢ Set.Icc s.corner.2 (s.corner.2 + s.side) := rfl

private lemma zero_mem (s : Square) (h : s ∈ fam) : ((0 : ℝ), (0 : ℝ)) ∈ s.points := by
  rw [pts_eq]
  rcases mem_fam s h with rfl | rfl | rfl | rfl <;> simp [q] <;> norm_num

private lemma vol_sq (s : Square) : (volume s.points).toReal = s.side ^ 2 := by
  have : s.points = Set.Icc s.corner.1 (s.corner.1 + s.side) ×ˢ Set.Icc s.corner.2 (s.corner.2 + s.side) := rfl
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp only [add_sub_cancel_left]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal s.side_pos.le]
  ring

private lemma union_eq : (⋃ s ∈ fam, s.points) = Set.Icc (-1/2 : ℝ) (1/2) ×ˢ Set.Icc (-1/2 : ℝ) (1/2) := by
  classical
  ext ⟨x, y⟩
  simp_rw [pts_eq]
  simp only [fam, Finset.mem_insert, Finset.mem_singleton, Set.iUnion_iUnion_eq_or_left,
    Set.iUnion_iUnion_eq_left, Set.mem_union, q, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro (h | h | h | h) <;> constructor <;>
      constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · right; right; right; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · right; right; left; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

private lemma area_fam : unionArea fam = 1 := by
  unfold unionArea
  rw [union_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

private lemma sel_bound (sel : Finset Square) (hs : sel ⊆ fam) (hd : PairwiseDisjointSquares sel) :
    unionArea sel ≤ 1/4 := by
  rcases sel.eq_empty_or_nonempty with rfl | ⟨s, hsm⟩
  · simp [unionArea]
  · have hall : ∀ t ∈ sel, t = s := by
      intro t ht
      by_contra hne
      have := hd ht hsm hne
      exact Set.disjoint_left.mp this (zero_mem t (hs ht)) (zero_mem s (hs hsm))
    have hu : (⋃ t ∈ sel, t.points) = s.points := by
      apply le_antisymm
      · exact Set.iUnion₂_subset fun t ht => by rw [hall t ht]
      · exact Set.subset_biUnion_of_mem (u := fun t : Square => t.points) hsm
    unfold unionArea
    rw [hu, vol_sq]
    rcases mem_fam s (hs hsm) with rfl | rfl | rfl | rfl <;> norm_num [q]

end V5Rado

theorem OMA.solution : type_of% @OMA.S_wp_covering_problem_of_rado_c2.main := by
  refine ⟨⟨V5Rado.fam, V5Rado.area_fam, V5Rado.sel_bound⟩, fun c hc => ?_⟩
  obtain ⟨sel, hs, hd, hc⟩ := hc V5Rado.fam V5Rado.area_fam
  exact hc.trans (V5Rado.sel_bound sel hs hd)

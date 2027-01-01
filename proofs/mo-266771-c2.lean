import OMAStatements.S_mo_266771_c2
import Mathlib

namespace EqGap266771

open MeasureTheory Set Filter Topology

/-- A set of positive (outer) Lebesgue measure has positive measure on both sides of some cut. -/
lemma exists_cut (Y : Set ℝ) (hY : 0 < volume Y) :
    ∃ t : ℝ, 0 < volume (Y ∩ Iio t) ∧ 0 < volume (Y ∩ Ioi t) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ t : ℝ, volume (Y ∩ Iio t) = 0 ∨ volume (Y ∩ Ioi t) = 0 := by
    intro t
    by_cases h : 0 < volume (Y ∩ Iio t)
    · right; exact le_antisymm (hcon t h) (zero_le)
    · left; exact le_antisymm (not_lt.mp h) (zero_le)
  set A : Set ℝ := {t | volume (Y ∩ Iio t) = 0} with hA
  have down : ∀ a b : ℝ, a ≤ b → b ∈ A → a ∈ A := by
    intro a b hab hb
    exact le_antisymm ((measure_mono (inter_subset_inter_right _ (Iio_subset_Iio hab))).trans
      (le_of_eq hb)) (zero_le)
  -- A is bounded above: otherwise Y is null
  have hbdd : BddAbove A := by
    by_contra hnb
    rw [not_bddAbove_iff] at hnb
    have : volume Y = 0 := by
      have hsub : Y ⊆ ⋃ n : ℕ, Y ∩ Iio (n : ℝ) := by
        intro y hy
        obtain ⟨n, hn⟩ := exists_nat_gt y
        exact mem_iUnion.mpr ⟨n, hy, hn⟩
      refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
      obtain ⟨b, hb, hnb'⟩ := hnb n
      exact down _ _ hnb'.le hb
    exact (lt_irrefl _ (this ▸ hY))
  -- A is nonempty: otherwise Y is null
  have hne : A.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hright : ∀ t : ℝ, volume (Y ∩ Ioi t) = 0 := by
      intro t
      rcases key t with h | h
      · exact absurd (show t ∈ A from h) (by rw [hemp]; exact notMem_empty t)
      · exact h
    have : volume Y = 0 := by
      have hsub : Y ⊆ ⋃ n : ℕ, Y ∩ Ioi (-(n : ℝ)) := by
        intro y hy
        obtain ⟨n, hn⟩ := exists_nat_gt (-y)
        exact mem_iUnion.mpr ⟨n, hy, by simp only [mem_Ioi]; linarith⟩
      exact measure_mono_null hsub (measure_iUnion_null fun n => hright _)
    exact (lt_irrefl _ (this ▸ hY))
  set s := sSup A
  have hleft : volume (Y ∩ Iio s) = 0 := by
    have hsub : Y ∩ Iio s ⊆ ⋃ n : ℕ, Y ∩ Iio (s - 1 / ((n : ℝ) + 1)) := by
      intro y ⟨hy, hys⟩
      have hpos : 0 < s - y := by simp only [mem_Iio] at hys; linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact mem_iUnion.mpr ⟨n, hy, by simp only [mem_Iio]; linarith⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup hne (show s - 1 / ((n : ℝ) + 1) < s by linarith)
    exact down _ _ hlt.le ha
  have hright : volume (Y ∩ Ioi s) = 0 := by
    have hsub : Y ∩ Ioi s ⊆ ⋃ n : ℕ, Y ∩ Ioi (s + 1 / ((n : ℝ) + 1)) := by
      intro y ⟨hy, hys⟩
      have hpos : 0 < y - s := by simp only [mem_Ioi] at hys; linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact mem_iUnion.mpr ⟨n, hy, by simp only [mem_Ioi]; linarith⟩
    refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
    have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hnot : s + 1 / ((n : ℝ) + 1) ∉ A := fun hm => by
      have := le_csSup hbdd hm
      linarith
    rcases key (s + 1 / ((n : ℝ) + 1)) with h | h
    · exact absurd h hnot
    · exact h
  have hsub : Y ⊆ (Y ∩ Iio s) ∪ {s} ∪ (Y ∩ Ioi s) := by
    intro y hy
    rcases lt_trichotomy y s with h | h | h
    · exact Or.inl (Or.inl ⟨hy, h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨hy, h⟩
  have : volume Y = 0 := by
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, measure_union_null_iff]
    exact ⟨⟨hleft, Real.volume_singleton⟩, hright⟩
  exact lt_irrefl _ (this ▸ hY)

end EqGap266771

open MeasureTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_266771_c2.main := by
  intro Y hY hpos ε hε
  obtain ⟨t, h1, h2⟩ := EqGap266771.exists_cut Y hpos
  have hm1 : MeasurableSet (Y ∩ Iio t) := hY.inter measurableSet_Iio
  have hm2 : MeasurableSet (Y ∩ Ioi t) := hY.inter measurableSet_Ioi
  have n1 := Measure.sub_mem_nhds_zero_of_addHaar_pos volume _ hm1 h1
  have n2 := Measure.sub_mem_nhds_zero_of_addHaar_pos volume _ hm2 h2
  have n3 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem n1 n2) n3)
  have hd : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  obtain ⟨⟨hA, hB⟩, hC⟩ := hball hd
  obtain ⟨a, ⟨ha, hat⟩, b, ⟨hb, hbt⟩, hab⟩ := hA
  obtain ⟨c, ⟨hc, hct⟩, e, ⟨he, het⟩, hce⟩ := hB
  simp only [mem_Iio, mem_Ioi] at hat hbt hct het
  simp only [mem_Ioo] at hC
  refine ⟨b, hb, a, ha, e, he, c, hc, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

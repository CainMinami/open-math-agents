import OMAReductions.R_oeis_a379732_R1
import Mathlib

open OMA.S_oeis_a379732 MeasureTheory Metric Set

theorem OMA.solution : OMA.R_oeis_a379732_R1.H1 := by
  intro P l u D hl hu _ h R hR
  obtain ⟨n, W, hdis, hcov, hcell⟩ := h R hR
  let U := ⋃₀ P
  let B := ball (0 : EuclideanSpace ℝ (Fin 3)) R
  let B' := ball (0 : EuclideanSpace ℝ (Fin 3)) (R+D)
  let V := ⋃ i, W i
  have sub : V ⊆ B' := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨y, hy, hyR⟩ := (hcell i).2.2.1
    have hxy := (hcell i).2.2.2.1 x hi y hy
    exact mem_ball.mpr (by linarith [dist_triangle x y 0, mem_ball.mp hyR])
  have small (i : Fin n) : W i ⊆ V := subset_iUnion W i
  have fin : volume V ≠ ⊤ := measure_ne_top_of_subset sub measure_ball_ne_top
  have wf (i : Fin n) : volume (W i) ≠ ⊤ := measure_ne_top_of_subset (small i) fin
  have hd : Pairwise (fun i j => Disjoint (U ∩ W i) (U ∩ W j)) :=
    fun i j hij => (hdis hij).mono inter_subset_right inter_subset_right
  have sumV : volume.real V = ∑ i, volume.real (W i) :=
    measureReal_iUnion_fintype hdis (fun i => (hcell i).1) wf
  have sumU : volume.real (U ∩ V) = ∑ i, volume.real (U ∩ W i) := by
    unfold V
    rw [inter_iUnion]
    exact measureReal_iUnion_fintype hd (fun i => (hcell i).2.1)
      (fun i => measure_ne_top_of_subset inter_subset_right (wf i))
  constructor
  · calc
      l * volume.real B ≤ l * volume.real V :=
        mul_le_mul_of_nonneg_left (measureReal_mono hcov fin) hl
      _ ≤ volume.real (U ∩ V) := by
        rw [sumV, sumU, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => (hcell i).2.2.2.2.1
      _ ≤ volume.real (U ∩ B') := measureReal_mono (inter_subset_inter (Subset.refl U) sub)
        (measure_ne_top_of_subset inter_subset_right measure_ball_ne_top)
  · calc
      volume.real (U ∩ B) ≤ volume.real (U ∩ V) :=
        measureReal_mono (inter_subset_inter (Subset.refl U) hcov)
          (measure_ne_top_of_subset inter_subset_right fin)
      _ ≤ u * volume.real V := by
        rw [sumV, sumU, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => (hcell i).2.2.2.2.2
      _ ≤ u * volume.real B' :=
        mul_le_mul_of_nonneg_left (measureReal_mono sub measure_ball_ne_top) hu

import OMAReductions.R_oeis_a078797_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a078797_R1_H1_R1.H2 := by
  intro L m hm
  have h : 0 ≤ L.sum - (L.map (fun x => min x m)).sum ∧
      (L.sum - (L.map (fun x => min x m)).sum)*m ≤ (L.map (fun x => x^2)).sum := by
    induction L with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      have he : (x - min x m)*m ≤ x^2 := by
        rcases le_total x m with h|h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
      constructor
      · linarith [min_le_left x m]
      · linarith [ih.2]
  rw [← sub_div, abs_of_nonneg (div_nonneg h.1 (by positivity)), le_div_iff₀ hm, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h.2 (by positivity)

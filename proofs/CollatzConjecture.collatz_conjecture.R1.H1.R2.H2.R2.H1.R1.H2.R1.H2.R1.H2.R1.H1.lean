import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Finite check for the band 600 < n <= 1200: the residue hypotheses leave only
679, 763, 799, 871, 1051, each of which reaches a smaller positive non-multiple
of 3 (545, 97, 641, 797, 901) in a small number of Collatz steps.
-/

namespace CollatzBand600

private def L : List ℕ := [31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,    751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,    1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,    2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,    2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,    3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,    3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603]

private abbrev hypProp (n : ℕ) : Prop :=
  n % 4608 ∈ L ∧ n % 9 ≠ 1 ∧ n % 27 ≠ 13 ∧ n % 27 ≠ 22

private abbrev targetProp (n : ℕ) : Prop :=
  n = 679 ∨ n = 763 ∨ n = 799 ∨ n = 871 ∨ n = 1051

private instance (n : ℕ) : Decidable (hypProp n) := by unfold hypProp; infer_instance
private instance (n : ℕ) : Decidable (targetProp n) := by unfold targetProp; infer_instance

private theorem finite_check :
    (List.range 600).all (fun j =>
      !decide (hypProp (601 + j)) || decide (targetProp (601 + j))) = true := by
  decide +kernel

end CollatzBand600

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmem hm9 hm2713 hm2722
  have hhyp : CollatzBand600.hypProp n := ⟨hmem, hm9, hm2713, hm2722⟩
  have hj : n - 601 < 600 := by omega
  have hb := List.all_eq_true.mp CollatzBand600.finite_check (n - 601)
    (List.mem_range.mpr hj)
  have hnt : 601 + (n - 601) = n := by omega
  have htrue : decide (CollatzBand600.hypProp n) = true := decide_eq_true hhyp
  rw [hnt, htrue] at hb
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hb
  have ht : CollatzBand600.targetProp n := hb
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · refine Or.inr ⟨545, 21, 0, by norm_num, by norm_num, by decide, ?_⟩
    decide +kernel
  · refine Or.inr ⟨97, 34, 0, by norm_num, by norm_num, by decide, ?_⟩
    decide +kernel
  · refine Or.inr ⟨641, 21, 0, by norm_num, by norm_num, by decide, ?_⟩
    decide +kernel
  · refine Or.inr ⟨797, 57, 0, by norm_num, by norm_num, by decide, ?_⟩
    decide +kernel
  · refine Or.inr ⟨901, 39, 0, by norm_num, by norm_num, by decide, ?_⟩
    decide +kernel

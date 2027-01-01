import OMAStatements.S_mse_4170595_c2
import Mathlib

namespace OPN4170595

open OMA.S_mse_4170595_c2

lemma case3 (m : ℕ) (hm : Odd m) (h7 : 7 ≤ m) (h5 : ¬ 5 ∣ m) :
    ∃ t, Conditions 5 1 m 2 t ∧ m < t ∧ 2 ^ 2 < m ∧ 2 * m < 2 ^ 2 + t + 1 := by
  obtain ⟨j, rfl⟩ := hm
  have hj : 3 ≤ j := by omega
  obtain ⟨c, hc⟩ := Nat.even_mul_succ_self j
  have hc1 : 1 ≤ c := by nlinarith
  refine ⟨j * (j + 1) - 1, ⟨by norm_num, by norm_num, by norm_num, ?_, ⟨j, rfl⟩,
    ⟨c - 1, by omega⟩, le_refl 2, by omega, ?_⟩, ?_, by omega, ?_⟩
  · exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5
  · have h1 : 1 ≤ j * (j + 1) := by nlinarith
    zify [h1]
    ring
  · have : 2 * j + 2 < j * (j + 1) := by nlinarith
    omega
  · have : 4 * j + 2 < j * (j + 1) + 4 := by nlinarith
    omega

lemma case4 : Conditions 17 1 23 9 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨11, by norm_num⟩, ⟨0, by norm_num⟩,
    by norm_num, by norm_num, by norm_num⟩

end OPN4170595

theorem OMA.solution : type_of% @OMA.S_mse_4170595_c2.main :=
  ⟨OPN4170595.case3, OPN4170595.case4, by norm_num, by norm_num⟩

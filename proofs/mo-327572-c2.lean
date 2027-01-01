import OMAStatements.S_mo_327572_c2
import Mathlib

namespace W7_327572

open OMA.S_mo_327572_c2

theorem rec_a (n : ℕ) : a (n + 1) = (2 * (n : ℚ) + 1) ^ 2 * a n / (4 * ((n : ℚ) + 1) ^ 2) := by
  have h := Nat.succ_mul_centralBinom_succ n
  have h' : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by exact_mod_cast h
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hc : (Nat.centralBinom (n + 1) : ℚ) = 2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) / ((n : ℚ) + 1) := by
    field_simp; linarith
  simp only [a]
  rw [hc]
  field_simp
  ring

theorem rec_c (n : ℕ) : c (n + 1) = c n + 4 / (2 * (n : ℚ) + 1) - 2 / ((n : ℚ) + 1) := by
  simp only [c]
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, harmonic_succ, harmonic_succ, harmonic_succ]
  push_cast
  have h1 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h3 : (2 * (n : ℚ) + 1 + 1) ≠ 0 := by positivity
  field_simp
  ring

end W7_327572

open OMA.S_mo_327572_c2 W7_327572 in
theorem OMA.solution : type_of% @OMA.S_mo_327572_c2.main := by
  refine ⟨⟨by simp [a], fun n => ?_⟩, fun n => ?_, by simp [c], ?_⟩
  · rw [rec_a]
    have : (4 * ((n : ℚ) + 1) ^ 2) ≠ 0 := by positivity
    field_simp
  · rw [rec_a, rec_c]
    have h1 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  · have hH := Real.tendsto_harmonic_sub_log
    have h2 : Filter.Tendsto (fun n : ℕ => (harmonic (2 * n) : ℝ) - Real.log ((2 * n : ℕ) : ℝ))
        Filter.atTop (nhds Real.eulerMascheroniConstant) :=
      hH.comp (Filter.tendsto_atTop_mono (fun n => show id n ≤ 2 * n by simp; omega) Filter.tendsto_id)
    have hlim := ((h2.sub hH).add_const (Real.log 2)).const_mul 4
    rw [sub_self, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    simp only [c]
    push_cast
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [Real.log_mul (by norm_num) hn']
    ring

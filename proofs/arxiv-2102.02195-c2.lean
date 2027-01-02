import OMAStatements.S_arxiv_2102_02195_c2
import Mathlib

namespace W2102_02195

open OMA.S_arxiv_2102_02195_c2

/-- One step of the escape estimate. -/
theorem step (c w : ℂ) (r : ℝ) (hr : 2 ≤ r) (hc : ‖c‖ < r) (hw : r ≤ ‖w‖) :
    (‖w‖ - 1) * ‖w‖ ≤ ‖f c w‖ := by
  unfold f
  have h1 : ‖w ^ 2‖ ≤ ‖w ^ 2 + c‖ + ‖c‖ := by
    have := norm_add_le (w ^ 2 + c) (-c)
    simpa using this
  rw [norm_pow] at h1
  nlinarith

theorem iter_bound (c z : ℂ) (h : max 2 ‖c‖ < ‖z‖) (n : ℕ) :
    (‖z‖ - 1) ^ n * ‖z‖ ≤ ‖(f c)^[n] z‖ := by
  have h2 : 2 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) h
  have hc : ‖c‖ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) h
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hk1 : 1 ≤ (‖z‖ - 1) ^ k := one_le_pow₀ (by linarith)
    have hge : ‖z‖ ≤ ‖(f c)^[k] z‖ := by nlinarith
    have hs := step c ((f c)^[k] z) ‖z‖ h2.le hc hge
    calc (‖z‖ - 1) ^ (k + 1) * ‖z‖ = (‖z‖ - 1) * ((‖z‖ - 1) ^ k * ‖z‖) := by ring
      _ ≤ (‖z‖ - 1) * ‖(f c)^[k] z‖ := by
          apply mul_le_mul_of_nonneg_left ih; linarith
      _ ≤ (‖(f c)^[k] z‖ - 1) * ‖(f c)^[k] z‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); linarith
      _ ≤ ‖f c ((f c)^[k] z)‖ := hs

end W2102_02195

open OMA.S_arxiv_2102_02195_c2 W2102_02195 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_02195_c2.main := by
  intro c z h
  have h2 : 2 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) h
  have hgeo : Filter.Tendsto (fun n : ℕ => (‖z‖ - 1) ^ n * ‖z‖) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const (by linarith)
  exact Filter.tendsto_atTop_mono (iter_bound c z h) hgeo

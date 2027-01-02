import OMAReductions.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Integer lower bounds and Archimedean scaling for the logarithm. -/

namespace GapScale

theorem scale (n d : ℕ) (h : (Real.logb 2 (n:ℝ))^2 < d) :
    ∃ M : ℕ, 0 < M ∧ (Nat.log 2 (n^M) + 1)^2 < d*M^2 := by
  let x := Real.logb 2 (n:ℝ)
  have hd : (0:ℝ) ≤ d := by positivity
  have hh : x < Real.sqrt d := by
    have hs := Real.sq_sqrt hd
    have hn := Real.sqrt_nonneg (d:ℝ)
    change x^2 < (d:ℝ) at h
    nlinarith
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / (Real.sqrt d - x))
  have hpos : 0 < Real.sqrt d - x := sub_pos.mpr hh
  have hm : (0:ℝ) < M := lt_trans (by positivity) hM
  have hlog := Real.natLog_le_logb (n^M) 2
  rw [Nat.cast_pow, Real.logb_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  change (Nat.log 2 (n^M) : ℝ) ≤ M * x at hlog
  have hr := (div_lt_iff₀ hpos).mp hM
  have hs : (Nat.log 2 (n^M):ℝ) + 1 < Real.sqrt d * M := by nlinarith
  have hb := pow_lt_pow_left₀ hs (by positivity) (show 2 ≠ 0 by decide)
  rw [mul_pow, Real.sq_sqrt hd] at hb
  exact ⟨M, by exact_mod_cast hm, by exact_mod_cast hb⟩

theorem low (n d : ℕ) (hn : 4000000000000001000 < n) (h : (Real.logb 2 (n:ℝ))^2 < d) :
    3818 < d := by
  have hv : 15819 ≤ Nat.log 2 (n^256) := by
    exact (show 15819 ≤ Nat.log 2 ((4000000000000001000:ℕ)^256) by decide +kernel).trans
      (Nat.log_mono_right (Nat.pow_le_pow_left hn.le _))
  have hw := Real.natLog_le_logb (n^256) 2
  rw [Nat.cast_pow, Real.logb_pow] at hw
  norm_num only [Nat.cast_ofNat] at hw
  have ht : (15819 : ℝ) ≤ 256 * Real.logb 2 (n:ℝ) :=
    (show (15819:ℝ) ≤ Nat.log 2 (n^256) by exact_mod_cast hv).trans hw
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15819) ht 2
  exact_mod_cast (show (3818:ℝ) < d by nlinarith)

end GapScale

theorem OMA.solution : OMA.R_OeisA217317_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n d hn h
  exact ⟨GapScale.low n d hn h, GapScale.scale n d h⟩

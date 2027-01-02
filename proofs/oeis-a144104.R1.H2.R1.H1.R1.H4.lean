import OMAReductions.R_oeis_a144104_R1_H2_R1_H1_R1
import Mathlib

open Real Finset
namespace CountAnchor

lemma anchor_log :
    (249532984:ℝ)/10000000 ≤ log (68719476736:ℝ) ∧
      log (68719476736:ℝ) ≤ 249532986/10000000 := by
  rw [show (68719476736:ℝ) = 2^36 by norm_num, Real.log_pow]
  push_cast
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

lemma anchor_num {l : ℝ} (lo : 249532984/10000000 ≤ l)
    (hi : l ≤ 249532986/10000000) :
    (3006871000:ℝ) + ((68719476736:ℝ)+68719476736/(10*l^3)) <
      68719476736 / (l-1-1/l-(383/100)/l^2) * l := by
  have lp : 0 < l := by linarith
  have dp : 0 < l-1-1/l-(383/100)/l^2 := by
    have h : 1/l ≤ 1 := (div_le_iff₀ lp).mpr (by linarith)
    have h' : (383/100)/l^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have upper : l-1-1/l-(383/100)/l^2 ≤ (239070728:ℝ)/10000000 := by
    have u : 1/(249532986/10000000:ℝ) ≤ 1/l := by gcongr
    have v : (383/100)/(249532986/10000000:ℝ)^2 ≤ (383/100)/l^2 := by gcongr
    linarith
  calc
    _ ≤ 3006871000 + (68719476736+68719476736/(10*(249532984/10000000:ℝ)^3)) := by gcongr
    _ < 68719476736 / (239070728/10000000:ℝ) * (249532984/10000000) := by norm_num
    _ ≤ _ := by gcongr

lemma defect (m : ℕ) :
    (∑ q ∈ m.primesLE, (log m - log q)) =
      (m.primeCounting:ℝ) * log m - Chebyshev.theta m := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, OMA.R_oeis_a144104_R1_H2_R1.count_primes,
    OMA.R_oeis_a144104_R1_H2_R1.theta_primes]

end CountAnchor

theorem OMA.solution : OMA.R_oeis_a144104_R1_H2_R1_H1_R1.H4 := by
  intro m hm mass L
  have em : (m:ℝ) = 68719476736 := by exact_mod_cast hm
  obtain ⟨lo,hi⟩ := CountAnchor.anchor_log
  rw [← em] at lo hi
  have hl := CountAnchor.anchor_num lo hi
  rw [← em] at hl
  rw [CountAnchor.defect] at mass
  unfold L
  constructor <;> linarith

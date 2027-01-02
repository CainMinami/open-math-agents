import OMAReductions.R_oeis_a246794_R1_H1_R1_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a246794

open Real

private lemma log100 : log 100 ≤ 5 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 100) (by norm_num : (100:ℝ) ≤ 2^7)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private lemma log301 : log 301 ≤ 6 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 301^2)
    (by norm_num : (301:ℝ)^2 ≤ 2^17)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private lemma log1200 : log 1200 ≤ 8 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 1200) (by norm_num : (1200:ℝ) ≤ 2^11)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

private lemma log_sq_bound (x a c r : ℝ) (hx : 1 ≤ x) (ha : 0 < a)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (hb : log a ≤ c) (hh : x ≤ a*r) :
    (log x)^2 ≤ c^2*r := by
  have hs : 1 ≤ √r := Real.one_le_sqrt.mpr hr
  have hp : 0 < √r := by linarith
  have h := Real.log_le_log (by linarith : 0 < x) hh
  rw [Real.log_mul ha.ne' (by linarith : r ≠ 0)] at h
  have ht := Real.log_le_sub_one_of_pos hp
  have he := Real.log_pow (√r) 2
  rw [Real.sq_sqrt (by linarith : 0 ≤ r)] at he
  norm_num at he
  have hu : log x ≤ c*√r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hs)]
  have hlog := Real.log_nonneg hx
  calc
    _ ≤ (c*√r)^2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ r)]

private lemma log_compare (y d : ℝ) (hy : 100 ≤ y) (hd : 300 ≤ d)
    (hs : y ≤ d^2+d) : (y+d)*(log y)^2 ≤ (3/5)*y*d := by
  have hpos : 0 < y+d := by linarith
  by_cases h : y ≤ d
  · have hb := log_sq_bound y 100 5 (y/100) (by linarith) (by norm_num)
      (by norm_num) (by linarith) log100 (by linarith)
    have ht := mul_le_mul_of_nonneg_left hb hpos.le
    nlinarith only [ht,mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ y),
      mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ d by linarith)]
  by_cases h' : y ≤ 4*d
  · have hb := log_sq_bound y 1200 8 (d/300) (by linarith) (by norm_num)
      (by norm_num) (by linarith) log1200 (by linarith)
    have ht := mul_le_mul_of_nonneg_left hb hpos.le
    nlinarith only [ht,mul_le_mul_of_nonneg_right (le_of_not_ge h) (by linarith : 0 ≤ d),sq_nonneg d]
  have hb := log_sq_bound (d+1) 301 6 (d/300) (by linarith) (by norm_num)
    (by norm_num) (by linarith) log301 (by linarith)
  have h₁ := Real.log_le_log (show 0 < y by linarith) (show y ≤ (d+1)^2 by nlinarith)
  rw [Real.log_pow] at h₁
  norm_num at h₁
  have h₂ : (log y)^2 ≤ (2*log (d+1))^2 := by
    have := Real.log_nonneg (by linarith : 1 ≤ y)
    gcongr
  have h₃ : (log y)^2 ≤ (12/25)*d := by nlinarith only [h₂,hb]
  have ht := mul_le_mul_of_nonneg_left h₃ hpos.le
  nlinarith only [ht, mul_le_mul_of_nonneg_right (le_of_not_ge h') (by linarith : 0 ≤ d)]

private lemma cheb_lower (y : ℕ) (hy : 100 ≤ (y:ℝ)) :
    3/5*(y:ℝ) ≤ (Nat.primeCounting y : ℝ)*log y := by
  have hlog : 0 < log y := Real.log_pos (by linarith)
  have h := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge y)
  have hl := Real.log_le_sub_one_of_pos (show 0 < ((y:ℝ)+1)/100 by linarith)
  rw [Real.log_div (by linarith : (y:ℝ)+1 ≠ 0) (by norm_num : (100:ℝ) ≠ 0)] at hl
  have hp := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show 0 ≤ (y:ℝ) by positivity)
  linarith only [h,hl,hp,hy,log100]

private lemma compare_power (y d : ℝ) (i : ℕ) (hy : 100 ≤ y) (hd : 300 ≤ d)
    (hs : y ≤ d^2+d) (hi : 3/5*y ≤ (i:ℝ)*log y) :
    y^(i+1) ≤ (y+d)^i := by
  have hp : 0 < y := by linarith
  have hq : 0 < y+d := by linarith
  have hl : 0 < log y := Real.log_pos (by linarith)
  have ht := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at ht
  have hu := (le_div_iff₀ hq).mp (show log y - log (y+d)+1 ≤ y/(y+d) by linarith only [ht])
  have hh : d ≤ (log (y+d) - log y)*(y+d) := by linarith only [hu]
  have hc : (y+d)*(log y)^2 ≤ ((i:ℝ)*log y)*((log (y+d)-log y)*(y+d)) :=
    (log_compare y d hy hd hs).trans (mul_le_mul hi hh (by linarith) (by positivity))
  apply (Real.log_le_log_iff (pow_pos hp _) (pow_pos hq _)).mp
  rw [Real.log_pow,Real.log_pow, Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right _ (mul_pos hq hl)
  linarith only [hc]

theorem OMA.solution : OMA.R_oeis_a246794_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro y d hy hd hs
  have h : 100 ≤ (y:ℝ) := by exact_mod_cast hy
  have t := compare_power y d (Nat.primeCounting y) h (by exact_mod_cast hd) (by exact_mod_cast hs) (cheb_lower y h)
  exact_mod_cast t

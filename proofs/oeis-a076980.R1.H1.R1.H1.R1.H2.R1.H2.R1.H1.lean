import OMAReductions.R_oeis_a076980_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Real OMA.R_oeis_a076980_R1

private lemma scaled_log {A B s : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : 0 < s) (h : s*(A-B) < B) : s*(log A-log B)<1 := by
  have ht := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at ht
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hs.le) ?_
  rw [div_sub_one hb.ne',← mul_div_assoc,div_lt_iff₀ hb,one_mul]
  exact h

private lemma y_bound {k y : ℕ} (hk : 600 < k) (hy : y ≤ 3*k) :
    y^3 ≤ k^10 := by
  have h : 27 ≤ k^7 := by
    have : k ≤ k^7 := Nat.le_self_pow (by decide) _
    omega
  calc
    _ ≤ (3*k)^3 := Nat.pow_le_pow_left hy _
    _ = 27*k^3 := by ring
    _ ≤ k^7*k^3 := Nat.mul_le_mul_right _ h
    _ = k^10 := by ring

theorem OMA.solution : OMA.R_oeis_a076980_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k y hk hlo hhi hA hB
  have hy := (y_bound hk hhi).trans (leyland_binary_growth (by omega))
  have h4 : 2^k * 2^k < 3^y := by
    rw [← mul_pow]
    have hl : (4:ℕ)^k < 9^k := Nat.pow_lt_pow_left (by decide) (by omega)
    exact hl.trans_le (by
      rw [show 9=3^2 by decide,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hlo)
  have h10 : (2:ℕ)^k * 2^k < 10^k := by
    rw [← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have ha : 2^k * 10^k < 3^y + 2^k * 3^y := by
    have hle := Nat.mul_le_mul_left (2^k) (show 10^k ≤ 3^y+2^k by omega)
    rw [mul_add] at hle
    omega
  have hb : 2^k * 3^y < 10^k + 2^k * 10^k := by
    have hle := Nat.mul_le_mul_left (2^k) (show 3^y ≤ 10^k+2^k by
      have := leyland_binary_growth (k:=k) (by omega)
      omega)
    rw [mul_add] at hle
    omega
  have ha' : (2:ℝ)^k * 10^k < 3^y + 2^k * 3^y := by exact_mod_cast ha
  have hb' : (2:ℝ)^k * 3^y < 10^k + 2^k * 10^k := by exact_mod_cast hb
  have e₁ := scaled_log (by positivity : (0:ℝ) < 10^k) (by positivity : (0:ℝ) < 3^y)
    (by positivity : (0:ℝ) < 2^k) (by linarith only [ha'])
  have e₂ := scaled_log (by positivity : (0:ℝ) < 3^y) (by positivity : (0:ℝ) < 10^k)
    (by positivity : (0:ℝ) < 2^k) (by linarith only [hb'])
  rw [log_pow,log_pow] at e₁ e₂
  rw [← abs_of_pos (by positivity : (0:ℝ)<2^k),← abs_mul,abs_lt]
  constructor <;> linarith only [e₁,e₂]

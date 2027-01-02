import OMAReductions.R_oeis_a005234_R1_H1_R2
import Mathlib

namespace OMA.P_A005234_width

lemma large (p : ℕ) (hp : p.Prime) (h : 30 < p) :
    (3*p)^2 ≤ primorial p ∧
    (2/3:ℝ) * (Real.log (↑(primorial p+3*p) : ℝ))^2 ≤ (Real.log (primorial p : ℝ))^2 := by
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul ((p-1)/2) (by omega)
  have e : primorial 7 = 210 := by decide
  have d : 210 ∣ primorial p := by
    rw [← e]
    exact primorial_dvd_primorial (by omega)
  have cop (r : ℕ) (hr : r.Prime) (h7 : 7 < r) : r.Coprime 210 := by
    rw [← e,hr.coprime_iff_not_dvd,hr.dvd_primorial_iff]
    omega
  have dq : q ∣ primorial p := hq.dvd_primorial_iff.mpr (by omega)
  have cp : p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun hd =>
    (show q < p by omega).not_ge (Nat.le_of_dvd hq.pos hd))
  have dm := (cp.mul_right (cop p hp (by omega))).mul_dvd_of_dvd_of_dvd
    (hp.dvd_primorial_iff.mpr le_rfl) ((cop q hq (by omega)).mul_dvd_of_dvd_of_dvd dq d)
  have pp := primorial_pos p
  have h1 := Nat.le_of_dvd pp dm
  have hw : (3*p)^2 ≤ primorial p := by
    nlinarith [Nat.mul_le_mul_left p (show 9*p ≤ q*210 by omega)]
  refine ⟨hw,?_⟩
  have ha : 2^5 ≤ primorial p := by nlinarith
  have hb : primorial p + 3*p ≤ 2*primorial p := by nlinarith
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2^5)
    (show (2:ℝ)^5 ≤ (primorial p : ℝ) by exact_mod_cast ha)
  rw [Real.log_pow] at hl
  norm_num at hl
  have hu := Real.log_le_log (show 0 < (↑(primorial p+3*p) : ℝ) by positivity)
    (show (↑(primorial p+3*p) : ℝ) ≤ 2*(primorial p:ℝ) by exact_mod_cast hb)
  rw [Real.log_mul (by norm_num) (by positivity)] at hu
  have hn := Real.log_nonneg (show 1 ≤ (↑(primorial p+3*p) : ℝ) by
    exact_mod_cast (show 1 ≤ primorial p+3*p by omega))
  have hh := pow_le_pow_left₀ hn (show Real.log (↑(primorial p+3*p) : ℝ) ≤
    6/5 * Real.log (primorial p:ℝ) by linarith) 2
  nlinarith [sq_nonneg (Real.log (primorial p:ℝ))]

end OMA.P_A005234_width

theorem OMA.solution : OMA.R_oeis_a005234_R1_H1_R2.H2 := by
  exact OMA.P_A005234_width.large


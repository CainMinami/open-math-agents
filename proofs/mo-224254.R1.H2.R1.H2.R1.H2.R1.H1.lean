import OMAReductions.R_mo_224254_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Idea: for 800 < n ≤ 1600 only a crude lower bound is needed. Since `pi2 n ≥ 0` and
`twinConst ≤ 1`, it suffices to show `2 * ∫_2^n dx/log²x < log(n+2)² √(n+2)`.
The integral is at most `14 / (log 2)² + 1584 / (log 16)² ≤ 237` (split at 16), while
`log(n+2)² √(n+2) ≥ (9 log 2)² · 27 > 1040`.
-/

namespace Mo224

open OMA.S_mo_224254

lemma twinConst_nonneg : 0 ≤ twinConst := by
  apply tprod_nonneg
  intro p
  have h1 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.2
  have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) - 1 := by linarith
  have h3 : (0 : ℝ) < (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
  have h4 : 1 / (((p : ℕ) : ℝ) - 1) ^ 2 ≤ 1 := by
    rw [div_le_one h3]
    nlinarith
  linarith

lemma twinConst_le_one : twinConst ≤ 1 := by
  rw [twinConst]
  apply tprod_le_of_prod_le'
  · norm_num
  · intro s
    refine Finset.prod_le_one (fun p _ => ?_) (fun p _ => ?_)
    · have h1 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.2
      have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) - 1 := by linarith
      have h3 : (0 : ℝ) < (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
      have h4 : 1 / (((p : ℕ) : ℝ) - 1) ^ 2 ≤ 1 := by
        rw [div_le_one h3]
        nlinarith
      linarith
    · have h3 : (0 : ℝ) ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
      linarith

lemma integrand_cont : ContinuousOn (fun x : ℝ => 1 / Real.log x ^ 2) (Set.Icc 2 1600) := by
  have hlog : ContinuousOn (fun x : ℝ => Real.log x) (Set.Icc (2 : ℝ) 1600) :=
    Real.continuousOn_log.mono (fun x hx => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have := hx.1
      linarith)
  have hadd : ContinuousOn (fun x : ℝ => (Real.log x) ^ 2) (Set.Icc (2 : ℝ) 1600) := hlog.pow 2
  have hne : ∀ x ∈ Set.Icc (2 : ℝ) 1600, (Real.log x) ^ 2 ≠ 0 := by
    intro x hx h0
    have h1 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.1
    have h2 := Real.log_two_gt_d9
    have : 0 < (Real.log x) ^ 2 := by nlinarith [sq_nonneg (Real.log x - Real.log 2)]
    exact absurd h0 (ne_of_gt this)
  exact continuousOn_const.div hadd hne

lemma integrable_of (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1600) :
    IntervalIntegrable (fun x : ℝ => 1 / Real.log x ^ 2) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact integrand_cont.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)

lemma bound_2_16 : ∫ x in (2 : ℝ)..16, 1 / Real.log x ^ 2 ≤ 14 * 2.09 := by
  have hab : (2 : ℝ) ≤ 16 := by norm_num
  have hf := integrable_of 2 16 le_rfl hab (by norm_num)
  have hg : IntervalIntegrable (fun _ : ℝ => (2.09 : ℝ)) MeasureTheory.volume 2 16 :=
    intervalIntegrable_const
  have hle : ∀ x ∈ Set.Icc (2 : ℝ) 16, 1 / Real.log x ^ 2 ≤ (2.09 : ℝ) := by
    intro x hx
    have h1 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.1
    have h2 := Real.log_two_gt_d9
    have hpos : 0 < Real.log x := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.log x ^ 2)]
    nlinarith [sq_nonneg (Real.log x - Real.log 2)]
  have h := intervalIntegral.integral_mono_on hab hf hg hle
  rw [intervalIntegral.integral_const] at h
  simp only [smul_eq_mul] at h
  have hb : (16 : ℝ) - 2 = 14 := by norm_num
  rw [hb] at h
  exact h

lemma bound_16_n (n : ℕ) (hn : 16 ≤ n) (hn1600 : n ≤ 1600) :
    ∫ x in (16 : ℝ)..(n : ℝ), 1 / Real.log x ^ 2 ≤ 0.131 * ((n : ℝ) - 16) := by
  have hab : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hf := integrable_of 16 (n : ℝ) (by norm_num) hab (by exact_mod_cast hn1600)
  have hg : IntervalIntegrable (fun _ : ℝ => (0.131 : ℝ)) MeasureTheory.volume 16 (n : ℝ) :=
    intervalIntegrable_const
  have hle : ∀ x ∈ Set.Icc (16 : ℝ) (n : ℝ), 1 / Real.log x ^ 2 ≤ (0.131 : ℝ) := by
    intro x hx
    have h1 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx.1
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    have h2 := Real.log_two_gt_d9
    have hpos : 0 < Real.log x := by linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.log x ^ 2)]
    nlinarith [sq_nonneg (Real.log x - 4 * Real.log 2)]
  have h := intervalIntegral.integral_mono_on hab hf hg hle
  rw [intervalIntegral.integral_const] at h
  simp only [smul_eq_mul] at h
  linarith [h]

end Mo224

open Mo224 OMA.S_mo_224254

theorem OMA.solution : OMA.R_mo_224254_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn800 hn1600
  have hn800r : (800 : ℝ) < (n : ℝ) := by exact_mod_cast hn800
  have hn1600r : (n : ℝ) ≤ 1600 := by exact_mod_cast hn1600
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by linarith
  have h16n : (16 : ℝ) ≤ (n : ℝ) := by linarith
  have hn16 : 16 ≤ n := by omega
  -- split the integral at 16
  have hI1 := bound_2_16
  have hI2 := bound_16_n n hn16 hn1600
  have h2_16 := integrable_of 2 16 le_rfl (by norm_num) (by norm_num)
  have h16_n := integrable_of 16 (n : ℝ) (by norm_num) h16n (by exact_mod_cast hn1600)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h2_16 h16_n
  have hI : ∫ x in (2 : ℝ)..(n : ℝ), 1 / Real.log x ^ 2 ≤ 237 := by
    rw [← hsplit]
    have hnsub : (n : ℝ) - 16 ≤ 1584 := by linarith
    have h3 : (0.131 : ℝ) * ((n : ℝ) - 16) ≤ 0.131 * 1584 := by linarith
    linarith
  -- nonnegativity of the integral
  have hI0 : 0 ≤ ∫ x in (2 : ℝ)..(n : ℝ), 1 / Real.log x ^ 2 := by
    apply intervalIntegral.integral_nonneg h2n
    intro x hx
    have h1 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.1
    have h2 := Real.log_two_gt_d9
    have hpos : 0 < Real.log x := by linarith
    positivity
  -- twin constant bounds
  have hP0 := twinConst_nonneg
  have hP1 := twinConst_le_one
  have hpileft : 2 * twinConst * ∫ x in (2 : ℝ)..(n : ℝ), 1 / Real.log x ^ 2 ≤ 474 := by
    have h1 : twinConst * ∫ x in (2 : ℝ)..(n : ℝ), 1 / Real.log x ^ 2 ≤ 1 * 237 :=
      mul_le_mul hP1 hI hI0 (by linarith)
    linarith
  -- lower bound of log(n+2)^2 * sqrt(n+2)
  have hlog : 9 * Real.log 2 ≤ Real.log ((n : ℝ) + 2) := by
    have h1 : (512 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 512) h1
    have h3 : Real.log 512 = 9 * Real.log 2 := by
      rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hsqrt : 27 ≤ Real.sqrt ((n : ℝ) + 2) := by
    have h1 : (729 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have h2 := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt 729 = 27 := by
      rw [show (729 : ℝ) = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hlog2 := Real.log_two_gt_d9
  have hlogpos : (0 : ℝ) < Real.log ((n : ℝ) + 2) := by linarith
  have hsq : (38 : ℝ) ≤ Real.log ((n : ℝ) + 2) ^ 2 := by nlinarith
  have hR : 1000 < Real.log ((n : ℝ) + 2) ^ 2 * Real.sqrt ((n : ℝ) + 2) := by
    have : (38 : ℝ) * 27 ≤ Real.log ((n : ℝ) + 2) ^ 2 * Real.sqrt ((n : ℝ) + 2) :=
      mul_le_mul hsq hsqrt (by norm_num) (by linarith)
    linarith
  have hpi : (0 : ℝ) ≤ (pi2 n : ℝ) := by positivity
  linarith


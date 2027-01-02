import OMAStatements.S_mo_269405_c2
import Mathlib

namespace W5_269405
open OMA.S_mo_269405_c2

theorem last (P : ℕ → Prop) (m : ℕ) (h0 : P 0) :
    ∃ k ≤ m, P k ∧ (k = m ∨ ¬ P (k + 1)) := by
  induction m with
  | zero => exact ⟨0, le_rfl, h0, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨k, hk, hP, h⟩ := ih
    rcases h with rfl | h
    · by_cases h : P (k + 1)
      · exact ⟨k + 1, le_rfl, h, Or.inl rfl⟩
      · exact ⟨k, Nat.le_succ k, hP, Or.inr h⟩
    · exact ⟨k, hk.trans (Nat.le_succ m), hP, Or.inr h⟩

theorem cos_step {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cos x - Real.cos y ≤ y * (y - x) := by
  rw [Real.cos_sub_cos]
  have e : -2 * Real.sin ((x + y) / 2) * Real.sin ((x - y) / 2)
      = 2 * (Real.sin ((x + y) / 2) * Real.sin ((y - x) / 2)) := by
    rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.sin_neg]; ring
  rw [e]
  have h1 : |Real.sin ((x + y) / 2)| ≤ (x + y) / 2 :=
    Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by linarith))
  have h2 : |Real.sin ((y - x) / 2)| ≤ (y - x) / 2 :=
    Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by linarith))
  have h3 : Real.sin ((x + y) / 2) * Real.sin ((y - x) / 2) ≤ (x + y) / 2 * ((y - x) / 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
  nlinarith

theorem sin_step {x y : ℝ} (hxy : x ≤ y) : Real.sin y - Real.sin x ≤ y - x := by
  have h := Real.abs_sin_le_abs (x := (y - x) / 2)
  rw [Real.sin_sub_sin]
  have h2 := Real.abs_cos_le_one ((y + x) / 2)
  have h3 : Real.sin ((y - x) / 2) * Real.cos ((y + x) / 2) ≤ (y - x) / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rw [abs_of_nonneg (by linarith : 0 ≤ (y - x) / 2)] at h
    nlinarith [abs_nonneg (Real.sin ((y - x) / 2)), abs_nonneg (Real.cos ((y + x) / 2))]
  linarith

theorem approx (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) (hm : 1 ≤ m) :
    ApproxBySines y m (7 / (m * √m)) := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  set h : ℝ := Real.pi / (2 * m) with hh
  have hh0 : 0 < h := by positivity
  have hmh : (m : ℝ) * h = Real.pi / 2 := by rw [hh]; field_simp
  have harg : ∀ a : ℕ, Real.pi * a / (2 * m) = a * h := fun a => by rw [hh]; ring
  have hδ : 0 ≤ 7 / (m * √m) := by positivity
  unfold ApproxBySines
  simp only [harg]
  obtain ⟨c, hc, hc1, hc2⟩ := last (fun c => Real.sin (c * h) ≤ 1 - y) m (by simpa using hy.2)
  set r := 1 - y - Real.sin (c * h) with hr
  have hr0 : 0 ≤ r := by linarith
  rcases hc2 with rfl | hc2
  · refine ⟨c, c, le_rfl, le_rfl, ?_⟩
    rw [hmh, Real.sin_pi_div_two] at hr
    have : y = 0 := le_antisymm (by linarith) hy.1
    rw [this]; simpa using hδ
  have hrh : r ≤ h := by
    have := sin_step (x := c * h) (y := (c + 1 : ℕ) * h) (by push_cast; nlinarith)
    push_cast at this hc2
    linarith
  have hch : 0 ≤ Real.sin (c * h) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    have : (c : ℝ) ≤ m := by exact_mod_cast hc
    nlinarith
  obtain ⟨k, hk, hk1, hk2⟩ := last (fun k => 1 - Real.cos (k * h) ≤ r) m (by simpa using hr0)
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
  refine ⟨m - k, c, Nat.sub_le _ _, hc, ?_⟩
  have hs : Real.sin (((m - k : ℕ) : ℝ) * h) = Real.cos (k * h) := by
    rw [Nat.cast_sub hk, sub_mul, hmh, Real.sin_pi_div_two_sub]
  rw [hs]
  have e : y - (Real.cos (k * h) - Real.sin (c * h)) = -(r - (1 - Real.cos (k * h))) := by
    rw [hr]; ring
  rw [e, abs_neg, abs_of_nonneg (by linarith)]
  rcases hk2 with rfl | hk2
  · rw [hmh, Real.cos_pi_div_two]
    have := hy.1
    linarith
  have hstep := cos_step (x := k * h) (y := (k + 1 : ℕ) * h) (by positivity)
    (by push_cast; nlinarith)
  push_cast at hstep hk2
  have h1 : r - (1 - Real.cos (k * h)) ≤ (k + 1) * h ^ 2 := by nlinarith
  refine h1.trans ?_
  -- bound on `k`
  have hkh : (k : ℝ) * h ≤ Real.pi / 2 := by nlinarith
  have hcos : Real.cos (k * h) ≤ 1 - 2 / Real.pi ^ 2 * (k * h) ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hk3 : 2 / Real.pi ^ 2 * (k * h) ^ 2 ≤ h := by linarith
  have hk4 : (k : ℝ) ^ 2 ≤ Real.pi * m := by
    have : 2 / Real.pi ^ 2 * (k * h) ^ 2 = (k ^ 2 / (Real.pi * m)) * h := by
      rw [hh]; field_simp
    rw [this] at hk3
    have h5 : (k : ℝ) ^ 2 / (Real.pi * m) ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    exact (div_le_one (by positivity)).1 h5
  set q := √(m : ℝ) with hq
  have hq2 : q ^ 2 = m := Real.sq_sqrt hmpos.le
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hm0
  have hk5 : (k : ℝ) ≤ 1.775 * q := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  rw [hh, ← hq2, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h6 : Real.pi ^ 2 ≤ 9.9225 := by nlinarith
  have h7 : ((k : ℝ) + 1) * Real.pi ^ 2 ≤ 2.775 * q * 9.9225 :=
    mul_le_mul (by linarith) h6 (by positivity) (by positivity)
  have h8 : 0 < q ^ 3 := by positivity
  calc ((k : ℝ) + 1) * Real.pi ^ 2 * (q ^ 2 * q) ≤ 2.775 * q * 9.9225 * (q ^ 2 * q) := by gcongr
    _ ≤ 7 * (2 * q ^ 2) ^ 2 := by nlinarith [pow_pos (by linarith : 0 < q) 4]

theorem I_mem : I ∈ Set.Icc (0 : ℝ) 1 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  constructor
  · apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    have := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
    have : 0 ≤ Real.pi - x := by linarith [hx.2]
    positivity
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
      (f := fun x => x ^ 2 * (Real.pi - x) / (Real.pi * Real.sin x)) (by
        intro x hx
        rw [Set.uIoc_of_le zero_le_one] at hx
        have hs := Real.sin_gt_sub_cube hx.1
        have hx0 := hx.1
        have hs0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
        have h2 : 0 ≤ Real.pi - x := by linarith [hx.2]
        rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
        have h3 : x * (Real.pi - x) ≤ Real.pi * (1 - x ^ 2 / 6) := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ Real.pi) (by linarith [hx.2] : 0 ≤ 1 - x),
            mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 6 - Real.pi)]
        calc x ^ 2 * (Real.pi - x) = x * (x * (Real.pi - x)) := by ring
          _ ≤ x * (Real.pi * (1 - x ^ 2 / 6)) := by gcongr
          _ = Real.pi * (x - x ^ 3 / 6) := by ring
          _ ≤ Real.pi * Real.sin x := by gcongr)
    have h' := (le_abs_self _).trans h
    simpa [I] using h'

end W5_269405

theorem OMA.solution : type_of% @OMA.S_mo_269405_c2.main :=
  ⟨W5_269405.approx, W5_269405.I_mem, W5_269405.approx _ W5_269405.I_mem⟩

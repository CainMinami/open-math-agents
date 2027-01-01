import OMAStatements.S_mo_259119_c2

open MeasureTheory Complex
open scoped ENNReal Real

namespace OMA_mo_259119_c2_proof

private noncomputable def doubleSum (z x y : ℝ) : ℝ :=
  (1 / (2 * Real.pi * z)) *
    ∑' n : ℤ, ∑' m : ℤ,
      Real.exp (-z * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
        Real.cos ((m : ℝ) * y) * Real.cos ((n : ℝ) * x)

private noncomputable def dualLatticeSum (z x y : ℝ) : ℝ :=
  ∑' l : ℤ, ∑' k : ℤ,
    (z ^ 2 + (y + 2 * Real.pi * (k : ℝ)) ^ 2 + (x + 2 * Real.pi * (l : ℝ)) ^ 2) ^
      (-(3 : ℝ) / 2)

private noncomputable def term (z x y : ℝ) (p : ℤ × ℤ) : ℝ :=
  Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
    Real.cos ((p.2 : ℝ) * y) * Real.cos ((p.1 : ℝ) * x)

private noncomputable def dualTerm (z x y : ℝ) (p : ℤ × ℤ) : ℝ :=
  (z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) ^
    (-(3 : ℝ) / 2)

private lemma summable_exp_neg_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * |(k : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hlt).congr fun n => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  exact Summable.of_nat_of_neg_add_one (hnat.congr fun n => by simp)
    (((summable_nat_add_iff 1).mpr hnat).congr fun n => by
      simp only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, abs_neg]
      rw [Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)])

private lemma summable_exp_neg_shift_sq {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Summable (fun k : ℤ => Real.exp (-(u + 2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t))) := by
  let c : ℝ := Real.pi ^ 2 / (4 * t)
  have hc : 0 < c := by positivity
  let C : ℝ := Real.exp (c * (|u| / Real.pi + 1))
  refine ((summable_exp_neg_abs_int hc).mul_left C).of_nonneg_of_le
    (fun _ => le_of_lt (Real.exp_pos _)) fun k => ?_
  rw [show C * Real.exp (-c * |(k : ℝ)|) = Real.exp (c * (|u| / Real.pi + 1) - c * |(k : ℝ)|) by
    simp only [C, ← Real.exp_add]; congr 1; ring]
  refine Real.exp_le_exp.mpr ?_
  by_cases hk : |(k : ℝ)| ≤ |u| / Real.pi + 1
  · have h1 : 0 ≤ c * (|u| / Real.pi + 1 - |(k : ℝ)|) := mul_nonneg (le_of_lt hc) (by linarith)
    have h2 : -(u + 2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u + 2 * Real.pi * (k : ℝ))]) (by positivity)
    linarith
  · push Not at hk
    have hpi : 0 < Real.pi := Real.pi_pos
    have hge : Real.pi * |(k : ℝ)| ≤ |u + 2 * Real.pi * (k : ℝ)| := by
      have htri : |2 * Real.pi * (k : ℝ)| - |u| ≤ |u + 2 * Real.pi * (k : ℝ)| := by
        have := norm_sub_norm_le (2 * Real.pi * (k : ℝ)) (-u)
        simpa [sub_neg_eq_add, add_comm] using this
      have h2pi : |2 * Real.pi * (k : ℝ)| = 2 * Real.pi * |(k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      have hu : |u| < Real.pi * |(k : ℝ)| := by
        have hmul := mul_lt_mul_of_pos_left hk hpi
        have hEq : Real.pi * (|u| / Real.pi + 1) = |u| + Real.pi := by field_simp
        linarith
      linarith
    have hsq : Real.pi ^ 2 * (k : ℝ) ^ 2 ≤ (u + 2 * Real.pi * (k : ℝ)) ^ 2 := by
      have hnn : 0 ≤ Real.pi * |(k : ℝ)| := by positivity
      have := sq_le_sq' (by linarith [abs_nonneg (u + 2 * Real.pi * (k : ℝ)), hnn]) hge
      simpa [mul_pow, sq_abs] using this
    have hk1 : 1 ≤ |(k : ℝ)| := by
      have : 0 ≤ |u| / Real.pi := by positivity
      linarith
    have hlin : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ), hk1]
    have hdiv : c * |(k : ℝ)| ≤ (u + 2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t) := by
      simp only [c]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [hsq, hlin, sq_nonneg Real.pi]) (by positivity)
    have hpos : 0 ≤ c * (|u| / Real.pi + 1) := by positivity
    rw [neg_div]; linarith

private lemma summable_exp_neg_norm_int_prod {z : ℝ} (hz : 0 < z) :
    Summable (fun p : ℤ × ℤ => Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))) := by
  have h1 := summable_exp_neg_abs_int (c := z / 2) (by linarith)
  have hprod : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(z / 2) * |(p.1 : ℝ)|) * Real.exp (-(z / 2) * |(p.2 : ℝ)|)) :=
    h1.mul_of_nonneg h1 (fun _ => le_of_lt (Real.exp_pos _)) (fun _ => le_of_lt (Real.exp_pos _))
  refine hprod.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) fun p => ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hle : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) / 2 ≤ Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by
      nlinarith [sq_nonneg (|(p.1 : ℝ)| - |(p.2 : ℝ)|), sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ)])
  nlinarith [hz, hle]

private lemma summable_pow_exp_neg_norm {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ =>
      (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
        Real.exp (-c * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))) := by
  let a : ℝ := c / 4
  have ha : 0 < a := by positivity
  refine ((summable_exp_neg_norm_int_prod (z := c / 2) (by linarith)).mul_left (1 + 2 / a ^ 2)).of_nonneg_of_le
    (fun _ => by positivity) fun p => ?_
  set r : ℝ := Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have he : (a * r) ^ 2 / 2 ≤ Real.exp (a * r) := by
    have h1 := Real.sum_le_exp_of_nonneg (mul_nonneg (le_of_lt ha) hr) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at h1
    linarith [mul_nonneg (le_of_lt ha) hr]
  have hbound : 1 + r ^ 2 ≤ (1 + 2 / a ^ 2) * Real.exp (a * r) := by
    have h1 : 1 ≤ Real.exp (a * r) := Real.one_le_exp (mul_nonneg (le_of_lt ha) hr)
    have h2 : r ^ 2 ≤ (2 / a ^ 2) * Real.exp (a * r) := by
      have := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 / a ^ 2 by positivity)
      have hEq : 2 / a ^ 2 * ((a * r) ^ 2 / 2) = r ^ 2 := by field_simp
      linarith
    linarith
  have hexp : Real.exp (a * r) * Real.exp (-c * r) ≤ Real.exp (-(c / 2) * r) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; simp only [a]; nlinarith [hc, hr]
  calc (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * Real.exp (-c * r)
      = (1 + r ^ 2) * Real.exp (-c * r) := by rw [hr2]; ring
    _ ≤ ((1 + 2 / a ^ 2) * Real.exp (a * r)) * Real.exp (-c * r) :=
        mul_le_mul_of_nonneg_right hbound (le_of_lt (Real.exp_pos _))
    _ = (1 + 2 / a ^ 2) * (Real.exp (a * r) * Real.exp (-c * r)) := by ring
    _ ≤ (1 + 2 / a ^ 2) * Real.exp (-(c / 2) * r) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma summable_term {z : ℝ} (hz : 0 < z) (x y : ℝ) :
    Summable (fun p : ℤ × ℤ => term z x y p) := by
  refine (summable_exp_neg_norm_int_prod hz).of_norm_bounded fun p => ?_
  simp only [term, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)|
      ≤ Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) * 1 * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (le_of_lt (Real.exp_pos _)))
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma summable_inv_abs_int_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℤ => (1 + |(k : ℝ)|) ^ (-p)) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ (-p)) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine h1.congr fun n => ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one, add_comm]
  exact Summable.of_nat_of_neg_add_one (hnat.congr fun n => by simp)
    (((summable_nat_add_iff 1).mpr hnat).congr fun n => by
      simp only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, abs_neg]
      rw [Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)])

private lemma coord_quad_bound {z : ℝ} (hz : 0 < z) (u : ℝ) :
    ∃ C > 0, ∀ k : ℤ, (1 + |(k : ℝ)|) ^ 2 ≤ C * (z ^ 2 / 2 + (u + 2 * Real.pi * (k : ℝ)) ^ 2) := by
  let C : ℝ := max (2 * (1 + (|u| / Real.pi + 1)) ^ 2 / z ^ 2) (4 / Real.pi ^ 2)
  have hC1 : 2 * (1 + (|u| / Real.pi + 1)) ^ 2 / z ^ 2 ≤ C := le_max_left _ _
  have hC2 : 4 / Real.pi ^ 2 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC2
  refine ⟨C, hCpos, fun k => ?_⟩
  by_cases hk : |(k : ℝ)| ≤ |u| / Real.pi + 1
  · have h1 : (1 + |(k : ℝ)|) ^ 2 ≤ (1 + (|u| / Real.pi + 1)) ^ 2 := by
      have hnn : 0 ≤ 1 + |(k : ℝ)| := by positivity
      have hle : 1 + |(k : ℝ)| ≤ 1 + (|u| / Real.pi + 1) := by linarith
      exact pow_le_pow_left₀ hnn hle 2
    have h3 : (1 + (|u| / Real.pi + 1)) ^ 2 ≤ C * (z ^ 2 / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hC1 (show (0 : ℝ) ≤ z ^ 2 / 2 by positivity)
      have hEq : 2 * (1 + (|u| / Real.pi + 1)) ^ 2 / z ^ 2 * (z ^ 2 / 2) =
          (1 + (|u| / Real.pi + 1)) ^ 2 := by field_simp
      linarith
    have h2 : C * (z ^ 2 / 2) ≤ C * (z ^ 2 / 2 + (u + 2 * Real.pi * (k : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (le_of_lt hCpos)
    exact (h1.trans h3).trans h2
  · push Not at hk
    have hpi : 0 < Real.pi := Real.pi_pos
    have hge : Real.pi * |(k : ℝ)| ≤ |u + 2 * Real.pi * (k : ℝ)| := by
      have htri : |2 * Real.pi * (k : ℝ)| - |u| ≤ |u + 2 * Real.pi * (k : ℝ)| := by
        have := norm_sub_norm_le (2 * Real.pi * (k : ℝ)) (-u)
        simpa [sub_neg_eq_add, add_comm] using this
      have h2pi : |2 * Real.pi * (k : ℝ)| = 2 * Real.pi * |(k : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      have hu : |u| < Real.pi * |(k : ℝ)| := by
        have hm := mul_lt_mul_of_pos_left hk hpi
        have hEq : Real.pi * (|u| / Real.pi + 1) = |u| + Real.pi := by field_simp
        linarith
      linarith
    have hsq : Real.pi ^ 2 * (k : ℝ) ^ 2 ≤ (u + 2 * Real.pi * (k : ℝ)) ^ 2 := by
      have hnn : 0 ≤ Real.pi * |(k : ℝ)| := by positivity
      have := pow_le_pow_left₀ hnn hge 2
      simpa [mul_pow, sq_abs] using this
    have hk1 : 1 ≤ |(k : ℝ)| := by
      have : 0 ≤ |u| / Real.pi := by positivity
      linarith
    have h1k : (1 + |(k : ℝ)|) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
      have hle : 1 + |(k : ℝ)| ≤ 2 * |(k : ℝ)| := by linarith
      have hp := pow_le_pow_left₀ (by positivity) hle 2
      calc (1 + |(k : ℝ)|) ^ 2 ≤ (2 * |(k : ℝ)|) ^ 2 := hp
        _ = 4 * (k : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
    have h4 : 4 * (k : ℝ) ^ 2 ≤ C * (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hC2 (show (0 : ℝ) ≤ Real.pi ^ 2 * (k : ℝ) ^ 2 by positivity)
      have hEq : 4 / Real.pi ^ 2 * (Real.pi ^ 2 * (k : ℝ) ^ 2) = 4 * (k : ℝ) ^ 2 := by field_simp
      linarith
    have h5 : C * (Real.pi ^ 2 * (k : ℝ) ^ 2) ≤ C * (z ^ 2 / 2 + (u + 2 * Real.pi * (k : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hsq, sq_nonneg z]) (le_of_lt hCpos)
    exact (h1k.trans h4).trans h5

private lemma summable_dualTerm {z : ℝ} (hz : 0 < z) (x y : ℝ) :
    Summable (fun p : ℤ × ℤ => dualTerm z x y p) := by
  have h1 : Summable (fun k : ℤ => (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ))) :=
    summable_inv_abs_int_rpow (p := 3 / 2) (by norm_num)
  rcases coord_quad_bound hz x with ⟨C₁, hC₁, hx_b⟩
  rcases coord_quad_bound hz y with ⟨C₂, hC₂, hy_b⟩
  let C : ℝ := max C₁ C₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hprod : Summable (fun p : ℤ × ℤ =>
      (2 * C) ^ ((3 : ℝ) / 2) *
        ((1 + |(p.1 : ℝ)|) ^ (-(3 / 2 : ℝ)) * (1 + |(p.2 : ℝ)|) ^ (-(3 / 2 : ℝ)))) :=
    (Summable.mul_of_nonneg h1 h1 (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  refine hprod.of_nonneg_of_le (fun p => by unfold dualTerm; positivity) fun p => ?_
  unfold dualTerm
  have hA : (1 + |(p.1 : ℝ)|) ^ 2 ≤ C * (z ^ 2 / 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) :=
    (hx_b p.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hB : (1 + |(p.2 : ℝ)|) ^ 2 ≤ C * (z ^ 2 / 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2) :=
    (hy_b p.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hsq : (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) ≤
      ((1 + |(p.1 : ℝ)|) ^ 2 + (1 + |(p.2 : ℝ)|) ^ 2) / 2 := by
    linarith [sq_nonneg ((1 + |(p.1 : ℝ)|) - (1 + |(p.2 : ℝ)|))]
  have ham : (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) ≤
      (2 * C) * (z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) := by
    have hsum := add_le_add hA hB
    have hCeq : C * (z ^ 2 / 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) +
        C * (z ^ 2 / 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2) =
        C * (z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) := by ring
    have hnonneg : 0 ≤ C * (z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) := by positivity
    linarith
  have hbase_pos : 0 < (1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|) := by positivity
  have hstep := Real.rpow_le_rpow_of_nonpos hbase_pos ham (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  have heq_neg : -(3 : ℝ) / 2 = -(3 / 2 : ℝ) := by norm_num
  rw [heq_neg]
  have hmul : (z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) ^ (-(3 / 2 : ℝ)) =
      (2 * C) ^ ((3 : ℝ) / 2) *
        ((2 * C) * (z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2)) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.mul_rpow (x := 2 * C) (by positivity) (by positivity), ← mul_assoc, ← Real.rpow_add (by positivity)]
    norm_num
  rw [hmul]
  have hsplit : ((1 + |(p.1 : ℝ)|) * (1 + |(p.2 : ℝ)|)) ^ (-(3 / 2 : ℝ)) =
      (1 + |(p.1 : ℝ)|) ^ (-(3 / 2 : ℝ)) * (1 + |(p.2 : ℝ)|) ^ (-(3 / 2 : ℝ)) :=
    Real.mul_rpow (by positivity) (by positivity)
  rw [← hsplit]
  exact mul_le_mul_of_nonneg_left hstep (by positivity)

-- Step 1: 1D shifted Gaussian Poisson summation
private lemma theta_poisson_cos {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2) * Real.cos ((m : ℝ) * y)) =
      Real.sqrt (Real.pi / t) *
        ∑' k : ℤ, Real.exp (-(y + 2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ha : 0 < ((t / Real.pi : ℝ) : ℂ).re := by simp [div_pos ht hpi]
  let b : ℂ := Complex.I * (y / (2 * Real.pi) : ℝ)
  have hq := Complex.tsum_exp_neg_quadratic ha b
  have hsum_L : Summable (fun m : ℤ =>
      Complex.exp (-(Real.pi : ℂ) * ((t / Real.pi : ℝ) : ℂ) * (m : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (m : ℂ))) := by
    refine (summable_exp_neg_abs_int ht).of_norm_bounded fun m => ?_
    simp only [Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * ((t / Real.pi : ℝ) : ℂ) * (m : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * b * (m : ℂ)).re = -t * (m : ℝ) ^ 2 := by
      have h1 : -(Real.pi : ℂ) * ((t / Real.pi : ℝ) : ℂ) * (m : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * b * (m : ℂ) =
          ((-t * (m : ℝ) ^ 2 : ℝ) : ℂ) + (((m : ℝ) * y : ℝ) : ℂ) * Complex.I := by
        simp only [b]; push_cast; field_simp
      rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre]
    refine Real.exp_le_exp.mpr ?_
    have : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
      by_cases hm : m = 0
      · subst hm; simp
      · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        nlinarith [sq_abs (m : ℝ), h1]
    nlinarith [ht, this]
  have hsum_R : Summable (fun k : ℤ =>
      Complex.exp (-(Real.pi : ℂ) / ((t / Real.pi : ℝ) : ℂ) * ((k : ℂ) + Complex.I * b) ^ 2)) := by
    refine (summable_exp_neg_shift_sq ht (-y)).of_norm_bounded fun k => ?_
    have hval : -(Real.pi : ℂ) / ((t / Real.pi : ℝ) : ℂ) * ((k : ℂ) + Complex.I * b) ^ 2 =
        ((-(-y + 2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t) : ℝ) : ℂ) := by
      simp only [b]; push_cast
      have hI : Complex.I * (Complex.I * ((y : ℂ) / (2 * (Real.pi : ℂ)))) = -((y : ℂ) / (2 * (Real.pi : ℂ))) := by
        rw [← mul_assoc, Complex.I_mul_I]; ring
      rw [hI]
      field_simp; ring
    rw [hval, Complex.norm_exp, Complex.ofReal_re]
  have hre_eq := congrArg Complex.re hq
  rw [Complex.re_tsum hsum_L] at hre_eq
  have hLHS : ∑' m : ℤ,
      (Complex.exp (-(Real.pi : ℂ) * ((t / Real.pi : ℝ) : ℂ) * (m : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (m : ℂ))).re =
      ∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2) * Real.cos ((m : ℝ) * y) := by
    refine tsum_congr fun m => ?_
    have he : -(Real.pi : ℂ) * ((t / Real.pi : ℝ) : ℂ) * (m : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (m : ℂ) =
        ((-t * (m : ℝ) ^ 2 : ℝ) : ℂ) + (((m : ℝ) * y : ℝ) : ℂ) * Complex.I := by
      simp only [b]; push_cast; field_simp
    rw [he, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    ring
  have hpref : (1 / ((t / Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (Real.pi / t) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (le_of_lt (div_pos ht hpi))]
    norm_cast
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
  rw [hLHS, hpref, Complex.re_ofReal_mul, Complex.re_tsum hsum_R] at hre_eq
  rw [hre_eq]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  change (Complex.exp (-(Real.pi : ℂ) / ((t / Real.pi : ℝ) : ℂ) * (((-k : ℤ) : ℂ) + Complex.I * b) ^ 2)).re = _
  have hval : -(Real.pi : ℂ) / ((t / Real.pi : ℝ) : ℂ) * (((-k : ℤ) : ℂ) + Complex.I * b) ^ 2 =
      ((-(y + 2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t) : ℝ) : ℂ) := by
    simp only [b, Int.cast_neg]; push_cast
    have hI : Complex.I * (Complex.I * ((y : ℂ) / (2 * (Real.pi : ℂ)))) = -((y : ℂ) / (2 * (Real.pi : ℂ))) := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    rw [hI]
    field_simp; ring
  rw [hval, Complex.exp_ofReal_re]

-- Step 2: Gaussian subordination integral
private lemma gaussian_subord {z R : ℝ} (hz : 0 < z) (hR : 0 ≤ R) :
    ∫ t : ℝ in Set.Ioi 0, t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t) - R ^ 2 * t) =
      (2 * Real.sqrt Real.pi / z) * Real.exp (-z * R) := by
  by_cases hR0 : R = 0
  · subst hR0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero, mul_zero,
      Real.exp_zero, mul_one]
    have himg : (fun u : ℝ => z ^ 2 / (4 * u)) '' Set.Ioi 0 = Set.Ioi 0 := by
      ext t; constructor
      · rintro ⟨u, hu, rfl⟩; have hu0 : 0 < u := hu; show 0 < z ^ 2 / (4 * u); positivity
      · intro ht; have ht0 : 0 < t := ht; exact ⟨z ^ 2 / (4 * t), show 0 < z ^ 2 / (4 * t) by positivity, by field_simp⟩
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u hu => by
        have hu0 : 0 < u := hu
        have hd : HasDerivAt (fun x : ℝ => z ^ 2 / (4 * x)) (-(z ^ 2) / (4 * u ^ 2)) u := by
          have h0 := (hasDerivAt_const u (z ^ 2)).div ((hasDerivAt_id u).const_mul 4) (by positivity)
          exact h0.congr_deriv (by simp only [id_eq]; field_simp; ring)
        exact hd.hasDerivWithinAt)
      (fun u₁ hu₁ u₂ hu₂ h => by
        have h1 : (0 : ℝ) < u₁ := hu₁
        have h2 : (0 : ℝ) < u₂ := hu₂
        have h3 : 0 < z ^ 2 := sq_pos_of_pos hz
        have he : z ^ 2 * (4 * u₂) = z ^ 2 * (4 * u₁) := by
          have := (div_eq_div_iff (by positivity : 4 * u₁ ≠ 0) (by positivity : 4 * u₂ ≠ 0)).mp h
          exact this
        nlinarith [h3])
      (fun t => t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t)))
    rw [himg] at hchg
    rw [hchg]
    have hcongr : ∫ u : ℝ in Set.Ioi 0,
        |-(z ^ 2) / (4 * u ^ 2)| • ((z ^ 2 / (4 * u)) ^ (-(3 : ℝ) / 2) *
          Real.exp (-z ^ 2 / (4 * (z ^ 2 / (4 * u))))) =
        (2 / z) * ∫ u : ℝ in Set.Ioi 0, u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * u)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := hu
      simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos (show 0 < z ^ 2 by positivity),
        abs_of_pos (show 0 < 4 * u ^ 2 by positivity)]
      have he : -z ^ 2 / (4 * (z ^ 2 / (4 * u))) = -(1 * u) := by field_simp
      rw [he]
      have hp : z ^ 2 / (4 * u ^ 2) * (z ^ 2 / (4 * u)) ^ (-(3 : ℝ) / 2) =
          (2 / z) * u ^ ((1 / 2 : ℝ) - 1) := by
        rw [show (-(3 : ℝ) / 2) = -(3 / 2 : ℝ) by norm_num,
          Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (le_of_lt hu0),
          Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num), Real.rpow_neg (le_of_lt hu0),
          show (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
              ← Real.rpow_mul (by norm_num)]; norm_num,
          show (z ^ 2) ^ ((3 : ℝ) / 2) = z ^ 3 by
            rw [← Real.rpow_natCast z 2, ← Real.rpow_mul (le_of_lt hz)]; norm_num,
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
          show u ^ (-(1 / 2 : ℝ)) = (u ^ (1 / 2 : ℝ))⁻¹ from Real.rpow_neg (le_of_lt hu0) _,
          show u ^ ((3 : ℝ) / 2) = u * u ^ ((1 / 2 : ℝ)) by
            rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hu0, Real.rpow_one]]
        field_simp
        rw [← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hu0)]; norm_num; ring
      rw [← mul_assoc, hp]; ring
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by norm_num),
      Real.Gamma_one_half_eq]
    simp; ring
  · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    let a : ℝ := R
    let b : ℝ := z / 2
    have ha : 0 < a := hRpos
    have hb : 0 < b := by positivity
    have hI_eq : ∫ s : ℝ in Set.Ioi 0, a * Real.exp (-(a * s - b / s) ^ 2) =
        ∫ s : ℝ in Set.Ioi 0, (b / s ^ 2) * Real.exp (-(a * s - b / s) ^ 2) := by
      have himg : (fun w : ℝ => b / (a * w)) '' Set.Ioi 0 = Set.Ioi 0 := by
        ext s; constructor
        · rintro ⟨w, hw, rfl⟩; have hw0 : 0 < w := hw; show 0 < b / (a * w); positivity
        · intro hs; have hs0 : 0 < s := hs; exact ⟨b / (a * s), show 0 < b / (a * s) by positivity, by field_simp⟩
      have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun w hw => by
          have hw0 : 0 < w := hw
          have hd : HasDerivAt (fun x : ℝ => b / (a * x)) (-b / (a * w ^ 2)) w := by
            have h0 := (hasDerivAt_const w b).div ((hasDerivAt_id w).const_mul a) (by positivity)
            exact h0.congr_deriv (by simp only [id_eq]; field_simp; ring)
          exact hd.hasDerivWithinAt)
        (fun w₁ hw₁ w₂ hw₂ h => by
          have h1 : a * w₁ ≠ 0 := mul_ne_zero ha.ne' (ne_of_gt hw₁)
          have h2 : a * w₂ ≠ 0 := mul_ne_zero ha.ne' (ne_of_gt hw₂)
          have he := (div_eq_div_iff h1 h2).mp h
          have hbne : b * a ≠ 0 := mul_ne_zero hb.ne' ha.ne'
          nlinarith [mul_pos ha hb])
        (fun s => a * Real.exp (-(a * s - b / s) ^ 2))
      rw [himg] at hchg
      rw [hchg]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hw0 : 0 < w := hw
      simp only [smul_eq_mul, abs_div, abs_neg, abs_of_pos hb,
        abs_of_pos (show 0 < a * w ^ 2 by positivity)]
      have he : (a * (b / (a * w)) - b / (b / (a * w))) ^ 2 = (a * w - b / w) ^ 2 := by
        field_simp; ring
      rw [he]; field_simp
    have hI_sum : ∫ s : ℝ in Set.Ioi 0, (a + b / s ^ 2) * Real.exp (-(a * s - b / s) ^ 2) =
        Real.sqrt Real.pi := by
      let u : ℝ → ℝ := fun s => a * s - b / s
      have himg : u '' Set.Ioi 0 = Set.univ := by
        ext v; constructor
        · intro _; exact Set.mem_univ _
        · intro _
          let s : ℝ := (v + Real.sqrt (v ^ 2 + 4 * a * b)) / (2 * a)
          have hneg : -v < Real.sqrt (v ^ 2 + 4 * a * b) := by
            have h1 : (-v) ^ 2 < v ^ 2 + 4 * a * b := by nlinarith [mul_pos ha hb]
            have h2 := Real.sqrt_lt_sqrt (sq_nonneg (-v)) h1
            by_cases hv : 0 ≤ v
            · have hsp : 0 < Real.sqrt (v ^ 2 + 4 * a * b) :=
                Real.sqrt_pos.mpr (by have := mul_pos ha hb; nlinarith [sq_nonneg v])
              linarith
            · rwa [Real.sqrt_sq (show 0 ≤ -v by linarith)] at h2
          have hs_pos : 0 < s := div_pos (by linarith) (by positivity)
          refine ⟨s, hs_pos, ?_⟩
          simp only [u, s]
          have hsq_eq : Real.sqrt (v ^ 2 + 4 * a * b) ^ 2 = v ^ 2 + 4 * a * b :=
            Real.sq_sqrt (by positivity)
          have hden : v + Real.sqrt (v ^ 2 + 4 * a * b) ≠ 0 := by linarith
          have hsq' : (v + Real.sqrt (v ^ 2 + 4 * a * b)) ^ 2 =
              2 * v ^ 2 + 2 * v * Real.sqrt (v ^ 2 + 4 * a * b) + 4 * a * b := by
            rw [add_sq, hsq_eq]; ring
          have hlhs : a * ((v + Real.sqrt (v ^ 2 + 4 * a * b)) / (2 * a)) -
              b / ((v + Real.sqrt (v ^ 2 + 4 * a * b)) / (2 * a)) =
              ((v + Real.sqrt (v ^ 2 + 4 * a * b)) ^ 2 - 4 * a * b) /
                (2 * (v + Real.sqrt (v ^ 2 + 4 * a * b))) := by
            field_simp [ha.ne', hden]; ring
          rw [hlhs, div_eq_iff (mul_ne_zero (by norm_num) hden)]
          linarith [hsq']
      have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun s hs => by
          have hs0 : 0 < s := hs
          have hd : HasDerivAt u (a + b / s ^ 2) s := by
            have h1 := (hasDerivAt_id s).const_mul a
            have h2 := (hasDerivAt_const s b).div (hasDerivAt_id s) hs0.ne'
            exact (h1.sub h2).congr_deriv (by simp only [id_eq]; field_simp; ring)
          exact hd.hasDerivWithinAt)
        (fun s₁ hs₁ s₂ hs₂ h => by
          have h1 : 0 < s₁ := hs₁; have h2 : 0 < s₂ := hs₂
          simp only [u] at h
          have : (s₁ - s₂) * (a + b / (s₁ * s₂)) = 0 := by field_simp at h ⊢; linarith
          rcases mul_eq_zero.mp this with hd | hp
          · linarith
          · linarith [show 0 < a + b / (s₁ * s₂) by positivity])
        (fun v => Real.exp (-v ^ 2))
      rw [himg, setIntegral_univ] at hchg
      have hG : ∫ v : ℝ, Real.exp (-v ^ 2) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [hG] at hchg
      refine (setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_).trans hchg.symm
      have hs0 : 0 < s := hs
      simp only [smul_eq_mul, abs_of_pos (show 0 < a + b / s ^ 2 by positivity), u]
    have hint_sum : IntegrableOn (fun s : ℝ => (a + b / s ^ 2) * Real.exp (-(a * s - b / s) ^ 2))
        (Set.Ioi 0) volume := by
      by_contra hni
      have h0 := integral_undef hni
      rw [h0] at hI_sum
      exact (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)) hI_sum.symm
    have hcont_exp : ContinuousOn (fun s : ℝ => Real.exp (-(a * s - b / s) ^ 2)) (Set.Ioi 0) :=
      Real.continuous_exp.comp_continuousOn (((continuousOn_const.mul continuousOn_id).sub
        (continuousOn_const.div continuousOn_id fun s hs => (show (0 : ℝ) < s from hs).ne')).pow 2).neg
    have hint1 : IntegrableOn (fun s : ℝ => a * Real.exp (-(a * s - b / s) ^ 2))
        (Set.Ioi 0) volume := by
      refine hint_sum.mono' ((continuousOn_const.mul hcont_exp).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (le_of_lt (Real.exp_pos _))
    have hint2 : IntegrableOn (fun s : ℝ => (b / s ^ 2) * Real.exp (-(a * s - b / s) ^ 2))
        (Set.Ioi 0) volume := by
      refine hint_sum.mono' (((continuousOn_const.div (continuous_id.pow 2).continuousOn
        fun s hs => ne_of_gt (pow_pos (show (0 : ℝ) < s from hs) 2)).mul hcont_exp).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := hs
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
    have hI2 : ∫ s : ℝ in Set.Ioi 0, (b / s ^ 2) * Real.exp (-(a * s - b / s) ^ 2) =
        Real.sqrt Real.pi / 2 := by
      have hadd : ∫ s : ℝ in Set.Ioi 0, (a + b / s ^ 2) * Real.exp (-(a * s - b / s) ^ 2) =
          (∫ s : ℝ in Set.Ioi 0, a * Real.exp (-(a * s - b / s) ^ 2)) +
          ∫ s : ℝ in Set.Ioi 0, (b / s ^ 2) * Real.exp (-(a * s - b / s) ^ 2) := by
        rw [← integral_add hint1 hint2]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ => by ring
      linarith [hI_sum, hadd, hI_eq]
    have himg2 : (fun s : ℝ => s ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
      ext t; constructor
      · rintro ⟨s, hs, rfl⟩; have hs0 : 0 < s := hs; show 0 < s ^ 2; positivity
      · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt (le_of_lt ht)⟩
    have hchg2 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun s _ => (hasDerivAt_pow 2 s).hasDerivWithinAt)
      (fun s₁ hs₁ s₂ hs₂ h => by
        have h1 : 0 < s₁ := hs₁; have h2 : 0 < s₂ := hs₂; nlinarith)
      (fun t => t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t) - R ^ 2 * t))
    rw [himg2] at hchg2
    rw [hchg2]
    have hcongr2 : ∫ s : ℝ in Set.Ioi 0,
        |((2 : ℕ) : ℝ) * s ^ (2 - 1)| • ((s ^ 2) ^ (-(3 : ℝ) / 2) *
          Real.exp (-z ^ 2 / (4 * s ^ 2) - R ^ 2 * s ^ 2)) =
        (2 / b * Real.exp (-z * R)) *
          ∫ s : ℝ in Set.Ioi 0, (b / s ^ 2) * Real.exp (-(a * s - b / s) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hs
      simp only [smul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      rw [abs_of_pos (show (0 : ℝ) < 2 * s by positivity)]
      have hpow : (s ^ 2) ^ (-(3 : ℝ) / 2) = s ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_mul (le_of_lt hs0)]; norm_num
      rw [hpow]
      have hcoeff : 2 * s * s ^ (-3 : ℝ) = 2 / b * (b / s ^ 2) := by
        rw [show s ^ (-3 : ℝ) = (s ^ 3)⁻¹ by
          rw [Real.rpow_neg (le_of_lt hs0), show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]]
        field_simp
      have hexp : Real.exp (-z ^ 2 / (4 * s ^ 2) - R ^ 2 * s ^ 2) =
          Real.exp (-z * R) * Real.exp (-(a * s - b / s) ^ 2) := by
        rw [← Real.exp_add]; congr 1; simp only [a, b]; field_simp; ring
      rw [hexp, ← mul_assoc, hcoeff]; ring
    rw [hcongr2, hI2]
    simp only [b]; field_simp

-- Step 3: dual gamma integral ∫_{Ioi 0} t^(-5/2) exp(-A/(4t)) dt = 4√π A^(-3/2)
private lemma inv_gamma_three_halves {A : ℝ} (hA : 0 < A) :
    ∫ t : ℝ in Set.Ioi 0, t ^ (-(5 : ℝ) / 2) * Real.exp (-A / (4 * t)) =
      4 * Real.sqrt Real.pi * A ^ (-(3 : ℝ) / 2) := by
  have himg : (fun u : ℝ => u⁻¹) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩; show 0 < u⁻¹; exact inv_pos.mpr hu
    · intro ht; exact ⟨t⁻¹, show 0 < t⁻¹ from inv_pos.mpr ht, inv_inv t⟩
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (hasDerivAt_inv (ne_of_gt hu)).hasDerivWithinAt)
    (fun _ _ _ _ h => inv_injective h)
    (fun t => t ^ (-(5 : ℝ) / 2) * Real.exp (-A / (4 * t)))
  rw [himg] at hchg
  rw [hchg]
  have hcongr : ∫ u : ℝ in Set.Ioi 0,
      |-(u ^ 2)⁻¹| • ((u⁻¹) ^ (-(5 : ℝ) / 2) * Real.exp (-A / (4 * u⁻¹))) =
      ∫ u : ℝ in Set.Ioi 0, u ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(A / 4 * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 < u := hu
    simp only [smul_eq_mul, abs_neg, abs_of_pos (show 0 < (u ^ 2)⁻¹ by positivity)]
    have he : -A / (4 * u⁻¹) = -(A / 4 * u) := by field_simp
    rw [he, Real.inv_rpow (le_of_lt hu0),
      show u ^ (-(5 : ℝ) / 2) = (u ^ ((5 : ℝ) / 2))⁻¹ by
        rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hu0)], inv_inv]
    rw [← mul_assoc]
    congr 1
    rw [show (u ^ 2)⁻¹ = u ^ (-2 : ℝ) by
      rw [Real.rpow_neg (le_of_lt hu0), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast],
      ← Real.rpow_add hu0]
    congr 1; norm_num
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity)]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, one_div, inv_div,
    Real.div_rpow (by norm_num) (le_of_lt hA),
    show (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul (by norm_num)]; norm_num,
    show A ^ (-(3 : ℝ) / 2) = (A ^ ((3 : ℝ) / 2))⁻¹ by
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hA)]]
  ring

-- Step 4: Exact 2D Poisson summation identity
private lemma double_sum_poisson {z : ℝ} (hz : 0 < z) (x y : ℝ) :
    doubleSum z x y = dualLatticeSum z x y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum_t := summable_term hz x y
  have hsum_norm := summable_exp_neg_norm_int_prod hz
  have hLHS : doubleSum z x y =
      (1 / (4 * Real.pi ^ (3 / 2 : ℝ))) *
        ∫ t : ℝ in Set.Ioi 0,
          t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t)) *
            ((∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x)) *
              (∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2) * Real.cos ((m : ℝ) * y))) := by
    let F : ℤ × ℤ → ℝ → ℝ := fun p t =>
      t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t) - ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * t) *
        Real.cos ((p.2 : ℝ) * y) * Real.cos ((p.1 : ℝ) * x)
    have hnorm_int : ∀ p : ℤ × ℤ,
        ∫⁻ t : ℝ in Set.Ioi 0, ‖F p t‖ₑ ∂volume ≤
          ENNReal.ofReal ((2 * Real.sqrt Real.pi / z) *
            Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))) := by
      intro p
      have hpos_int : ∫ t : ℝ in Set.Ioi 0,
          t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t) - ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * t) =
          (2 * Real.sqrt Real.pi / z) *
            Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) := by
        have hgs := gaussian_subord hz (Real.sqrt_nonneg ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))
        simpa [Real.sq_sqrt (show 0 ≤ (p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 by positivity), neg_mul] using hgs
      have hint_p : IntegrableOn (fun t : ℝ =>
          t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t) - ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * t))
          (Set.Ioi 0) volume := by
        by_contra hni
        rw [integral_undef hni] at hpos_int
        have : 0 < (2 * Real.sqrt Real.pi / z) *
            Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) := by positivity
        linarith
      calc ∫⁻ t : ℝ in Set.Ioi 0, ‖F p t‖ₑ ∂volume
          ≤ ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal
              (t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t) - ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * t)) ∂volume := by
            refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
            have ht0 : 0 < t := ht
            rw [← ofReal_norm, Real.norm_eq_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [F, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
              abs_of_pos (Real.exp_pos _)]
            calc t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t) - ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * t) *
                    |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)|
                ≤ t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t) - ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * t) * 1 * 1 := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                    (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ = _ := by ring
        _ = ENNReal.ofReal (∫ t : ℝ in Set.Ioi 0,
              t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t) - ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * t)) :=
            (ofReal_integral_eq_lintegral_ofReal hint_p
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                  have ht0 : 0 < t := ht; positivity)).symm
        _ = _ := by rw [hpos_int]
    have hF_meas : ∀ p : ℤ × ℤ, AEStronglyMeasurable (F p) (volume.restrict (Set.Ioi 0)) := by
      intro p
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (ContinuousOn.mul ?_ continuousOn_const).mul continuousOn_const
      refine (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)).mul ?_
      refine Real.continuous_exp.comp_continuousOn ?_
      exact (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun t ht => mul_ne_zero (by norm_num) (ne_of_gt (show (0 : ℝ) < t from ht))).sub
        (continuousOn_const.mul continuousOn_id)
    have hF_sum : (∑' p : ℤ × ℤ, ∫⁻ t : ℝ in Set.Ioi 0, ‖F p t‖ₑ ∂volume) ≠ ∞ := by
      have hle : ∑' p : ℤ × ℤ, ∫⁻ t : ℝ in Set.Ioi 0, ‖F p t‖ₑ ∂volume ≤
          ENNReal.ofReal (∑' p : ℤ × ℤ, (2 * Real.sqrt Real.pi / z) *
            Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum_norm.mul_left _)]
        exact ENNReal.tsum_le_tsum hnorm_int
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hswap := MeasureTheory.integral_tsum hF_meas hF_sum
    have hterm_eq : ∀ p : ℤ × ℤ,
        ∫ t : ℝ in Set.Ioi 0, F p t = (2 * Real.sqrt Real.pi / z) * term z x y p := by
      intro p
      simp only [F, term, integral_mul_const]
      have hgs := gaussian_subord hz (Real.sqrt_nonneg ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))
      simp only [Real.sq_sqrt (show 0 ≤ (p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 by positivity)] at hgs
      rw [hgs]; ring
    have hsum_F_eq : ∀ t : ℝ, 0 < t →
        (∑' p : ℤ × ℤ, F p t) =
          t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t)) *
            ((∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x)) *
              (∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2) * Real.cos ((m : ℝ) * y))) := by
      intro t ht
      have hns : ∀ u : ℝ, Summable (fun k : ℤ => ‖Real.exp (-t * (k : ℝ) ^ 2) * Real.cos ((k : ℝ) * u)‖) := by
        intro u
        refine (summable_exp_neg_abs_int ht).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-t * (k : ℝ) ^ 2) * |Real.cos ((k : ℝ) * u)|
            ≤ Real.exp (-t * (k : ℝ) ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (le_of_lt (Real.exp_pos _))
          _ ≤ Real.exp (-t * |(k : ℝ)|) := by
              rw [mul_one]; refine Real.exp_le_exp.mpr ?_
              by_cases hk : k = 0
              · subst hk; simp
              · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
                have hsq : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ), h1]
                nlinarith [hsq, ht]
      have hm := tsum_mul_tsum_of_summable_norm (hns x) (hns y)
      rw [hm, ← tsum_mul_left]
      refine tsum_congr fun p => ?_
      simp only [F]
      have hexp : Real.exp (-z ^ 2 / (4 * t) - ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * t) =
          Real.exp (-z ^ 2 / (4 * t)) * (Real.exp (-t * (p.1 : ℝ) ^ 2) * Real.exp (-t * (p.2 : ℝ) ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hEq_int : ∫ t : ℝ in Set.Ioi 0,
        t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t)) *
          ((∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x)) *
            (∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2) * Real.cos ((m : ℝ) * y))) =
        (2 * Real.sqrt Real.pi / z) * ∑' p : ℤ × ℤ, term z x y p := by
      rw [← setIntegral_congr_fun measurableSet_Ioi (fun t ht => hsum_F_eq t ht), hswap]
      simp_rw [hterm_eq, tsum_mul_left]
    rw [hEq_int]
    unfold doubleSum
    have hp : (∑' p : ℤ × ℤ, term z x y p) =
        ∑' n : ℤ, ∑' m : ℤ, Real.exp (-z * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
          Real.cos ((m : ℝ) * y) * Real.cos ((n : ℝ) * x) :=
      hsum_t.tsum_prod' (fun n => hsum_t.comp_injective fun _ _ h => (Prod.mk.inj h).2)
    rw [← hp]
    have hcoef : 1 / (4 * Real.pi ^ (3 / 2 : ℝ)) * (2 * Real.sqrt Real.pi / z) = 1 / (2 * Real.pi * z) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpi, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hsr : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
      field_simp; norm_num
    rw [← mul_assoc, hcoef]
  rw [hLHS]
  have hsub : ∫ t : ℝ in Set.Ioi 0,
        t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t)) *
          ((∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2) * Real.cos ((n : ℝ) * x)) *
            (∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2) * Real.cos ((m : ℝ) * y))) =
      Real.pi * ∫ t : ℝ in Set.Ioi 0,
        ∑' p : ℤ × ℤ,
          t ^ (-(5 : ℝ) / 2) *
            Real.exp (-(z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) / (4 * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    rw [theta_poisson_cos ht0 x, theta_poisson_cos ht0 y]
    have hsq : Real.sqrt (Real.pi / t) * Real.sqrt (Real.pi / t) = Real.pi / t :=
      Real.mul_self_sqrt (by positivity)
    have hprod_t : (∑' l : ℤ, Real.exp (-(x + 2 * Real.pi * (l : ℝ)) ^ 2 / (4 * t))) *
        (∑' k : ℤ, Real.exp (-(y + 2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t))) =
        ∑' p : ℤ × ℤ, Real.exp (-(x + 2 * Real.pi * (p.1 : ℝ)) ^ 2 / (4 * t)) *
          Real.exp (-(y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 / (4 * t)) :=
      (tsum_mul_tsum_of_summable_norm
        ((summable_exp_neg_shift_sq ht0 x).congr fun _ => (Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))).symm)
        ((summable_exp_neg_shift_sq ht0 y).congr fun _ => (Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))).symm))
    have hpow : t ^ (-(3 : ℝ) / 2) * (1 / t) = t ^ (-(5 : ℝ) / 2) := by
      rw [one_div, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]; congr 1; norm_num
    rw [show Real.sqrt (Real.pi / t) * (∑' l : ℤ, Real.exp (-(x + 2 * Real.pi * (l : ℝ)) ^ 2 / (4 * t))) *
        (Real.sqrt (Real.pi / t) * ∑' k : ℤ, Real.exp (-(y + 2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t))) =
        (Real.sqrt (Real.pi / t) * Real.sqrt (Real.pi / t)) *
          ((∑' l : ℤ, Real.exp (-(x + 2 * Real.pi * (l : ℝ)) ^ 2 / (4 * t))) *
            (∑' k : ℤ, Real.exp (-(y + 2 * Real.pi * (k : ℝ)) ^ 2 / (4 * t)))) by ring,
      hsq, hprod_t]
    set S : ℝ := ∑' p : ℤ × ℤ, Real.exp (-(x + 2 * Real.pi * (p.1 : ℝ)) ^ 2 / (4 * t)) *
      Real.exp (-(y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 / (4 * t))
    calc t ^ (-(3 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t)) * (Real.pi / t * S)
        = (Real.pi * ((t ^ (-(3 : ℝ) / 2) * (1 / t)) * Real.exp (-z ^ 2 / (4 * t)))) * S := by ring
      _ = (Real.pi * (t ^ (-(5 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t)))) * S := by rw [hpow]
      _ = ∑' p : ℤ × ℤ,
            (Real.pi * (t ^ (-(5 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t)))) *
              (Real.exp (-(x + 2 * Real.pi * (p.1 : ℝ)) ^ 2 / (4 * t)) *
                Real.exp (-(y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 / (4 * t))) := by
          rw [← tsum_mul_left]
      _ = ∑' p : ℤ × ℤ,
            Real.pi * (t ^ (-(5 : ℝ) / 2) *
              Real.exp (-(z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) / (4 * t))) := by
          refine tsum_congr fun p => ?_
          rw [show (Real.pi * (t ^ (-(5 : ℝ) / 2) * Real.exp (-z ^ 2 / (4 * t)))) *
                (Real.exp (-(x + 2 * Real.pi * (p.1 : ℝ)) ^ 2 / (4 * t)) *
                  Real.exp (-(y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 / (4 * t))) =
              Real.pi * (t ^ (-(5 : ℝ) / 2) *
                (Real.exp (-z ^ 2 / (4 * t)) *
                  (Real.exp (-(x + 2 * Real.pi * (p.1 : ℝ)) ^ 2 / (4 * t)) *
                    Real.exp (-(y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 / (4 * t))))) by ring,
            ← Real.exp_add, ← Real.exp_add]
          congr 3; ring
      _ = Real.pi * ∑' p : ℤ × ℤ,
            t ^ (-(5 : ℝ) / 2) *
              Real.exp (-(z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) / (4 * t)) :=
          tsum_mul_left
  rw [hsub]
  have hRHS_swap : ∫ t : ℝ in Set.Ioi 0,
        ∑' p : ℤ × ℤ,
          t ^ (-(5 : ℝ) / 2) *
            Real.exp (-(z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) / (4 * t)) =
      4 * Real.sqrt Real.pi * ∑' p : ℤ × ℤ, dualTerm z x y p := by
    let G : ℤ × ℤ → ℝ → ℝ := fun p t =>
      t ^ (-(5 : ℝ) / 2) *
        Real.exp (-(z ^ 2 + (y + 2 * Real.pi * (p.2 : ℝ)) ^ 2 + (x + 2 * Real.pi * (p.1 : ℝ)) ^ 2) / (4 * t))
    have hG_int : ∀ p : ℤ × ℤ,
        ∫ t : ℝ in Set.Ioi 0, G p t = 4 * Real.sqrt Real.pi * dualTerm z x y p := fun p =>
      inv_gamma_three_halves (by positivity)
    have hG_meas : ∀ p : ℤ × ℤ, AEStronglyMeasurable (G p) (volume.restrict (Set.Ioi 0)) := by
      intro p
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)).mul ?_
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun t ht => by linarith [(show (0 : ℝ) < t from ht)])
    have hG_sum : (∑' p : ℤ × ℤ, ∫⁻ t : ℝ in Set.Ioi 0, ‖G p t‖ₑ ∂volume) ≠ ∞ := by
      have hle : ∑' p : ℤ × ℤ, ∫⁻ t : ℝ in Set.Ioi 0, ‖G p t‖ₑ ∂volume ≤
          ENNReal.ofReal (∑' p : ℤ × ℤ, 4 * Real.sqrt Real.pi * dualTerm z x y p) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun p => by unfold dualTerm; positivity)
          ((summable_dualTerm hz x y).mul_left _)]
        refine ENNReal.tsum_le_tsum fun p => le_of_eq ?_
        have hint_p : IntegrableOn (G p) (Set.Ioi 0) volume := by
          by_contra hni
          have := hG_int p; rw [integral_undef hni] at this
          have : 0 < 4 * Real.sqrt Real.pi * dualTerm z x y p := by unfold dualTerm; positivity
          linarith
        calc ∫⁻ t : ℝ in Set.Ioi 0, ‖G p t‖ₑ ∂volume
            = ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (G p t) ∂volume :=
              setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
                have ht0 : 0 < t := ht
                rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by simp only [G]; positivity)]
          _ = ENNReal.ofReal (∫ t : ℝ in Set.Ioi 0, G p t) :=
              (ofReal_integral_eq_lintegral_ofReal hint_p
                (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                    have ht0 : 0 < t := ht; simp only [G]; positivity)).symm
          _ = _ := by rw [hG_int p]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    rw [MeasureTheory.integral_tsum hG_meas hG_sum]
    simp_rw [hG_int, tsum_mul_left]
  rw [hRHS_swap]
  unfold dualLatticeSum
  have hp : (∑' p : ℤ × ℤ, dualTerm z x y p) =
      ∑' l : ℤ, ∑' k : ℤ, (z ^ 2 + (y + 2 * Real.pi * (k : ℝ)) ^ 2 + (x + 2 * Real.pi * (l : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) :=
    (summable_dualTerm hz x y).tsum_prod' (fun l => (summable_dualTerm hz x y).comp_injective fun _ _ h => (Prod.mk.inj h).2)
  rw [← hp]
  have hcoef2 : 1 / (4 * Real.pi ^ (3 / 2 : ℝ)) * (Real.pi * (4 * Real.sqrt Real.pi)) = 1 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpi, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    have hsr : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
    field_simp
  rw [← mul_assoc, ← mul_assoc, show 1 / (4 * Real.pi ^ (3 / 2 : ℝ)) * Real.pi * (4 * Real.sqrt Real.pi) =
    1 / (4 * Real.pi ^ (3 / 2 : ℝ)) * (Real.pi * (4 * Real.sqrt Real.pi)) by ring, hcoef2, one_mul]

-- Step 5: 3D harmonicity of z * doubleSum z x y on z > 0
private lemma harmonic_eq_zero {z : ℝ} (hz : 0 < z) (x y : ℝ) :
    deriv (fun u => deriv (fun t => t * doubleSum t x y) u) z +
      deriv (fun u => deriv (fun t => z * doubleSum z t y) u) x +
      deriv (fun u => deriv (fun t => z * doubleSum z x t) u) y = 0 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hg_eq : ∀ t a b : ℝ, 0 < t →
      t * doubleSum t a b = (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, term t a b p := by
    intro t a b ht
    unfold doubleSum
    have hp : (∑' p : ℤ × ℤ, term t a b p) =
        ∑' n : ℤ, ∑' m : ℤ, Real.exp (-t * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
          Real.cos ((m : ℝ) * b) * Real.cos ((n : ℝ) * a) :=
      (summable_term ht a b).tsum_prod' (fun n => (summable_term ht a b).comp_injective fun _ _ h => (Prod.mk.inj h).2)
    rw [← hp]; field_simp
  let u0 : ℝ → ℝ := fun t => (1 + (0 : ℝ)) * t
  let g_dom (c : ℝ) (p : ℤ × ℤ) : ℝ :=
    (1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) *
      Real.exp (-c * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))
  have hdom_sum : ∀ {c : ℝ}, 0 < c → Summable (g_dom c) := fun hc => summable_pow_exp_neg_norm hc
  have hgz_sum : Summable (g_dom (z / 2)) := hdom_sum (by linarith)
  have hsqrt_le : ∀ p : ℤ × ℤ,
      Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) ≤ 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := fun p => by
    have : (Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) ^ 2 = (p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) - 1), this]
  -- z second derivative
  have hzz : deriv (fun u => deriv (fun t => t * doubleSum t x y) u) z =
      (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term z x y p := by
    have hs_open : IsOpen (Set.Ioi (z / 2)) := isOpen_Ioi
    have hmem : z ∈ Set.Ioi (z / 2) := by show z / 2 < z; linarith
    have hfe : ∀ u ∈ Set.Ioi (z / 2),
        HasDerivAt (fun t => ∑' p : ℤ × ℤ, term t x y p)
          (∑' p : ℤ × ℤ, -Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term u x y p) u := by
      intro u hu
      exact hasDerivAt_tsum_of_isPreconnected (u := g_dom (z / 2))
        (g := fun p t => term t x y p)
        (g' := fun p t => -Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term t x y p)
        (t := Set.Ioi (z / 2)) (y₀ := z)
        hgz_sum hs_open isPreconnected_Ioi
        (fun p t _ => by
          unfold term
          have hd := (Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).neg.mul_const (Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)))
          exact ((hd.mul_const (Real.cos ((p.2 : ℝ) * y))).mul_const (Real.cos ((p.1 : ℝ) * x))).congr_deriv (by simp only [Pi.neg_apply, id_eq, neg_mul]; ring))
        (fun p t ht => by
          have ht' : z / 2 < t := ht
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), term,
            abs_of_pos (Real.exp_pos _)]
          have hc : |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)| ≤ 1 :=
            mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
          have hexp : Real.exp (-t * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) ≤
              Real.exp (-(z / 2) * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) :=
            Real.exp_le_exp.mpr (by nlinarith [ht', Real.sqrt_nonneg ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)])
          calc Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
                  (Real.exp (-t * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                    |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)|)
              ≤ Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
                  Real.exp (-(z / 2) * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                rw [mul_assoc]; exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc |>.trans hexp
            _ ≤ g_dom (z / 2) p := mul_le_mul_of_nonneg_right (hsqrt_le p) (le_of_lt (Real.exp_pos _)))
        hmem (summable_term hz x y) hu
    have hfe2 : HasDerivAt
        (fun u => ∑' p : ℤ × ℤ, -Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term u x y p)
        (∑' p : ℤ × ℤ, ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term z x y p) z := by
      exact hasDerivAt_tsum_of_isPreconnected (u := g_dom (z / 2))
        (g := fun p u => -Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term u x y p)
        (g' := fun p u => ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term u x y p)
        (t := Set.Ioi (z / 2)) (y₀ := z)
        hgz_sum hs_open isPreconnected_Ioi
        (fun p t _ => by
          unfold term
          have hd := (Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).neg.mul_const (Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)))
          have hsq : Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) =
              (p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 := Real.mul_self_sqrt (by positivity)
          exact (((hd.mul_const (Real.cos ((p.2 : ℝ) * y))).mul_const (Real.cos ((p.1 : ℝ) * x))).const_mul
            (-Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))).congr_deriv (by
              calc -Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
                    (Real.exp (-t * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                      (-1 * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                      Real.cos ((p.2 : ℝ) * y) * Real.cos ((p.1 : ℝ) * x))
                  = (Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                      (Real.exp (-t * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                        Real.cos ((p.2 : ℝ) * y) * Real.cos ((p.1 : ℝ) * x)) := by ring
                _ = ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
                      (Real.exp (-t * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                        Real.cos ((p.2 : ℝ) * y) * Real.cos ((p.1 : ℝ) * x)) := by rw [hsq]))
        (fun p t ht => by
          have ht' : z / 2 < t := ht
          simp only [Real.norm_eq_abs, abs_mul, term, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (show 0 ≤ (p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 by positivity)]
          have hc : |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)| ≤ 1 :=
            mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
          have hexp : Real.exp (-t * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) ≤
              Real.exp (-(z / 2) * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) :=
            Real.exp_le_exp.mpr (by nlinarith [ht', Real.sqrt_nonneg ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)])
          calc ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
                  (Real.exp (-t * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                    |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)|)
              ≤ ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
                  Real.exp (-(z / 2) * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [mul_assoc]; exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc |>.trans hexp
            _ ≤ g_dom (z / 2) p := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _)))
        hmem (hgz_sum.of_norm_bounded fun p => by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), term,
            abs_of_pos (Real.exp_pos _)]
          have hc : |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)| ≤ 1 :=
            mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
          calc Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
                  (Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                    |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)|)
              ≤ Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) *
                  Real.exp (-(z / 2) * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
                rw [mul_assoc]
                exact (mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc).trans
                  (Real.exp_le_exp.mpr (by nlinarith [hz, Real.sqrt_nonneg ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)]))
            _ ≤ g_dom (z / 2) p := mul_le_mul_of_nonneg_right (hsqrt_le p) (le_of_lt (Real.exp_pos _)))
        hmem
    have hev1 : (fun u => deriv (fun t => t * doubleSum t x y) u) =ᶠ[nhds z]
        fun u => (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, -Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term u x y p := by
      filter_upwards [hs_open.mem_nhds hmem] with u hu
      have hev0 : (fun t => t * doubleSum t x y) =ᶠ[nhds u]
          fun t => (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, term t x y p := by
        filter_upwards [hs_open.mem_nhds hu] with t ht
        exact hg_eq t x y (by linarith [(show z / 2 < t from ht)])
      rw [hev0.deriv_eq, deriv_const_mul _ (hfe u hu).differentiableAt, (hfe u hu).deriv]
    rw [hev1.deriv_eq, deriv_const_mul _ hfe2.differentiableAt, hfe2.deriv]
  -- x second derivative
  have hxx : deriv (fun u => deriv (fun t => z * doubleSum z t y) u) x =
      (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, -((p.1 : ℝ) ^ 2) * term z x y p := by
    have hgz : Summable (g_dom z) := hdom_sum hz
    have hfe : ∀ u : ℝ,
        HasDerivAt (fun t => ∑' p : ℤ × ℤ, term z t y p)
          (∑' p : ℤ × ℤ, -(p.1 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
            Real.cos ((p.2 : ℝ) * y) * Real.sin ((p.1 : ℝ) * u)) u := by
      intro u
      exact hasDerivAt_tsum_of_isPreconnected (u := g_dom z)
        (g := fun p t => term z t y p)
        (g' := fun p t => -(p.1 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          Real.cos ((p.2 : ℝ) * y) * Real.sin ((p.1 : ℝ) * t))
        (t := Set.univ) (y₀ := x)
        hgz isOpen_univ isPreconnected_univ
        (fun p t _ => by
          unfold term
          have hd := (Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul (p.1 : ℝ))
          exact (hd.const_mul (Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
            Real.cos ((p.2 : ℝ) * y))).congr_deriv (by simp only [id_eq]; ring))
        (fun p t _ => by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          have hc : |Real.cos ((p.2 : ℝ) * y)| * |Real.sin ((p.1 : ℝ) * t)| ≤ 1 :=
            mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
          have h1 : |(p.1 : ℝ)| ≤ 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (|(p.1 : ℝ)| - 1), sq_abs (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
          calc |(p.1 : ℝ)| * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  |Real.cos ((p.2 : ℝ) * y)| * |Real.sin ((p.1 : ℝ) * t)|
              = |(p.1 : ℝ)| * (Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  (|Real.cos ((p.2 : ℝ) * y)| * |Real.sin ((p.1 : ℝ) * t)|)) := by ring
            _ ≤ |(p.1 : ℝ)| * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc) (abs_nonneg _)
            _ ≤ g_dom z p := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _)))
        (Set.mem_univ x) (summable_term hz x y) (Set.mem_univ u)
    have hfe2 : HasDerivAt
        (fun u => ∑' p : ℤ × ℤ, -(p.1 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          Real.cos ((p.2 : ℝ) * y) * Real.sin ((p.1 : ℝ) * u))
        (∑' p : ℤ × ℤ, -((p.1 : ℝ) ^ 2) * term z x y p) x := by
      exact hasDerivAt_tsum_of_isPreconnected (u := g_dom z)
        (g := fun p u => -(p.1 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          Real.cos ((p.2 : ℝ) * y) * Real.sin ((p.1 : ℝ) * u))
        (g' := fun p u => -((p.1 : ℝ) ^ 2) * term z u y p)
        (t := Set.univ) (y₀ := x)
        hgz isOpen_univ isPreconnected_univ
        (fun p t _ => by
          unfold term
          have hd := (Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (p.1 : ℝ))
          exact (hd.const_mul (-(p.1 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
            Real.cos ((p.2 : ℝ) * y))).congr_deriv (by simp only [id_eq]; ring))
        (fun p t _ => by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, term, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (sq_nonneg (p.1 : ℝ))]
          have hc : |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * t)| ≤ 1 :=
            mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
          calc (p.1 : ℝ) ^ 2 * (Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * t)|)
              ≤ (p.1 : ℝ) ^ 2 * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                rw [mul_assoc]; exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc
            _ ≤ g_dom z p := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p.2 : ℝ)]) (le_of_lt (Real.exp_pos _)))
        (Set.mem_univ x) (hgz.of_norm_bounded fun p => by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          have hc : |Real.cos ((p.2 : ℝ) * y)| * |Real.sin ((p.1 : ℝ) * x)| ≤ 1 :=
            mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
          have h1 : |(p.1 : ℝ)| ≤ 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (|(p.1 : ℝ)| - 1), sq_abs (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
          calc |(p.1 : ℝ)| * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  |Real.cos ((p.2 : ℝ) * y)| * |Real.sin ((p.1 : ℝ) * x)|
              = |(p.1 : ℝ)| * (Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  (|Real.cos ((p.2 : ℝ) * y)| * |Real.sin ((p.1 : ℝ) * x)|)) := by ring
            _ ≤ |(p.1 : ℝ)| * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc) (abs_nonneg _)
            _ ≤ g_dom z p := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _)))
        (Set.mem_univ x)
    have hfun : (fun u => deriv (fun t => z * doubleSum z t y) u) =
        fun u => (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, -(p.1 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          Real.cos ((p.2 : ℝ) * y) * Real.sin ((p.1 : ℝ) * u) := by
      funext u
      rw [show (fun t => z * doubleSum z t y) = fun t => (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, term z t y p from
        funext fun t => hg_eq z t y hz, deriv_const_mul _ (hfe u).differentiableAt, (hfe u).deriv]
    rw [hfun, deriv_const_mul _ hfe2.differentiableAt, hfe2.deriv]
  -- y second derivative
  have hyy : deriv (fun u => deriv (fun t => z * doubleSum z x t) u) y =
      (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, -((p.2 : ℝ) ^ 2) * term z x y p := by
    have hgz : Summable (g_dom z) := hdom_sum hz
    have hfe : ∀ u : ℝ,
        HasDerivAt (fun t => ∑' p : ℤ × ℤ, term z x t p)
          (∑' p : ℤ × ℤ, -(p.2 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
            Real.sin ((p.2 : ℝ) * u) * Real.cos ((p.1 : ℝ) * x)) u := by
      intro u
      exact hasDerivAt_tsum_of_isPreconnected (u := g_dom z)
        (g := fun p t => term z x t p)
        (g' := fun p t => -(p.2 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          Real.sin ((p.2 : ℝ) * t) * Real.cos ((p.1 : ℝ) * x))
        (t := Set.univ) (y₀ := y)
        hgz isOpen_univ isPreconnected_univ
        (fun p t _ => by
          unfold term
          have hd := (Real.hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul (p.2 : ℝ))
          exact ((hd.const_mul (Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)))).mul_const
            (Real.cos ((p.1 : ℝ) * x))).congr_deriv (by simp only [id_eq]; ring))
        (fun p t _ => by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          have hc : |Real.sin ((p.2 : ℝ) * t)| * |Real.cos ((p.1 : ℝ) * x)| ≤ 1 :=
            mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
          have h1 : |(p.2 : ℝ)| ≤ 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (|(p.2 : ℝ)| - 1), sq_abs (p.2 : ℝ), sq_nonneg (p.1 : ℝ)]
          calc |(p.2 : ℝ)| * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  |Real.sin ((p.2 : ℝ) * t)| * |Real.cos ((p.1 : ℝ) * x)|
              = |(p.2 : ℝ)| * (Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  (|Real.sin ((p.2 : ℝ) * t)| * |Real.cos ((p.1 : ℝ) * x)|)) := by ring
            _ ≤ |(p.2 : ℝ)| * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc) (abs_nonneg _)
            _ ≤ g_dom z p := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _)))
        (Set.mem_univ y) (summable_term hz x y) (Set.mem_univ u)
    have hfe2 : HasDerivAt
        (fun u => ∑' p : ℤ × ℤ, -(p.2 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          Real.sin ((p.2 : ℝ) * u) * Real.cos ((p.1 : ℝ) * x))
        (∑' p : ℤ × ℤ, -((p.2 : ℝ) ^ 2) * term z x y p) y := by
      exact hasDerivAt_tsum_of_isPreconnected (u := g_dom z)
        (g := fun p u => -(p.2 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          Real.sin ((p.2 : ℝ) * u) * Real.cos ((p.1 : ℝ) * x))
        (g' := fun p u => -((p.2 : ℝ) ^ 2) * term z x u p)
        (t := Set.univ) (y₀ := y)
        hgz isOpen_univ isPreconnected_univ
        (fun p t _ => by
          unfold term
          have hd := (Real.hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul (p.2 : ℝ))
          exact ((hd.const_mul (-(p.2 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)))).mul_const
            (Real.cos ((p.1 : ℝ) * x))).congr_deriv (by simp only [id_eq]; ring))
        (fun p t _ => by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, term, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (sq_nonneg (p.2 : ℝ))]
          have hc : |Real.cos ((p.2 : ℝ) * t)| * |Real.cos ((p.1 : ℝ) * x)| ≤ 1 :=
            mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
          calc (p.2 : ℝ) ^ 2 * (Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  |Real.cos ((p.2 : ℝ) * t)| * |Real.cos ((p.1 : ℝ) * x)|)
              ≤ (p.2 : ℝ) ^ 2 * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                rw [mul_assoc]; exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc
            _ ≤ g_dom z p := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p.1 : ℝ)]) (le_of_lt (Real.exp_pos _)))
        (Set.mem_univ y) (hgz.of_norm_bounded fun p => by
          simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          have hc : |Real.sin ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)| ≤ 1 :=
            mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
          have h1 : |(p.2 : ℝ)| ≤ 1 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (|(p.2 : ℝ)| - 1), sq_abs (p.2 : ℝ), sq_nonneg (p.1 : ℝ)]
          calc |(p.2 : ℝ)| * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  |Real.sin ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)|
              = |(p.2 : ℝ)| * (Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
                  (|Real.sin ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)|)) := by ring
            _ ≤ |(p.2 : ℝ)| * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc) (abs_nonneg _)
            _ ≤ g_dom z p := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _)))
        (Set.mem_univ y)
    have hfun : (fun u => deriv (fun t => z * doubleSum z x t) u) =
        fun u => (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, -(p.2 : ℝ) * Real.exp (-z * Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) *
          Real.sin ((p.2 : ℝ) * u) * Real.cos ((p.1 : ℝ) * x) := by
      funext u
      rw [show (fun t => z * doubleSum z x t) = fun t => (1 / (2 * Real.pi)) * ∑' p : ℤ × ℤ, term z x t p from
        funext fun t => hg_eq z x t hz, deriv_const_mul _ (hfe u).differentiableAt, (hfe u).deriv]
    rw [hfun, deriv_const_mul _ hfe2.differentiableAt, hfe2.deriv]
  have hs1 : Summable (fun p : ℤ × ℤ => ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term z x y p) :=
    (hdom_sum hz).of_norm_bounded fun p => by
      simp only [Real.norm_eq_abs, abs_mul, term, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (show 0 ≤ (p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 by positivity)]
      have hc : |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)| ≤ 1 :=
        mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (mul_le_mul_of_nonneg_left (by rw [mul_assoc]; exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _)))
  have hs2 : Summable (fun p : ℤ × ℤ => -((p.1 : ℝ) ^ 2) * term z x y p) :=
    (hdom_sum hz).of_norm_bounded fun p => by
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, term, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sq_nonneg (p.1 : ℝ))]
      have hc : |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)| ≤ 1 :=
        mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (mul_le_mul_of_nonneg_left (by rw [mul_assoc]; exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p.2 : ℝ)]) (le_of_lt (Real.exp_pos _)))
  have hs3 : Summable (fun p : ℤ × ℤ => -((p.2 : ℝ) ^ 2) * term z x y p) :=
    (hdom_sum hz).of_norm_bounded fun p => by
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, term, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sq_nonneg (p.2 : ℝ))]
      have hc : |Real.cos ((p.2 : ℝ) * y)| * |Real.cos ((p.1 : ℝ) * x)| ≤ 1 :=
        mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
      exact (mul_le_mul_of_nonneg_left (by rw [mul_assoc]; exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p.1 : ℝ)]) (le_of_lt (Real.exp_pos _)))
  rw [hzz, hxx, hyy, ← mul_add, ← mul_add, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
  have hzero : (fun p : ℤ × ℤ =>
      ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2) * term z x y p +
        -((p.1 : ℝ) ^ 2) * term z x y p + -((p.2 : ℝ) ^ 2) * term z x y p) = 0 :=
    funext fun _ => by simp only [Pi.zero_apply]; ring
  rw [hzero]; change (1 / (2 * Real.pi)) * (∑' _ : ℤ × ℤ, (0 : ℝ)) = 0; rw [tsum_zero, mul_zero]

-- Step 6: Asymptotics
private lemma tendsto_zero_origin :
    Filter.Tendsto (fun z : ℝ => z ^ 3 * doubleSum z 0 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let rest (z : ℝ) : ℝ := ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, dualTerm z 0 0 p.1
  let B : ℝ := ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
    (2 : ℝ) ^ ((3 : ℝ) / 2) * dualTerm 1 0 0 p.1
  have hB_sum : Summable (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} =>
      (2 : ℝ) ^ ((3 : ℝ) / 2) * dualTerm 1 0 0 p.1) :=
    ((summable_dualTerm zero_lt_one 0 0).subtype _).mul_left _
  have hbound : ∀ z : ℝ, 0 < z →
      0 ≤ z ^ 3 * rest z ∧ z ^ 3 * rest z ≤ z ^ 3 * B := by
    intro z hz
    constructor
    · exact mul_nonneg (by positivity) (tsum_nonneg fun p => by unfold dualTerm; positivity)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine ((summable_dualTerm hz 0 0).subtype _).tsum_le_tsum (fun p => ?_) hB_sum
      unfold dualTerm
      have hp_ne : (1 : ℝ) ≤ (p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2 := by
        have h : p.1.1 ≠ 0 ∨ p.1.2 ≠ 0 := by
          by_contra h0; push Not at h0; exact p.2 (Prod.ext h0.1 h0.2)
        rcases h with h1 | h2
        · have : (1 : ℝ) ≤ |(p.1.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
          nlinarith [sq_abs (p.1.1 : ℝ), sq_nonneg (p.1.2 : ℝ)]
        · have : (1 : ℝ) ≤ |(p.1.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
          nlinarith [sq_abs (p.1.2 : ℝ), sq_nonneg (p.1.1 : ℝ)]
      have hpi1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
      have hle : (1 : ℝ) ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2 ≤
          2 * (z ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) := by
        nlinarith [hp_ne, hpi1, sq_nonneg z]
      have hr := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num : -(3 : ℝ) / 2 ≤ 0)
      have hmul : (z ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) =
          (2 : ℝ) ^ ((3 : ℝ) / 2) *
            (2 * (z ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2)) ^ (-(3 : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc, ← Real.rpow_add (by norm_num)]
        norm_num
      have hr2 := Real.rpow_le_rpow_of_nonpos (by positivity)
        (show (1 : ℝ) ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2 ≤
          2 * (z ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) from hle)
        (by norm_num : -(3 : ℝ) / 2 ≤ 0)
      have hinv : (2 * (z ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2)) ^ (-(3 : ℝ) / 2) ≤
          ((1 : ℝ) ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) :=
        hr2
      -- Wait: bound goes opposite way! (z^2 + A)^(-3/2) ≤ A^(-3/2) ≤ 2^(3/2) * (1 + A)^(-3/2)!
      have hle' : ((1 : ℝ) ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) ≤
          2 * (0 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) := by
        nlinarith [hp_ne, hpi1]
      have hstep1 : (z ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) ≤
          (0 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by nlinarith [hp_ne, hpi1]) (by nlinarith [sq_nonneg z]) (by norm_num)
      have hstep2 : (0 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) ≤
          (2 : ℝ) ^ ((3 : ℝ) / 2) *
            ((1 : ℝ) ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) := by
        have h := Real.rpow_le_rpow_of_nonpos (by nlinarith [hp_ne, hpi1])
          (show (0 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) ≥
            ((1 : ℝ) ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) / 2 by linarith)
          (by norm_num : -(3 : ℝ) / 2 ≤ 0)
        calc _ ≤ (((1 : ℝ) ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) / 2) ^ (-(3 : ℝ) / 2) := h
          _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * ((1 : ℝ) ^ 2 + (0 + 2 * Real.pi * (p.1.2 : ℝ)) ^ 2 + (0 + 2 * Real.pi * (p.1.1 : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) := by
            rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num)]; norm_num; ring
      exact hstep1.trans hstep2
  have hrest_tend : Filter.Tendsto (fun z : ℝ => z ^ 3 * rest z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero' (by filter_upwards [self_mem_nhdsWithin] with z hz using (hbound z hz).1)
      (by filter_upwards [self_mem_nhdsWithin] with z hz using (hbound z hz).2) ?_
    simpa using (((continuous_pow 3).tendsto 0).mul_const B).mono_left nhdsWithin_le_nhds
  have hev : (fun z : ℝ => z ^ 3 * doubleSum z 0 0) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun z : ℝ => 1 + z ^ 3 * rest z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : 0 < z := hz
    rw [double_sum_poisson hz0 0 0]
    unfold dualLatticeSum
    have hp : (∑' p : ℤ × ℤ, dualTerm z 0 0 p) =
        ∑' l : ℤ, ∑' k : ℤ, (z ^ 2 + (0 + 2 * Real.pi * (k : ℝ)) ^ 2 + (0 + 2 * Real.pi * (l : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) :=
      (summable_dualTerm hz0 0 0).tsum_prod' (fun l => (summable_dualTerm hz0 0 0).comp_injective fun _ _ h => (Prod.mk.inj h).2)
    rw [← hp]
    have hsplit : (∑' p : ℤ × ℤ, dualTerm z 0 0 p) = dualTerm z 0 0 (0, 0) + rest z :=
      (summable_dualTerm hz0 0 0).tsum_eq_add_tsum_ite (0, 0) |>.trans <| by
        congr 1
        refine (tsum_subtype_eq_of_support_subset (f := fun p : ℤ × ℤ =>
          if p = (0, 0) then 0 else dualTerm z 0 0 p) (s := {p | p ≠ (0, 0)}) ?_).symm.trans ?_
        · intro p hp; simp only [Function.mem_support, ne_eq] at hp; by_contra h; exact h (fun heq => by simp [heq] at hp)
        · refine tsum_congr fun p => if_neg p.2
    rw [hsplit, mul_add]
    have h0 : z ^ 3 * dualTerm z 0 0 (0, 0) = 1 := by
      unfold dualTerm
      simp only [Int.cast_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
      rw [← Real.rpow_natCast z 2, ← Real.rpow_mul (le_of_lt hz0), Nat.cast_ofNat,
        show (2 : ℝ) * (-(3 : ℝ) / 2) = -3 by norm_num,
        show z ^ 3 = z ^ (3 : ℝ) by norm_cast, ← Real.rpow_add hz0]
      norm_num
    rw [h0]
  exact Filter.Tendsto.congr' hev.symm (by simpa using tendsto_const_nhds.add hrest_tend)

private lemma tendsto_atTop_one (x y : ℝ) :
    Filter.Tendsto (fun z : ℝ => 2 * Real.pi * z * doubleSum z x y)
      Filter.atTop (nhds 1) := by
  let B : ℝ := ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
    Real.exp (-Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2))
  have hB_all : Summable (fun p : ℤ × ℤ =>
      Real.exp (-Real.sqrt ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))) :=
    (summable_exp_neg_norm_int_prod zero_lt_one).congr fun p => by simp only [neg_mul, one_mul]
  have hB_sum : Summable (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} =>
      Real.exp (-Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2))) :=
    hB_all.subtype _
  have hrest : Filter.Tendsto (fun z : ℝ => 2 * Real.pi * z * doubleSum z x y - 1)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun z : ℝ => Real.exp (-(z - 1)) * B) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with z hz
      have hz0 : 0 < z := by linarith
      have heq : 2 * Real.pi * z * doubleSum z x y = ∑' p : ℤ × ℤ, term z x y p := by
        unfold doubleSum
        have hp : (∑' p : ℤ × ℤ, term z x y p) =
            ∑' n : ℤ, ∑' m : ℤ, Real.exp (-z * Real.sqrt ((m : ℝ) ^ 2 + (n : ℝ) ^ 2)) *
              Real.cos ((m : ℝ) * y) * Real.cos ((n : ℝ) * x) :=
          (summable_term hz0 x y).tsum_prod' (fun n => (summable_term hz0 x y).comp_injective fun _ _ h => (Prod.mk.inj h).2)
        rw [← hp, ← mul_assoc]
        have : 2 * Real.pi * z * (1 / (2 * Real.pi * z)) = 1 := by
          have hpi := Real.pi_pos; field_simp
        rw [this, one_mul]
      rw [heq]
      have hsplit : (∑' p : ℤ × ℤ, term z x y p) - 1 =
          ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, term z x y p.1 := by
        have hs := (summable_term hz0 x y).tsum_eq_add_tsum_ite (0, 0)
        have ht0 : term z x y (0, 0) = 1 := by simp [term]
        rw [hs, ht0, add_sub_cancel_left]
        refine (tsum_subtype_eq_of_support_subset (f := fun p : ℤ × ℤ =>
          if p = (0, 0) then 0 else term z x y p) (s := {p | p ≠ (0, 0)}) ?_).symm.trans ?_
        · intro p hp; simp only [Function.mem_support, ne_eq] at hp; by_contra h; exact h (fun heq => by simp [heq] at hp)
        · refine tsum_congr fun p => if_neg p.2
      rw [hsplit]
      have hterm_b : ∀ p : {p : ℤ × ℤ // p ≠ (0, 0)},
          ‖term z x y p.1‖ ≤ Real.exp (-(z - 1)) * Real.exp (-Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2)) := by
        intro p
        simp only [term, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hc : |Real.cos ((p.1.2 : ℝ) * y)| * |Real.cos ((p.1.1 : ℝ) * x)| ≤ 1 :=
          mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
        have hr1 : 1 ≤ Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          have h : p.1.1 ≠ 0 ∨ p.1.2 ≠ 0 := by
            by_contra h0; push Not at h0; exact p.2 (Prod.ext h0.1 h0.2)
          rcases h with h1 | h2
          · have : (1 : ℝ) ≤ |(p.1.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
            nlinarith [sq_abs (p.1.1 : ℝ), sq_nonneg (p.1.2 : ℝ)]
          · have : (1 : ℝ) ≤ |(p.1.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
            nlinarith [sq_abs (p.1.2 : ℝ), sq_nonneg (p.1.1 : ℝ)]
        calc Real.exp (-z * Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2)) *
                |Real.cos ((p.1.2 : ℝ) * y)| * |Real.cos ((p.1.1 : ℝ) * x)|
            ≤ Real.exp (-z * Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2)) := by
              rw [mul_assoc]; exact mul_le_of_le_one_right (le_of_lt (Real.exp_pos _)) hc
          _ ≤ Real.exp (-(z - 1)) * Real.exp (-Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2)) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith [hz, hr1]
      calc ‖∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, term z x y p.1‖
          ≤ ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)}, ‖term z x y p.1‖ :=
            norm_tsum_le_tsum_norm (((summable_term hz0 x y).subtype _).norm)
        _ ≤ ∑' p : {p : ℤ × ℤ // p ≠ (0, 0)},
              Real.exp (-(z - 1)) * Real.exp (-Real.sqrt ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2)) :=
            (((summable_term hz0 x y).subtype _).norm).tsum_le_tsum hterm_b (hB_sum.mul_left _)
        _ = Real.exp (-(z - 1)) * B := tsum_mul_left
    · have ht1 : Filter.Tendsto (fun z : ℝ => -(z - 1)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id)
      simpa using (Real.tendsto_exp_atBot.comp ht1).mul_const B
  simpa using hrest.add_const (1 : ℝ)

end OMA_mo_259119_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_259119_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z x y
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine tsum_congr fun n => tsum_congr fun m => ?_
      rw [show (n : ℝ) * (x + 2 * Real.pi) = (n : ℝ) * x + (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
    · refine tsum_congr fun n => tsum_congr fun m => ?_
      rw [mul_neg, Real.cos_neg]
    · refine tsum_congr fun n => tsum_congr fun m => ?_
      rw [show (m : ℝ) * (y + 2 * Real.pi) = (m : ℝ) * y + (m : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi]
    · refine tsum_congr fun n => tsum_congr fun m => ?_
      rw [mul_neg, Real.cos_neg]
  · intro z x y hz
    refine ⟨OMA_mo_259119_c2_proof.summable_term hz x y,
      OMA_mo_259119_c2_proof.summable_dualTerm hz x y,
      OMA_mo_259119_c2_proof.double_sum_poisson hz x y,
      ?_,
      OMA_mo_259119_c2_proof.harmonic_eq_zero hz x y⟩
    change 0 < OMA_mo_259119_c2_proof.doubleSum z x y
    rw [OMA_mo_259119_c2_proof.double_sum_poisson hz x y]
    unfold OMA_mo_259119_c2_proof.dualLatticeSum
    have hp : (∑' p : ℤ × ℤ, OMA_mo_259119_c2_proof.dualTerm z x y p) =
        ∑' l : ℤ, ∑' k : ℤ, (z ^ 2 + (y + 2 * Real.pi * (k : ℝ)) ^ 2 + (x + 2 * Real.pi * (l : ℝ)) ^ 2) ^ (-(3 : ℝ) / 2) :=
      (OMA_mo_259119_c2_proof.summable_dualTerm hz x y).tsum_prod' (fun l => (OMA_mo_259119_c2_proof.summable_dualTerm hz x y).comp_injective fun _ _ h => (Prod.mk.inj h).2)
    rw [← hp]
    refine lt_of_lt_of_le (show (0 : ℝ) < OMA_mo_259119_c2_proof.dualTerm z x y (0, 0) by
      unfold OMA_mo_259119_c2_proof.dualTerm; positivity) ?_
    exact (OMA_mo_259119_c2_proof.summable_dualTerm hz x y).le_tsum (0, 0) fun _ _ => by
      unfold OMA_mo_259119_c2_proof.dualTerm; positivity
  · exact OMA_mo_259119_c2_proof.tendsto_zero_origin
  · exact OMA_mo_259119_c2_proof.tendsto_atTop_one

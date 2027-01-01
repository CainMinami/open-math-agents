import OMAStatements.S_mo_380707_c2

namespace OMA.S_mo_380707_c2

private theorem transfer {a b s : ℝ} (hb : b ≠ 0) (he : a + b + 1 / b = 0)
    (hs : 0 ≤ s) (h : approximable b s) : approximable a (s / 2) := by
  intro ε hε
  have B := abs_pos.mpr hb
  let C := 1 + 1 / (|b| * (|b| / 2))
  let D := (2 * |b|) ^ (s / 2)
  have hC : 0 < C := by unfold C; positivity
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨p, q, hq, hsmall⟩ := h (min (|b| / 2) (ε / (C * D))) (by positivity)
  let r := (p : ℝ) / q
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hq1 : 1 ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  obtain ⟨hnear, herr⟩ := lt_min_iff.mp hsmall
  have hdist : |b - r| < |b| / 2 :=
    lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hq1 hs)) hnear
  have hlo : |b| / 2 ≤ |r| := by linarith [abs_sub_abs_le_abs_sub b r]
  have hhi : |r| ≤ 2 * |b| := by
    have ht := abs_sub_abs_le_abs_sub r b
    rw [abs_sub_comm r b] at ht
    linarith
  have hr : r ≠ 0 := abs_pos.mp (by linarith)
  have hp : p ≠ 0 := by
    intro hz
    apply hr
    simp [r, hz]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  refine ⟨-(p^2 + q^2), p*q, mul_ne_zero hp hq, ?_⟩
  push_cast
  -- 有理映射在离开零点的小邻域上有统一的误差放大上界。
  have hid : a - -( (p : ℝ)^2 + (q : ℝ)^2) / (p*q) =
      (r - b) * (1 - 1 / (b*r)) := by
    rw [show a = -b - 1 / b by linarith]
    unfold r
    field_simp
    ring
  have hc : |1 - 1 / (b*r)| ≤ C := by
    calc
      _ ≤ |(1 : ℝ)| + |1 / (b*r)| := abs_sub _ _
      _ ≤ C := by
        rw [abs_div, abs_mul, abs_one]
        exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hlo B.le)) _
  have hd : |(p : ℝ) * q| ^ (s / 2) ≤ D * |(q : ℝ)| ^ s := by
    have heq : |(p : ℝ) * q| = |r| * |(q : ℝ)| ^ (2 : ℕ) := by
      rw [abs_mul, show |r| = |(p : ℝ)| / |(q : ℝ)| from abs_div _ _]
      field_simp
    rw [heq, Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_natCast_mul
      (abs_nonneg _)]
    rw [show ((2 : ℕ) : ℝ) * (s / 2) = s by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hhi (div_nonneg hs (by norm_num)))
      (Real.rpow_nonneg (abs_nonneg _) s)
  rw [hid, abs_mul, abs_sub_comm r b]
  calc
    _ ≤ (|b - r| * C) * (D * |(q : ℝ)| ^ s) := by gcongr
    _ = |b - r| * |(q : ℝ)| ^ s * (C * D) := by ring
    _ < ε := (lt_div_iff₀ (by positivity : 0 < C * D)).mp herr

end OMA.S_mo_380707_c2

open OMA.S_mo_380707_c2

theorem OMA.solution : type_of% @OMA.S_mo_380707_c2.main := by
  intro a b _ ha he
  have hi : Irrational b := by
    rintro ⟨r, rfl⟩
    apply ha
    refine ⟨-r - 1 / r, ?_⟩
    push_cast
    linarith
  refine ⟨hi, ?_⟩
  unfold irrationalityMeasure
  refine iSup_le fun s => iSup_le fun hs => iSup_le fun h => ?_
  have hh := transfer hi.ne_zero he hs h
  calc
    ENNReal.ofReal s = 2 * ENNReal.ofReal (s / 2) := by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    _ ≤ _ := mul_le_mul_right (le_iSup_of_le (s / 2)
      (le_iSup_of_le (div_nonneg hs (by norm_num)) (le_iSup (fun _ : approximable a (s / 2) => ENNReal.ofReal (s / 2)) hh))) _

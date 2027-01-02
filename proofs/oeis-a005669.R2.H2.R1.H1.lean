import OMAReductions.R_oeis_a005669_R2_H2_R1

-- Step oeis-a005669.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a005669.R2.H2.R1
-- Credit: @CosmicCrusader23
-- Sandwich C x / log x between consecutive powers of two using Nat.log 2 x.

open Filter Topology

theorem OMA.solution : OMA.R_oeis_a005669_R2_H2_R1.H1 := by
  intro C hmono hgrid
  have hm : Tendsto (fun x : ℕ => Nat.log 2 x) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 ^ b, fun x hx => ?_⟩
    calc
      b = Nat.log 2 (2 ^ b) := (Nat.log_pow (by decide : 1 < 2) b).symm
      _ ≤ Nat.log 2 x := Nat.log_mono_right hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio_lo : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine h1.congr fun k => ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hratio_hi : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (k : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) / ((k : ℝ) + 1))⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      hratio_lo.inv₀ one_ne_zero
    rw [inv_one] at h1
    refine h1.congr fun k => ?_
    rw [inv_div]
  have hlo : Tendsto (fun x : ℕ =>
      (C (2 ^ Nat.log 2 x) : ℝ) / ((Nat.log 2 x : ℝ) * Real.log 2) *
        ((Nat.log 2 x : ℝ) / ((Nat.log 2 x : ℝ) + 1))) atTop (𝓝 2) := by
    have h := hgrid.mul hratio_lo
    rw [mul_one] at h
    exact h.comp hm
  have hhi : Tendsto (fun x : ℕ =>
      (C (2 ^ (Nat.log 2 x + 1)) : ℝ) / (((Nat.log 2 x + 1 : ℕ) : ℝ) * Real.log 2) *
        (((Nat.log 2 x : ℝ) + 1) / (Nat.log 2 x : ℝ))) atTop (𝓝 2) := by
    have h := (hgrid.comp (tendsto_add_atTop_nat 1)).mul hratio_hi
    rw [mul_one] at h
    exact h.comp hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with x hx
    set k := Nat.log 2 x
    have hk1 : 1 ≤ k := by
      calc
        1 = Nat.log 2 (2 ^ 1) := (Nat.log_pow (by decide : 1 < 2) 1).symm
        _ = Nat.log 2 2 := by rw [pow_one]
        _ ≤ k := Nat.log_mono_right hx
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hpow_le : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
    have hx_lt : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    have hC_lo : (C (2 ^ k) : ℝ) ≤ (C x : ℝ) := by exact_mod_cast hmono hpow_le
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hlog_hi : Real.log (x : ℝ) ≤ ((k : ℝ) + 1) * Real.log 2 := by
      have hx_le_r : (x : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hx_lt.le
      calc
        Real.log (x : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log hx_pos hx_le_r
        _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 1)
        _ = ((k : ℝ) + 1) * Real.log 2 := by push_cast; rfl
    have heq :
        (C (2 ^ k) : ℝ) / ((k : ℝ) * Real.log 2) * ((k : ℝ) / ((k : ℝ) + 1)) =
          (C (2 ^ k) : ℝ) / (((k : ℝ) + 1) * Real.log 2) := by
      have hkp1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [heq]
    exact div_le_div₀ (Nat.cast_nonneg _) hC_lo hlogx_pos hlog_hi
  · filter_upwards [eventually_ge_atTop 2] with x hx
    set k := Nat.log 2 x
    have hk1 : 1 ≤ k := by
      calc
        1 = Nat.log 2 (2 ^ 1) := (Nat.log_pow (by decide : 1 < 2) 1).symm
        _ = Nat.log 2 2 := by rw [pow_one]
        _ ≤ k := Nat.log_mono_right hx
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hpow_le : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
    have hx_lt : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    have hC_hi : (C x : ℝ) ≤ (C (2 ^ (k + 1)) : ℝ) := by exact_mod_cast hmono hx_lt.le
    have hlog_lo : (k : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h2k_le : (2 : ℝ) ^ k ≤ (x : ℝ) := by exact_mod_cast hpow_le
      calc
        (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
        _ ≤ Real.log (x : ℝ) := Real.log_le_log h2k_pos h2k_le
    have hklog_pos : 0 < (k : ℝ) * Real.log 2 := mul_pos hk_pos hlog2
    have heq :
        (C (2 ^ (k + 1)) : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log 2) *
          (((k : ℝ) + 1) / (k : ℝ)) =
          (C (2 ^ (k + 1)) : ℝ) / ((k : ℝ) * Real.log 2) := by
      have hkp1 : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    rw [heq]
    exact div_le_div₀ (Nat.cast_nonneg _) hC_hi hklog_pos hlog_lo

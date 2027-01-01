import OMAReductions.R_mo_425290_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_425290_R1_H1_R1.H1 := by
  intro hcore hGRH p hp δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  let m : ℕ := k + 1
  have hm1 : 1 ≤ m := Nat.succ_pos k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hinv_le : 1 / (m : ℝ) ≤ δ := by dsimp [m]; push_cast; exact hk.le
  obtain ⟨good, hdens, hwit⟩ := hcore hGRH p hp m hm1
  refine ⟨good, hdens, ?_⟩
  intro i hi
  obtain ⟨r, hr, hmod, hpow⟩ := hwit i hi
  refine ⟨r, hr, hmod, ?_⟩
  have hpowR : (r : ℝ) ^ m ≤ ((p ^ i : ℕ) : ℝ) ^ (m + 1) := by exact_mod_cast hpow
  have hrpow1 : ((r : ℝ) ^ (m : ℝ)) ≤ (((p ^ i : ℕ) : ℝ) ^ ((m + 1 : ℕ) : ℝ)) := by
    simpa only [Real.rpow_natCast] using hpowR
  have hrpow2 := Real.rpow_le_rpow (by positivity) hrpow1 (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [← Real.rpow_mul (Nat.cast_nonneg r),
      ← Real.rpow_mul (Nat.cast_nonneg (p ^ i)),
      mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one] at hrpow2
  have hexp : (((m + 1 : ℕ) : ℝ) * (1 / (m : ℝ))) = 1 + 1 / (m : ℝ) := by
    push_cast
    field_simp [ne_of_gt hm_pos]
  rw [hexp] at hrpow2
  have hbase1 : (1 : ℝ) ≤ ((p ^ i : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow i p hp.pos
  exact hrpow2.trans (Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith))

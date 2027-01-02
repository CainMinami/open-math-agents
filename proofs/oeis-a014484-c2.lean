import OMAStatements.S_oeis_a014484_c2

namespace OMA.P_oeis_a014484_c2

open OMA.S_oeis_a014484_c2

private def c (n : ℕ) : ℚ :=
  ((n : ℚ) + 1) * ((n : ℚ) + 2) * (2 * (n : ℚ) + 3) / 6 * 2 ^ n

private lemma mk_c_mul :
    PowerSeries.mk c * (1 - PowerSeries.C 2 * PowerSeries.X) ^ 4 =
      1 + PowerSeries.C 2 * PowerSeries.X := by
  have h1 : (1 - PowerSeries.C 2 * PowerSeries.X : PowerSeries ℚ) ^ 4 =
      1 + PowerSeries.C (-8) * PowerSeries.X + PowerSeries.C 24 * PowerSeries.X ^ 2 +
        PowerSeries.C (-32) * PowerSeries.X ^ 3 + PowerSeries.C 16 * PowerSeries.X ^ 4 := by
    simp only [map_neg, map_ofNat]; ring
  rw [h1]
  ext n
  simp only [mul_add, map_add, ← mul_assoc, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, PowerSeries.coeff_one,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul_X_pow]
  rcases n with _ | _ | _ | _ | n <;>
    simp [c, pow_succ] <;> ring

private lemma egf_eq_mk_c : egf = PowerSeries.mk c := by
  have hmul : (1 - PowerSeries.C 2 * PowerSeries.X : PowerSeries ℚ) *
      (1 - PowerSeries.C 2 * PowerSeries.X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hpow : (1 - PowerSeries.C 2 * PowerSeries.X : PowerSeries ℚ) ^ 4 *
      (1 - PowerSeries.C 2 * PowerSeries.X)⁻¹ ^ 4 = 1 := by
    rw [← mul_pow, hmul, one_pow]
  calc
    egf = (1 + PowerSeries.C 2 * PowerSeries.X) *
        (1 - PowerSeries.C 2 * PowerSeries.X)⁻¹ ^ 4 := rfl
    _ = (PowerSeries.mk c * (1 - PowerSeries.C 2 * PowerSeries.X) ^ 4) *
        (1 - PowerSeries.C 2 * PowerSeries.X)⁻¹ ^ 4 := by rw [mk_c_mul]
    _ = PowerSeries.mk c * ((1 - PowerSeries.C 2 * PowerSeries.X) ^ 4 *
        (1 - PowerSeries.C 2 * PowerSeries.X)⁻¹ ^ 4) := by rw [mul_assoc]
    _ = PowerSeries.mk c := by rw [hpow, mul_one]

private lemma explicit_formula (n : ℕ) :
    a n = ((n : ℚ) + 1) * ((n : ℚ) + 2) * (2 * (n : ℚ) + 3) / 6 *
      2 ^ n * (n.factorial : ℚ) := by
  unfold a
  rw [egf_eq_mk_c, PowerSeries.coeff_mk]
  unfold c
  ring

private lemma mathar_recurrence (n : ℕ) (hn : 2 ≤ n) :
    a n + (-2 * (n : ℚ) - 9) * a (n - 1) + 6 * ((n : ℚ) + 1) * a (n - 2) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  rw [explicit_formula (k + 2), explicit_formula (k + 1), explicit_formula k]
  simp only [Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  push_cast
  ring

end OMA.P_oeis_a014484_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a014484_c2.main :=
  ⟨OMA.P_oeis_a014484_c2.explicit_formula, OMA.P_oeis_a014484_c2.mathar_recurrence⟩

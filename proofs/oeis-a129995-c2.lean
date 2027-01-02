import OMAStatements.S_oeis_a129995_c2

open OMA.S_oeis_a129995_c2 PowerSeries

namespace OMA.P_oeis_a129995_c2

lemma prodTerm_four (n : ℕ) :
    prodTerm n 4 = (n + 1) * (n ^ 2 + 2) * (n ^ 3 + 3) * (n ^ 4 + 4) := by
  unfold prodTerm
  have h : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [h]
  simp [Finset.prod_insert, mul_assoc]

lemma a_eq (n : ℕ) :
    a n = (((n : ℚ) + 1) * ((n : ℚ) ^ 2 + 2) * ((n : ℚ) ^ 3 + 3) * ((n : ℚ) ^ 4 + 4)) / 24 := by
  unfold a
  rw [prodTerm_four]
  norm_num [Nat.factorial]

lemma coeff_one_sub_X_pow : ∀ (k m : ℕ),
    (PowerSeries.coeff m) ((1 - (X : PowerSeries ℚ)) ^ k) =
      if m ≤ k then (-1 : ℚ) ^ m * (k.choose m : ℚ) else 0
  | 0, m => by
      cases m <;> simp [PowerSeries.coeff_one]
  | k + 1, 0 => by
      rw [pow_succ, mul_sub, mul_one, map_sub, PowerSeries.coeff_zero_mul_X, sub_zero,
          coeff_one_sub_X_pow k 0]
      simp
  | k + 1, m + 1 => by
      rw [pow_succ, mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X,
          coeff_one_sub_X_pow k (m + 1), coeff_one_sub_X_pow k m]
      by_cases hm : m + 1 ≤ k
      · have h1 : m + 1 ≤ k + 1 := by omega
        have h2 : m ≤ k := by omega
        rw [if_pos hm, if_pos h2, if_pos h1, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      · by_cases hm' : m = k
        · subst hm'
          simp [pow_succ]
        · have h1 : ¬ m + 1 ≤ k + 1 := by omega
          have h2 : ¬ m ≤ k := by omega
          simp [hm, h1, h2]

lemma coeff_ofNat_mul_X_pow (c d m : ℕ) :
    (PowerSeries.coeff m) ((c : PowerSeries ℚ) * X ^ d) = if m = d then (c : ℚ) else 0 := by
  rw [← map_natCast C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  simp

lemma coeff_ofNat_mul_X (c m : ℕ) :
    (PowerSeries.coeff m) ((c : PowerSeries ℚ) * X) = if m = 1 then (c : ℚ) else 0 := by
  simpa using coeff_ofNat_mul_X_pow c 1 m

lemma gf_identity :
    (1 - (X : PowerSeries ℚ)) ^ 11 * PowerSeries.mk a =
      1 - 6 * X + 165 * X ^ 2 + 2970 * X ^ 3 + 22480 * X ^ 4 + 55969 * X ^ 5 +
      51511 * X ^ 6 + 16490 * X ^ 7 + 1595 * X ^ 8 + 25 * X ^ 9 := by
  ext m
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (PowerSeries.coeff i) ((1 - (X : PowerSeries ℚ)) ^ 11) *
      (PowerSeries.coeff j) (PowerSeries.mk a))]
  simp only [PowerSeries.coeff_mk, coeff_one_sub_X_pow]
  rcases lt_or_ge m 11 with hm | hm
  · interval_cases m <;>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        a_eq, map_add, map_sub, PowerSeries.coeff_one, ← map_ofNat C,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X] <;>
      norm_num [Nat.choose]
  · have hsum :
        (∑ k ∈ Finset.range (m + 1),
          (if k ≤ 11 then (-1 : ℚ) ^ k * ((11 : ℕ).choose k : ℚ) else 0) * a (m - k)) =
        ∑ k ∈ Finset.range 12, (-1 : ℚ) ^ k * ((11 : ℕ).choose k : ℚ) * a (m - k) := by
      have hsub : Finset.range 12 ⊆ Finset.range (m + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk11 : k ≤ 11 := by
          have := Finset.mem_range.mp hk; omega
        rw [if_pos hk11]
      · intro k _ hknot
        have hk11 : ¬ k ≤ 11 := by
          intro hle
          exact hknot (Finset.mem_range.mpr (by omega))
        rw [if_neg hk11, zero_mul]
    rw [hsum]
    have hrhs :
        (PowerSeries.coeff m)
          (1 - 6 * (X : PowerSeries ℚ) + 165 * X ^ 2 + 2970 * X ^ 3 + 22480 * X ^ 4 +
            55969 * X ^ 5 + 51511 * X ^ 6 + 16490 * X ^ 7 + 1595 * X ^ 8 + 25 * X ^ 9) = 0 := by
      simp only [map_add, map_sub, PowerSeries.coeff_one, ← map_ofNat C,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
        show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega,
        show m ≠ 4 by omega, show m ≠ 5 by omega, show m ≠ 6 by omega, show m ≠ 7 by omega,
        show m ≠ 8 by omega, show m ≠ 9 by omega, ↓reduceIte]
      norm_num
    rw [hrhs]
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = t + 11 := ⟨m - 11, by omega⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    simp only [show t + 11 - 0 = t + 11 by omega, show t + 11 - 1 = t + 10 by omega,
      show t + 11 - 2 = t + 9 by omega, show t + 11 - 3 = t + 8 by omega,
      show t + 11 - 4 = t + 7 by omega, show t + 11 - 5 = t + 6 by omega,
      show t + 11 - 6 = t + 5 by omega, show t + 11 - 7 = t + 4 by omega,
      show t + 11 - 8 = t + 3 by omega, show t + 11 - 9 = t + 2 by omega,
      show t + 11 - 10 = t + 1 by omega, show t + 11 - 11 = t by omega, a_eq]
    norm_num [Nat.choose]
    push_cast
    ring

end OMA.P_oeis_a129995_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a129995_c2.main := by
  refine ⟨?_, OMA.P_oeis_a129995_c2.gf_identity, by decide⟩
  intro n
  have hdvd : 24 ∣ prodTerm n 4 := by
    rw [OMA.P_oeis_a129995_c2.prodTerm_four]
    exact (ZMod.natCast_eq_zero_iff _ 24).mp (by
      push_cast
      generalize (n : ZMod 24) = x
      revert x
      decide)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨(c : ℤ), ?_⟩
  unfold a
  rw [hc]
  norm_num [Nat.factorial]

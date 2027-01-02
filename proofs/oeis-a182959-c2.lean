import OMAStatements.S_oeis_a182959_c2

namespace OMA.P_oeis_a182959_c2

open PowerSeries

private def C2 : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (2 : ℚ) ^ n * (catalan n : ℚ))

private lemma C2_eq : C2 = 1 + 2 * X * C2 ^ 2 := by
  ext n
  rcases n with _ | m
  · simp [C2, catalan_zero]
  · rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add]
    rw [show (2 : PowerSeries ℚ) * X * C2 ^ 2 = C 2 * (X * (C2 * C2)) by
      simp only [map_ofNat]; ring]
    rw [coeff_C_mul, coeff_succ_X_mul, coeff_mul]
    simp only [C2, coeff_mk, catalan_succ']
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      ((2 : ℚ) ^ i * (catalan i : ℚ)) * ((2 : ℚ) ^ j * (catalan j : ℚ))) m]
    have hsum : ∑ k ∈ Finset.range (m + 1),
        ((2 : ℚ) ^ k * (catalan k : ℚ)) * ((2 : ℚ) ^ (m - k) * (catalan (m - k) : ℚ)) =
        (2 : ℚ) ^ m * ∑ k ∈ Finset.range (m + 1),
          (catalan k : ℚ) * (catalan (m - k) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : (2 : ℚ) ^ k * (2 : ℚ) ^ (m - k) = (2 : ℚ) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      linear_combination (catalan k : ℚ) * (catalan (m - k) : ℚ) * hpow
    rw [hsum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) m]
    push_cast
    ring

private lemma S_eq (S : PowerSeries ℚ) (hS2 : S ^ 2 = 1 - 8 * X) (hS0 : coeff 0 S = 1) :
    S = 1 - 4 * X * C2 := by
  have hsq : (1 - 4 * X * C2) ^ 2 = 1 - 8 * X := by
    linear_combination -8 * X * C2_eq
  have hdiff : (S - (1 - 4 * X * C2)) * (S + (1 - 4 * X * C2)) = 0 := by
    linear_combination hS2 - hsq
  rcases mul_eq_zero.mp hdiff with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have h0 := congrArg (coeff 0) h
    simp [coeff_zero_eq_constantCoeff] at hS0 h0
    simp [hS0, C2] at h0

private lemma A_eq (S A : PowerSeries ℚ) (hS2 : S ^ 2 = 1 - 8 * X) (hS0 : coeff 0 S = 1)
    (hA : A * (1 - 2 * X + S) = 2 * (1 + X) ^ 2) :
    A = (1 + X) * (2 * C2 - 1) := by
  have hS := S_eq S hS2 hS0
  have hmul : (1 + X) * (2 * C2 - 1) * (1 - 2 * X + S) = 2 * (1 + X) ^ 2 := by
    rw [hS]
    linear_combination 4 * (1 + X) * C2_eq
  have hne : (1 - 2 * X + S : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have := congrArg (coeff 0) h0
    simp [coeff_zero_eq_constantCoeff] at hS0 this
    simp [hS0] at this
  exact mul_right_cancel₀ hne (hA.trans hmul.symm)

private lemma catalan_mul_succ (m : ℕ) :
    ((m : ℚ) + 1) * (catalan m : ℚ) = (Nat.centralBinom m : ℚ) := by
  exact_mod_cast (show (m + 1) * catalan m = Nat.centralBinom m by
    rw [mul_comm, catalan_eq_centralBinom_div]
    exact Nat.div_mul_cancel (Nat.succ_dvd_centralBinom m))

private lemma centralBinom_step (m : ℕ) :
    ((m : ℚ) + 1) * (Nat.centralBinom (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ m

private lemma coeff_A_closed (k : ℕ) :
    coeff (k + 2) ((1 + X) * (2 * C2 - 1)) =
      3 * (2 : ℚ) ^ (k + 2) * (3 * ((k + 2 : ℕ) : ℚ) - 1) *
        (Nat.centralBinom (k + 1) : ℚ) / (((k + 2 : ℕ) : ℚ) * (((k + 2 : ℕ) : ℚ) + 1)) := by
  have hexp : (1 + X) * (2 * C2 - 1) = C 2 * C2 - 1 + C 2 * (X * C2) - X := by
    simp only [map_ofNat]; ring
  rw [hexp]
  simp only [map_sub, map_add, coeff_C_mul, coeff_one, coeff_X, coeff_succ_X_mul, C2, coeff_mk]
  have h1 : ¬ k + 2 = 0 := by omega
  have h2 : ¬ k + 2 = 1 := by omega
  simp only [h1, h2, ↓reduceIte, sub_zero]
  have hc2 := catalan_mul_succ (k + 2)
  have hc1 := catalan_mul_succ (k + 1)
  have hcb := centralBinom_step (k + 1)
  have hne1 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : ((k + 2 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  have hcat2 : (catalan (k + 2) : ℚ) = (Nat.centralBinom (k + 2) : ℚ) / ((k : ℚ) + 3) := by
    rw [eq_div_iff (by positivity : (k : ℚ) + 3 ≠ 0)]; push_cast at hc2; linarith
  have hcat1 : (catalan (k + 1) : ℚ) = (Nat.centralBinom (k + 1) : ℚ) / ((k : ℚ) + 2) := by
    rw [eq_div_iff (by positivity : (k : ℚ) + 2 ≠ 0)]; push_cast at hc1; linarith
  have hcb2 : (Nat.centralBinom (k + 2) : ℚ) =
      2 * (2 * ((k : ℚ) + 1) + 1) * (Nat.centralBinom (k + 1) : ℚ) / ((k : ℚ) + 2) := by
    rw [eq_div_iff (by positivity : (k : ℚ) + 2 ≠ 0)]
    push_cast at hcb ⊢
    linarith
  rw [hcat2, hcat1, hcb2]
  push_cast
  field_simp
  ring

end OMA.P_oeis_a182959_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a182959_c2.main := by
  intro S A hS2 hS0 hA
  have hAeq := OMA.P_oeis_a182959_c2.A_eq S A hS2 hS0 hA
  subst hAeq
  have h0 : PowerSeries.coeff 0 ((1 + PowerSeries.X) * (2 * OMA.P_oeis_a182959_c2.C2 - 1)) = 1 := by
    have hexp : (1 + PowerSeries.X) * (2 * OMA.P_oeis_a182959_c2.C2 - 1) =
        PowerSeries.C 2 * OMA.P_oeis_a182959_c2.C2 - 1 +
          PowerSeries.C 2 * (PowerSeries.X * OMA.P_oeis_a182959_c2.C2) - PowerSeries.X := by
      simp only [map_ofNat]; ring
    rw [hexp]
    simp [OMA.P_oeis_a182959_c2.C2, catalan_zero]
    norm_num
  have h1 : PowerSeries.coeff 1 ((1 + PowerSeries.X) * (2 * OMA.P_oeis_a182959_c2.C2 - 1)) = 5 := by
    have hexp : (1 + PowerSeries.X) * (2 * OMA.P_oeis_a182959_c2.C2 - 1) =
        PowerSeries.C 2 * OMA.P_oeis_a182959_c2.C2 - 1 +
          PowerSeries.C 2 * (PowerSeries.X * OMA.P_oeis_a182959_c2.C2) - PowerSeries.X := by
      simp only [map_ofNat]; ring
    rw [hexp]
    simp [OMA.P_oeis_a182959_c2.C2, catalan_zero, catalan_one]
    norm_num
  have hclosed : ∀ n : ℕ, 2 ≤ n →
      PowerSeries.coeff n ((1 + PowerSeries.X) * (2 * OMA.P_oeis_a182959_c2.C2 - 1)) =
        3 * (2 : ℚ) ^ n * (3 * (n : ℚ) - 1) * (Nat.centralBinom (n - 1) : ℚ) /
          ((n : ℚ) * ((n : ℚ) + 1)) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simpa [Nat.add_sub_cancel] using OMA.P_oeis_a182959_c2.coeff_A_closed k
  refine ⟨h0, h1, hclosed, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h4 := hclosed (m + 4) (by omega)
  have h3 := hclosed (m + 3) (by omega)
  have h2 := hclosed (m + 2) (by omega)
  simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega] at h4 h3 h2 ⊢
  rw [h4, h3, h2]
  have hcb1 := OMA.P_oeis_a182959_c2.centralBinom_step (m + 1)
  have hcb2 := OMA.P_oeis_a182959_c2.centralBinom_step (m + 2)
  have hc2 : (Nat.centralBinom (m + 2) : ℚ) =
      2 * (2 * ((m : ℚ) + 1) + 1) * (Nat.centralBinom (m + 1) : ℚ) / ((m : ℚ) + 2) := by
    rw [eq_div_iff (by positivity : (m : ℚ) + 2 ≠ 0)]; push_cast at hcb1 ⊢; linarith
  have hc3 : (Nat.centralBinom (m + 3) : ℚ) =
      2 * (2 * ((m : ℚ) + 2) + 1) * (Nat.centralBinom (m + 2) : ℚ) / ((m : ℚ) + 3) := by
    rw [eq_div_iff (by positivity : (m : ℚ) + 3 ≠ 0)]; push_cast at hcb2 ⊢; linarith
  rw [hc3, hc2]
  simp only [pow_succ]
  push_cast
  field_simp
  ring

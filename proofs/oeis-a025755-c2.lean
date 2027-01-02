import OMAStatements.S_oeis_a025755_c2

namespace OMA.P_oeis_a025755_c2

open OMA.S_oeis_a025755_c2 PowerSeries

private noncomputable def a : ℕ → ℚ
  | 0 => 1
  | n + 1 => (100 : ℚ) ^ n * (ascPochhammer ℚ n).eval (9 / 10) / (n + 1).factorial

private lemma a_rec (n : ℕ) (hn : 2 ≤ n) :
    (n : ℚ) * a n + 10 * (-10 * (n : ℚ) + 11) * a (n - 1) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, Nat.add_sub_cancel, ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

private lemma coeff_dX_mul_sub (P : PowerSeries ℚ) (n : ℕ) :
    coeff n ((1 - C (100 : ℚ) * X) * d⁄dX ℚ P) =
      ((n + 1 : ℕ) : ℚ) * coeff (n + 1) P - 100 * (n : ℚ) * coeff n P := by
  rw [sub_mul, one_mul, map_sub, coeff_derivative]
  congr 1
  · push_cast; ring
  · rw [mul_assoc, coeff_C_mul]
    cases n with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul, coeff_derivative]
      push_cast
      ring

private lemma ode_of_isPatalan10 {F : PowerSeries ℚ} (hF : IsPatalan10 F) :
    (1 - C (100 : ℚ) * X) * d⁄dX ℚ F = C (11 : ℚ) - C (10 : ℚ) * F := by
  set G : PowerSeries ℚ := C (11 : ℚ) - C (10 : ℚ) * F
  have hG10 : G ^ 10 = 1 - C (100 : ℚ) * X := hF.2
  have hd : d⁄dX ℚ (G ^ 10) = d⁄dX ℚ (1 - C (100 : ℚ) * X) := congrArg (d⁄dX ℚ) hG10
  have hd_lhs : d⁄dX ℚ (G ^ 10) = 10 * G ^ 9 * d⁄dX ℚ G := by
    rw [derivative_pow]; norm_num
  have hd_rhs : d⁄dX ℚ (1 - C (100 : ℚ) * X) = -C (100 : ℚ) := by
    simp [map_sub, derivative_one, Derivation.leibniz, derivative_C, derivative_X]
  rw [hd_lhs, hd_rhs] at hd
  have hmul : G * (10 * G ^ 9 * d⁄dX ℚ G) = G * (-C (100 : ℚ)) := congrArg (G * ·) hd
  have hG10' : G * (10 * G ^ 9 * d⁄dX ℚ G) = C (10 : ℚ) * G ^ 10 * d⁄dX ℚ G := by
    have h10 : (10 : PowerSeries ℚ) = C (10 : ℚ) := (map_ofNat C 10).symm
    rw [h10]; ring
  rw [hG10', hG10] at hmul
  have hdG : d⁄dX ℚ G = -C (10 : ℚ) * d⁄dX ℚ F := by
    simp [G, map_sub, derivative_C, Derivation.leibniz]
  rw [hdG] at hmul
  have h100 : C (10 : ℚ) * (1 - C (100 : ℚ) * X) * (-C (10 : ℚ) * d⁄dX ℚ F) =
      -C (100 : ℚ) * ((1 - C (100 : ℚ) * X) * d⁄dX ℚ F) := by
    have : C (10 : ℚ) * C (10 : ℚ) = C (100 : ℚ) := by rw [← map_mul]; norm_num
    linear_combination -((1 - C (100 : ℚ) * X) * d⁄dX ℚ F) * this
  rw [h100, mul_comm G (-C (100 : ℚ))] at hmul
  have hcancel : (-C (100 : ℚ)) * ((1 - C (100 : ℚ) * X) * d⁄dX ℚ F - G) = 0 := by
    linear_combination hmul
  ext n
  have hn := congrArg (coeff n) hcancel
  simp only [map_zero, neg_mul, map_neg, coeff_C_mul, neg_eq_zero] at hn
  have h0 : coeff n ((1 - C (100 : ℚ) * X) * d⁄dX ℚ F - G) = 0 := by
    rcases mul_eq_zero.mp hn with h100' | h
    · norm_num at h100'
    · exact h
  rw [map_sub, sub_eq_zero] at h0
  exact h0

private lemma coeffs_of_isPatalan10 {F : PowerSeries ℚ} (hF : IsPatalan10 F) :
    ∀ n : ℕ, coeff n F = a n := by
  have hode := ode_of_isPatalan10 hF
  intro n
  induction n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, hF.1, a]
  | succ n ih =>
    have hn := congrArg (coeff n) hode
    rw [coeff_dX_mul_sub, map_sub, coeff_C_mul] at hn
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, mul_zero, sub_zero,
        coeff_zero_C, coeff_zero_eq_constantCoeff, hF.1, mul_one] at hn
      have ha1 : a 1 = 1 := by simp [a]
      rw [ha1]; linarith
    | succ m =>
      have hC : coeff (m + 1) (C (11 : ℚ)) = 0 := coeff_succ_C
      rw [hC, zero_sub, ih] at hn
      have hrec := a_rec (m + 2) (by omega)
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub] at hrec
      have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hlin : ((m + 2 : ℕ) : ℚ) * (coeff (m + 2) F - a (m + 2)) = 0 := by
        push_cast at hn hrec ⊢
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hm2)

private lemma exists_isPatalan10 : IsPatalan10 (PowerSeries.mk a) := by
  set F0 : PowerSeries ℚ := PowerSeries.mk a
  have hconst : constantCoeff F0 = 1 := by simp [F0, a]
  refine ⟨hconst, ?_⟩
  have hode : (1 - C (100 : ℚ) * X) * d⁄dX ℚ F0 = C (11 : ℚ) - C (10 : ℚ) * F0 := by
    ext n
    rw [coeff_dX_mul_sub, map_sub, coeff_C_mul]
    simp only [F0, coeff_mk]
    cases n with
    | zero =>
      simp [a]; norm_num
    | succ m =>
      have hC : coeff (m + 1) (C (11 : ℚ)) = 0 := coeff_succ_C
      rw [hC, zero_sub]
      have hrec := a_rec (m + 2) (by omega)
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub] at hrec
      push_cast at hrec ⊢
      linarith
  set G0 : PowerSeries ℚ := C (11 : ℚ) - C (10 : ℚ) * F0
  set H : PowerSeries ℚ := G0 ^ 10
  have hH0 : coeff 0 H = 1 := by
    rw [coeff_zero_eq_constantCoeff]
    simp [H, G0, hconst]; norm_num
  have hH_ode : (1 - C (100 : ℚ) * X) * d⁄dX ℚ H = -C (100 : ℚ) * H := by
    have hdG0 : d⁄dX ℚ G0 = -C (10 : ℚ) * d⁄dX ℚ F0 := by
      simp [G0, map_sub, derivative_C, Derivation.leibniz]
    have hdH : d⁄dX ℚ H = C (10 : ℚ) * G0 ^ 9 * d⁄dX ℚ G0 := by
      have h10 : (10 : PowerSeries ℚ) = C (10 : ℚ) := (map_ofNat C 10).symm
      simp [H, derivative_pow, ← h10]; ring
    rw [hdH, hdG0]
    have h100 : C (10 : ℚ) * C (10 : ℚ) = C (100 : ℚ) := by rw [← map_mul]; norm_num
    calc (1 - C (100 : ℚ) * X) * (C (10 : ℚ) * G0 ^ 9 * (-C (10 : ℚ) * d⁄dX ℚ F0))
        = -(C (10 : ℚ) * C (10 : ℚ)) * G0 ^ 9 * ((1 - C (100 : ℚ) * X) * d⁄dX ℚ F0) := by ring
      _ = -C (100 : ℚ) * G0 ^ 9 * G0 := by rw [h100, hode]
      _ = -C (100 : ℚ) * H := by simp [H]; ring
  have hH1 : coeff 1 H = -100 := by
    have h0 := congrArg (coeff 0) hH_ode
    rw [coeff_dX_mul_sub, neg_mul, map_neg, coeff_C_mul, hH0] at h0
    norm_num at h0
    linarith
  have hH_ge2 : ∀ n : ℕ, 2 ≤ n → coeff n H = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero =>
      have h1 := congrArg (coeff 1) hH_ode
      rw [coeff_dX_mul_sub, neg_mul, map_neg, coeff_C_mul] at h1
      norm_num at h1
      linarith
    | succ k ih =>
      have hk := congrArg (coeff (k + 2)) hH_ode
      rw [coeff_dX_mul_sub, neg_mul, map_neg, coeff_C_mul, ih (by omega)] at hk
      simp only [mul_zero, sub_zero, neg_zero] at hk
      have hpos : ((k + 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hk).resolve_left hpos
  ext n
  cases n with
  | zero => simp [hH0]
  | succ m =>
    cases m with
    | zero => simp [hH1]
    | succ k =>
      rw [hH_ge2 (k + 2) (by omega), map_sub, coeff_one]
      simp

theorem main : type_of% @OMA.S_oeis_a025755_c2.main := by
  refine ⟨⟨PowerSeries.mk a, exists_isPatalan10, fun F hF => ?_⟩, fun F hF => ?_⟩
  · ext n
    rw [coeffs_of_isPatalan10 hF n, coeff_mk]
  · refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [coeffs_of_isPatalan10 hF n, coeffs_of_isPatalan10 hF (n - 1)]
      exact a_rec n hn
    · rw [coeffs_of_isPatalan10 hF n]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp [a]

end OMA.P_oeis_a025755_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a025755_c2.main :=
  OMA.P_oeis_a025755_c2.main

import OMAStatements.S_oeis_a279014_c2

namespace OEISA279014C2

open PowerSeries OMA.S_oeis_a279014_c2

noncomputable abbrev D := d⁄dX ℚ

lemma S_sq : S ^ 2 = 1 - 4 * X := by
  have u : HasSubst (-4 * X : ℚ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have u : HasSubst (-4 * X : ℚ⟦X⟧) := .of_constantCoeff_zero' (by simp)
  change MvPowerSeries.constantCoeff S = 1
  rw [S, PowerSeries.constantCoeff_subst u]
  have hX : MvPowerSeries.constantCoeff (X : ℚ⟦X⟧) = 0 := PowerSeries.constantCoeff_X
  simp only [PowerSeries.binomialSeries, coeff_mk, hX, mul_zero, neg_zero]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd; simp [zero_pow hd, hX]

lemma S_inv_coeff (n : ℕ) : coeff n S⁻¹ = (Nat.choose (2 * n) n : ℚ) := by
  have hS_ne : constantCoeff S ≠ 0 := by rw [S_const]; norm_num
  let G : ℚ⟦X⟧ := PowerSeries.mk (fun k => (Nat.choose (2 * k) k : ℚ))
  have hDG : (1 - 4 * X) * D G = 2 * G := by
    ext m
    simp only [sub_mul, one_mul, map_sub, coeff_derivative, coeff_mk, G]
    have h4 : coeff m (4 * X * D G) = if m = 0 then 0 else 4 * (m : ℚ) * (Nat.choose (2 * m) m : ℚ) := by
      have : (4 * X * D G : ℚ⟦X⟧) = C 4 * (X * D G) := by simp only [map_ofNat]; ring
      rw [this, coeff_C_mul]
      cases m with
      | zero => simp
      | succ k => simp [G, coeff_derivative]; ring
    rw [h4]
    cases m with
    | zero =>
      rw [show (2 * G : ℚ⟦X⟧) = C 2 * G by simp only [map_ofNat], coeff_C_mul, coeff_mk]
      norm_num
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hnat1 : Nat.choose (2 * k + 4) (k + 2) * (k + 2) =
          (2 * k + 4) * Nat.choose (2 * k + 3) (k + 1) := by
        have := Nat.add_one_mul_choose_eq (2 * k + 3) (k + 1)
        linarith
      have hnat2 : Nat.choose (2 * k + 3) (k + 1) * (k + 2) =
          (2 * k + 3) * Nat.choose (2 * k + 2) (k + 1) := by
        have hsym : Nat.choose (2 * k + 3) (k + 2) = Nat.choose (2 * k + 3) (k + 1) := by
          rw [← Nat.choose_symm (by omega : k + 2 ≤ 2 * k + 3)]; congr 1; omega
        have h2 := Nat.add_one_mul_choose_eq (2 * k + 2) (k + 1)
        rw [← hsym]; linarith
      have hq1 : (Nat.choose (2 * (k + 1 + 1)) (k + 1 + 1) : ℚ) * (k + 2 : ℚ) =
          (2 * k + 4 : ℚ) * (Nat.choose (2 * k + 3) (k + 1) : ℚ) := by
        have : 2 * (k + 1 + 1) = 2 * k + 4 := by omega
        rw [this]; exact_mod_cast hnat1
      have hq2 : (Nat.choose (2 * k + 3) (k + 1) : ℚ) * (k + 2 : ℚ) =
          (2 * k + 3 : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) := by
        have : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [this]; exact_mod_cast hnat2
      have hk2 : (k + 2 : ℚ) ≠ 0 := by positivity
      have hcomb : ((Nat.choose (2 * (k + 1 + 1)) (k + 1 + 1) : ℚ) * (k + 2 : ℚ)) * (k + 2 : ℚ) =
          (2 * (2 * k + 3) : ℚ) * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) * (k + 2 : ℚ) := by
        linear_combination (k + 2 : ℚ) * hq1 + (2 * k + 4 : ℚ) * hq2
      have hmain := mul_right_cancel₀ hk2 hcomb
      have hcoeff2 : coeff (k + 1) (2 * G) = 2 * (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) := by
        rw [show (2 * G : ℚ⟦X⟧) = C 2 * G by simp only [map_ofNat], coeff_C_mul, coeff_mk]
      rw [hcoeff2]
      push_cast at hmain ⊢
      linarith
  have hDS : S * D S = -2 := by
    have h1 := congrArg D S_sq
    simp [D, ← map_ofNat C] at h1
    simp only [map_ofNat] at h1
    have h2 : (2 : ℚ⟦X⟧) * (S * D S) = (2 : ℚ⟦X⟧) * (-2) := by linear_combination h1
    have h2ne : (2 : ℚ⟦X⟧) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; simp [← map_ofNat C] at this
    exact mul_left_cancel₀ h2ne h2
  have hDprod : D (S * G) = 0 := by
    have hmul : (S * (1 - 4 * X)) * D (S * G) = (S * (1 - 4 * X)) * 0 := by
      simp only [D, Derivation.leibniz, smul_eq_mul, mul_zero]
      calc S * (1 - 4 * X) * (S * d⁄dX ℚ G + G * d⁄dX ℚ S)
          = S ^ 2 * ((1 - 4 * X) * D G) + (1 - 4 * X) * (S * D S) * G := by ring
        _ = (1 - 4 * X) * (2 * G) + (1 - 4 * X) * (-2) * G := by rw [S_sq, hDG, hDS]
        _ = 0 := by ring
    have hne : (S * (1 - 4 * X) : ℚ⟦X⟧) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; simp [S_const] at this
    exact mul_left_cancel₀ hne hmul
  have hmul1 : S * G = 1 := by
    ext m
    cases m with
    | zero => simp [G, S_const]
    | succ k =>
      have h0 := congrArg (coeff k) hDprod
      rw [coeff_derivative, map_zero] at h0
      have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
      have hzero : coeff (k + 1) (S * G) = 0 := (mul_eq_zero.mp h0).resolve_right hk1
      simp [hzero]
  have heq : S⁻¹ = G := by
    calc S⁻¹ = S⁻¹ * 1 := (mul_one _).symm
      _ = S⁻¹ * (S * G) := by rw [hmul1]
      _ = (S⁻¹ * S) * G := by ring
      _ = G := by rw [PowerSeries.inv_mul_cancel _ hS_ne, one_mul]
  rw [heq, coeff_mk]

noncomputable def B (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk (fun n => if n = 0 ∨ n < k then 0 else (Nat.choose (2 * n - 1) (n - k) : ℚ))

noncomputable def T : ℚ⟦X⟧ := (1 - S) * (1 + S)⁻¹

lemma T_const : constantCoeff T = 0 := by
  simp [T, S_const]

lemma T_quad : X * (1 + T) ^ 2 = T := by
  have h1S : constantCoeff (1 + S) ≠ 0 := by simp [S_const]
  have h1T : (1 + T) * (1 + S) = 2 := by
    unfold T
    calc (1 + (1 - S) * (1 + S)⁻¹) * (1 + S)
        = (1 + S) + (1 - S) * ((1 + S)⁻¹ * (1 + S)) := by ring
      _ = (1 + S) + (1 - S) * 1 := by rw [PowerSeries.inv_mul_cancel _ h1S]
      _ = 2 := by ring
  have hmul : (X * (1 + T) ^ 2) * (1 + S) ^ 2 = T * (1 + S) ^ 2 := by
    calc (X * (1 + T) ^ 2) * (1 + S) ^ 2
        = X * ((1 + T) * (1 + S)) ^ 2 := by ring
      _ = X * 2 ^ 2 := by rw [h1T]
      _ = 1 - S ^ 2 := by rw [S_sq]; ring
      _ = (1 - S) * (1 + S) := by ring
      _ = (1 - S) * ((1 + S)⁻¹ * (1 + S)) * (1 + S) := by rw [PowerSeries.inv_mul_cancel _ h1S, mul_one]
      _ = T * (1 + S) ^ 2 := by unfold T; ring
  have hne : (1 + S) ^ 2 ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp [S_const] at this
  exact mul_right_cancel₀ hne hmul

lemma B_zero_eq : B 0 = (S⁻¹ - 1) * C (1 / 2) := by
  ext n
  rw [B, coeff_mk, coeff_mul_C, map_sub, S_inv_coeff]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, Nat.not_lt_zero, or_self, ↓reduceIte, Nat.sub_zero,
      coeff_one, sub_zero]
    have h2 : 2 * Nat.choose (2 * (m + 1) - 1) (m + 1) = Nat.choose (2 * (m + 1)) (m + 1) := by
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2' : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, h2', Nat.choose_succ_succ (2 * m + 1) m]
      have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
      rw [hsym]; ring
    have hq : (2 : ℚ) * (Nat.choose (2 * (m + 1) - 1) (m + 1) : ℚ) =
        (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) := by exact_mod_cast h2
    linarith

lemma B_one_eq : B 1 = B 0 := by
  ext n
  simp only [B, coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, Nat.not_lt_zero, or_self, ↓reduceIte,
      show ¬(m + 1 < 1) by omega, Nat.sub_zero, Nat.add_sub_cancel]
    congr 1
    rw [← Nat.choose_symm (by omega : m ≤ 2 * (m + 1) - 1)]
    congr 1; omega

lemma B_rec_one : X * (B 2 + 2 * B 1 + B 0) = B 1 - X := by
  ext n
  cases n with
  | zero => simp [B]
  | succ m =>
    simp only [PowerSeries.coeff_succ_X_mul, map_add, map_sub, coeff_X]
    have h2B : coeff m (2 * B 1) = 2 * coeff m (B 1) := by
      rw [show (2 * B 1 : ℚ⟦X⟧) = C 2 * B 1 by simp only [map_ofNat], coeff_C_mul]
    rw [h2B]
    simp only [B, coeff_mk]
    cases m with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, false_or, show ¬(j + 1 + 1 < 1) by omega,
        show ¬(j + 1 < 1) by omega, show ¬(j + 1 < 0) by omega, ↓reduceIte,
        show j + 1 + 1 ≠ 1 by omega, sub_zero]
      by_cases hj : j = 0
      · subst hj; norm_num
      · simp only [show ¬(j + 1 < 2) by omega, ↓reduceIte]
        have h2j : 2 * (j + 1 + 1) - 1 = (2 * (j + 1) - 1) + 2 := by omega
        rw [h2j]
        set r := j - 1
        have hr0 : j + 1 - 2 = r := by omega
        have hr1 : j + 1 - 1 = r + 1 := by omega
        have hr2 : j + 1 - 0 = r + 2 := by omega
        have hr3 : j + 1 + 1 - 1 = r + 2 := by omega
        rw [hr0, hr1, hr2, hr3]
        have hc1 := Nat.choose_succ_succ (2 * (j + 1) - 1 + 1) (r + 1)
        have hc2 := Nat.choose_succ_succ (2 * (j + 1) - 1) r
        have hc3 := Nat.choose_succ_succ (2 * (j + 1) - 1) (r + 1)
        have hnat : Nat.choose (2 * (j + 1) - 1 + 2) (r + 2) =
            Nat.choose (2 * (j + 1) - 1) r + 2 * Nat.choose (2 * (j + 1) - 1) (r + 1) +
            Nat.choose (2 * (j + 1) - 1) (r + 2) := by linarith
        exact_mod_cast hnat.symm

lemma B_rec (k : ℕ) (hk : 2 ≤ k) :
    X * (B (k + 1) + 2 * B k + B (k - 1)) = B k := by
  ext n
  cases n with
  | zero => simp [B]
  | succ m =>
    simp only [PowerSeries.coeff_succ_X_mul, map_add]
    have h2B : coeff m (2 * B k) = 2 * coeff m (B k) := by
      rw [show (2 * B k : ℚ⟦X⟧) = C 2 * B k by simp only [map_ofNat], coeff_C_mul]
    rw [h2B]
    simp only [B, coeff_mk]
    by_cases hmk : m + 1 < k
    · have h1 : m < k + 1 := by omega
      have h2 : m < k := by omega
      have h3 : m < k - 1 := by omega
      simp [hmk, h1, h2, h3]
    · have hm0 : m ≠ 0 := by omega
      simp only [Nat.succ_ne_zero, hm0, hmk, false_or, or_self, ↓reduceIte]
      have h2m : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
      rw [h2m]
      by_cases h1 : m < k
      · have h1' : m < k + 1 := by omega
        have h3 : ¬(m < k - 1) := by omega
        simp only [h1, h1', h3, ↓reduceIte, mul_zero, add_zero, zero_add]
        rw [show m - (k - 1) = 0 by omega, show m + 1 - k = 0 by omega]
        simp
      · by_cases h2 : m < k + 1
        · have h3 : ¬(m < k - 1) := by omega
          simp only [h1, h2, h3, ↓reduceIte, zero_add]
          rw [show m - k = 0 by omega, show m - (k - 1) = 1 by omega,
            show m + 1 - k = 1 by omega]
          have hc1 := Nat.choose_succ_succ (2 * m - 1 + 1) 0
          have hc2 := Nat.choose_succ_succ (2 * m - 1) 0
          simp only [Nat.choose_zero_right] at hc1 hc2 ⊢
          push_cast [hc1, hc2]; ring
        · have h3 : ¬(m < k - 1) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          set r := m - (k + 1)
          have hr1 : m - k = r + 1 := by omega
          have hr2 : m - (k - 1) = r + 2 := by omega
          have hr3 : m + 1 - k = r + 2 := by omega
          rw [hr1, hr2, hr3]
          have hc1 := Nat.choose_succ_succ (2 * m - 1 + 1) (r + 1)
          have hc2 := Nat.choose_succ_succ (2 * m - 1) r
          have hc3 := Nat.choose_succ_succ (2 * m - 1) (r + 1)
          have hnat : Nat.choose (2 * m - 1 + 2) (r + 2) =
              Nat.choose (2 * m - 1) r + 2 * Nat.choose (2 * m - 1) (r + 1) +
              Nat.choose (2 * m - 1) (r + 2) := by linarith
          exact_mod_cast hnat.symm

lemma B_pow (k : ℕ) : B (k + 1) = B 1 * T ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 =>
      rw [pow_one]
      have hrec := B_rec_one
      rw [B_one_eq] at hrec ⊢
      have hX : X * B 2 = (1 - 3 * X) * B 0 - X := by linear_combination hrec
      have hXT : X * (B 0 * T) = (1 - 3 * X) * B 0 - X := by
        have hSne : constantCoeff S ≠ 0 := by rw [S_const]; norm_num
        have h1Sne : constantCoeff (1 + S) ≠ 0 := by simp [S_const]
        have hB0S : B 0 * (2 * S) = 1 - S := by
          rw [B_zero_eq]
          calc (S⁻¹ - 1) * C (1 / 2) * (2 * S)
              = (S⁻¹ * S - S) * (C (1 / 2) * 2) := by ring
            _ = (1 - S) * 1 := by
                rw [PowerSeries.inv_mul_cancel _ hSne, show (C (1 / 2 : ℚ) : ℚ⟦X⟧) * 2 = 1 by
                  rw [← map_ofNat C 2, ← map_mul]; norm_num]
            _ = 1 - S := by ring
        have hTS : T * (1 + S) = 1 - S := by
          unfold T; rw [mul_assoc, PowerSeries.inv_mul_cancel _ h1Sne, mul_one]
        have hmul : (X * (B 0 * T)) * (2 * S * (1 + S)) =
            ((1 - 3 * X) * B 0 - X) * (2 * S * (1 + S)) := by
          calc (X * (B 0 * T)) * (2 * S * (1 + S))
              = X * (B 0 * (2 * S)) * (T * (1 + S)) := by ring
            _ = X * (1 - S) * (1 - S) := by rw [hB0S, hTS]
            _ = ((1 - 3 * X) * (1 - S) - 2 * X * S) * (1 + S) := by
                have := S_sq; linear_combination this
            _ = ((1 - 3 * X) * (B 0 * (2 * S)) - 2 * X * S) * (1 + S) := by rw [hB0S]
            _ = ((1 - 3 * X) * B 0 - X) * (2 * S * (1 + S)) := by ring
        have hne : (2 * S * (1 + S) : ℚ⟦X⟧) ≠ 0 := by
          intro h; have := congrArg constantCoeff h; simp [S_const, ← map_ofNat C] at this
        exact mul_right_cancel₀ hne hmul
      exact mul_left_cancel₀ X_ne_zero (hX.trans hXT.symm)
    | m + 2 =>
      have hrec := B_rec (m + 2) (by omega)
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      simp only [show m + 2 - 1 = m + 1 by omega] at hrec
      rw [h1, h0] at hrec
      have hX : X * B (m + 3) = X * (B 1 * T ^ (m + 2)) := by
        have hT := T_quad
        linear_combination hrec - B 1 * T ^ m * hT
      exact mul_left_cancel₀ X_ne_zero hX

lemma fib_tele (N : ℕ) :
    (1 - T - T ^ 2) *
      (∑ k ∈ Finset.range (N + 1), C (Nat.fib (k + 2) : ℚ) * (B 1 * T ^ k)) =
    (1 + T) * B 1 - C (Nat.fib (N + 3) : ℚ) * (B 1 * T ^ (N + 1)) -
      C (Nat.fib (N + 2) : ℚ) * (B 1 * T ^ (N + 2)) := by
  induction N with
  | zero =>
    simp [Nat.fib, map_ofNat]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hfib : (Nat.fib (m + 4) : ℚ) = (Nat.fib (m + 2) : ℚ) + (Nat.fib (m + 3) : ℚ) := by
      exact_mod_cast Nat.fib_add_two
    rw [hfib, map_add]
    ring

lemma mk_a_gf :
    PowerSeries.mk (fun n => (a n : ℚ)) * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) =
      1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3 + (1 - 4 * X + X ^ 2) * S := by
  set F : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ))
  have hFT : (1 - T - T ^ 2) * (F - 1 - B 0) = (1 + T) * B 1 := by
    ext N
    have hTpow : ∀ k, N < k → coeff N (B 1 * T ^ k) = 0 := by
      have h0 : ∀ k j, j < k → coeff j (T ^ k) = 0 := by
        intro k
        induction k with
        | zero => intro j hj; omega
        | succ k ih =>
          intro j hj
          rw [pow_succ', PowerSeries.coeff_mul]
          apply Finset.sum_eq_zero
          rintro ⟨u, v⟩ huv
          simp only [Finset.HasAntidiagonal.mem_antidiagonal] at huv
          cases u with
          | zero => simp [T_const]
          | succ u' => rw [ih v (by omega), mul_zero]
      intro k hk
      rw [PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨u, v⟩ huv
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at huv
      rw [h0 k v (by omega), mul_zero]
    have hmul_eq : ∀ P : ℚ⟦X⟧,
        coeff N (P * (F - 1 - B 0)) =
        coeff N (P * ∑ k ∈ Finset.range (N + 1), C (Nat.fib (k + 2) : ℚ) * (B 1 * T ^ k)) := by
      intro P
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      congr 1
      have hle : p.2 ≤ N := by omega
      cases h2 : p.2 with
      | zero => simp [F, a, B]
      | succ m =>
        have hB0 : coeff (m + 1) (B 0) = (Nat.choose (2 * (m + 1) - 1) (m + 1) : ℚ) := by
          simp [B]
        simp only [map_sub, F, coeff_mk, coeff_one, show m + 1 ≠ 0 by omega, ↓reduceIte,
          sub_zero, hB0, map_sum, coeff_C_mul]
        rw [a, if_neg (by omega : m + 1 ≠ 0), Finset.sum_range_succ']
        simp only [zero_add, Nat.fib_one, one_mul, Nat.sub_zero, Nat.cast_add, add_sub_cancel_right]
        rw [Nat.cast_sum]
        have hsub : Finset.range (m + 1) ⊆ Finset.range (N + 1) :=
          Finset.range_mono (by omega)
        have hsub_eq : ∑ k ∈ Finset.range (m + 1),
            (Nat.fib (k + 2) : ℚ) * coeff (m + 1) (B 1 * T ^ k) =
            ∑ k ∈ Finset.range (N + 1),
            (Nat.fib (k + 2) : ℚ) * coeff (m + 1) (B 1 * T ^ k) := by
          apply Finset.sum_subset hsub
          intro k _ hk
          rw [Finset.mem_range] at hk
          rw [← B_pow k, B, coeff_mk]
          simp only [show m + 1 = 0 ∨ m + 1 < k + 1 by omega, ↓reduceIte, mul_zero]
        refine (Finset.sum_congr rfl fun k hk => ?_).trans hsub_eq
        rw [Finset.mem_range] at hk
        rw [← B_pow k, B, coeff_mk]
        simp only [show ¬(m + 1 = 0 ∨ m + 1 < k + 1) by omega, ↓reduceIte, Nat.cast_mul]
    rw [hmul_eq (1 - T - T ^ 2), fib_tele N]
    simp only [map_sub, coeff_C_mul, hTpow (N + 1) (by omega), hTpow (N + 2) (by omega),
      mul_zero, sub_zero]
  have hSne : constantCoeff S ≠ 0 := by rw [S_const]; norm_num
  have h1Sne : constantCoeff (1 + S) ≠ 0 := by simp [S_const]
  have hB0S : B 0 * (2 * S) = 1 - S := by
    rw [B_zero_eq]
    calc (S⁻¹ - 1) * C (1 / 2) * (2 * S)
        = (S⁻¹ * S - S) * (C (1 / 2) * 2) := by ring
      _ = (1 - S) * 1 := by
          rw [PowerSeries.inv_mul_cancel _ hSne, show (C (1 / 2 : ℚ) : ℚ⟦X⟧) * 2 = 1 by
            rw [← map_ofNat C 2, ← map_mul]; norm_num]
      _ = 1 - S := by ring
  have hTS : T * (1 + S) = 1 - S := by
    unfold T; rw [mul_assoc, PowerSeries.inv_mul_cancel _ h1Sne, mul_one]
  have hmul := congrArg (fun p => p * (2 * S * (1 + S) ^ 2)) hFT
  rw [B_one_eq] at hmul
  have hlhs : (1 - T - T ^ 2) * (F - 1 - B 0) * (2 * S * (1 + S) ^ 2) =
      ((1 + S) ^ 2 - (1 - S) * (1 + S) - (1 - S) ^ 2) * (F * (2 * S) - 2 * S - (1 - S)) := by
    calc (1 - T - T ^ 2) * (F - 1 - B 0) * (2 * S * (1 + S) ^ 2)
        = ((1 + S) ^ 2 - (T * (1 + S)) * (1 + S) - (T * (1 + S)) ^ 2) *
          (F * (2 * S) - 2 * S - B 0 * (2 * S)) := by ring
      _ = ((1 + S) ^ 2 - (1 - S) * (1 + S) - (1 - S) ^ 2) *
          (F * (2 * S) - 2 * S - (1 - S)) := by rw [hTS, hB0S]
  have hrhs : (1 + T) * B 0 * (2 * S * (1 + S) ^ 2) =
      ((1 + S) + (1 - S)) * (1 - S) * (1 + S) := by
    calc (1 + T) * B 0 * (2 * S * (1 + S) ^ 2)
        = ((1 + S) + T * (1 + S)) * (B 0 * (2 * S)) * (1 + S) := by ring
      _ = ((1 + S) + (1 - S)) * (1 - S) * (1 + S) := by rw [hTS, hB0S]
  rw [hlhs, hrhs] at hmul
  have hclean : (4 * S - 4 * X) * (2 * S * F - 1 - S) = 2 * (1 - S ^ 2) := by
    have := S_sq; linear_combination hmul - (2 * S * F - 1 - S) * this
  have h1 : (2 * (1 - 4 * X) - 2 * X * S) * F = 1 - 3 * X + (1 - X) * S := by
    have h4 : (8 * (1 - 4 * X) - 8 * X * S) * F = 4 - 12 * X + (4 - 4 * X) * S := by
      have := S_sq; linear_combination hclean + (2 - 8 * F) * this
    have h4' : (C (4 : ℚ)) * ((2 * (1 - 4 * X) - 2 * X * S) * F) =
        (C (4 : ℚ)) * (1 - 3 * X + (1 - X) * S) := by
      simp only [map_ofNat]; linear_combination h4
    have h4ne : (C (4 : ℚ) : ℚ⟦X⟧) ≠ 0 := by
      intro h; have := congrArg constantCoeff h; simp at this
    exact mul_left_cancel₀ h4ne h4'
  have hrat : (2 * (1 - 4 * X) - 2 * X * S) * (1 - 4 * X + X * S) =
      2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3 := by
    have := S_sq; linear_combination -2 * X ^ 2 * this
  have hnum : (1 - 3 * X + (1 - X) * S) * (1 - 4 * X + X * S) =
      1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3 + (1 - 4 * X + X ^ 2) * S := by
    have := S_sq; linear_combination (X - X ^ 2) * this
  calc F * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3)
      = ((2 * (1 - 4 * X) - 2 * X * S) * F) * (1 - 4 * X + X * S) := by rw [← hrat]; ring
    _ = (1 - 3 * X + (1 - X) * S) * (1 - 4 * X + X * S) := by rw [h1]
    _ = 1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3 + (1 - 4 * X + X ^ 2) * S := hnum

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

end OEISA279014C2

theorem OMA.solution : type_of% @OMA.S_oeis_a279014_c2.main := by
  open PowerSeries in
  refine ⟨OEISA279014C2.mk_a_gf, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun m => (OMA.S_oeis_a279014_c2.a m : ℚ))
  have q :
      C 12 * OEISA279014C2.D (OEISA279014C2.D A) * X
        + C 12 * OEISA279014C2.D (OEISA279014C2.D A) * X ^ 2
        - C 684 * OEISA279014C2.D (OEISA279014C2.D A) * X ^ 3
        + C 1668 * OEISA279014C2.D (OEISA279014C2.D A) * X ^ 4
        + C 432 * OEISA279014C2.D (OEISA279014C2.D A) * X ^ 5
        - C 236 * OEISA279014C2.D A + C 1484 * OEISA279014C2.D A * X
        - C 2540 * OEISA279014C2.D A * X ^ 2 + C 1396 * OEISA279014C2.D A * X ^ 3
        + C 1432 * OEISA279014C2.D A * X ^ 4 + C 472 * A
        - C 328 * A * X - C 1624 * A * X ^ 2 + C 392 * A * X ^ 3 =
      -C 636 * X ^ 2 + C 196 * X ^ 3 := by
    refine mul_left_cancel₀ (a := (1 - 12 * X + 49 * X ^ 2 - 72 * X ^ 3 + 16 * X ^ 4 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := OEISA279014C2.ode OMA.S_oeis_a279014_c2.S (1 - 4 * X + X ^ 2)
      (A * (2 - 16 * X + 30 * X ^ 2 + 8 * X ^ 3) - (1 - 6 * X + 7 * X ^ 2 + 4 * X ^ 3))
      (by linear_combination OEISA279014C2.mk_a_gf)
    have h2 := congrArg OEISA279014C2.D h
    simp [OEISA279014C2.S_sq, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2 ⊢
    linear_combination (3 * X + 15 * X ^ 2 - 108 * X ^ 3) * h2 + (-59 + 189 * X + 344 * X ^ 2) * h
  have c := congrArg (coeff (k + 4)) q
  rcases k with _ | k <;>
    simp [A, OEISA279014C2.D, coeff_mul_X_pow', coeff_derivative] at c ⊢ <;>
    linear_combination 1 / 4 * c

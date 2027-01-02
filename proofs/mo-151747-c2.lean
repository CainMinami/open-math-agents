import OMAStatements.S_mo_151747_c2
import Mathlib

namespace OMA.P_mo_151747_c2

open OMA.S_mo_151747_c2 PowerSeries Filter
open scoped BigOperators Topology

/-! ### Part 1: Basic properties of `gaussCoeff` and `HasSubst (X * (1 - X))` -/

private lemma hasSubst_t : PowerSeries.HasSubst (X * (1 - X) : PowerSeries ℂ) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by change PowerSeries.constantCoeff (X * (1 - X) : PowerSeries ℂ) = 0; simp)

private lemma gaussCoeff_zero (a b c : ℂ) : gaussCoeff a b c 0 = 1 := rfl

private lemma gaussCoeff_succ (a b c : ℂ) (n : ℕ) :
    gaussCoeff a b c (n + 1) =
      (a + n) * (b + n) * gaussCoeff a b c n / ((c + n) * (n + 1 : ℂ)) := rfl

private lemma gaussCoeff_rec (a b c : ℂ) (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    (c + n) * (n + 1 : ℂ) * gaussCoeff a b c (n + 1) =
      (a + n) * (b + n) * gaussCoeff a b c n := by
  rw [gaussCoeff_succ]
  have h1 : c + (n : ℂ) ≠ 0 := hc n
  have h2 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  field_simp

private lemma gaussCoeff_eq_zero_of_eq_zero {a b c : ℂ} {m : ℕ}
    (hm : gaussCoeff a b c m = 0) : ∀ n ≥ m, gaussCoeff a b c n = 0 := by
  intro n hnm
  induction n, hnm using Nat.le_induction with
  | base => exact hm
  | succ k _ ih => rw [gaussCoeff_succ, ih, mul_zero, zero_div]

private lemma gaussCoeff_one (a b c : ℂ) : gaussCoeff a b c 1 = a * b / c := by
  simp [gaussCoeff]

private lemma gaussCoeff_two (a b c : ℂ) :
    gaussCoeff a b c 2 = (a + 1) * (b + 1) * (a * b / c) / ((c + 1) * 2) := by
  rw [gaussCoeff_succ, gaussCoeff_one]
  norm_num

private lemma gaussCoeff_eq_zero_iff_zero_factor {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (n : ℕ) (hn : gaussCoeff a b c n ≠ 0) :
    gaussCoeff a b c (n + 1) = 0 ↔ (a + n) * (b + n) = 0 := by
  rw [gaussCoeff_succ, div_eq_zero_iff]
  have hne : (c + n) * (n + 1 : ℂ) ≠ 0 := mul_ne_zero (hc n) (Nat.cast_add_one_ne_zero n)
  simp [hne, hn]

/-! ### Part 2: Reverse direction (`←`) -/

private lemma gauss_eq_poly_of_vanish_one {a b c : ℂ} (h1 : gaussCoeff a b c 1 = 0) :
    gauss a b c = 1 := by
  ext n
  cases n with
  | zero => simp [gauss, gaussCoeff]
  | succ m =>
    simp [gauss, PowerSeries.coeff_one, gaussCoeff_eq_zero_of_eq_zero h1 (m + 1) (by omega)]

private lemma gauss_eq_poly_of_vanish_two {a b c : ℂ} (h2 : gaussCoeff a b c 2 = 0) :
    gauss a b c = 1 + C (gaussCoeff a b c 1) * X := by
  ext n
  match n with
  | 0 => simp [gauss, gaussCoeff]
  | 1 => simp [gauss]
  | n + 2 =>
    have h0 : gaussCoeff a b c (n + 2) = 0 := gaussCoeff_eq_zero_of_eq_zero h2 (n + 2) (by omega)
    simp [gauss, h0, PowerSeries.coeff_one]

private lemma gauss_eq_poly_of_vanish_three {a b c : ℂ} (h3 : gaussCoeff a b c 3 = 0) :
    gauss a b c = 1 + C (gaussCoeff a b c 1) * X + C (gaussCoeff a b c 2) * X ^ 2 := by
  ext n
  match n with
  | 0 => simp [gauss, gaussCoeff]
  | 1 => simp [gauss, PowerSeries.coeff_X_pow]
  | 2 => simp [gauss, PowerSeries.coeff_X_pow]
  | n + 3 =>
    have h0 : gaussCoeff a b c (n + 3) = 0 := gaussCoeff_eq_zero_of_eq_zero h3 (n + 3) (by omega)
    simp [gauss, h0, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]

private lemma subst_t_one : (1 : PowerSeries ℂ).subst (X * (1 - X) : PowerSeries ℂ) = 1 := by
  simpa using PowerSeries.subst_C (a := (X * (1 - X) : PowerSeries ℂ)) (1 : ℂ)

private lemma subst_t_poly1 (g1 : ℂ) :
    (1 + C g1 * X : PowerSeries ℂ).subst (X * (1 - X)) =
      1 + C g1 * X - C g1 * X ^ 2 := by
  rw [PowerSeries.subst_add hasSubst_t, PowerSeries.subst_mul hasSubst_t,
      subst_t_one, PowerSeries.subst_C, PowerSeries.subst_X hasSubst_t]
  change 1 + C g1 * (X * (1 - X)) = _
  ring

private lemma subst_t_poly2 (g1 g2 : ℂ) :
    (1 + C g1 * X + C g2 * X ^ 2 : PowerSeries ℂ).subst (X * (1 - X)) =
      1 + C g1 * X + C (g2 - g1) * X ^ 2 + C (-2 * g2) * X ^ 3 + C g2 * X ^ 4 := by
  rw [PowerSeries.subst_add hasSubst_t, PowerSeries.subst_add hasSubst_t,
      PowerSeries.subst_mul hasSubst_t, PowerSeries.subst_mul hasSubst_t,
      subst_t_one, PowerSeries.subst_C, PowerSeries.subst_C,
      PowerSeries.subst_X hasSubst_t, PowerSeries.subst_pow hasSubst_t,
      PowerSeries.subst_X hasSubst_t]
  change 1 + C g1 * (X * (1 - X)) + C g2 * (X * (1 - X)) ^ 2 = _
  simp only [map_sub, map_mul, map_neg, map_ofNat]
  ring

private lemma reverse_dir {a b c a' b' c' : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc' : ∀ n : ℕ, c' + n ≠ 0)
    (h : (a * b = 0 ∧ a' * b' = 0) ∨
      (2 * c = a + b + 1 ∧ a * b * c' = a' * b' * c ∧
        (((a + 2) * (b + 2) = 0 ∧ (a' + 1) * (b' + 1) = 0) ∨
         ((a + 4) * (b + 4) = 0 ∧ (a' + 2) * (b' + 2) = 0 ∧
          (a + 2) * (b + 2) * (c' + 1) = (a' + 1) * (b' + 1) * (c + 1))))) :
    gauss a b c = (gauss a' b' c').subst (X * (1 - X) : PowerSeries ℂ) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc0' : c' ≠ 0 := by simpa using hc' 0
  have hc1 : c + 1 ≠ 0 := by simpa using hc 1
  have hc1' : c' + 1 ≠ 0 := by simpa using hc' 1
  have hc2 : c + 2 ≠ 0 := by simpa using hc 2
  have hc3 : c + 3 ≠ 0 := by simpa using hc 3
  rcases h with ⟨hab, hab'⟩ | ⟨h2c, h1eq, hcase⟩
  · have hg1 : gaussCoeff a b c 1 = 0 := by rw [gaussCoeff_one, hab, zero_div]
    have hg1' : gaussCoeff a' b' c' 1 = 0 := by rw [gaussCoeff_one, hab', zero_div]
    rw [gauss_eq_poly_of_vanish_one hg1, gauss_eq_poly_of_vanish_one hg1', subst_t_one]
  · have hg1_eq : gaussCoeff a b c 1 = gaussCoeff a' b' c' 1 := by
      rw [gaussCoeff_one, gaussCoeff_one]
      field_simp
      linear_combination h1eq
    rcases hcase with ⟨hab2, hab1'⟩ | ⟨hab4, hab2', h2eq⟩
    · have hg2' : gaussCoeff a' b' c' 2 = 0 := by
        rw [gaussCoeff_succ, Nat.cast_one, hab1', zero_mul, zero_div]
      have hg3 : gaussCoeff a b c 3 = 0 := by
        rw [gaussCoeff_succ, Nat.cast_ofNat, hab2, zero_mul, zero_div]
      rw [gauss_eq_poly_of_vanish_two hg2', subst_t_poly1]
      have hg2 : gaussCoeff a b c 2 = -gaussCoeff a' b' c' 1 := by
        rw [← hg1_eq, gaussCoeff_two, gaussCoeff_one]
        have hrel : (a + 1) * (b + 1) = -((c + 1) * 2) := by
          rcases mul_eq_zero.mp hab2 with ha | hb
          · have ha' : a = -2 := by linear_combination ha
            rw [ha'] at h2c ⊢; linear_combination h2c
          · have hb' : b = -2 := by linear_combination hb
            rw [hb'] at h2c ⊢; linear_combination h2c
        rw [hrel]
        field_simp
      ext n
      match n with
      | 0 => simp [gauss, gaussCoeff]
      | 1 => simp [gauss, hg1_eq]
      | 2 => simp [gauss, hg2, PowerSeries.coeff_X_pow]
      | n + 3 =>
        have h0 : gaussCoeff a b c (n + 3) = 0 :=
          gaussCoeff_eq_zero_of_eq_zero hg3 (n + 3) (by omega)
        simp [gauss, h0, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    · have hg3' : gaussCoeff a' b' c' 3 = 0 := by
        rw [gaussCoeff_succ, Nat.cast_ofNat, hab2', zero_mul, zero_div]
      have hg5 : gaussCoeff a b c 5 = 0 := by
        rw [gaussCoeff_succ, Nat.cast_ofNat, hab4, zero_mul, zero_div]
      rw [gauss_eq_poly_of_vanish_three hg3', subst_t_poly2]
      have h2' : gaussCoeff a' b' c' 2 =
          (a + 2) * (b + 2) * (a * b / c) / ((c + 1) * 2) := by
        rw [gaussCoeff_two]
        field_simp
        have hcalc : (a' + 1) * (b' + 1) * (a' * b') * (c * (c + 1)) =
            (a + 2) * (b + 2) * (a * b) * (c' * (c' + 1)) := by
          calc (a' + 1) * (b' + 1) * (a' * b') * (c * (c + 1))
              = ((a' + 1) * (b' + 1) * (c + 1)) * (a' * b' * c) := by ring
            _ = ((a + 2) * (b + 2) * (c' + 1)) * (a * b * c') := by rw [← h2eq, ← h1eq]
            _ = (a + 2) * (b + 2) * (a * b) * (c' * (c' + 1)) := by ring
        linear_combination hcalc
      have hg2 : gaussCoeff a b c 2 = gaussCoeff a' b' c' 2 - gaussCoeff a' b' c' 1 := by
        rw [gaussCoeff_two, h2', ← hg1_eq, gaussCoeff_one]
        field_simp
        linear_combination (a * b) * h2c
      have hg3 : gaussCoeff a b c 3 = -2 * gaussCoeff a' b' c' 2 := by
        rw [gaussCoeff_succ, gaussCoeff_two, h2']
        push_cast
        field_simp
        rcases mul_eq_zero.mp hab4 with ha | hb
        · have ha' : a = -4 := by linear_combination ha
          rw [ha'] at h2c ⊢
          have hc'2 : c = (b - 3) / 2 := by linear_combination h2c / 2
          rw [hc'2]; ring
        · have hb' : b = -4 := by linear_combination hb
          rw [hb'] at h2c ⊢
          have hc'2 : c = (a - 3) / 2 := by linear_combination h2c / 2
          rw [hc'2]; ring
      have hg4 : gaussCoeff a b c 4 = gaussCoeff a' b' c' 2 := by
        rw [gaussCoeff_succ, hg3]
        have hrel : (a + 3) * (b + 3) = -2 * (c + 3) := by
          rcases mul_eq_zero.mp hab4 with ha | hb
          · have ha' : a = -4 := by linear_combination ha
            rw [ha'] at h2c ⊢; linear_combination h2c
          · have hb' : b = -4 := by linear_combination hb
            rw [hb'] at h2c ⊢; linear_combination h2c
        push_cast
        rw [hrel]
        field_simp
        ring
      ext n
      match n with
      | 0 => simp [gauss, gaussCoeff]
      | 1 =>
        simp only [gauss, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, hg1_eq]
        norm_num
      | 2 =>
        simp only [gauss, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, hg2]
        norm_num
      | 3 =>
        simp only [gauss, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, hg3]
        norm_num
      | 4 =>
        simp only [gauss, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, hg4]
        norm_num
      | n + 5 =>
        have h0 : gaussCoeff a b c (n + 5) = 0 :=
          gaussCoeff_eq_zero_of_eq_zero hg5 (n + 5) (by omega)
        simp only [gauss, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, h0]
        simp [show n + 5 ≠ 1 by omega, show n + 5 ≠ 2 by omega,
          show n + 5 ≠ 3 by omega, show n + 5 ≠ 4 by omega]

/-! ### Part 3: Analyticity and ODE of `F(x) = ∑' n, gaussCoeff a b c n * x^n` on `(-1, 1)` -/

private lemma gaussCoeff_bound (a b c : ℂ) (hc : ∀ n : ℕ, c + n ≠ 0) :
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖gaussCoeff a b c n‖ ≤ C * r ^ n := by
  intro r hr
  have hrpos : 0 < r := by linarith
  -- Ratio ‖(a+n)(b+n)/((c+n)(n+1))‖ → 1 < r as n → ∞
  have hlim : Tendsto (fun n : ℕ => ‖(a + n) * (b + n) / ((c + n) * (n + 1 : ℂ))‖) atTop (𝓝 1) := by
    have hA : Tendsto (fun n : ℕ => (a + n) / (n + 1 : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => a / ((n : ℂ) + 1) + ((n : ℂ) / ((n : ℂ) + 1))) atTop (𝓝 (0 + 1)) := by
        refine Tendsto.add ?_ ?_
        · have hnorm : Tendsto (fun n : ℕ => ‖a‖ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            have := (tendsto_const_div_atTop_nhds_zero_nat ‖a‖).comp (tendsto_add_atTop_nat 1)
            simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine hnorm.congr fun n => ?_
          rw [norm_div, show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
              Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
        · have h1' : Tendsto (fun n : ℕ => (1 : ℂ) - 1 / ((n : ℂ) + 1)) atTop (𝓝 (1 - 0)) := by
            refine tendsto_const_nhds.sub ?_
            rw [tendsto_zero_iff_norm_tendsto_zero]
            have h1'' : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
              have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
              simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using this
            refine h1''.congr fun n => ?_
            rw [norm_div, norm_one, show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
                Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
          rw [sub_zero] at h1'
          refine h1'.congr fun n => ?_
          have hne : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
          field_simp; ring
      rw [zero_add] at h1
      refine h1.congr fun n => ?_
      rw [add_div]
    have hB : Tendsto (fun n : ℕ => (b + n) / (c + n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℂ) + (b - c) / (c + n)) atTop (𝓝 (1 + 0)) := by
        refine tendsto_const_nhds.add ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hgt : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ ‖c + (n : ℂ)‖ := by
          filter_upwards [eventually_ge_atTop (Nat.ceil (2 * ‖c‖) + 1)] with n hn
          have h1 : 2 * ‖c‖ ≤ (n : ℝ) := by
            have := Nat.le_ceil (2 * ‖c‖)
            have : (Nat.ceil (2 * ‖c‖) : ℝ) ≤ n := by exact_mod_cast (by omega : Nat.ceil (2 * ‖c‖) ≤ n)
            linarith
          have h2 : (n : ℝ) - ‖c‖ ≤ ‖c + (n : ℂ)‖ := by
            have := norm_sub_norm_le (n : ℂ) (-c)
            simp only [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at this
            rwa [add_comm (n : ℂ) c] at this
          linarith
        have hdom : Tendsto (fun n : ℕ => ‖b - c‖ / ((n : ℝ) / 2)) atTop (𝓝 0) := by
          have := tendsto_const_div_atTop_nhds_zero_nat (2 * ‖b - c‖)
          refine this.congr fun n => ?_
          ring
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [hgt, eventually_gt_atTop 0] with n hn hn0
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hn
      rw [add_zero] at h1
      refine h1.congr fun n => ?_
      have hne : c + n ≠ 0 := hc n
      field_simp; ring
    have hprod := (hA.mul hB).norm
    rw [mul_one, norm_one] at hprod
    refine hprod.congr fun n => ?_
    congr 1
    rw [div_mul_div_comm]
    congr 1; ring
  have hev : ∀ᶠ n : ℕ in atTop, ‖(a + n) * (b + n) / ((c + n) * (n + 1 : ℂ))‖ ≤ r :=
    hlim.eventually (ge_mem_nhds hr)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k => ‖gaussCoeff a b c k‖ / r ^ k)
  refine ⟨max M 0, le_max_right _ _, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : ‖gaussCoeff a b c n‖ / r ^ n ≤ M := Finset.le_sup' (f := fun k => ‖gaussCoeff a b c k‖ / r ^ k) hmem
    have hle' : ‖gaussCoeff a b c n‖ / r ^ n ≤ max M 0 := le_trans hle (le_max_left _ _)
    exact (div_le_iff₀ (pow_pos hrpos n)).mp hle'
  · push Not at hn
    have hleN : N ≤ n := le_of_lt hn
    clear hn
    induction n, hleN using Nat.le_induction with
    | base =>
      have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
      have hle : ‖gaussCoeff a b c N‖ / r ^ N ≤ max M 0 :=
        le_trans (Finset.le_sup' (f := fun k => ‖gaussCoeff a b c k‖ / r ^ k) hmem) (le_max_left _ _)
      exact (div_le_iff₀ (pow_pos hrpos N)).mp hle
    | succ k hk ih =>
      rw [gaussCoeff_succ, show (a + k) * (b + k) * gaussCoeff a b c k / ((c + k) * (k + 1 : ℂ)) =
          ((a + k) * (b + k) / ((c + k) * (k + 1 : ℂ))) * gaussCoeff a b c k by ring,
          norm_mul, pow_succ]
      calc ‖(a + k) * (b + k) / ((c + k) * (k + 1 : ℂ))‖ * ‖gaussCoeff a b c k‖
          ≤ r * (max M 0 * r ^ k) :=
            mul_le_mul (hN k hk) ih (norm_nonneg _) (le_of_lt hrpos)
        _ = max M 0 * (r ^ k * r) := by ring

private noncomputable def evalSeries (g : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, g n * (x : ℂ) ^ n

private noncomputable def fmSeries (g : ℕ → ℂ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (g n)

private lemma fmSeries_apply (g : ℕ → ℂ) (n : ℕ) (x : ℝ) :
    fmSeries g n (fun _ => x) = g n * (x : ℂ) ^ n := by
  simp only [fmSeries, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Complex.real_smul, Complex.ofReal_pow, mul_comm]

private lemma fmSeries_norm (g : ℕ → ℂ) (n : ℕ) : ‖fmSeries g n‖ = ‖g n‖ := by
  simp [fmSeries, ContinuousMultilinearMap.norm_mkPiRing]

private lemma fmSeries_radius_ge_one {g : ℕ → ℂ}
    (hbd : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖g n‖ ≤ C * r ^ n) :
    (1 : ENNReal) ≤ (fmSeries g).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  lift r to NNReal using ne_top_of_lt hr
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
  set q : ℝ := ((r : ℝ) + 1) / 2 with hq_def
  have hq0 : 0 < q := by linarith [hq_def]
  have hq1 : q < 1 := by linarith [hq_def]
  have hrq : (r : ℝ) ≤ q := by linarith [hq_def]
  have hρ : 1 < q⁻¹ := one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩
  obtain ⟨C, hC0, hC⟩ := hbd q⁻¹ hρ
  refine FormalMultilinearSeries.le_radius_of_bound (fmSeries g) C fun n => ?_
  rw [fmSeries_norm]
  calc ‖g n‖ * (r : ℝ) ^ n
      ≤ (C * (q⁻¹) ^ n) * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hr0 n)
    _ = C * ((r : ℝ) / q) ^ n := by rw [mul_assoc, ← mul_pow, inv_mul_eq_div]
    _ ≤ C * 1 ^ n := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hr0 (le_of_lt hq0)) ?_ n) hC0
        exact (div_le_one hq0).mpr hrq
    _ = C := by simp

private lemma evalSeries_hasFPowerSeriesOnBall {g : ℕ → ℂ}
    (hbd : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖g n‖ ≤ C * r ^ n) :
    HasFPowerSeriesOnBall (evalSeries g) (fmSeries g) 0 1 := by
  have hrad : (1 : ENNReal) ≤ (fmSeries g).radius := fmSeries_radius_ge_one hbd
  have h0 : HasFPowerSeriesOnBall (fmSeries g).sum (fmSeries g) 0 (fmSeries g).radius :=
    (fmSeries g).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)
  have hmono : HasFPowerSeriesOnBall (fmSeries g).sum (fmSeries g) 0 1 :=
    h0.mono zero_lt_one hrad
  refine hmono.congr ?_
  intro x _
  simp only [evalSeries, FormalMultilinearSeries.sum, fmSeries_apply]

private lemma evalSeries_analyticOnNhd {g : ℕ → ℂ}
    (hbd : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖g n‖ ≤ C * r ^ n) :
    AnalyticOnNhd ℝ (evalSeries g) (Metric.ball 0 1) := by
  intro x hx
  have hball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
    simpa [Metric.mem_ball, Real.dist_eq] using hx
  exact (evalSeries_hasFPowerSeriesOnBall hbd).analyticAt_of_mem hball

private lemma bound_shift {g : ℕ → ℂ}
    (hbd : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖g n‖ ≤ C * r ^ n) :
    ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖((n + 1 : ℂ) * g (n + 1))‖ ≤ C * r ^ n := by
  intro r hr
  let s : ℝ := (1 + r) / 2
  have hs_def : s = (1 + r) / 2 := rfl
  have hs1 : 1 < s := by linarith [hs_def]
  have hsr : s < r := by linarith [hs_def]
  have hspos : 0 < s := by linarith [hs_def]
  obtain ⟨C, hC0, hC⟩ := hbd s hs1
  have hratio : s / r < 1 := (div_lt_one (by linarith)).mpr hsr
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (s / r) ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_inv_iff₀.mpr ⟨by positivity, hratio⟩)
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (r / s) ^ n) atTop (𝓝 0) := by
      have h0 := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < r / s from (one_lt_div hspos).mpr hsr)
      have h0' : Tendsto (fun n : ℕ => (1 : ℝ) / (r / s) ^ n) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < r / s from (one_lt_div hspos).mpr hsr)
      simpa [add_div, pow_one, pow_zero] using h0.add h0'
    refine h2.congr fun n => ?_
    rw [div_eq_mul_inv, ← inv_pow, inv_div]
  have hbdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ((n : ℝ) + 1) * (s / r) ^ n ≤ K := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
    let M := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n => ((n : ℝ) + 1) * (s / r) ^ n)
    refine ⟨max M 1, by positivity, fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact le_trans (Finset.le_sup' (f := fun k : ℕ => ((k : ℝ) + 1) * (s / r) ^ k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_left _ _)
    · exact le_trans (hN n (by omega)) (le_max_right _ _)
  obtain ⟨K, hK0, hK⟩ := hbdd
  refine ⟨C * s * K, by positivity, fun n => ?_⟩
  rw [norm_mul, show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have hrpos : 0 < r := by linarith
  calc ((n : ℝ) + 1) * ‖g (n + 1)‖
      ≤ ((n : ℝ) + 1) * (C * s ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (hC (n + 1)) (by positivity)
    _ = C * s * (((n : ℝ) + 1) * (s / r) ^ n) * r ^ n := by
        have hsr_mul : (s / r) ^ n * r ^ n = s ^ n := by
          rw [div_pow, div_mul_cancel₀ _ (by positivity)]
        calc ((n : ℝ) + 1) * (C * s ^ (n + 1))
            = C * s * ((n : ℝ) + 1) * s ^ n := by rw [pow_succ]; ring
          _ = C * s * ((n : ℝ) + 1) * ((s / r) ^ n * r ^ n) := by rw [hsr_mul]
          _ = C * s * (((n : ℝ) + 1) * (s / r) ^ n) * r ^ n := by ring
    _ ≤ C * s * K * r ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK n) (by positivity)) (pow_nonneg (le_of_lt hrpos) n)

private lemma summable_evalSeries {g : ℕ → ℂ}
    (hbd : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖g n‖ ≤ C * r ^ n)
    {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => g n * (x : ℂ) ^ n) := by
  set q : ℝ := (|x| + 1) / 2 with hq_def
  have hq0 : 0 < q := by linarith [abs_nonneg x, hq_def]
  have hq1 : q < 1 := by linarith [hq_def]
  have hρ : 1 < q⁻¹ := one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩
  obtain ⟨C, hC0, hC⟩ := hbd q⁻¹ hρ
  have hgeom : Summable (fun n : ℕ => C * (|x| / q) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg (abs_nonneg x) (le_of_lt hq0))
      ((div_lt_one hq0).mpr (by linarith [hq_def]))).mul_left C
  refine Summable.of_norm_bounded hgeom fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc ‖g n‖ * |x| ^ n ≤ (C * (q⁻¹) ^ n) * |x| ^ n :=
        mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (abs_nonneg x) n)
    _ = C * (|x| / q) ^ n := by rw [mul_assoc, ← mul_pow, inv_mul_eq_div]

private lemma evalSeries_hasDerivAt {g : ℕ → ℂ}
    (hbd : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖g n‖ ≤ C * r ^ n)
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (evalSeries g) (evalSeries (fun n => (n + 1 : ℂ) * g (n + 1)) x) x := by
  set R : ℝ := (|x| + 1) / 2 with hR_def
  have hR0 : 0 < R := by linarith [abs_nonneg x, hR_def]
  have hR1 : R < 1 := by linarith [hR_def]
  set δ : ℝ := (1 - |x|) / 2 with hδ_def
  have hδ : 0 < δ := by linarith [hδ_def]
  set q : ℝ := (R + 1) / 2 with hq_def
  have hq0 : 0 < q := by linarith [hq_def]
  have hq1 : q < 1 := by linarith [hq_def]
  obtain ⟨C, hC0, hC⟩ := bound_shift hbd q⁻¹ (one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩)
  let u : ℕ → ℝ := fun n => match n with | 0 => 0 | n + 1 => C * (R / q) ^ n
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_of_lt_one (div_nonneg (le_of_lt hR0) (le_of_lt hq0))
      ((div_lt_one hq0).mpr (by linarith [hq_def]))).mul_left C
  have hderiv : ∀ n : ℕ, ∀ y ∈ Metric.ball x δ,
      HasDerivAt (fun t : ℝ => g n * (t : ℂ) ^ n)
        (match n with | 0 => 0 | k + 1 => ((k + 1 : ℂ) * g (k + 1)) * (y : ℂ) ^ k) y := by
    intro n y _
    cases n with
    | zero => simpa using hasDerivAt_const y (g 0)
    | succ k =>
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      have h2 := (h1.pow (k + 1)).const_mul (g (k + 1))
      simp only [Nat.add_sub_cancel] at h2
      have heq : g (k + 1) * ((↑(k + 1) : ℂ) * (y : ℂ) ^ k * 1) =
          ((k + 1 : ℂ) * g (k + 1)) * (y : ℂ) ^ k := by push_cast; ring
      rwa [heq] at h2
  have hbound : ∀ n : ℕ, ∀ y ∈ Metric.ball x δ,
      ‖(match n with | 0 => (0 : ℂ) | k + 1 => ((k + 1 : ℂ) * g (k + 1)) * (y : ℂ) ^ k)‖ ≤ u n := by
    intro n y hy
    cases n with
    | zero => simp [u]
    | succ k =>
      have hyR : |y| ≤ R := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have := abs_sub_abs_le_abs_sub y x
        linarith [hR_def, hδ_def]
      simp only [u]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc ‖((k + 1 : ℂ) * g (k + 1))‖ * |y| ^ k
          ≤ (C * (q⁻¹) ^ k) * R ^ k :=
            mul_le_mul (hC k) (pow_le_pow_left₀ (abs_nonneg y) hyR k)
              (pow_nonneg (abs_nonneg y) k) (by positivity)
        _ = C * (R / q) ^ k := by rw [mul_assoc, ← mul_pow, inv_mul_eq_div]
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball x δ).isPreconnected hderiv hbound (Metric.mem_ball_self hδ)
    (summable_evalSeries hbd hx) (Metric.mem_ball_self hδ)
  have hsum_eq : (∑' n : ℕ, match n with | 0 => (0 : ℂ) | k + 1 => ((k + 1 : ℂ) * g (k + 1)) * (x : ℂ) ^ k) =
      evalSeries (fun n => (n + 1 : ℂ) * g (n + 1)) x := by
    rw [Summable.tsum_eq_zero_add]
    · simp [evalSeries]
    · refine Summable.of_norm_bounded hu fun n => hbound n x (Metric.mem_ball_self hδ)
  rwa [hsum_eq] at htsum

private lemma evalSeries_ode (a b c : ℂ) (hc : ∀ n : ℕ, c + n ≠ 0) {x : ℝ} (hx : |x| < 1) :
    let g := gaussCoeff a b c
    let g1 := fun n : ℕ => (n + 1 : ℂ) * g (n + 1)
    let g2 := fun n : ℕ => (n + 1 : ℂ) * g1 (n + 1)
    ((x : ℂ) * (1 - x)) * evalSeries g2 x + (c - (a + b + 1) * x) * evalSeries g1 x -
      a * b * evalSeries g x = 0 := by
  intro g g1 g2
  have hbd0 := gaussCoeff_bound a b c hc
  have hbd1 := bound_shift hbd0
  have hbd2 := bound_shift hbd1
  have hs0 := summable_evalSeries hbd0 hx
  have hs1 := summable_evalSeries hbd1 hx
  have hs2 := summable_evalSeries hbd2 hx
  -- Shift x * ∑ u n x^n = ∑ (if n = 0 then 0 else u (n-1)) x^n
  have shift_mul : ∀ {f : ℕ → ℂ}, Summable (fun n => f n * (x : ℂ) ^ n) →
      (x : ℂ) * evalSeries f x = ∑' n : ℕ, (match n with | 0 => 0 | k + 1 => f k) * (x : ℂ) ^ n := by
    intro f hf
    symm
    rw [Summable.tsum_eq_zero_add]
    · simp only [zero_mul, zero_add, evalSeries, ← tsum_mul_left]
      congr 1; ext n; rw [pow_succ]; ring
    · rw [← summable_nat_add_iff 1]
      exact (hf.mul_left (x : ℂ)).congr fun n => by rw [pow_succ]; ring
  have shift_mul2 : ∀ {f : ℕ → ℂ}, Summable (fun n => f n * (x : ℂ) ^ n) →
      (x : ℂ) ^ 2 * evalSeries f x =
        ∑' n : ℕ, (match n with | 0 => 0 | 1 => 0 | k + 2 => f k) * (x : ℂ) ^ n := by
    intro f hf
    symm
    rw [Summable.tsum_eq_zero_add]
    · simp only [zero_mul, zero_add]
      rw [Summable.tsum_eq_zero_add]
      · simp only [zero_mul, zero_add, evalSeries, ← tsum_mul_left]
        congr 1; ext n; rw [pow_add]; ring
      · rw [← summable_nat_add_iff 1]
        exact (hf.mul_left ((x : ℂ) ^ 2)).congr fun n => by rw [pow_add]; ring
    · rw [← summable_nat_add_iff 2]
      exact (hf.mul_left ((x : ℂ) ^ 2)).congr fun n => by rw [pow_add]; ring
  have hs_g2_1 : Summable (fun n : ℕ => (match n with | 0 => (0 : ℂ) | k + 1 => g2 k) * (x : ℂ) ^ n) := by
    rw [← summable_nat_add_iff 1]
    exact (hs2.mul_left (x : ℂ)).congr fun n => by rw [pow_succ]; ring
  have hs_g2_2 : Summable (fun n : ℕ => (match n with | 0 => (0 : ℂ) | 1 => 0 | k + 2 => g2 k) * (x : ℂ) ^ n) := by
    rw [← summable_nat_add_iff 2]
    exact (hs2.mul_left ((x : ℂ) ^ 2)).congr fun n => by rw [pow_add]; ring
  have hs_g1_1 : Summable (fun n : ℕ => (match n with | 0 => (0 : ℂ) | k + 1 => g1 k) * (x : ℂ) ^ n) := by
    rw [← summable_nat_add_iff 1]
    exact (hs1.mul_left (x : ℂ)).congr fun n => by rw [pow_succ]; ring
  have hrew : ((x : ℂ) * (1 - x)) * evalSeries g2 x + (c - (a + b + 1) * x) * evalSeries g1 x -
      a * b * evalSeries g x =
      ((x : ℂ) * evalSeries g2 x - (x : ℂ) ^ 2 * evalSeries g2 x) +
      (c * evalSeries g1 x - (a + b + 1) * ((x : ℂ) * evalSeries g1 x)) -
      a * b * evalSeries g x := by ring
  rw [hrew, shift_mul hs2, shift_mul2 hs2, shift_mul hs1, evalSeries, evalSeries,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  rw [← hs_g2_1.tsum_sub hs_g2_2,
      ← (hs1.mul_left c).tsum_sub (hs_g1_1.mul_left (a + b + 1)),
      ← (hs_g2_1.sub hs_g2_2).tsum_add ((hs1.mul_left c).sub (hs_g1_1.mul_left (a + b + 1))),
      ← ((hs_g2_1.sub hs_g2_2).add ((hs1.mul_left c).sub (hs_g1_1.mul_left (a + b + 1)))).tsum_sub (hs0.mul_left (a * b))]
  trans (∑' _ : ℕ, (0 : ℂ))
  swap
  · exact tsum_zero
  congr 1; ext n
  have hrec := gaussCoeff_rec a b c hc n
  cases n with
  | zero =>
    simp only [g1, g, Nat.zero_add, Nat.cast_zero, add_zero, zero_add, pow_zero, mul_one,
      zero_mul, sub_zero, one_mul, mul_zero] at hrec ⊢
    exact sub_eq_zero.mpr hrec
  | succ m =>
    cases m with
    | zero =>
      dsimp only [g2, g1, g] at hrec ⊢
      simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, zero_add, pow_one, zero_mul, sub_zero, one_mul] at hrec ⊢
      linear_combination (x : ℂ) * hrec
    | succ k =>
      dsimp only [g2, g1, g] at hrec ⊢
      push_cast at hrec ⊢
      linear_combination (x : ℂ) ^ (k + 2) * hrec

/-! ### Part 4: Linking formal substitution to analytic equality on `(-1/3, 1/3)` -/

private lemma coeff_t_pow (k n : ℕ) :
    PowerSeries.coeff n ((X * (1 - X) : PowerSeries ℂ) ^ k) =
      if k ≤ n ∧ n ≤ 2 * k then ((-1 : ℂ) ^ (n - k) * (k.choose (n - k) : ℂ)) else 0 := by
  rw [mul_pow, show (1 - X : PowerSeries ℂ) = (-X) + 1 by ring, add_pow]
  simp only [one_pow, mul_one, Finset.mul_sum, map_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      PowerSeries.coeff n (X ^ k * ((-X : PowerSeries ℂ) ^ j * (k.choose j : PowerSeries ℂ))) =
        if n = k + j then (-1 : ℂ) ^ j * (k.choose j : ℂ) else 0 := by
    intro j _
    rw [show (-X : PowerSeries ℂ) = C (-1 : ℂ) * X by simp, mul_pow, ← map_pow,
        show (k.choose j : PowerSeries ℂ) = C (k.choose j : ℂ) by simp,
        show X ^ k * (C ((-1 : ℂ) ^ j) * X ^ j * C (k.choose j : ℂ)) =
          C ((-1 : ℂ) ^ j * (k.choose j : ℂ)) * X ^ (k + j) by rw [map_mul, pow_add]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · rw [Finset.sum_eq_single (n - k)]
    · rw [if_pos (by omega)]
    · intro j _ hne; rw [if_neg (by omega)]
    · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [if_neg]; omega

private lemma evalSeries_subst_eq_on_small {a b c a' b' c' : ℂ}
    (hc' : ∀ n : ℕ, c' + n ≠ 0)
    (heq : gauss a b c = (gauss a' b' c').subst (X * (1 - X) : PowerSeries ℂ))
    {x : ℝ} (hx : |x| < 1 / 3) :
    evalSeries (gaussCoeff a b c) x = evalSeries (gaussCoeff a' b' c') (x * (1 - x)) := by
  let u : ℕ × ℕ → ℂ := fun p =>
    gaussCoeff a' b' c' p.1 * PowerSeries.coeff p.2 ((X * (1 - X) : PowerSeries ℂ) ^ p.1) *
      (x : ℂ) ^ p.2
  have hrow : ∀ k : ℕ, ∑' n : ℕ, u (k, n) = gaussCoeff a' b' c' k * ((x * (1 - x) : ℝ) : ℂ) ^ k := by
    intro k
    rw [tsum_eq_sum (s := Finset.Icc k (2 * k))]
    · have hbij : ∑ n ∈ Finset.Icc k (2 * k), u (k, n) =
          gaussCoeff a' b' c' k *
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (-1 : ℂ) ^ j * (x : ℂ) ^ (k + j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => n - k) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
        · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
        · intro j hj; refine ⟨k + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
        · intro n hn
          rw [Finset.mem_Icc] at hn
          simp only [u, coeff_t_pow, if_pos hn, Nat.add_sub_of_le hn.1]
          ring
      rw [hbij]
      congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, mul_pow,
          show (1 - (x : ℂ)) = (-(x : ℂ)) + 1 by ring, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
      ring
    · intro n hn
      simp only [u, coeff_t_pow]
      rw [if_neg (by simpa [Finset.mem_Icc] using hn), mul_zero, zero_mul]
  have hcol : ∀ n : ℕ, ∑' k : ℕ, u (k, n) = gaussCoeff a b c n * (x : ℂ) ^ n := by
    intro n
    have hcoeff : gaussCoeff a b c n =
        ∑ k ∈ Finset.range (n + 1),
          gaussCoeff a' b' c' k * PowerSeries.coeff n ((X * (1 - X) : PowerSeries ℂ) ^ k) := by
      have h1 : PowerSeries.coeff n (gauss a b c) =
          PowerSeries.coeff n ((gauss a' b' c').subst (X * (1 - X) : PowerSeries ℂ)) := by rw [heq]
      simp only [gauss, PowerSeries.coeff_mk] at h1
      rw [h1, PowerSeries.coeff, PowerSeries.coeff_subst hasSubst_t]
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [PowerSeries.coeff_mk, smul_eq_mul]
      · intro k hk
        simp only [Function.mem_support, ne_eq, smul_eq_mul, PowerSeries.coeff_mk] at hk
        have h0 : MvPowerSeries.coeff (Finsupp.single () n) ((X * (1 - X) : PowerSeries ℂ) ^ k) =
            PowerSeries.coeff n ((X * (1 - X) : PowerSeries ℂ) ^ k) := rfl
        rw [h0, coeff_t_pow] at hk
        by_contra hnot
        have hgt : n < k := by have := Finset.mem_range.not.mp hnot; omega
        exact hk (by rw [if_neg (by omega), mul_zero])
    rw [hcoeff, Finset.sum_mul, tsum_eq_sum (s := Finset.range (n + 1))]
    intro k hk
    simp only [u, coeff_t_pow]
    have hgt : n < k := by have := Finset.mem_range.not.mp hk; omega
    rw [if_neg (by omega), mul_zero, zero_mul]
  -- Summability of u on ℕ × ℕ
  have hsum_row : ∀ k : ℕ, ∑' n : ℕ, ‖u (k, n)‖ =
      ‖gaussCoeff a' b' c' k‖ * (|x| + |x| ^ 2) ^ k := by
    intro k
    rw [tsum_eq_sum (s := Finset.Icc k (2 * k))]
    · have hbij : ∑ n ∈ Finset.Icc k (2 * k), ‖u (k, n)‖ =
          ‖gaussCoeff a' b' c' k‖ *
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |x| ^ (k + j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => n - k) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
        · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
        · intro j hj; refine ⟨k + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
        · intro n hn
          rw [Finset.mem_Icc] at hn
          simp only [u, coeff_t_pow, if_pos hn, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
            Nat.add_sub_of_le hn.1]
          ring
      rw [hbij]
      congr 1
      have hbin : (|x| + |x| ^ 2) ^ k = |x| ^ k * (|x| + 1) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hbin, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, pow_add]; ring
    · intro n hn
      simp only [u, coeff_t_pow]
      rw [if_neg (by simpa [Finset.mem_Icc] using hn), mul_zero, zero_mul, norm_zero]
  have hlt1 : |x| + |x| ^ 2 < 1 := by
    have h0 : 0 ≤ |x| := abs_nonneg x
    nlinarith
  have hnorm_sum : Summable (fun k : ℕ => ∑' n : ℕ, ‖u (k, n)‖) := by
    simp only [hsum_row]
    set q : ℝ := (|x| + |x| ^ 2 + 1) / 2 with hq_def
    have hq0 : 0 < q := by linarith [abs_nonneg x, sq_nonneg |x|, hq_def]
    have hq1 : q < 1 := by linarith [hq_def]
    obtain ⟨C, hC0, hC⟩ := gaussCoeff_bound a' b' c' hc' q⁻¹ (one_lt_inv_iff₀.mpr ⟨hq0, hq1⟩)
    have hgeom : Summable (fun k : ℕ => C * ((|x| + |x| ^ 2) / q) ^ k) :=
      (summable_geometric_of_lt_one (div_nonneg (by positivity) (le_of_lt hq0))
        ((div_lt_one hq0).mpr (by linarith [hq_def]))).mul_left C
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hgeom
    calc ‖gaussCoeff a' b' c' k‖ * (|x| + |x| ^ 2) ^ k
        ≤ (C * (q⁻¹) ^ k) * (|x| + |x| ^ 2) ^ k :=
          mul_le_mul_of_nonneg_right (hC k) (by positivity)
      _ = C * ((|x| + |x| ^ 2) / q) ^ k := by rw [mul_assoc, ← mul_pow, inv_mul_eq_div]
  have hu_summable : Summable u := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, hnorm_sum⟩
    refine summable_of_ne_finset_zero (s := Finset.Icc k (2 * k)) fun n hn => ?_
    simp only [u, coeff_t_pow]
    rw [if_neg (by simpa [Finset.mem_Icc] using hn), mul_zero, zero_mul, norm_zero]
  have hcomm := hu_summable.tsum_comm'
    (fun k => hu_summable.comp_injective (fun _ _ h => (Prod.mk.inj h).2))
    (fun n => hu_summable.comp_injective (fun _ _ h => (Prod.mk.inj h).1))
  simp only [evalSeries]
  calc ∑' n : ℕ, gaussCoeff a b c n * (x : ℂ) ^ n
      = ∑' n : ℕ, ∑' k : ℕ, u (k, n) := by congr 1; ext n; exact (hcol n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, u (k, n) := by simpa [Function.comp_def] using hcomm
    _ = ∑' k : ℕ, gaussCoeff a' b' c' k * ((x * (1 - x) : ℝ) : ℂ) ^ k := by
        congr 1; ext k; exact hrow k

/-! ### Part 5: Forward direction (`→`) -/

private lemma forward_dir {a b c a' b' c' : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc' : ∀ n : ℕ, c' + n ≠ 0)
    (heq : gauss a b c = (gauss a' b' c').subst (X * (1 - X) : PowerSeries ℂ)) :
    (a * b = 0 ∧ a' * b' = 0) ∨
      (2 * c = a + b + 1 ∧ a * b * c' = a' * b' * c ∧
        (((a + 2) * (b + 2) = 0 ∧ (a' + 1) * (b' + 1) = 0) ∨
         ((a + 4) * (b + 4) = 0 ∧ (a' + 2) * (b' + 2) = 0 ∧
          (a + 2) * (b + 2) * (c' + 1) = (a' + 1) * (b' + 1) * (c + 1)))) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc0' : c' ≠ 0 := by simpa using hc' 0
  -- First, coeff 1 gives a * b / c = a' * b' / c'
  have hg1_eq : gaussCoeff a b c 1 = gaussCoeff a' b' c' 1 := by
    have h1 : PowerSeries.coeff 1 (gauss a b c) =
        PowerSeries.coeff 1 ((gauss a' b' c').subst (X * (1 - X) : PowerSeries ℂ)) := by rw [heq]
    simp only [gauss, PowerSeries.coeff_mk] at h1
    rw [h1, PowerSeries.coeff, PowerSeries.coeff_subst hasSubst_t]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : MvPowerSeries.coeff (Finsupp.single () 1) ((X * (1 - X) : PowerSeries ℂ) ^ 0) =
          PowerSeries.coeff 1 ((X * (1 - X) : PowerSeries ℂ) ^ 0) := rfl
      have h1' : MvPowerSeries.coeff (Finsupp.single () 1) ((X * (1 - X) : PowerSeries ℂ) ^ 1) =
          PowerSeries.coeff 1 ((X * (1 - X) : PowerSeries ℂ) ^ 1) := rfl
      simp only [PowerSeries.coeff_mk, smul_eq_mul, h0, h1', coeff_t_pow]
      norm_num
    · intro k hk
      simp only [Function.mem_support, ne_eq, smul_eq_mul, PowerSeries.coeff_mk] at hk
      have h0 : MvPowerSeries.coeff (Finsupp.single () 1) ((X * (1 - X) : PowerSeries ℂ) ^ k) =
          PowerSeries.coeff 1 ((X * (1 - X) : PowerSeries ℂ) ^ k) := rfl
      rw [h0, coeff_t_pow] at hk
      by_contra hnot
      have hgt : 1 < k := by have := Finset.mem_range.not.mp hnot; omega
      exact hk (by rw [if_neg (by omega), mul_zero])
  have h1eq : a * b * c' = a' * b' * c := by
    rw [gaussCoeff_one, gaussCoeff_one] at hg1_eq
    have := (div_eq_div_iff hc0 hc0').mp hg1_eq
    exact this
  by_cases hab : a * b = 0
  · left
    refine ⟨hab, ?_⟩
    rw [hab, zero_mul] at h1eq
    exact (mul_eq_zero.mp h1eq.symm).resolve_right hc0
  · right
    have hab' : a' * b' ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h1eq
      exact hab ((mul_eq_zero.mp h1eq).resolve_right hc0')
    let g := gaussCoeff a b c
    let g' := gaussCoeff a' b' c'
    let F := evalSeries g
    let H := evalSeries g'
    have hbd_g := gaussCoeff_bound a b c hc
    have hbd_g' := gaussCoeff_bound a' b' c' hc'
    -- Analytic equality F(x) = H(x * (1 - x)) on I = (-1/2, 1)
    let I : Set ℝ := Set.Ioo (-(1 / 2 : ℝ)) 1
    have hF_an : AnalyticOnNhd ℝ F I :=
      (evalSeries_analyticOnNhd hbd_g).mono fun x hx => by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hx.1], hx.2⟩
    have hH_an : AnalyticOnNhd ℝ (fun x : ℝ => H (x * (1 - x))) I := by
      have ht_an : AnalyticOnNhd ℝ (fun x : ℝ => x * (1 - x)) I :=
        analyticOnNhd_id.mul (analyticOnNhd_const.sub analyticOnNhd_id)
      refine (evalSeries_analyticOnNhd hbd_g').comp ht_an fun x hx => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have h1 : -(1 / 2 : ℝ) < x := hx.1
      have h2 : x < 1 := hx.2
      constructor
      · nlinarith [mul_pos (show 0 < x + 1 / 2 by linarith) (show 0 < 3 / 2 - x by linarith)]
      · nlinarith [sq_nonneg (x - 1 / 2)]
    have hFH : Set.EqOn F (fun x : ℝ => H (x * (1 - x))) I := by
      refine hF_an.eqOn_of_preconnected_of_eventuallyEq hH_an isPreconnected_Ioo
        (show (0 : ℝ) ∈ I by constructor <;> norm_num) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 3 by norm_num)] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
      exact evalSeries_subst_eq_on_small hc' heq hx
    -- Symmetry F(1 - x) = F(x) on (0, 1)
    have hsymm : ∀ x ∈ Set.Ioo (0 : ℝ) 1, F (1 - x) = F x := by
      intro x hx
      have hxI : x ∈ I := ⟨by linarith [hx.1], hx.2⟩
      have h1xI : 1 - x ∈ I := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [hFH h1xI, hFH hxI]
      dsimp only
      congr 1; ring
    let g1 := fun n : ℕ => (n + 1 : ℂ) * g (n + 1)
    let g2 := fun n : ℕ => (n + 1 : ℂ) * g1 (n + 1)
    let F1 := evalSeries g1
    let F2 := evalSeries g2
    have hbd_g1 := bound_shift hbd_g
    have hbd_g2 := bound_shift hbd_g1
    -- F1(1 - x) = -F1(x) and F2(1 - x) = F2(x) on (0, 1)
    have hF1_symm : ∀ x ∈ Set.Ioo (0 : ℝ) 1, F1 (1 - x) = -F1 x := by
      intro x hx
      have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      have h1x1 : |1 - x| < 1 := abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hL : HasDerivAt (fun t : ℝ => F (1 - t)) (-F1 (1 - x)) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x := by
          have h0 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
          have heq : (0 : ℝ) - 1 = -1 := by norm_num
          rwa [heq] at h0
        have hcomp := (evalSeries_hasDerivAt hbd_g h1x1).scomp x hsub
        have hval : (-1 : ℝ) • F1 (1 - x) = -F1 (1 - x) := by rw [neg_one_smul]
        rwa [hval] at hcomp
      have hR : HasDerivAt F (F1 x) x := evalSeries_hasDerivAt hbd_g hx1
      have hEq : (fun t : ℝ => F (1 - t)) =ᶠ[𝓝 x] F :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hsymm
      have heqd := (hL.congr_of_eventuallyEq hEq.symm).unique hR
      linear_combination -heqd
    have hF2_symm : ∀ x ∈ Set.Ioo (0 : ℝ) 1, F2 (1 - x) = F2 x := by
      intro x hx
      have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      have h1x1 : |1 - x| < 1 := abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hL : HasDerivAt (fun t : ℝ => F1 (1 - t)) (-F2 (1 - x)) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x := by
          have h0 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
          have heq : (0 : ℝ) - 1 = -1 := by norm_num
          rwa [heq] at h0
        have hcomp := (evalSeries_hasDerivAt hbd_g1 h1x1).scomp x hsub
        have hval : (-1 : ℝ) • F2 (1 - x) = -F2 (1 - x) := by rw [neg_one_smul]
        rwa [hval] at hcomp
      have hR : HasDerivAt (fun t : ℝ => -F1 t) (-F2 x) x :=
        (evalSeries_hasDerivAt hbd_g1 hx1).neg
      have hEq : (fun t : ℝ => F1 (1 - t)) =ᶠ[𝓝 x] (fun t : ℝ => -F1 t) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hF1_symm
      have heqd := (hL.congr_of_eventuallyEq hEq.symm).unique hR
      linear_combination -heqd
    -- Deduce 2 * c = a + b + 1
    have h2c : 2 * c = a + b + 1 := by
      by_contra hne
      have hF1_zero_on : ∀ x ∈ Set.Ioo (0 : ℝ) 1, F1 x = 0 := by
        intro x hx
        have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
        have h1x1 : |1 - x| < 1 := abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hode1 := evalSeries_ode a b c hc hx1
        have hode2 := evalSeries_ode a b c hc h1x1
        dsimp only at hode1 hode2
        rw [show evalSeries g (1 - x) = F (1 - x) from rfl,
            show evalSeries g1 (1 - x) = F1 (1 - x) from rfl,
            show evalSeries g2 (1 - x) = F2 (1 - x) from rfl,
            hsymm x hx, hF1_symm x hx, hF2_symm x hx] at hode2
        have hprod : (2 * c - (a + b + 1)) * F1 x = 0 := by
          have : ((1 - x : ℝ) : ℂ) = 1 - (x : ℂ) := by push_cast; ring
          rw [this] at hode2
          linear_combination hode1 - hode2
        exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
      have hF1_an : AnalyticOnNhd ℝ F1 (Set.Ioo (-1 : ℝ) 1) :=
        (evalSeries_analyticOnNhd hbd_g1).mono fun x hx => by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hx
      have hF1_zero : Set.EqOn F1 (fun _ => (0 : ℂ)) (Set.Ioo (-1 : ℝ) 1) :=
        hF1_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo
          (show (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by constructor <;> norm_num)
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) hF1_zero_on)
      have h0 := hF1_zero (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by constructor <;> norm_num)
      have hF1_0 : F1 0 = a * b / c := by
        simp only [F1, evalSeries, Complex.ofReal_zero]
        rw [tsum_eq_single 0]
        · simp [g1, g, gaussCoeff_one]
        · intro n hn; simp [zero_pow hn]
      rw [hF1_0] at h0
      exact hab ((div_eq_zero_iff.mp h0).resolve_right hc0)
    -- Now use F(x) = H(x*(1-x)) and 2*c = a+b+1 to get the second recurrence for g'
    let g1' := fun n : ℕ => (n + 1 : ℂ) * g' (n + 1)
    let g2' := fun n : ℕ => (n + 1 : ℂ) * g1' (n + 1)
    let H1 := evalSeries g1'
    let H2 := evalSeries g2'
    have hbd_g1' := bound_shift hbd_g'
    have hbd_g2' := bound_shift hbd_g1'
    have hH_ode2 : ∀ t ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 8),
        ((t : ℂ) * (1 - 4 * t)) * H2 t + (c - (2 * a + 2 * b + 4) * t) * H1 t -
          a * b * H t = 0 := by
      intro t ht
      -- Pick x = (1 - √(1 - 4*t)) / 2 ∈ (-1/4, 1/4) so x * (1 - x) = t
      have hdisc : 0 < 1 - 4 * t := by linarith [ht.2]
      let x : ℝ := (1 - Real.sqrt (1 - 4 * t)) / 2
      have hsq : Real.sqrt (1 - 4 * t) ^ 2 = 1 - 4 * t := Real.sq_sqrt (le_of_lt hdisc)
      have hxt : x * (1 - x) = t := by
        dsimp only [x]
        nlinarith [hsq]
      have hx_lo : -(1 / 4 : ℝ) < x := by
        have hlt : Real.sqrt (1 - 4 * t) < 3 / 2 := by
          rw [Real.sqrt_lt' (by norm_num)]
          linarith [ht.1]
        dsimp only [x]; linarith
      have hx_hi : x < 1 / 4 := by
        have hgt : 1 / 2 < Real.sqrt (1 - 4 * t) := by
          rw [Real.lt_sqrt (by norm_num)]
          linarith [ht.2]
        dsimp only [x]; linarith
      have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have ht1 : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      -- Chain rule on I = (-1/2, 1): F1(y) = (1 - 2y) * H1(y*(1-y))
      have hF1_eq : ∀ y ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4),
          F1 y = (1 - 2 * (y : ℂ)) * H1 (y * (1 - y)) := by
        intro y hy
        have hy1 : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hty1 : |y * (1 - y)| < 1 := abs_lt.mpr ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩
        have hL : HasDerivAt F (F1 y) y := evalSeries_hasDerivAt hbd_g hy1
        have ht_d : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * y) y := by
          have h1 := (hasDerivAt_id y).sub (hasDerivAt_pow 2 y)
          have heq1 : (fun s : ℝ => s * (1 - s)) = (fun s : ℝ => s - s ^ 2) := by ext s; ring
          rw [heq1]
          have heq2 : (1 : ℝ) - ((2 : ℕ) : ℝ) * y ^ (2 - 1) = 1 - 2 * y := by push_cast; ring
          rwa [heq2] at h1
        have hR : HasDerivAt (fun s : ℝ => H (s * (1 - s)))
            ((1 - 2 * (y : ℂ)) * H1 (y * (1 - y))) y := by
          have hcomp := (evalSeries_hasDerivAt hbd_g' hty1).scomp y ht_d
          have hval : (1 - 2 * y) • H1 (y * (1 - y)) = (1 - 2 * (y : ℂ)) * H1 (y * (1 - y)) := by
            rw [Complex.real_smul]; push_cast; ring
          rwa [hval] at hcomp
        have hEq : F =ᶠ[𝓝 y] (fun s : ℝ => H (s * (1 - s))) :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith [hy.1] : -(1 / 2 : ℝ) < y)
            (by linarith [hy.2] : y < 1)) hFH
        exact (hL.congr_of_eventuallyEq hEq.symm).unique hR
      have hF1_x : F1 x = (1 - 2 * (x : ℂ)) * H1 t := by
        rw [hF1_eq x ⟨hx_lo, hx_hi⟩, hxt]
      have hF2_x : F2 x = (1 - 4 * (t : ℂ)) * H2 t - 2 * H1 t := by
        have hL : HasDerivAt F1 (F2 x) x := evalSeries_hasDerivAt hbd_g1 hx1
        have ht_d : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * x) x := by
          have h1 := (hasDerivAt_id x).sub (hasDerivAt_pow 2 x)
          have heq1 : (fun s : ℝ => s * (1 - s)) = (fun s : ℝ => s - s ^ 2) := by ext s; ring
          rw [heq1]
          have heq2 : (1 : ℝ) - ((2 : ℕ) : ℝ) * x ^ (2 - 1) = 1 - 2 * x := by push_cast; ring
          rwa [heq2] at h1
        have h1_d : HasDerivAt (fun s : ℝ => (1 - 2 * (s : ℂ))) (-2 : ℂ) x := by
          have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have hsub := (hasDerivAt_const x (1 : ℂ)).sub (hof.const_mul (2 : ℂ))
          have hval : (0 : ℂ) - 2 * 1 = -2 := by ring
          rwa [hval] at hsub
        have h2_d : HasDerivAt (fun s : ℝ => H1 (s * (1 - s)))
            ((1 - 2 * (x : ℂ)) * H2 t) x := by
          have hcomp := (evalSeries_hasDerivAt hbd_g1' (by rwa [hxt] : |x * (1 - x)| < 1)).scomp x ht_d
          have hval : (1 - 2 * x) • H2 (x * (1 - x)) = (1 - 2 * (x : ℂ)) * H2 t := by
            rw [hxt, Complex.real_smul]; push_cast; ring
          rwa [hval] at hcomp
        have hR := h1_d.mul h2_d
        have hEq : (fun s : ℝ => (1 - 2 * (s : ℂ)) * H1 (s * (1 - s))) =ᶠ[𝓝 x] F1 :=
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_lo hx_hi) hF1_eq).symm
        have heqd := (hL.congr_of_eventuallyEq hEq).unique hR
        rw [heqd, hxt]
        have hx2 : (1 - 2 * (x : ℂ)) * (1 - 2 * (x : ℂ)) = 1 - 4 * (t : ℂ) := by
          have : (t : ℂ) = (x : ℂ) * (1 - (x : ℂ)) := by exact_mod_cast hxt.symm
          rw [this]; ring
        linear_combination H2 t * hx2
      have hode := evalSeries_ode a b c hc hx1
      dsimp only at hode
      have hFx : evalSeries g x = H t := by
        change F x = H t
        rw [hFH ⟨by linarith, by linarith⟩]; dsimp only; rw [hxt]
      rw [hFx, show evalSeries g1 x = F1 x from rfl, show evalSeries g2 x = F2 x from rfl,
          hF1_x, hF2_x] at hode
      have hxtC : (x : ℂ) * (1 - (x : ℂ)) = (t : ℂ) := by exact_mod_cast hxt
      linear_combination hode + ((x : ℂ) * H1 t) * h2c +
        ((1 - 4 * (t : ℂ)) * H2 t - 2 * H1 t - (2 * a + 2 * b + 2) * H1 t) * hxtC.symm
    -- Expand the second ODE for H as a power series in t around 0 to get the second recurrence for g'
    have hrec2 : ∀ k : ℕ, (c + k) * (k + 1 : ℂ) * g' (k + 1) = (2 * k + a) * (2 * k + b) * g' k := by
      let coeffH : ℕ → ℂ := fun k =>
        (c + k) * (k + 1 : ℂ) * g' (k + 1) - (2 * k + a) * (2 * k + b) * g' k
      have hbd_cH : ∀ r : ℝ, 1 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖coeffH n‖ ≤ C * r ^ n := by
        intro r hr
        obtain ⟨C1, hC1, h1⟩ := hbd_g1' r hr
        obtain ⟨C2, hC2, h2⟩ := hbd_g2' r hr
        obtain ⟨C0, hC0, h0⟩ := hbd_g' r hr
        -- Simple bound via shifting and polynomial growth
        let s : ℝ := (1 + r) / 2
        have hs_def : s = (1 + r) / 2 := rfl
        have hs1 : 1 < s := by linarith [hs_def]
        have hsr : s < r := by linarith [hs_def]
        have hspos : 0 < s := by linarith [hs_def]
        obtain ⟨D0, hD0, hD0_le⟩ := hbd_g' s hs1
        obtain ⟨D1, hD1, hD1_le⟩ := hbd_g1' s hs1
        -- Bound ((n : ℝ) + 1)^2 * (s / r)^n
        have hlim : Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 2) * (s / r) ^ n) atTop (𝓝 0) := by
          have h0' := tendsto_pow_const_div_const_pow_of_one_lt 2
            (show (1 : ℝ) < r / s from (one_lt_div hspos).mpr hsr)
          have h1' := tendsto_pow_const_div_const_pow_of_one_lt 1
            (show (1 : ℝ) < r / s from (one_lt_div hspos).mpr hsr)
          have h2' := tendsto_pow_const_div_const_pow_of_one_lt 0
            (show (1 : ℝ) < r / s from (one_lt_div hspos).mpr hsr)
          have hsum := (h0'.add (h1'.const_mul 2)).add h2'
          simp only [add_zero, mul_zero] at hsum
          refine hsum.congr fun n => ?_
          simp only [pow_zero, pow_one, div_pow, div_div_eq_mul_div]
          have hne : r ^ n ≠ 0 := by positivity
          field_simp; ring
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
        let M := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
          (fun n => (((n : ℝ) + 1) ^ 2) * (s / r) ^ n)
        let K := max M 1
        have hK : ∀ n : ℕ, (((n : ℝ) + 1) ^ 2) * (s / r) ^ n ≤ K := fun n => by
          by_cases hn : n ≤ N
          · exact le_trans (Finset.le_sup' (f := fun k : ℕ => (((k : ℝ) + 1) ^ 2) * (s / r) ^ k)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_left _ _)
          · exact le_trans (hN n (by omega)) (le_max_right _ _)
        refine ⟨(‖c‖ + 1) * D1 * K + (2 + ‖a‖) * (2 + ‖b‖) * D0 * K, by positivity, fun n => ?_⟩
        have h1_le : ‖(c + n) * g1' n‖ ≤ (‖c‖ + 1) * D1 * K * r ^ n := by
          rw [norm_mul]
          have hcn : ‖c + (n : ℂ)‖ ≤ (‖c‖ + 1) * ((n : ℝ) + 1) := by
            calc ‖c + (n : ℂ)‖ ≤ ‖c‖ + ‖(n : ℂ)‖ := norm_add_le _ _
              _ = ‖c‖ + (n : ℝ) := by rw [Complex.norm_natCast]
              _ ≤ (‖c‖ + 1) * ((n : ℝ) + 1) := by nlinarith [norm_nonneg c]
          have hle1 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          have hrpos : 0 < r := by linarith
          calc ‖c + (n : ℂ)‖ * ‖g1' n‖
              ≤ ((‖c‖ + 1) * ((n : ℝ) + 1)) * (D1 * s ^ n) :=
                mul_le_mul hcn (hD1_le n) (norm_nonneg _) (by positivity)
            _ = (‖c‖ + 1) * D1 * (((n : ℝ) + 1) * (s / r) ^ n) * r ^ n := by
                have hsr_mul : (s / r) ^ n * r ^ n = s ^ n := by
                  rw [div_pow, div_mul_cancel₀ _ (by positivity)]
                calc ((‖c‖ + 1) * ((n : ℝ) + 1)) * (D1 * s ^ n)
                    = (‖c‖ + 1) * D1 * ((n : ℝ) + 1) * ((s / r) ^ n * r ^ n) := by rw [hsr_mul]; ring
                  _ = (‖c‖ + 1) * D1 * (((n : ℝ) + 1) * (s / r) ^ n) * r ^ n := by ring
            _ ≤ (‖c‖ + 1) * D1 * K * r ^ n := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hrpos) n)
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact le_trans (mul_le_mul_of_nonneg_right hle1 (by positivity)) (hK n)
        have h2_le : ‖(2 * n + a) * (2 * n + b) * g' n‖ ≤ (2 + ‖a‖) * (2 + ‖b‖) * D0 * K * r ^ n := by
          rw [norm_mul, norm_mul]
          have ha_le : ‖2 * (n : ℂ) + a‖ ≤ (2 + ‖a‖) * ((n : ℝ) + 1) := by
            calc ‖2 * (n : ℂ) + a‖ ≤ ‖2 * (n : ℂ)‖ + ‖a‖ := norm_add_le _ _
              _ = 2 * (n : ℝ) + ‖a‖ := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
              _ ≤ (2 + ‖a‖) * ((n : ℝ) + 1) := by nlinarith [norm_nonneg a]
          have hb_le : ‖2 * (n : ℂ) + b‖ ≤ (2 + ‖b‖) * ((n : ℝ) + 1) := by
            calc ‖2 * (n : ℂ) + b‖ ≤ ‖2 * (n : ℂ)‖ + ‖b‖ := norm_add_le _ _
              _ = 2 * (n : ℝ) + ‖b‖ := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
              _ ≤ (2 + ‖b‖) * ((n : ℝ) + 1) := by nlinarith [norm_nonneg b]
          have hrpos : 0 < r := by linarith
          calc ‖2 * (n : ℂ) + a‖ * ‖2 * (n : ℂ) + b‖ * ‖g' n‖
              ≤ ((2 + ‖a‖) * ((n : ℝ) + 1)) * ((2 + ‖b‖) * ((n : ℝ) + 1)) * (D0 * s ^ n) :=
                mul_le_mul (mul_le_mul ha_le hb_le (norm_nonneg _) (by positivity))
                  (hD0_le n) (norm_nonneg _) (by positivity)
            _ = (2 + ‖a‖) * (2 + ‖b‖) * D0 * ((((n : ℝ) + 1) ^ 2) * (s / r) ^ n) * r ^ n := by
                have hsr_mul : (s / r) ^ n * r ^ n = s ^ n := by
                  rw [div_pow, div_mul_cancel₀ _ (by positivity)]
                calc ((2 + ‖a‖) * ((n : ℝ) + 1)) * ((2 + ‖b‖) * ((n : ℝ) + 1)) * (D0 * s ^ n)
                    = (2 + ‖a‖) * (2 + ‖b‖) * D0 * (((n : ℝ) + 1) ^ 2) * ((s / r) ^ n * r ^ n) := by
                        rw [hsr_mul]; ring
                  _ = (2 + ‖a‖) * (2 + ‖b‖) * D0 * ((((n : ℝ) + 1) ^ 2) * (s / r) ^ n) * r ^ n := by ring
            _ ≤ (2 + ‖a‖) * (2 + ‖b‖) * D0 * K * r ^ n :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hK n) (by positivity))
                  (pow_nonneg (le_of_lt hrpos) n)
        calc ‖coeffH n‖
            = ‖(c + n) * g1' n - (2 * n + a) * (2 * n + b) * g' n‖ := by
              simp only [coeffH, g1']; congr 1; ring
          _ ≤ ‖(c + n) * g1' n‖ + ‖(2 * n + a) * (2 * n + b) * g' n‖ := norm_sub_le _ _
          _ ≤ (‖c‖ + 1) * D1 * K * r ^ n + (2 + ‖a‖) * (2 + ‖b‖) * D0 * K * r ^ n :=
              add_le_add h1_le h2_le
          _ = ((‖c‖ + 1) * D1 * K + (2 + ‖a‖) * (2 + ‖b‖) * D0 * K) * r ^ n := by ring
      have heval_zero : ∀ t ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 8), evalSeries coeffH t = 0 := by
        intro t ht
        have ht1 : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hs0' := summable_evalSeries hbd_g' ht1
        have hs1' := summable_evalSeries hbd_g1' ht1
        have hs2' := summable_evalSeries hbd_g2' ht1
        have shift_mul : ∀ {f : ℕ → ℂ}, Summable (fun n => f n * (t : ℂ) ^ n) →
            (t : ℂ) * evalSeries f t = ∑' n : ℕ, (match n with | 0 => 0 | k + 1 => f k) * (t : ℂ) ^ n := by
          intro f hf
          symm
          rw [Summable.tsum_eq_zero_add]
          · simp only [zero_mul, zero_add, evalSeries, ← tsum_mul_left]
            congr 1; ext n; rw [pow_succ]; ring
          · rw [← summable_nat_add_iff 1]
            exact (hf.mul_left (t : ℂ)).congr fun n => by rw [pow_succ]; ring
        have shift_mul2 : ∀ {f : ℕ → ℂ}, Summable (fun n => f n * (t : ℂ) ^ n) →
            (t : ℂ) ^ 2 * evalSeries f t =
              ∑' n : ℕ, (match n with | 0 => 0 | 1 => 0 | k + 2 => f k) * (t : ℂ) ^ n := by
          intro f hf
          symm
          rw [Summable.tsum_eq_zero_add]
          · simp only [zero_mul, zero_add]
            rw [Summable.tsum_eq_zero_add]
            · simp only [zero_mul, zero_add, evalSeries, ← tsum_mul_left]
              congr 1; ext n; rw [pow_add]; ring
            · rw [← summable_nat_add_iff 1]
              exact (hf.mul_left ((t : ℂ) ^ 2)).congr fun n => by rw [pow_add]; ring
          · rw [← summable_nat_add_iff 2]
            exact (hf.mul_left ((t : ℂ) ^ 2)).congr fun n => by rw [pow_add]; ring
        have hs_g2_1 : Summable (fun n : ℕ => (match n with | 0 => (0 : ℂ) | k + 1 => g2' k) * (t : ℂ) ^ n) := by
          rw [← summable_nat_add_iff 1]; exact (hs2'.mul_left (t : ℂ)).congr fun n => by rw [pow_succ]; ring
        have hs_g2_2 : Summable (fun n : ℕ => (match n with | 0 => (0 : ℂ) | 1 => 0 | k + 2 => g2' k) * (t : ℂ) ^ n) := by
          rw [← summable_nat_add_iff 2]; exact (hs2'.mul_left ((t : ℂ) ^ 2)).congr fun n => by rw [pow_add]; ring
        have hs_g1_1 : Summable (fun n : ℕ => (match n with | 0 => (0 : ℂ) | k + 1 => g1' k) * (t : ℂ) ^ n) := by
          rw [← summable_nat_add_iff 1]; exact (hs1'.mul_left (t : ℂ)).congr fun n => by rw [pow_succ]; ring
        have hode := hH_ode2 t ht
        have hrew : ((t : ℂ) * (1 - 4 * t)) * H2 t + (c - (2 * a + 2 * b + 4) * t) * H1 t -
            a * b * H t =
            ((t : ℂ) * evalSeries g2' t - 4 * ((t : ℂ) ^ 2 * evalSeries g2' t)) +
            (c * evalSeries g1' t - (2 * a + 2 * b + 4) * ((t : ℂ) * evalSeries g1' t)) -
            a * b * evalSeries g' t := by ring
        rw [hrew, shift_mul hs2', shift_mul2 hs2', shift_mul hs1', evalSeries, evalSeries,
            ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left] at hode
        rw [← hs_g2_1.tsum_sub (hs_g2_2.mul_left 4),
            ← (hs1'.mul_left c).tsum_sub (hs_g1_1.mul_left (2 * a + 2 * b + 4)),
            ← (hs_g2_1.sub (hs_g2_2.mul_left 4)).tsum_add ((hs1'.mul_left c).sub (hs_g1_1.mul_left (2 * a + 2 * b + 4))),
            ← ((hs_g2_1.sub (hs_g2_2.mul_left 4)).add ((hs1'.mul_left c).sub (hs_g1_1.mul_left (2 * a + 2 * b + 4)))).tsum_sub (hs0'.mul_left (a * b))] at hode
        rw [← hode, evalSeries]
        congr 1; ext n
        cases n with
        | zero => simp [coeffH, g']
        | succ m =>
          cases m with
          | zero => simp [coeffH, g2', g1', g']; ring
          | succ k => simp [coeffH, g2', g1', g']; push_cast; ring
      have hfp := evalSeries_hasFPowerSeriesOnBall hbd_cH
      have hzero_fp : HasFPowerSeriesAt (fun _ : ℝ => (0 : ℂ)) (0 : FormalMultilinearSeries ℝ ℝ ℂ) (0 : ℝ) := by
        have h0 : HasFPowerSeriesAt (fun _ : ℝ => (0 : ℂ)) (constFormalMultilinearSeries ℝ ℝ (0 : ℂ)) (0 : ℝ) :=
          hasFPowerSeriesAt_const
        have heq0 : constFormalMultilinearSeries ℝ ℝ (0 : ℂ) = 0 := by
          ext n v; cases n <;> simp [constFormalMultilinearSeries]
        rwa [heq0] at h0
      have hev : evalSeries coeffH =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℂ)) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) heval_zero
      have hser_eq : fmSeries coeffH = 0 :=
        (hfp.hasFPowerSeriesAt.congr hev).eq_formalMultilinearSeries hzero_fp
      intro k
      have hk0 : fmSeries coeffH k (fun _ => (1 : ℝ)) = 0 := by rw [hser_eq]; simp
      rw [fmSeries_apply] at hk0
      simp only [Complex.ofReal_one, one_pow, mul_one] at hk0
      exact sub_eq_zero.mp hk0
    -- Cross-multiply the two recurrences for g'
    have hpoly_eq : ∀ k : ℕ, g' k ≠ 0 →
        (2 * (k : ℂ) + a) * (2 * (k : ℂ) + b) * (c' + k) =
          (a' + k) * (b' + k) * (c + k) := by
      intro k hgk
      have h1 := gaussCoeff_rec a' b' c' hc' k
      have h2 := hrec2 k
      have hmul : ((2 * (k : ℂ) + a) * (2 * (k : ℂ) + b) * (c' + k) -
          (a' + k) * (b' + k) * (c + k)) * g' k = 0 := by
        linear_combination (c' + k) * h2.symm - (c + k) * h1.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hgk)
    -- Prove g' 3 = 0 via 3rd finite difference!
    have hg'3 : g' 3 = 0 := by
      by_contra hne3
      have hne0 : g' 0 ≠ 0 := by simp [g', gaussCoeff]
      have hne1 : g' 1 ≠ 0 := fun h => hne3 (gaussCoeff_eq_zero_of_eq_zero h 3 (by omega))
      have hne2 : g' 2 ≠ 0 := fun h => hne3 (gaussCoeff_eq_zero_of_eq_zero h 3 (by omega))
      have p0 := hpoly_eq 0 hne0
      have p1 := hpoly_eq 1 hne1
      have p2 := hpoly_eq 2 hne2
      have p3 := hpoly_eq 3 hne3
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at p0 p1 p2 p3
      have h18 : (18 : ℂ) = 0 := by
        linear_combination p3 - 3 * p2 + 3 * p1 - p0
      norm_num at h18
    -- Now split on g' 2 = 0 vs g' 2 ≠ 0
    have hne1 : g' 1 ≠ 0 := by
      rw [show g' 1 = a' * b' / c' from gaussCoeff_one a' b' c']
      exact div_ne_zero hab' hc0'
    refine ⟨h2c, h1eq, ?_⟩
    by_cases hg'2 : g' 2 = 0
    · left
      have hab1' : (a' + 1) * (b' + 1) = 0 := by
        have := (gaussCoeff_eq_zero_iff_zero_factor hc' 1 hne1).mp hg'2
        simpa using this
      have hab2 : (a + 2) * (b + 2) = 0 := by
        have h := hrec2 1
        rw [hg'2, mul_zero] at h
        have h' : (a + 2) * (b + 2) * g' 1 = 0 := by
          convert h.symm using 1; push_cast; ring
        exact (mul_eq_zero.mp h').resolve_right hne1
      exact ⟨hab2, hab1'⟩
    · right
      have hab2' : (a' + 2) * (b' + 2) = 0 := by
        have := (gaussCoeff_eq_zero_iff_zero_factor hc' 2 hg'2).mp hg'3
        simpa using this
      have hab4 : (a + 4) * (b + 4) = 0 := by
        have h := hrec2 2
        rw [hg'3, mul_zero] at h
        have h' : (a + 4) * (b + 4) * g' 2 = 0 := by
          convert h.symm using 1; push_cast; ring
        exact (mul_eq_zero.mp h').resolve_right hg'2
      have h2eq : (a + 2) * (b + 2) * (c' + 1) = (a' + 1) * (b' + 1) * (c + 1) := by
        have h := hpoly_eq 1 hne1
        convert h using 1 <;> push_cast <;> ring
      exact ⟨hab4, hab2', h2eq⟩

theorem main_proof : ∀ a b c a' b' c' : ℂ,
    (∀ n : ℕ, c + n ≠ 0) → (∀ n : ℕ, c' + n ≠ 0) →
    (gauss a b c = (gauss a' b' c').subst (X * (1 - X) : PowerSeries ℂ) ↔
      (a * b = 0 ∧ a' * b' = 0) ∨
      (2 * c = a + b + 1 ∧ a * b * c' = a' * b' * c ∧
        (((a + 2) * (b + 2) = 0 ∧ (a' + 1) * (b' + 1) = 0) ∨
         ((a + 4) * (b + 4) = 0 ∧ (a' + 2) * (b' + 2) = 0 ∧
          (a + 2) * (b + 2) * (c' + 1) = (a' + 1) * (b' + 1) * (c + 1))))) :=
  fun _ _ _ _ _ _ hc hc' => ⟨forward_dir hc hc', reverse_dir hc hc'⟩

end OMA.P_mo_151747_c2

theorem OMA.solution : type_of% @OMA.S_mo_151747_c2.main :=
  OMA.P_mo_151747_c2.main_proof


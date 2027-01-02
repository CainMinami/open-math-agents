import OMAReductions.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

-- Problem: do-balance-gap-records-for-four-p-th-powers-always-increase-p-0088.R2.H1
-- Credit: @knewberg
-- Formalizes the p ≥ 21 short-shell counting proof outlined by @minimumnz (LTS notes #3404726–#3404728).

open OMA.S_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088
open OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R2
open scoped BigOperators

namespace P0088H1

open scoped Classical

/-! ## Section 1: Elementary Power, Log, Bernoulli, and Parameter Helpers -/

lemma rpow_inv_le_of_le_pow {r q : ℝ} {n : ℕ} (hn : n ≠ 0) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (h : r ≤ q ^ n) : r ^ ((1 : ℝ) / n) ≤ q := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  calc r ^ ((1 : ℝ) / n) ≤ (q ^ n) ^ ((1 : ℝ) / n) :=
        Real.rpow_le_rpow hr h (by positivity)
    _ = q := by
        rw [← Real.rpow_natCast q n, ← Real.rpow_mul hq]
        simp [hn'.ne']

lemma le_rpow_inv_of_pow_le {r q : ℝ} {n : ℕ} (hn : n ≠ 0) (hq : 0 ≤ q)
    (h : q ^ n ≤ r) : q ≤ r ^ ((1 : ℝ) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  calc q = (q ^ n) ^ ((1 : ℝ) / n) := by
        rw [← Real.rpow_natCast q n, ← Real.rpow_mul hq]
        simp [hn'.ne']
    _ ≤ r ^ ((1 : ℝ) / n) :=
        Real.rpow_le_rpow (pow_nonneg hq n) h (by positivity)

lemma rpow_neg_inv_eq {x : ℝ} (hx : 0 ≤ x) {p : ℝ} :
    x ^ (-(1 : ℝ) / p) = (x ^ ((1 : ℝ) / p))⁻¹ := by
  rw [neg_div, Real.rpow_neg hx]

lemma one_add_mul_le_pow_real {u : ℝ} (hu : 0 ≤ u) (p : ℕ) :
    1 + (p : ℝ) * u ≤ (1 + u) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    push_cast
    rw [pow_succ]
    have h1 : 0 ≤ 1 + u := by linarith
    have hpu : 0 ≤ (p : ℝ) * u ^ 2 := by positivity
    calc 1 + ((p : ℝ) + 1) * u
        ≤ (1 + (p : ℝ) * u) * (1 + u) := by nlinarith [hpu]
      _ ≤ (1 + u) ^ p * (1 + u) := mul_le_mul_of_nonneg_right ih h1

lemma one_sub_pow_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (p : ℕ) :
    (p : ℝ) * u / (1 + (p : ℝ) * u) ≤ 1 - (1 - u) ^ p := by
  have hden : 0 < 1 + (p : ℝ) * u := by positivity
  rw [div_le_iff₀ hden]
  have hber : 1 + (p : ℝ) * u ≤ (1 + u) ^ p := one_add_mul_le_pow_real hu0 p
  have h1 : (1 - u) ^ p * (1 + (p : ℝ) * u) ≤ 1 := by
    calc (1 - u) ^ p * (1 + (p : ℝ) * u)
        ≤ (1 - u) ^ p * (1 + u) ^ p :=
          mul_le_mul_of_nonneg_left hber (pow_nonneg (by linarith) p)
      _ = ((1 - u) * (1 + u)) ^ p := (mul_pow _ _ _).symm
      _ = (1 - u ^ 2) ^ p := by ring
      _ ≤ 1 ^ p := pow_le_pow_left₀ (by nlinarith) (by nlinarith) p
      _ = 1 := one_pow p
  linarith

lemma pow_sub_pow_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {p : ℕ} (hp : 1 ≤ p) :
    (p : ℝ) * a ^ (p - 1) * (b - a) ≤ b ^ p - a ^ p ∧
      b ^ p - a ^ p ≤ (p : ℝ) * b ^ (p - 1) * (b - a) := by
  have hgeom : b ^ p - a ^ p = (∑ i ∈ Finset.range p, b ^ i * a ^ (p - 1 - i)) * (b - a) := by
    exact (geom_sum₂_mul b a p).symm
  rw [hgeom]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  constructor
  · apply mul_le_mul_of_nonneg_right _ hba
    calc (p : ℝ) * a ^ (p - 1)
        = ∑ _i ∈ Finset.range p, a ^ (p - 1) := by simp
      _ ≤ ∑ i ∈ Finset.range p, b ^ i * a ^ (p - 1 - i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hip : i ≤ p - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          calc a ^ (p - 1) = a ^ (i + (p - 1 - i)) := by rw [Nat.add_sub_of_le hip]
            _ = a ^ i * a ^ (p - 1 - i) := pow_add _ _ _
            _ ≤ b ^ i * a ^ (p - 1 - i) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab i) (pow_nonneg ha _)
  · apply mul_le_mul_of_nonneg_right _ hba
    calc ∑ i ∈ Finset.range p, b ^ i * a ^ (p - 1 - i)
        ≤ ∑ _i ∈ Finset.range p, b ^ (p - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hip : i ≤ p - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          calc b ^ i * a ^ (p - 1 - i)
              ≤ b ^ i * b ^ (p - 1 - i) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg (ha.trans hab) _)
            _ = b ^ (i + (p - 1 - i)) := (pow_add _ _ _).symm
            _ = b ^ (p - 1) := by rw [Nat.add_sub_of_le hip]
      _ = (p : ℝ) * b ^ (p - 1) := by simp

lemma pow_add_ge_quad {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) {p : ℕ} (hp : 2 ≤ p) :
    a ^ p + (p : ℝ) * a ^ (p - 1) * h +
      ((p : ℝ) * ((p : ℝ) - 1) / 2) * a ^ (p - 2) * h ^ 2 ≤ (a + h) ^ p := by
  induction p, hp using Nat.le_induction with
  | base =>
    simp only [Nat.reduceSub, pow_one, pow_zero, Nat.cast_ofNat]
    nlinarith
  | succ p hp ih =>
    have hp1 : 1 ≤ p := by omega
    have hsub1 : p + 1 - 1 = p := by omega
    have hsub2 : p + 1 - 2 = p - 1 := by omega
    rw [hsub1, hsub2, pow_succ (a + h) p]
    have hstep := mul_le_mul_of_nonneg_right ih (add_nonneg ha hh)
    have hpow : a ^ p = a * a ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ']
    have hpow2 : a ^ (p - 1) = a * a ^ (p - 2) := by
      conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_succ']
    have hcast : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hcoeff : ((p : ℝ) * ((p : ℝ) - 1) / 2) * a ^ (p - 2) * h ^ 2 * a =
        ((p : ℝ) * ((p : ℝ) - 1) / 2) * a ^ (p - 1) * h ^ 2 := by
      rw [hpow2]; ring
    have hmid : (p : ℝ) * a ^ (p - 1) * h * h = (p : ℝ) * a ^ (p - 1) * h ^ 2 := by ring
    have htop : a ^ p * a = a ^ (p + 1) := by rw [pow_succ]
    have hlin : (p : ℝ) * a ^ (p - 1) * h * a = (p : ℝ) * a ^ p * h := by rw [hpow]; ring
    have hnn3 : 0 ≤ ((p : ℝ) * ((p : ℝ) - 1) / 2) * a ^ (p - 2) * h ^ 2 * h := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith) (pow_nonneg ha _)) (sq_nonneg h)) hh
    linarith [hstep, hcoeff, hmid, htop, hlin, hnn3]

lemma rpow_inv_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {p : ℕ} (hp : 1 ≤ p) :
    (b - a) / ((p : ℝ) * b ^ (1 - (1 : ℝ) / p)) ≤
      b ^ ((1 : ℝ) / p) - a ^ ((1 : ℝ) / p) := by
  by_cases hb : b = 0
  · subst hb
    have ha0 : a = 0 := le_antisymm hab ha
    subst ha0; simp
  have hbpos : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hden : 0 < (p : ℝ) * b ^ (1 - (1 : ℝ) / p) := by positivity
  rw [div_le_iff₀ hden]
  set x := a ^ ((1 : ℝ) / p)
  set y := b ^ ((1 : ℝ) / p)
  have hx : 0 ≤ x := Real.rpow_nonneg ha _
  have hxy : x ≤ y := Real.rpow_le_rpow ha hab (by positivity)
  have hxp : x ^ p = a := by
    rw [← Real.rpow_natCast x p, ← Real.rpow_mul ha]
    simp [hp_pos.ne']
  have hyp : y ^ p = b := by
    rw [← Real.rpow_natCast y p, ← Real.rpow_mul hbpos.le]
    simp [hp_pos.ne']
  have hpow_y : y ^ (p - 1) = b ^ (1 - (1 : ℝ) / p) := by
    rw [← Real.rpow_natCast y (p - 1), ← Real.rpow_mul hbpos.le]
    congr 1
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hp
    rw [hcast]
    field_simp
  have hbd := (pow_sub_pow_bounds hx hxy hp).2
  rw [hxp, hyp, hpow_y] at hbd
  linarith

lemma one_sub_rpow_neg_le {x : ℝ} (hx : 1 ≤ x) {p : ℕ} (hp : 1 ≤ p) :
    1 - x ^ (-(1 : ℝ) / p) ≤ Real.log x / p := by
  have hxpos : 0 < x := by linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have heq : x ^ (-(1 : ℝ) / p) = Real.exp (-(Real.log x / p)) := by
    rw [Real.rpow_def_of_pos hxpos]
    congr 1; ring
  rw [heq]
  linarith [Real.add_one_le_exp (-(Real.log x / p))]

lemma log_four_lt_14 : Real.log 4 < (14 : ℝ) / 10 := by
  have h4 : (4 : ℝ) < Real.exp ((14 : ℝ) / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 14 / 10) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4

lemma log_201_100_lt : Real.log ((201 : ℝ) / 100) < (71 : ℝ) / 100 := by
  have h : ((201 : ℝ) / 100) < Real.exp ((71 : ℝ) / 100) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 71 / 100) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h

lemma log_three_lt_11 : Real.log 3 < (11 : ℝ) / 10 := by
  have h : (3 : ℝ) < Real.exp ((11 : ℝ) / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h

lemma log_four_lt_14_via_two : Real.log 4 < (14 : ℝ) / 10 := by
  exact log_four_lt_14

lemma one_add_rpow_le_add_rpow {x α : ℝ} (hx : 0 ≤ x) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (1 + x) ^ α ≤ 1 + x ^ α := by
  by_cases hx0 : x = 0
  · subst hx0; rw [add_zero, Real.one_rpow]; linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) α]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hsum : 0 < 1 + x := by linarith
  have h1 : (1 : ℝ) ≤ (1 + x) ^ (1 - α) := Real.one_le_rpow (by linarith) (by linarith)
  have h2 : x ^ (1 - α) ≤ (1 + x) ^ (1 - α) := Real.rpow_le_rpow hx (by linarith) (by linarith)
  have hmul : (1 + x) ^ α * (1 + x) ^ (1 - α) = 1 + x := by
    rw [← Real.rpow_add hsum]; simp
  have hxmul : x ^ α * x ^ (1 - α) = x := by
    rw [← Real.rpow_add hxpos]; simp
  have hrhs : 1 + x ≤ (1 + x ^ α) * (1 + x) ^ (1 - α) := by
    calc 1 + x = 1 + x ^ α * x ^ (1 - α) := by rw [hxmul]
      _ ≤ 1 * (1 + x) ^ (1 - α) + x ^ α * (1 + x) ^ (1 - α) := by
          have := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx α)
          linarith
      _ = (1 + x ^ α) * (1 + x) ^ (1 - α) := by ring
  nlinarith [Real.rpow_pos_of_pos hsum (1 - α)]

lemma e_ge_and_rho_gt {p e : ℕ} (hp : 21 ≤ p) (he : 0 < e) (h : e ^ p ≤ 4 * (e - 1) ^ p) :
    (7 : ℝ) / 10 < (e : ℝ) / (p : ℝ) ∧ 16 ≤ e := by
  have h2 : 2 ≤ e := by
    by_contra hlt
    have he1 : e = 1 := by omega
    subst he1; simp [show p ≠ 0 by omega] at h
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hem1_pos : (0 : ℝ) < (e - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hpow_r : ((e : ℝ)) ^ p ≤ 4 * ((e - 1 : ℕ) : ℝ) ^ p := by exact_mod_cast h
  have hsub : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ e)
  have hber : (p : ℝ) / (e : ℝ) ≤ (1 + (p : ℝ) / (e : ℝ)) - 1 := by linarith
  have hratio : (1 - 1 / (e : ℝ)) ^ p ≥ 1 / 4 := by
    rw [show 1 - 1 / (e : ℝ) = ((e : ℝ) - 1) / (e : ℝ) by field_simp, div_pow, ← hsub]
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (pow_pos he_pos p)]
    linarith
  have h1 : (p : ℝ) * (1 / (e : ℝ)) / (1 + (p : ℝ) * (1 / (e : ℝ))) ≤ 3 / 4 := by
    linarith [one_sub_pow_ge (u := 1 / (e : ℝ)) (by positivity)
      (by rw [div_le_one he_pos]; exact_mod_cast (by omega : 1 ≤ e)) p]
  -- Stronger bound via log 4 < 1.4:
  have hlog : (p : ℝ) / (e : ℝ) < Real.log 4 := by
    have hdiv : ((e : ℝ) / ((e : ℝ) - 1)) ^ p ≤ 4 := by
      rw [div_pow, ← hsub]
      exact (div_le_iff₀ (pow_pos hem1_pos p)).mpr hpow_r
    have hlog1 : (p : ℝ) * Real.log ((e : ℝ) / ((e : ℝ) - 1)) ≤ Real.log 4 := by
      have hpos : 0 < (e : ℝ) / ((e : ℝ) - 1) := div_pos he_pos (by linarith [hsub ▸ hem1_pos])
      calc (p : ℝ) * Real.log ((e : ℝ) / ((e : ℝ) - 1))
          = Real.log (((e : ℝ) / ((e : ℝ) - 1)) ^ p) := (Real.log_pow _ _).symm
        _ ≤ Real.log 4 := Real.log_le_log (pow_pos hpos p) hdiv
    have hlog_lb : 1 / (e : ℝ) < Real.log ((e : ℝ) / ((e : ℝ) - 1)) := by
      have he1_pos : 0 < (e : ℝ) - 1 := by linarith [hsub ▸ hem1_pos]
      have hne : -(1 / (e : ℝ)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero he_pos.ne')
      have hlt : 1 - 1 / (e : ℝ) < Real.exp (-(1 / (e : ℝ))) := by
        linarith [Real.add_one_lt_exp hne]
      have hinv : Real.exp (1 / (e : ℝ)) < (e : ℝ) / ((e : ℝ) - 1) := by
        have hpos1 : 0 < 1 - 1 / (e : ℝ) := by
          rw [show 1 - 1 / (e : ℝ) = ((e : ℝ) - 1) / (e : ℝ) by field_simp]; positivity
        have hrew : ((e : ℝ) / ((e : ℝ) - 1)) = (1 - 1 / (e : ℝ))⁻¹ := by field_simp
        rw [hrew, show Real.exp (1 / (e : ℝ)) = (Real.exp (-(1 / (e : ℝ))))⁻¹ by
          rw [Real.exp_neg, inv_inv]]
        exact inv_strictAnti₀ hpos1 hlt
      exact (Real.lt_log_iff_exp_lt (div_pos he_pos he1_pos)).mpr hinv
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hmul : (p : ℝ) / (e : ℝ) < (p : ℝ) * Real.log ((e : ℝ) / ((e : ℝ) - 1)) := by
      have := mul_lt_mul_of_pos_left hlog_lb hp_pos
      simpa [div_eq_mul_inv] using this
    exact hmul.trans_le hlog1
  have hlog4 := log_four_lt_14
  have hrho : (7 : ℝ) / 10 < (e : ℝ) / (p : ℝ) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ he_pos] at hlog
    have : (p : ℝ) < (14 : ℝ) / 10 * (e : ℝ) := by nlinarith
    rw [lt_div_iff₀ hp_pos]
    linarith
  have he16 : 16 ≤ e := by
    by_contra hlt
    have hp_r : (21 : ℝ) ≤ p := by exact_mod_cast hp
    have he_r : (e : ℝ) ≤ 15 := by exact_mod_cast (by omega : e ≤ 15)
    -- At e ≤ 15, (e/(e-1))^p ≥ (15/14)^21 > 4!
    have hmono : ((15 : ℝ) / 14) ^ 21 ≤ ((e : ℝ) / ((e : ℝ) - 1)) ^ p := by
      have he1_pos : 0 < (e : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ e by exact_mod_cast h2]
      have hbase : (15 : ℝ) / 14 ≤ (e : ℝ) / ((e : ℝ) - 1) := by
        rw [div_le_div_iff₀ (by norm_num) he1_pos]; linarith
      calc ((15 : ℝ) / 14) ^ 21
          ≤ ((15 : ℝ) / 14) ^ p := pow_le_pow_right₀ (by norm_num) hp
        _ ≤ ((e : ℝ) / ((e : ℝ) - 1)) ^ p := pow_le_pow_left₀ (by norm_num) hbase p
    have hbig : (4 : ℝ) < ((15 : ℝ) / 14) ^ 21 := by norm_num
    have hdiv : ((e : ℝ) / ((e : ℝ) - 1)) ^ p ≤ 4 := by
      rw [div_pow, ← hsub]
      exact (div_le_iff₀ (pow_pos hem1_pos p)).mpr hpow_r
    linarith
  exact ⟨hrho, he16⟩

lemma s_gt_887 {s : ℝ} (hs : (7 : ℝ) / 10 < s ^ 3) : (887 : ℝ) / 1000 < s := by
  have h : ((887 : ℝ) / 1000) ^ 3 < s ^ 3 := by
    have : ((887 : ℝ) / 1000) ^ 3 < (7 : ℝ) / 10 := by norm_num
    linarith
  by_contra hle
  push Not at hle
  have : s ^ 3 ≤ ((887 : ℝ) / 1000) ^ 3 := by
    by_cases hs0 : 0 ≤ s
    · exact pow_le_pow_left₀ hs0 hle 3
    · have : s ^ 3 < 0 := Odd.pow_neg (by decide) (lt_of_not_ge hs0)
      linarith [show (0 : ℝ) < ((887 : ℝ) / 1000) ^ 3 by norm_num]
  linarith

lemma shell_fits_in_gap {p e : ℕ} (hp : 21 ≤ p) (he : 16 ≤ e)
    (s : ℝ) (hs : s ^ 3 = (e : ℝ) / (p : ℝ)) (hs_pos : 0 < s) (hs_lb : (7 : ℝ) / 10 < s ^ 3) :
    let Δ : ℝ := (e : ℝ) ^ p / (400 * s ^ 4)
    e ^ p + ⌊Δ⌋₊ < (e + 1) ^ p := by
  intro Δ
  have he_pos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hΔ_nonneg : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hE_eq : (e : ℝ) = (p : ℝ) * s ^ 3 := by
    rw [hs]; field_simp
  have hΔ_lt : Δ < (p : ℝ) * (e : ℝ) ^ (p - 1) := by
    have hpow : (e : ℝ) ^ p = (e : ℝ) * (e : ℝ) ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
    dsimp [Δ]
    rw [hpow]
    conv_lhs => rw [show (e : ℝ) * (e : ℝ) ^ (p - 1) = (p : ℝ) * s ^ 3 * (e : ℝ) ^ (p - 1) by rw [← hE_eq]]
    have h400 : 1 < 400 * s := by
      have := s_gt_887 hs_lb
      linarith
    have hsimp : (p : ℝ) * s ^ 3 * (e : ℝ) ^ (p - 1) / (400 * s ^ 4) =
        (p : ℝ) * (e : ℝ) ^ (p - 1) / (400 * s) := by field_simp
    rw [hsimp]
    exact div_lt_self (by positivity) h400
  have hgap : (p : ℝ) * (e : ℝ) ^ (p - 1) ≤ ((e + 1 : ℕ) : ℝ) ^ p - (e : ℝ) ^ p := by
    have hcast : ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have := (pow_sub_pow_bounds he_pos.le (by linarith : (e : ℝ) ≤ (e : ℝ) + 1) (by omega : 1 ≤ p)).1
    linarith
  have hfl : (⌊Δ⌋₊ : ℝ) ≤ Δ := Nat.floor_le hΔ_nonneg
  have hreal : ((e ^ p + ⌊Δ⌋₊ : ℕ) : ℝ) < (((e + 1) ^ p : ℕ) : ℝ) := by
    push_cast at hgap ⊢; linarith
  exact_mod_cast hreal

/-! ## Section 2: Candidate Lower Bound `F_lb(s)` and Monotonicity -/

noncomputable def F_lb (s : ℝ) : ℝ :=
  let E : ℝ := 21 * s ^ 3
  let X : ℝ := E * (400 * s ^ 4) ^ (-(1 : ℝ) / 21)
  let t : ℝ := X / 21
  let q : ℝ := (4 + t) ^ ((1 : ℝ) / 21)
  7 * (X - 1) ^ 3 / (q ^ 3 * E * (E + 1) * s ^ 2 * 21)

lemma F_lb_ge_of_rat {s u_lo u_hi q_hi : ℝ}
    (hs : 0 < s) (hu_lo : 0 < u_lo) (hu_hi : 0 < u_hi) (hq_hi : 0 < q_hi)
    (h1 : u_lo ^ 21 ≤ 400 * s ^ 4)
    (h2 : 400 * s ^ 4 ≤ u_hi ^ 21)
    (h3 : 4 + s ^ 3 / u_lo ≤ q_hi ^ 21)
    (hX_gt : 1 < 21 * s ^ 3 / u_hi) :
    let E := 21 * s ^ 3
    let X_lo := E / u_hi
    7 * (X_lo - 1) ^ 3 / (q_hi ^ 3 * E * (E + 1) * s ^ 2 * 21) ≤ F_lb s := by
  intro E X_lo
  unfold F_lb
  dsimp only
  have hE_pos : 0 < E := by dsimp [E]; positivity
  set X : ℝ := E * (400 * s ^ 4) ^ (-(1 : ℝ) / 21)
  set t : ℝ := X / 21
  set q : ℝ := (4 + t) ^ ((1 : ℝ) / 21)
  have hu_ge : u_lo ≤ (400 * s ^ 4) ^ ((1 : ℝ) / 21) :=
    le_rpow_inv_of_pow_le (by decide : (21 : ℕ) ≠ 0) hu_lo.le h1
  have hu_le : (400 * s ^ 4) ^ ((1 : ℝ) / 21) ≤ u_hi :=
    rpow_inv_le_of_le_pow (by decide : (21 : ℕ) ≠ 0) (by positivity) hu_hi.le h2
  have hX_ge : X_lo ≤ X := by
    dsimp [X_lo, X]
    rw [rpow_neg_inv_eq (by positivity), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hE_pos.le (by linarith) hu_le
  have hX_le : X ≤ E / u_lo := by
    dsimp [X]
    rw [rpow_neg_inv_eq (by positivity), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hE_pos.le hu_lo hu_ge
  have ht_le : t ≤ s ^ 3 / u_lo := by
    dsimp [t]
    have : E / u_lo / 21 = s ^ 3 / u_lo := by dsimp [E]; field_simp
    linarith [div_le_div_of_nonneg_right hX_le (by norm_num : (0 : ℝ) ≤ 21)]
  have hq_le : q ≤ q_hi := by
    dsimp [q]
    apply rpow_inv_le_of_le_pow (by decide : (21 : ℕ) ≠ 0) (by
      have : 0 ≤ X := by dsimp [X]; positivity
      have : 0 ≤ t := by dsimp [t]; linarith
      linarith) hq_hi.le
    linarith
  have hq_pos : 0 < q := by
    dsimp [q]
    have : 0 ≤ t := by dsimp [t, X]; positivity
    positivity
  have hnum : 7 * (X_lo - 1) ^ 3 ≤ 7 * (X - 1) ^ 3 := by
    gcongr
  have hden_le : q ^ 3 * E * (E + 1) * s ^ 2 * 21 ≤ q_hi ^ 3 * E * (E + 1) * s ^ 2 * 21 := by
    gcongr
  have hden_pos : 0 < q ^ 3 * E * (E + 1) * s ^ 2 * 21 := by positivity
  exact div_le_div₀ (by
    have : 0 ≤ X - 1 := by linarith
    positivity) hnum hden_pos hden_le

lemma F_lb_rewrite {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s) :
    let E : ℝ := (p : ℝ) * s ^ 3
    let X : ℝ := E * (400 * s ^ 4) ^ (-(1 : ℝ) / p)
    let t : ℝ := X / p
    let q : ℝ := (4 + t) ^ ((1 : ℝ) / p)
    7 * (X - 1) ^ 3 / (q ^ 3 * E * (E + 1) * s ^ 2 * p) =
      7 * (E / (E + 1)) * (1 - 1 / X) ^ 3 *
        (400 : ℝ) ^ (-(3 : ℝ) / p + 3 / (p : ℝ) ^ 2) *
        s ^ ((1 : ℝ) - 21 / p + 12 / (p : ℝ) ^ 2) *
        (1 + 4 / t) ^ (-(3 : ℝ) / p) := by
  intro E X t q
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have h1X : (X - 1) ^ 3 = X ^ 3 * (1 - 1 / X) ^ 3 := by
    rw [← mul_pow]; congr 1; field_simp
  have hX3 : X ^ 3 = E ^ 3 * (400 : ℝ) ^ (-(3 : ℝ) / p) * s ^ (-(12 : ℝ) / p) := by
    dsimp [X]
    rw [mul_pow, ← Real.rpow_natCast ((400 * s ^ 4) ^ _) 3, ← Real.rpow_mul (by positivity)]
    rw [show (-(1 : ℝ) / p) * (3 : ℕ) = -(3 : ℝ) / p by push_cast; ring]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 400) (by positivity)]
    rw [← Real.rpow_natCast s 4, ← Real.rpow_mul hs.le]
    rw [show (4 : ℕ) * (-(3 : ℝ) / p) = -(12 : ℝ) / p by push_cast; ring]
    ring
  have hq3 : (q ^ 3)⁻¹ = t ^ (-(3 : ℝ) / p) * (1 + 4 / t) ^ (-(3 : ℝ) / p) := by
    dsimp [q]
    have h4t : 4 + t = t * (1 + 4 / t) := by field_simp; ring
    rw [h4t, Real.mul_rpow ht_pos.le (by positivity), mul_pow, mul_inv]
    congr 1 <;>
    · rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
          ← Real.rpow_neg (by positivity)]
      congr 1; push_cast; ring
  have ht_eq : t = s ^ 3 * (400 : ℝ) ^ (-(1 : ℝ) / p) * s ^ (-(4 : ℝ) / p) := by
    dsimp [t, X, E]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 400) (by positivity),
        ← Real.rpow_natCast s 4, ← Real.rpow_mul hs.le]
    rw [show (4 : ℕ) * (-(1 : ℝ) / p) = -(4 : ℝ) / p by push_cast; ring]
    field_simp
  have ht3 : t ^ (-(3 : ℝ) / p) =
      s ^ (-(9 : ℝ) / p) * (400 : ℝ) ^ (3 / (p : ℝ) ^ 2) * s ^ (12 / (p : ℝ) ^ 2) := by
    rw [ht_eq, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs.le,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 400),
        ← Real.rpow_mul hs.le]
    have h1 : (3 : ℕ) * (-(3 : ℝ) / p) = -(9 : ℝ) / p := by push_cast; ring
    have h2 : (-(1 : ℝ) / p) * (-(3 : ℝ) / p) = 3 / (p : ℝ) ^ 2 := by ring
    have h3 : (-(4 : ℝ) / p) * (-(3 : ℝ) / p) = 12 / (p : ℝ) ^ 2 := by ring
    rw [h1, h2, h3]
  have hEratio : E ^ 3 / (E * (E + 1) * s ^ 2 * p) = (E / (E + 1)) * s := by
    dsimp [E]; field_simp
  have h400 : (400 : ℝ) ^ (-(3 : ℝ) / p) * (400 : ℝ) ^ (3 / (p : ℝ) ^ 2) =
      (400 : ℝ) ^ (-(3 : ℝ) / p + 3 / (p : ℝ) ^ 2) :=
    (Real.rpow_add (by norm_num : (0 : ℝ) < 400) _ _).symm
  have hs_pow : s * s ^ (-(12 : ℝ) / p) * s ^ (-(9 : ℝ) / p) * s ^ (12 / (p : ℝ) ^ 2) =
      s ^ ((1 : ℝ) - 21 / p + 12 / (p : ℝ) ^ 2) := by
    have h0 : s * s ^ (-(12 : ℝ) / p) * s ^ (-(9 : ℝ) / p) * s ^ (12 / (p : ℝ) ^ 2) =
        s ^ (1 : ℝ) * s ^ (-(12 : ℝ) / p) * s ^ (-(9 : ℝ) / p) * s ^ (12 / (p : ℝ) ^ 2) := by
      rw [Real.rpow_one]
    rw [h0, ← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1; ring
  calc 7 * (X - 1) ^ 3 / (q ^ 3 * E * (E + 1) * s ^ 2 * p)
      = 7 * (E ^ 3 / (E * (E + 1) * s ^ 2 * p)) * (1 - 1 / X) ^ 3 *
          ((400 : ℝ) ^ (-(3 : ℝ) / p) * s ^ (-(12 : ℝ) / p)) * (q ^ 3)⁻¹ := by
        rw [h1X, hX3]; field_simp
    _ = 7 * (E / (E + 1)) * (1 - 1 / X) ^ 3 *
          ((400 : ℝ) ^ (-(3 : ℝ) / p) * (400 : ℝ) ^ (3 / (p : ℝ) ^ 2)) *
          (s * s ^ (-(12 : ℝ) / p) * s ^ (-(9 : ℝ) / p) * s ^ (12 / (p : ℝ) ^ 2)) *
          (1 + 4 / t) ^ (-(3 : ℝ) / p) := by
        rw [hEratio, hq3, ht3]; ring
    _ = _ := by rw [h400, hs_pow]

lemma t_gt_half {p : ℕ} (hp : 21 ≤ p) {s : ℝ} (hs : (69 : ℝ) / 100 < s ^ 3) :
    (1 : ℝ) / 2 < (p : ℝ) * s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / p) / p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := by
    by_contra hle; push Not at hle
    linarith [Odd.pow_nonpos (by decide : Odd 3) hle]
  have hrew : (p : ℝ) * s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / p) / p =
      s ^ (3 - 4 / (p : ℝ)) * (400 : ℝ) ^ (-(1 : ℝ) / p) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 400) (by positivity),
        ← Real.rpow_natCast s 4, ← Real.rpow_mul hs_pos.le]
    have hs3 : s ^ 3 * s ^ ((4 : ℕ) * (-(1 : ℝ) / p)) = s ^ (3 - 4 / (p : ℝ)) := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs_pos]
      congr 1; push_cast; ring
    have hmul_eq : (p : ℝ) * s ^ 3 * ((400 : ℝ) ^ (-(1 : ℝ) / p) * s ^ ((4 : ℕ) * (-(1 : ℝ) / p))) / p =
        (s ^ 3 * s ^ ((4 : ℕ) * (-(1 : ℝ) / p))) * (400 : ℝ) ^ (-(1 : ℝ) / p) := by
      field_simp
    rw [hmul_eq, hs3]
  rw [hrew]
  have hs_lb : (69 : ℝ) / 100 ≤ s ^ (3 - 4 / (p : ℝ)) := by
    by_cases h1 : s ≤ 1
    · calc (69 : ℝ) / 100 ≤ s ^ 3 := hs.le
        _ = s ^ (3 : ℝ) := (Real.rpow_natCast s 3).symm
        _ ≤ s ^ (3 - 4 / (p : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hs_pos h1 (by
            have : (0 : ℝ) < 4 / p := by positivity
            linarith)
    · push Not at h1
      calc (69 : ℝ) / 100 ≤ 1 := by norm_num
        _ ≤ s ^ (3 - 4 / (p : ℝ)) := Real.one_le_rpow h1.le (by
            have : (4 : ℝ) / p ≤ 4 / 21 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hp)
            linarith)
  have h400_lb : (3 : ℝ) / 4 ≤ (400 : ℝ) ^ (-(1 : ℝ) / p) := by
    have h400_21 : (400 : ℝ) ^ (-(1 : ℝ) / 21) ≤ (400 : ℝ) ^ (-(1 : ℝ) / p) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (1 : ℝ) / p ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
        rw [neg_div, neg_div]
        linarith)
    have hbase : (3 : ℝ) / 4 ≤ (400 : ℝ) ^ (-(1 : ℝ) / 21) := by
      rw [rpow_neg_inv_eq (by norm_num), le_inv_comm₀ (by norm_num) (by positivity)]
      exact rpow_inv_le_of_le_pow (by decide : (21 : ℕ) ≠ 0) (by norm_num) (by norm_num) (by norm_num)
    exact hbase.trans h400_21
  nlinarith

lemma F_lb_le_norm {p : ℕ} (hp : 21 ≤ p) {s : ℝ} (hs : (7 : ℝ) / 10 < s ^ 3) :
    let E : ℝ := (p : ℝ) * s ^ 3
    let X : ℝ := E * (400 * s ^ 4) ^ (-(1 : ℝ) / p)
    let t : ℝ := X / p
    let q : ℝ := (4 + t) ^ ((1 : ℝ) / p)
    F_lb s ≤ 7 * (X - 1) ^ 3 / (q ^ 3 * E * (E + 1) * s ^ 2 * p) := by
  intro E X t q
  have hs_pos : 0 < s := by
    by_contra hle; push Not at hle
    linarith [Odd.pow_nonpos (by decide : Odd 3) hle]
  have h400s4 : 1 < 400 * s ^ 4 := by
    have hs887 := s_gt_887 hs
    nlinarith [pow_pos hs_pos 2]
  have hp_r : (21 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hE_le : 21 * s ^ 3 ≤ E := by dsimp [E]; nlinarith [pow_pos hs_pos 3]
  have hX_rew : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / n) / n =
        s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / n) := by
    intro n hn; have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); field_simp
  set t21 : ℝ := 21 * s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / 21) / 21
  set X21 : ℝ := 21 * s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / 21)
  set E21 : ℝ := 21 * s ^ 3
  have ht21_gt : (1 : ℝ) / 2 < t21 := t_gt_half (by decide : 21 ≤ 21) (by linarith)
  have ht_ge : t21 ≤ t := by
    dsimp [t21, t, X, E]
    have h21_eq : (21 : ℝ) * s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / 21) / 21 =
        s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / 21) := by simpa using hX_rew 21 (by decide)
    rw [h21_eq, hX_rew p (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le h400s4.le (by
      have : (1 : ℝ) / p ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) hp_r
      rw [neg_div, neg_div]
      linarith)
  have hX21_gt : 1 < X21 := by
    have : X21 = 21 * t21 := by dsimp [X21, t21]; ring
    linarith
  have hX_ge : X21 ≤ X := by
    have h1 : X21 = 21 * t21 := by dsimp [X21, t21]; ring
    have h2 : X = p * t := by dsimp [t]; field_simp
    rw [h1, h2]; nlinarith
  have hrw_p := F_lb_rewrite (p := p) (by omega) hs_pos
  have hrw_21 := F_lb_rewrite (p := 21) (by decide) hs_pos
  dsimp only at hrw_p hrw_21
  rw [hrw_p]
  unfold F_lb
  dsimp only
  have hrw_21' : 7 * (21 * s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / 21) - 1) ^ 3 /
      (((4 + 21 * s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / 21) / 21) ^ ((1 : ℝ) / 21)) ^ 3 *
        (21 * s ^ 3) * (21 * s ^ 3 + 1) * s ^ 2 * 21) =
      7 * (E21 / (E21 + 1)) * (1 - 1 / X21) ^ 3 *
        (400 : ℝ) ^ (-(3 : ℝ) / 21 + 3 / (21 : ℝ) ^ 2) *
        s ^ ((1 : ℝ) - 21 / 21 + 12 / (21 : ℝ) ^ 2) *
        (1 + 4 / t21) ^ (-(3 : ℝ) / 21) := by
    simpa [E21, X21, t21] using hrw_21
  rw [hrw_21']
  have hf1 : E21 / (E21 + 1) ≤ E / (E + 1) := by
    have hE21_pos : 0 < E21 := by dsimp [E21]; positivity
    have hE_pos : 0 < E := by dsimp [E]; positivity
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hf2 : (1 - 1 / X21) ^ 3 ≤ (1 - 1 / X) ^ 3 := by
    apply pow_le_pow_left₀
    · have : 1 / X21 < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    · have := one_div_le_one_div_of_le (by linarith : 0 < X21) hX_ge
      linarith
  have hf3 : (400 : ℝ) ^ (-(3 : ℝ) / 21 + 3 / (21 : ℝ) ^ 2) *
        s ^ ((1 : ℝ) - 21 / 21 + 12 / (21 : ℝ) ^ 2) ≤
      (400 : ℝ) ^ (-(3 : ℝ) / p + 3 / (p : ℝ) ^ 2) *
        s ^ ((1 : ℝ) - 21 / p + 12 / (p : ℝ) ^ 2) := by
    have hLpos : 0 < (400 : ℝ) ^ (-(3 : ℝ) / 21 + 3 / (21 : ℝ) ^ 2) *
        s ^ ((1 : ℝ) - 21 / 21 + 12 / (21 : ℝ) ^ 2) := by positivity
    have hRpos : 0 < (400 : ℝ) ^ (-(3 : ℝ) / p + 3 / (p : ℝ) ^ 2) *
        s ^ ((1 : ℝ) - 21 / p + 12 / (p : ℝ) ^ 2) := by positivity
    rw [← Real.exp_log hLpos, ← Real.exp_log hRpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by norm_num), Real.log_rpow hs_pos,
        Real.log_rpow (by norm_num), Real.log_rpow hs_pos]
    have hfact :
        ((-(3 : ℝ) / p + 3 / (p : ℝ) ^ 2) - (-(3 : ℝ) / 21 + 3 / (21 : ℝ) ^ 2)) * Real.log 400 +
        (((1 : ℝ) - 21 / p + 12 / (p : ℝ) ^ 2) - ((1 : ℝ) - 21 / 21 + 12 / (21 : ℝ) ^ 2)) * Real.log s =
        ((1 : ℝ) / 21 - 1 / p) *
          ((3 - 3 * ((1 : ℝ) / 21 + 1 / p)) * Real.log 400 +
           (21 - 12 * ((1 : ℝ) / 21 + 1 / p)) * Real.log s) := by ring
    suffices hnn : 0 ≤ ((1 : ℝ) / 21 - 1 / p) *
        ((3 - 3 * ((1 : ℝ) / 21 + 1 / p)) * Real.log 400 +
         (21 - 12 * ((1 : ℝ) / 21 + 1 / p)) * Real.log s) by linarith
    apply mul_nonneg
    · have : (1 : ℝ) / p ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) hp_r
      linarith
    · have hsum_le : (1 : ℝ) / 21 + 1 / p ≤ 2 / 21 := by
        have : (1 : ℝ) / p ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) hp_r
        linarith
      have hlog400 : 0 ≤ Real.log 400 := Real.log_nonneg (by norm_num)
      have hc1 : (19 : ℝ) / 7 ≤ 3 - 3 * ((1 : ℝ) / 21 + 1 / p) := by linarith
      have hc2_lo : 0 ≤ 21 - 12 * ((1 : ℝ) / 21 + 1 / p) := by linarith
      have hc2_hi : 21 - 12 * ((1 : ℝ) / 21 + 1 / p) ≤ 21 := by
        have : 0 ≤ (1 : ℝ) / 21 + 1 / p := by positivity
        linarith
      by_cases hs1 : 1 ≤ s
      · have hls : 0 ≤ Real.log s := Real.log_nonneg hs1
        have h1 : 0 ≤ (3 - 3 * ((1 : ℝ) / 21 + 1 / p)) * Real.log 400 := mul_nonneg (by linarith only [hc1]) hlog400
        have h2 : 0 ≤ (21 - 12 * ((1 : ℝ) / 21 + 1 / p)) * Real.log s := mul_nonneg hc2_lo hls
        linarith only [h1, h2]
      · push Not at hs1
        have hls : Real.log s < 0 := Real.log_neg hs_pos hs1
        have hlog_s3 : Real.log ((7 : ℝ) / 10) ≤ 3 * Real.log s := by
          rw [show 3 * Real.log s = Real.log (s ^ 3) by rw [Real.log_pow]; ring]
          exact Real.log_le_log (by norm_num) hs.le
        have hkey : 0 ≤ (19 : ℝ) / 7 * Real.log 400 + 7 * Real.log ((7 : ℝ) / 10) := by
          have : 0 < Real.log ((400 : ℝ) ^ 19 * ((7 : ℝ) / 10) ^ 49) := by
            apply Real.log_pos; norm_num
          rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at this
          push_cast at this; linarith only [this]
        have h1 : (19 : ℝ) / 7 * Real.log 400 ≤ (3 - 3 * ((1 : ℝ) / 21 + 1 / p)) * Real.log 400 :=
          mul_le_mul_of_nonneg_right hc1 hlog400
        have h2 : 21 * Real.log s ≤ (21 - 12 * ((1 : ℝ) / 21 + 1 / p)) * Real.log s :=
          mul_le_mul_of_nonpos_right hc2_hi hls.le
        linarith only [h1, h2, hlog_s3, hkey]
  have hf4 : (1 + 4 / t21) ^ (-(3 : ℝ) / 21) ≤ (1 + 4 / t) ^ (-(3 : ℝ) / p) := by
    have hbase : 1 + 4 / t ≤ 1 + 4 / t21 := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 < t21) ht_ge
      linarith
    calc (1 + 4 / t21) ^ (-(3 : ℝ) / 21)
        ≤ (1 + 4 / t) ^ (-(3 : ℝ) / 21) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
      _ ≤ (1 + 4 / t) ^ (-(3 : ℝ) / p) :=
          Real.rpow_le_rpow_of_exponent_le (by
            have : 0 ≤ 4 / t := by positivity
            linarith) (by
            have : (3 : ℝ) / p ≤ 3 / 21 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp_r
            rw [neg_div, neg_div]
            linarith)
  have hp1 : 0 ≤ 7 * (E21 / (E21 + 1)) := by dsimp [E21]; positivity
  have hp2 : 0 ≤ (1 - 1 / X21) ^ 3 := by
    apply pow_nonneg
    have : 1 / X21 < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hp3 : 0 ≤ (400 : ℝ) ^ (-(3 : ℝ) / 21 + 3 / (21 : ℝ) ^ 2) *
        s ^ ((1 : ℝ) - 21 / 21 + 12 / (21 : ℝ) ^ 2) := by positivity
  have hp4 : 0 ≤ (1 + 4 / t21) ^ (-(3 : ℝ) / 21) := by positivity
  have h12 : 7 * (E21 / (E21 + 1)) * (1 - 1 / X21) ^ 3 ≤
      7 * (E / (E + 1)) * (1 - 1 / X) ^ 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num)) hf2 hp2 (by dsimp [E]; positivity)
  have h123 : 7 * (E21 / (E21 + 1)) * (1 - 1 / X21) ^ 3 *
        ((400 : ℝ) ^ (-(3 : ℝ) / 21 + 3 / (21 : ℝ) ^ 2) *
          s ^ ((1 : ℝ) - 21 / 21 + 12 / (21 : ℝ) ^ 2)) ≤
      7 * (E / (E + 1)) * (1 - 1 / X) ^ 3 *
        ((400 : ℝ) ^ (-(3 : ℝ) / p + 3 / (p : ℝ) ^ 2) *
          s ^ ((1 : ℝ) - 21 / p + 12 / (p : ℝ) ^ 2)) :=
    mul_le_mul h12 hf3 hp3 (mul_nonneg (by dsimp [E]; positivity) (hp2.trans hf2))
  have hfin := mul_le_mul h123 hf4 hp4 (mul_nonneg (mul_nonneg (by dsimp [E]; positivity) (hp2.trans hf2)) (by positivity))
  simpa only [E, X, t, mul_assoc] using hfin

lemma F_lb_mono {s₁ s₂ : ℝ} (hs₁ : (887 : ℝ) / 1000 ≤ s₁) (h12 : s₁ ≤ s₂) :
    F_lb s₁ ≤ F_lb s₂ := by
  have hs1p : 0 < s₁ := by linarith
  have hs2p : 0 < s₂ := by linarith
  unfold F_lb
  dsimp only
  have h1 := F_lb_rewrite (p := 21) (by decide) hs1p
  have h2 := F_lb_rewrite (p := 21) (by decide) hs2p
  dsimp only at h1 h2
  push_cast at h1 h2
  rw [h1, h2]
  have hE12 : 21 * s₁ ^ 3 ≤ 21 * s₂ ^ 3 := by gcongr
  have ht_eq : ∀ s : ℝ, 0 < s →
      21 * s ^ 3 * (400 * s ^ 4) ^ (-(1 : ℝ) / 21) / 21 =
        (400 : ℝ) ^ (-(1 : ℝ) / 21) * s ^ ((59 : ℝ) / 21) := by
    intro s hs
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 400) (by positivity),
        ← Real.rpow_natCast s 4, ← Real.rpow_mul hs.le]
    have hpow : s ^ 3 * s ^ ((4 : ℕ) * (-(1 : ℝ) / 21)) = s ^ ((59 : ℝ) / 21) := by
      rw [← Real.rpow_natCast s 3, ← Real.rpow_add hs]
      congr 1; push_cast; ring
    field_simp; rw [← hpow]; ring
  set t1 := 21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21) / 21
  set t2 := 21 * s₂ ^ 3 * (400 * s₂ ^ 4) ^ (-(1 : ℝ) / 21) / 21
  have ht12 : t1 ≤ t2 := by
    dsimp [t1, t2]; rw [ht_eq s₁ hs1p, ht_eq s₂ hs2p]
    gcongr
  have ht1_pos : 0 < t1 := by dsimp [t1]; positivity
  have hX1_gt : 1 < 21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21) := by
    have : (1 : ℝ) / 2 < t1 := by
      dsimp [t1]
      exact t_gt_half (by decide : 21 ≤ 21) (by
        have h887 : ((887 : ℝ) / 1000) ^ 3 ≤ s₁ ^ 3 := pow_le_pow_left₀ (by norm_num) hs₁ 3
        have h69 : (69 : ℝ) / 100 < ((887 : ℝ) / 1000) ^ 3 := by norm_num
        linarith)
    have : 21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21) = 21 * t1 := by dsimp [t1]; ring
    linarith
  have hX12 : 21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21) ≤
      21 * s₂ ^ 3 * (400 * s₂ ^ 4) ^ (-(1 : ℝ) / 21) := by
    have h1' : 21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21) = 21 * t1 := by dsimp [t1]; ring
    have h2' : 21 * s₂ ^ 3 * (400 * s₂ ^ 4) ^ (-(1 : ℝ) / 21) = 21 * t2 := by dsimp [t2]; ring
    linarith
  have hf1 : 21 * s₁ ^ 3 / (21 * s₁ ^ 3 + 1) ≤ 21 * s₂ ^ 3 / (21 * s₂ ^ 3 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hf2 : (1 - 1 / (21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21))) ^ 3 ≤
      (1 - 1 / (21 * s₂ ^ 3 * (400 * s₂ ^ 4) ^ (-(1 : ℝ) / 21))) ^ 3 := by
    apply pow_le_pow_left₀
    · have : 1 / (21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21)) < 1 :=
        (div_lt_one (by linarith)).mpr hX1_gt
      linarith
    · have := one_div_le_one_div_of_le (by linarith : 0 < 21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21)) hX12
      linarith
  have hf3 : s₁ ^ ((1 : ℝ) - 21 / 21 + 12 / (21 : ℝ) ^ 2) ≤
      s₂ ^ ((1 : ℝ) - 21 / 21 + 12 / (21 : ℝ) ^ 2) :=
    Real.rpow_le_rpow hs1p.le h12 (by norm_num)
  have hf4 : (1 + 4 / t1) ^ (-(3 : ℝ) / 21) ≤ (1 + 4 / t2) ^ (-(3 : ℝ) / 21) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) ht1_pos ht12]
  have hp2 : 0 ≤ (1 - 1 / (21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21))) ^ 3 := by
    apply pow_nonneg
    have : 1 / (21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21)) < 1 :=
      (div_lt_one (by linarith)).mpr hX1_gt
    linarith
  have hp2' : 0 ≤ (1 - 1 / (21 * s₂ ^ 3 * (400 * s₂ ^ 4) ^ (-(1 : ℝ) / 21))) ^ 3 := hp2.trans hf2
  have h12 : 7 * (21 * s₁ ^ 3 / (21 * s₁ ^ 3 + 1)) * (1 - 1 / (21 * s₁ ^ 3 * (400 * s₁ ^ 4) ^ (-(1 : ℝ) / 21))) ^ 3 ≤
      7 * (21 * s₂ ^ 3 / (21 * s₂ ^ 3 + 1)) * (1 - 1 / (21 * s₂ ^ 3 * (400 * s₂ ^ 4) ^ (-(1 : ℝ) / 21))) ^ 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num)) hf2 hp2 (by positivity)
  have h123 := mul_le_mul_of_nonneg_right h12 (by positivity : 0 ≤ (400 : ℝ) ^ (-(3 : ℝ) / 21 + 3 / (21 : ℝ) ^ 2))
  have h1234 := mul_le_mul h123 hf3 (by positivity) (by positivity)
  exact mul_le_mul h1234 hf4 (by positivity) (by positivity)

lemma F_lb_mono' {s₁ s₂ : ℝ} (hs₁ : (887 : ℝ) / 1000 ≤ s₁) (h12 : s₁ ≤ s₂) :
    F_lb s₁ ≤ F_lb s₂ :=
  F_lb_mono hs₁ h12

lemma candidate_card_ge {p e : ℕ} (hp : 21 ≤ p) (he : 16 ≤ e)
    (h_rho : (7 : ℝ) / 10 < (e : ℝ) / (p : ℝ)) :
    let E : ℝ := (e : ℝ)
    let s : ℝ := (E / p) ^ ((1 : ℝ) / 3)
    let Δ : ℝ := E ^ p / (400 * s ^ 4)
    let w : ℕ := ⌊Δ⌋₊
    let Norm : ℝ := E * (E + 1) * s ^ 2 * p / 42
    F_lb s ≤ (((Finset.range (w + 1)).filter (fun i => HasRep p (e ^ p + i) e)).card : ℝ) / Norm := by
  intro E s Δ w Norm
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have he_pos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hs3 : s ^ 3 = E / p := by
    dsimp [s]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    simp
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hNorm_pos : 0 < Norm := by dsimp [Norm]; positivity
  set X : ℝ := E * (400 * s ^ 4) ^ (-(1 : ℝ) / p)
  set t : ℝ := X / p
  set q : ℝ := (4 + t) ^ ((1 : ℝ) / p)
  have hXp : X ^ p = Δ := by
    dsimp [X, Δ]
    rw [mul_pow, ← Real.rpow_natCast ((400 * s ^ 4) ^ _) p, ← Real.rpow_mul (by positivity)]
    rw [show (-(1 : ℝ) / p) * (p : ℕ) = -1 by field_simp]
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have ht_gt : (1 : ℝ) / 2 < t := by
    have hE_eq : E = (p : ℝ) * s ^ 3 := by rw [hs3]; field_simp
    have := t_gt_half hp (by rw [hs3]; linarith)
    change (1 : ℝ) / 2 < E * (400 * s ^ 4) ^ (-(1 : ℝ) / p) / p
    rw [hE_eq]
    exact this
  have hqp : q ^ p = 4 + t := by
    dsimp [q]
    rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (by linarith)]
    simp [hp_pos.ne']
  have hq_gt : 1 < q := by
    have : 1 < (4 + t) := by linarith
    dsimp [q]
    exact Real.one_lt_rpow this (by positivity)
  have hq_pos : 0 < q := by linarith
  have hX_gt : 1 < X := by
    have hX_eq : X = (p : ℝ) * t := by dsimp [t]; field_simp
    have hp21 : (21 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [hX_eq, hp21, ht_gt]
  have hX_lt_E : X < E := by
    dsimp [X]
    have h400s4 : 1 < 400 * s ^ 4 := by
      have hs887 := s_gt_887 (hs3.symm ▸ h_rho)
      nlinarith [pow_pos hs_pos 2]
    have hlt : (400 * s ^ 4) ^ (-(1 : ℝ) / p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg h400s4 (by
        have : (0 : ℝ) < 1 / p := by positivity
        rw [neg_div]
        linarith)
    nlinarith
  -- Key gap inequalities
  have hz_gap : ∀ x y z : ℕ, x < ⌊X⌋₊ → y ≤ ⌊((x + 1 : ℕ) : ℝ) / q⌋₊ →
      z ≤ ⌊((y + 1 : ℕ) : ℝ) / q⌋₊ → z ^ p < (y + 1) ^ p - y ^ p := by
    intro x y z hx hy hz
    have hxp : ((x + 1 : ℕ) : ℝ) ≤ X := by
      calc ((x + 1 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast (by omega : x + 1 ≤ ⌊X⌋₊)
        _ ≤ X := Nat.floor_le (by linarith)
    have hy_le : (y : ℝ) ≤ ((x + 1 : ℕ) : ℝ) / q := by
      calc (y : ℝ) ≤ (⌊((x + 1 : ℕ) : ℝ) / q⌋₊ : ℝ) := by exact_mod_cast hy
        _ ≤ ((x + 1 : ℕ) : ℝ) / q := Nat.floor_le (by positivity)
    have hz_le : (z : ℝ) ≤ ((y + 1 : ℕ) : ℝ) / q := by
      calc (z : ℝ) ≤ (⌊((y + 1 : ℕ) : ℝ) / q⌋₊ : ℝ) := by exact_mod_cast hz
        _ ≤ ((y + 1 : ℕ) : ℝ) / q := Nat.floor_le (by positivity)
    have hy1_pos : (0 : ℝ) < (y + 1 : ℕ) := by positivity
    have hber := one_sub_pow_ge (u := 1 / ((y + 1 : ℕ) : ℝ)) (by positivity)
      (by rw [div_le_one hy1_pos]; exact_mod_cast (by omega : 1 ≤ y + 1)) p
    have hrew : (1 - 1 / ((y + 1 : ℕ) : ℝ)) ^ p = (y : ℝ) ^ p / ((y + 1 : ℕ) : ℝ) ^ p := by
      rw [← div_pow]; congr 1; push_cast; field_simp; ring
    rw [hrew] at hber
    have h1 : (p : ℝ) * (1 / ((y + 1 : ℕ) : ℝ)) / (1 + (p : ℝ) * (1 / ((y + 1 : ℕ) : ℝ))) =
        1 / (1 + ((y + 1 : ℕ) : ℝ) / p) := by field_simp; ring
    rw [h1] at hber
    have h2 : 1 / q ^ p < 1 / (1 + ((y + 1 : ℕ) : ℝ) / p) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      rw [hqp]
      have hy_lt : (y : ℝ) < X := lt_of_le_of_lt hy_le (div_lt_self (by positivity) hq_gt |>.trans_le hxp)
      have hX_eq : X = p * t := by dsimp [t]; field_simp
      have : ((y + 1 : ℕ) : ℝ) / p < t + 1 / p := by
        push_cast; rw [add_div]; gcongr; rw [div_lt_iff₀ hp_pos]; linarith
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast (by omega : 1 ≤ p)
      linarith
    have hzp : (z : ℝ) ^ p / ((y + 1 : ℕ) : ℝ) ^ p ≤ 1 / q ^ p := by
      rw [← div_pow, ← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) (by
        rw [div_le_iff₀ hy1_pos]
        simpa [div_eq_inv_mul] using hz_le) p
    have hlt : (z : ℝ) ^ p < ((y + 1 : ℕ) : ℝ) ^ p - (y : ℝ) ^ p := by
      have hsub : ((y + 1 : ℕ) : ℝ) ^ p - (y : ℝ) ^ p =
          ((y + 1 : ℕ) : ℝ) ^ p * (1 - (y : ℝ) ^ p / ((y + 1 : ℕ) : ℝ) ^ p) := by field_simp
      rw [hsub]
      have := hzp.trans_lt (h2.trans_le hber)
      rw [div_lt_iff₀ (pow_pos hy1_pos p)] at this
      linarith
    have hreal : ((z ^ p + y ^ p : ℕ) : ℝ) < (((y + 1) ^ p : ℕ) : ℝ) := by
      push_cast at hlt ⊢; linarith
    have hnat : z ^ p + y ^ p < (y + 1) ^ p := by exact_mod_cast hreal
    omega
  have hyz_gap : ∀ x y z : ℕ, x < ⌊X⌋₊ → y ≤ ⌊((x + 1 : ℕ) : ℝ) / q⌋₊ →
      z ≤ ⌊((y + 1 : ℕ) : ℝ) / q⌋₊ → y ^ p + z ^ p < (x + 1) ^ p - x ^ p := by
    intro x y z hx hy hz
    have hx1_pos : (0 : ℝ) < (x + 1 : ℕ) := by positivity
    have hxp : ((x + 1 : ℕ) : ℝ) ≤ X := by
      calc ((x + 1 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast (by omega : x + 1 ≤ ⌊X⌋₊)
        _ ≤ X := Nat.floor_le (by linarith)
    have hy_le : (y : ℝ) ≤ ((x + 1 : ℕ) : ℝ) / q := by
      calc (y : ℝ) ≤ (⌊((x + 1 : ℕ) : ℝ) / q⌋₊ : ℝ) := by exact_mod_cast hy
        _ ≤ ((x + 1 : ℕ) : ℝ) / q := Nat.floor_le (by positivity)
    have hz_le : (z : ℝ) ≤ ((y + 1 : ℕ) : ℝ) / q := by
      calc (z : ℝ) ≤ (⌊((y + 1 : ℕ) : ℝ) / q⌋₊ : ℝ) := by exact_mod_cast hz
        _ ≤ ((y + 1 : ℕ) : ℝ) / q := Nat.floor_le (by positivity)
    have hzy : z ≤ y := by
      have : (z : ℝ) < (y + 1 : ℕ) := lt_of_le_of_lt hz_le (div_lt_self (by positivity) hq_gt)
      have : z < y + 1 := by exact_mod_cast this
      omega
    have hber := one_sub_pow_ge (u := 1 / ((x + 1 : ℕ) : ℝ)) (by positivity)
      (by rw [div_le_one hx1_pos]; exact_mod_cast (by omega : 1 ≤ x + 1)) p
    have hrew : (1 - 1 / ((x + 1 : ℕ) : ℝ)) ^ p = (x : ℝ) ^ p / ((x + 1 : ℕ) : ℝ) ^ p := by
      rw [← div_pow]; congr 1; push_cast; field_simp; ring
    rw [hrew] at hber
    have h1 : (p : ℝ) * (1 / ((x + 1 : ℕ) : ℝ)) / (1 + (p : ℝ) * (1 / ((x + 1 : ℕ) : ℝ))) =
        1 / (1 + ((x + 1 : ℕ) : ℝ) / p) := by field_simp; ring
    rw [h1] at hber
    have hratio : ((y : ℝ) ^ p + (z : ℝ) ^ p) / ((x + 1 : ℕ) : ℝ) ^ p <
        1 / (1 + ((x + 1 : ℕ) : ℝ) / p) := by
      by_cases hbig : (p : ℝ) * q ≤ ((x + 1 : ℕ) : ℝ)
      · have hy1_le : ((y + 1 : ℕ) : ℝ) ≤ (((x + 1 : ℕ) : ℝ) / q) * (1 + 1 / (p : ℝ)) := by
          have h1pq : 1 ≤ ((x + 1 : ℕ) : ℝ) / (q * p) := by
            rw [one_le_div (by positivity)]; linarith
          calc ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; ring
            _ ≤ ((x + 1 : ℕ) : ℝ) / q + ((x + 1 : ℕ) : ℝ) / (q * p) := by linarith
            _ = (((x + 1 : ℕ) : ℝ) / q) * (1 + 1 / (p : ℝ)) := by field_simp
        have hz_le' : (z : ℝ) ≤ (((x + 1 : ℕ) : ℝ) / q ^ 2) * (1 + 1 / (p : ℝ)) := by
          calc (z : ℝ) ≤ ((y + 1 : ℕ) : ℝ) / q := hz_le
            _ ≤ (((x + 1 : ℕ) : ℝ) / q) * (1 + 1 / (p : ℝ)) / q :=
                div_le_div_of_nonneg_right hy1_le hq_pos.le
            _ = (((x + 1 : ℕ) : ℝ) / q ^ 2) * (1 + 1 / (p : ℝ)) := by field_simp
        have h1pe : (1 + 1 / (p : ℝ)) ^ p ≤ Real.exp 1 := by
          calc (1 + 1 / (p : ℝ)) ^ p ≤ (Real.exp (1 / (p : ℝ))) ^ p :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (p : ℝ))]) p
            _ = Real.exp ((p : ℝ) * (1 / (p : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp 1 := by field_simp
        have hyp_le : (y : ℝ) ^ p ≤ ((x + 1 : ℕ) : ℝ) ^ p / q ^ p := by
          rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hy_le p
        have hzp_le : (z : ℝ) ^ p ≤ ((x + 1 : ℕ) : ℝ) ^ p / (q ^ p) ^ 2 * Real.exp 1 := by
          calc (z : ℝ) ^ p
              ≤ ((((x + 1 : ℕ) : ℝ) / q ^ 2) * (1 + 1 / (p : ℝ))) ^ p :=
                pow_le_pow_left₀ (by positivity) hz_le' p
            _ = ((x + 1 : ℕ) : ℝ) ^ p / (q ^ p) ^ 2 * (1 + 1 / (p : ℝ)) ^ p := by
                rw [mul_pow, div_pow, ← pow_mul, mul_comm 2 p, pow_mul]
            _ ≤ ((x + 1 : ℕ) : ℝ) ^ p / (q ^ p) ^ 2 * Real.exp 1 := by gcongr
        have hlhs : ((y : ℝ) ^ p + (z : ℝ) ^ p) / ((x + 1 : ℕ) : ℝ) ^ p ≤
            (1 + Real.exp 1 / (4 + t)) / (4 + t) := by
          have : ((y : ℝ) ^ p + (z : ℝ) ^ p) / ((x + 1 : ℕ) : ℝ) ^ p ≤
              (1 + Real.exp 1 / q ^ p) / q ^ p := by
            have hadd := add_le_add hyp_le hzp_le
            have hpos := pow_pos hx1_pos p
            rw [div_le_iff₀ hpos]
            calc (y : ℝ) ^ p + (z : ℝ) ^ p
                ≤ ((x + 1 : ℕ) : ℝ) ^ p / q ^ p +
                  ((x + 1 : ℕ) : ℝ) ^ p / (q ^ p) ^ 2 * Real.exp 1 := hadd
              _ = (1 + Real.exp 1 / q ^ p) / q ^ p * ((x + 1 : ℕ) : ℝ) ^ p := by field_simp
          simpa [hqp] using this
        have hrhs : 1 / (1 + t) ≤ 1 / (1 + ((x + 1 : ℕ) : ℝ) / p) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hX_eq : X = p * t := by dsimp [t]; field_simp
          have : ((x + 1 : ℕ) : ℝ) / p ≤ t := by rw [div_le_iff₀ hp_pos]; linarith
          linarith
        have hmid : (1 + Real.exp 1 / (4 + t)) / (4 + t) < 1 / (1 + t) := by
          have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          field_simp
          nlinarith only [he3, ht_gt]
        exact hlhs.trans_lt (hmid.trans_le hrhs)
      · push Not at hbig
        have hlhs : ((y : ℝ) ^ p + (z : ℝ) ^ p) / ((x + 1 : ℕ) : ℝ) ^ p ≤ 2 / (4 + t) := by
          have hzp : (z : ℝ) ^ p ≤ (y : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hzy) p
          have hyp : (y : ℝ) ^ p ≤ ((x + 1 : ℕ) : ℝ) ^ p / q ^ p := by
            rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hy_le p
          rw [div_le_iff₀ (pow_pos hx1_pos p), ← hqp]
          have : 2 / q ^ p * ((x + 1 : ℕ) : ℝ) ^ p = 2 * (((x + 1 : ℕ) : ℝ) ^ p / q ^ p) := by ring
          linarith
        have hrhs : 1 / (1 + q) < 1 / (1 + ((x + 1 : ℕ) : ℝ) / p) := by
          apply one_div_lt_one_div_of_lt (by positivity)
          have : ((x + 1 : ℕ) : ℝ) / p < q := by rw [div_lt_iff₀ hp_pos]; linarith
          linarith
        have hmid : 2 / (4 + t) < 1 / (1 + q) := by
          rw [div_lt_div_iff₀ (by linarith) (by linarith)]
          have hq_lt : q < 1 + t / 2 := by
            have hpow_gt : 4 + t < (1 + t / 2) ^ p := by
              have hquad := pow_add_ge_quad (a := 1) (h := t / 2) (by norm_num) (by linarith) (by omega : 2 ≤ p)
              simp only [one_pow, mul_one] at hquad
              have hp_r : (21 : ℝ) ≤ p := by exact_mod_cast hp
              have h1 : 21 * (t / 2) ≤ (p : ℝ) * (t / 2) :=
                mul_le_mul_of_nonneg_right hp_r (by linarith)
              have h2 : (21 : ℝ) * 20 / 2 * (t / 2) ^ 2 ≤
                  (p : ℝ) * ((p : ℝ) - 1) / 2 * (t / 2) ^ 2 := by
                have hc : (21 : ℝ) * 20 / 2 ≤ (p : ℝ) * ((p : ℝ) - 1) / 2 := by
                  nlinarith only [hp_r]
                exact mul_le_mul_of_nonneg_right hc (sq_nonneg (t / 2))
              nlinarith only [hquad, h1, h2, ht_gt]
            rw [← hqp] at hpow_gt
            by_contra hge; push Not at hge
            exact hpow_gt.not_ge (pow_le_pow_left₀ (by linarith) hge p)
          linarith
        exact hlhs.trans_lt (hmid.trans hrhs)
    have hlt : (y : ℝ) ^ p + (z : ℝ) ^ p < ((x + 1 : ℕ) : ℝ) ^ p - (x : ℝ) ^ p := by
      have hsub : ((x + 1 : ℕ) : ℝ) ^ p - (x : ℝ) ^ p =
          ((x + 1 : ℕ) : ℝ) ^ p * (1 - (x : ℝ) ^ p / ((x + 1 : ℕ) : ℝ) ^ p) := by field_simp
      rw [hsub]
      have := hratio.trans_le hber
      rw [div_lt_iff₀ (pow_pos hx1_pos p)] at this
      linarith
    have hreal : ((y ^ p + z ^ p + x ^ p : ℕ) : ℝ) < (((x + 1) ^ p : ℕ) : ℝ) := by
      push_cast at hlt ⊢; linarith
    have hnat : y ^ p + z ^ p + x ^ p < (x + 1) ^ p := by exact_mod_cast hreal
    omega
  -- Construct Cand as a Finset of triples
  let Cand : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range ⌊X⌋₊).biUnion fun x =>
      (Finset.range (⌊((x + 1 : ℕ) : ℝ) / q⌋₊ + 1)).biUnion fun y =>
        (Finset.range (⌊((y + 1 : ℕ) : ℝ) / q⌋₊ + 1)).image fun z => (x, y, z)
  have hmem_Cand : ∀ a : ℕ × ℕ × ℕ, a ∈ Cand ↔
      a.1 < ⌊X⌋₊ ∧ a.2.1 ≤ ⌊((a.1 + 1 : ℕ) : ℝ) / q⌋₊ ∧ a.2.2 ≤ ⌊((a.2.1 + 1 : ℕ) : ℝ) / q⌋₊ := by
    intro ⟨x, y, z⟩
    simp only [Cand, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨x', hx', y', hy', z', hz', rfl, rfl, rfl⟩
      exact ⟨hx', by omega, by omega⟩
    · rintro ⟨hx, hy, hz⟩
      exact ⟨x, hx, y, by omega, z, by omega, rfl, rfl, rfl⟩
  let φ : ℕ × ℕ × ℕ → ℕ := fun ⟨x, y, z⟩ => x ^ p + y ^ p + z ^ p
  have hinj : Set.InjOn φ (Cand : Set (ℕ × ℕ × ℕ)) := by
    intro ⟨x₁, y₁, z₁⟩ h1 ⟨x₂, y₂, z₂⟩ h2 heq
    rw [Finset.mem_coe, hmem_Cand] at h1 h2
    dsimp only [φ] at heq
    have hx_eq : x₁ = x₂ := by
      rcases lt_trichotomy x₁ x₂ with hlt | h | hgt
      · have hg := hyz_gap x₁ y₁ z₁ h1.1 h1.2.1 h1.2.2
        have hle : (x₁ + 1) ^ p ≤ x₂ ^ p := Nat.pow_le_pow_left hlt p
        omega
      · exact h
      · have hg := hyz_gap x₂ y₂ z₂ h2.1 h2.2.1 h2.2.2
        have hle : (x₂ + 1) ^ p ≤ x₁ ^ p := Nat.pow_le_pow_left hgt p
        omega
    subst hx_eq
    have hy_eq : y₁ = y₂ := by
      rcases lt_trichotomy y₁ y₂ with hlt | h | hgt
      · have hg := hz_gap x₁ y₁ z₁ h1.1 h1.2.1 h1.2.2
        have hle : (y₁ + 1) ^ p ≤ y₂ ^ p := Nat.pow_le_pow_left hlt p
        omega
      · exact h
      · have hg := hz_gap x₁ y₂ z₂ h2.1 h2.2.1 h2.2.2
        have hle : (y₂ + 1) ^ p ≤ y₁ ^ p := Nat.pow_le_pow_left hgt p
        omega
    subst hy_eq
    have hz_eq : z₁ = z₂ := by
      have : z₁ ^ p = z₂ ^ p := by omega
      exact (Nat.pow_left_injective (by omega : p ≠ 0)) this
    subst hz_eq; rfl
  have himg_sub : Cand.image φ ⊆ (Finset.range (w + 1)).filter (fun i => HasRep p (e ^ p + i) e) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨⟨x, y, z⟩, hmem, rfl⟩
    rw [hmem_Cand] at hmem
    have hg := hyz_gap x y z hmem.1 hmem.2.1 hmem.2.2
    have hlt_fl : φ (x, y, z) < ⌊X⌋₊ ^ p := by
      dsimp [φ]
      exact (show x ^ p + y ^ p + z ^ p < (x + 1) ^ p by omega).trans_le
        (Nat.pow_le_pow_left hmem.1 p)
    have hle_Δ : (φ (x, y, z) : ℝ) ≤ Δ := by
      calc (φ (x, y, z) : ℝ) ≤ (⌊X⌋₊ : ℝ) ^ p := by exact_mod_cast hlt_fl.le
        _ ≤ X ^ p := pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith)) p
        _ = Δ := hXp
    have hle_w : φ (x, y, z) ≤ w := Nat.le_floor hle_Δ
    have hyx : y ≤ x := by
      have : (y : ℝ) < (x + 1 : ℕ) :=
        lt_of_le_of_lt (show (y : ℝ) ≤ ((x + 1 : ℕ) : ℝ) / q from
          (show (y : ℝ) ≤ (⌊((x + 1 : ℕ) : ℝ) / q⌋₊ : ℝ) by exact_mod_cast hmem.2.1).trans
            (Nat.floor_le (by positivity))) (div_lt_self (by positivity) hq_gt)
      have : y < x + 1 := by exact_mod_cast this
      omega
    have hzy : z ≤ y := by
      have : (z : ℝ) < (y + 1 : ℕ) :=
        lt_of_le_of_lt (show (z : ℝ) ≤ ((y + 1 : ℕ) : ℝ) / q from
          (show (z : ℝ) ≤ (⌊((y + 1 : ℕ) : ℝ) / q⌋₊ : ℝ) by exact_mod_cast hmem.2.2).trans
            (Nat.floor_le (by positivity))) (div_lt_self (by positivity) hq_gt)
      have : z < y + 1 := by exact_mod_cast this
      omega
    have hxe : x ≤ e := by
      have : (x : ℝ) < (e : ℝ) := lt_of_lt_of_le
        (lt_of_lt_of_le (by exact_mod_cast hmem.1 : (x : ℝ) < ⌊X⌋₊) (Nat.floor_le (by linarith))) hX_lt_E.le
      have : x < e := by exact_mod_cast this
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), z, y, x, hzy, hyx, hxe, ?_⟩
    dsimp [φ]; ring
  have hcard_ge : Cand.card ≤ ((Finset.range (w + 1)).filter (fun i => HasRep p (e ^ p + i) e)).card := by
    calc Cand.card = (Cand.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ _ := Finset.card_le_card himg_sub
  -- Exact cardinality lower bound for Cand
  have hCand_card : ((Cand.card : ℕ) : ℝ) ≥ (X - 1) ^ 3 / (6 * q ^ 3) := by
    have hcard_eq : Cand.card = ∑ x ∈ Finset.range ⌊X⌋₊,
        ∑ y ∈ Finset.range (⌊((x + 1 : ℕ) : ℝ) / q⌋₊ + 1), (⌊((y + 1 : ℕ) : ℝ) / q⌋₊ + 1) := by
      dsimp [Cand]
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro x _
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro y _
          rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro ⟨a, b, c⟩ hm1 hm2
          simp only [Finset.mem_image, Prod.mk.injEq] at hm1 hm2
          obtain ⟨_, _, _, hb1, _⟩ := hm1
          obtain ⟨_, _, _, hb2, _⟩ := hm2
          exact hne (hb1.trans hb2.symm)
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨a, b, c⟩ hm1 hm2
        simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at hm1 hm2
        obtain ⟨_, _, _, _, ha1, _, _⟩ := hm1
        obtain ⟨_, _, _, _, ha2, _, _⟩ := hm2
        exact hne (ha1.trans ha2.symm)
    have hinner : ∀ x : ℕ, ((x + 1 : ℕ) : ℝ) ^ 2 / (2 * q ^ 3) ≤
        ∑ y ∈ Finset.range (⌊((x + 1 : ℕ) : ℝ) / q⌋₊ + 1),
          ((⌊((y + 1 : ℕ) : ℝ) / q⌋₊ + 1 : ℕ) : ℝ) := by
      intro x
      set M : ℕ := ⌊((x + 1 : ℕ) : ℝ) / q⌋₊
      have hsum_y : ∑ y ∈ Finset.range (M + 1), ((y + 1 : ℕ) : ℝ) =
          ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) / 2 := by
        induction M with
        | zero => norm_num
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hM1 : ((x + 1 : ℕ) : ℝ) / q ≤ (M + 1 : ℕ) := by
        have hlt := (Nat.lt_floor_add_one (((x + 1 : ℕ) : ℝ) / q)).le
        simpa [M, Nat.cast_add, Nat.cast_one] using hlt
      calc ((x + 1 : ℕ) : ℝ) ^ 2 / (2 * q ^ 3)
          = ((((x + 1 : ℕ) : ℝ) / q) ^ 2 / 2) / q := by field_simp
        _ ≤ (((M + 1 : ℕ) : ℝ) ^ 2 / 2) / q := by
            apply div_le_div_of_nonneg_right _ hq_pos.le
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact pow_le_pow_left₀ (by positivity) hM1 2
        _ ≤ (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) / 2) / q := by
            apply div_le_div_of_nonneg_right _ hq_pos.le
            apply div_le_div_of_nonneg_right _ (by norm_num)
            have : ((M + 1 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ M + 2)
            rw [sq]
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = (∑ y ∈ Finset.range (M + 1), ((y + 1 : ℕ) : ℝ)) / q := by rw [hsum_y]
        _ = ∑ y ∈ Finset.range (M + 1), ((y + 1 : ℕ) : ℝ) / q := Finset.sum_div _ _ _
        _ ≤ ∑ y ∈ Finset.range (M + 1), ((⌊((y + 1 : ℕ) : ℝ) / q⌋₊ + 1 : ℕ) : ℝ) := by
            apply Finset.sum_le_sum; intro y _
            simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (((y + 1 : ℕ) : ℝ) / q)).le
    have hsum_sq : ∀ N : ℕ, (N : ℝ) ^ 3 / 3 ≤ ∑ x ∈ Finset.range N, ((x + 1 : ℕ) : ℝ) ^ 2 := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep : (((n + 1 : ℕ) : ℝ) ^ 3) / 3 ≤ (n : ℝ) ^ 3 / 3 + ((n + 1 : ℕ) : ℝ) ^ 2 := by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast
          nlinarith only [hn]
        linarith only [ih, hstep]
    have hfl_ge : X - 1 ≤ (⌊X⌋₊ : ℝ) := by linarith only [Nat.lt_floor_add_one X]
    rw [ge_iff_le, hcard_eq]
    calc (X - 1) ^ 3 / (6 * q ^ 3)
        ≤ (⌊X⌋₊ : ℝ) ^ 3 / (6 * q ^ 3) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact pow_le_pow_left₀ (by linarith only [hX_gt]) hfl_ge 3
      _ = ((⌊X⌋₊ : ℝ) ^ 3 / 3) / (2 * q ^ 3) := by ring
      _ ≤ (∑ x ∈ Finset.range ⌊X⌋₊, ((x + 1 : ℕ) : ℝ) ^ 2) / (2 * q ^ 3) :=
            div_le_div_of_nonneg_right (hsum_sq ⌊X⌋₊) (by positivity)
      _ = ∑ x ∈ Finset.range ⌊X⌋₊, ((x + 1 : ℕ) : ℝ) ^ 2 / (2 * q ^ 3) := Finset.sum_div _ _ _
      _ ≤ ∑ x ∈ Finset.range ⌊X⌋₊,
            ∑ y ∈ Finset.range (⌊((x + 1 : ℕ) : ℝ) / q⌋₊ + 1),
              ((⌊((y + 1 : ℕ) : ℝ) / q⌋₊ + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun x _ => hinner x
      _ = ((∑ x ∈ Finset.range ⌊X⌋₊,
            ∑ y ∈ Finset.range (⌊((x + 1 : ℕ) : ℝ) / q⌋₊ + 1),
              (⌊((y + 1 : ℕ) : ℝ) / q⌋₊ + 1) : ℕ) : ℝ) := by
            simp only [Nat.cast_sum]
  -- Combine with F_lb_le_norm
  have hnorm_eq : ((X - 1) ^ 3 / (6 * q ^ 3)) / Norm =
      7 * (X - 1) ^ 3 / (q ^ 3 * E * (E + 1) * s ^ 2 * p) := by
    dsimp [Norm]; field_simp; ring
  have hstep1 : F_lb s ≤ ((X - 1) ^ 3 / (6 * q ^ 3)) / Norm := by
    rw [hnorm_eq]
    have := F_lb_le_norm hp (hs3.symm ▸ h_rho)
    have hE_eq : (p : ℝ) * s ^ 3 = E := by rw [hs3]; field_simp
    simpa [hE_eq, X, t, q] using this
  have hstep2 : ((X - 1) ^ 3 / (6 * q ^ 3)) / Norm ≤
      (((Finset.range (w + 1)).filter (fun i => HasRep p (e ^ p + i) e)).card : ℝ) / Norm := by
    apply div_le_div_of_nonneg_right _ hNorm_pos.le
    exact hCand_card.trans (by exact_mod_cast hcard_ge)
  exact hstep1.trans hstep2

/-! ## Section 3: Easy Regime `s ≤ 4` -/

lemma convex_one_div_sq {a b s : ℝ} (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) :
    (71 : ℝ) / 100 * s + 1 / s ^ 2 ≤
      max ((71 : ℝ) / 100 * a + 1 / a ^ 2) ((71 : ℝ) / 100 * b + 1 / b ^ 2) := by
  by_cases hab : a = b
  · subst hab
    have : s = a := le_antisymm hsb has
    subst this; exact le_max_left _ _
  have hpos : 0 < b - a := by linarith [lt_of_le_of_ne (has.trans hsb) hab]
  have hbpos : 0 < b := lt_of_lt_of_le ha (has.trans hsb)
  have hspos : 0 < s := lt_of_lt_of_le ha has
  set u : ℝ := (s - a) / (b - a)
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hpos.le
  have hu1 : 0 ≤ 1 - u := by
    have : u ≤ 1 := (div_le_one hpos).mpr (by linarith)
    linarith
  have hs_eq : s = (1 - u) * a + u * b := by dsimp [u]; field_simp; ring
  have h1s : 1 / s ≤ (1 - u) / a + u / b := by
    rw [div_le_iff₀ hspos, hs_eq]
    have hid : ((1 - u) / a + u / b) * ((1 - u) * a + u * b) - 1 =
        u * (1 - u) * (b - a) ^ 2 / (a * b) := by field_simp; ring
    have hnn : 0 ≤ u * (1 - u) * (b - a) ^ 2 / (a * b) := by positivity
    linarith
  have hcs : ((1 - u) / a + u / b) ^ 2 ≤ (1 - u) / a ^ 2 + u / b ^ 2 := by
    have hid : ((1 - u) / a ^ 2 + u / b ^ 2) - ((1 - u) / a + u / b) ^ 2 =
        u * (1 - u) * (1 / a - 1 / b) ^ 2 := by field_simp; ring
    have hnn : 0 ≤ u * (1 - u) * (1 / a - 1 / b) ^ 2 := by positivity
    linarith
  have h1s2 : 1 / s ^ 2 ≤ (1 - u) * (1 / a ^ 2) + u * (1 / b ^ 2) := by
    have hsq : 1 / s ^ 2 = (1 / s) ^ 2 := by ring
    rw [hsq]
    calc (1 / s) ^ 2 ≤ ((1 - u) / a + u / b) ^ 2 := pow_le_pow_left₀ (by positivity) h1s 2
      _ ≤ (1 - u) / a ^ 2 + u / b ^ 2 := hcs
      _ = (1 - u) * (1 / a ^ 2) + u * (1 / b ^ 2) := by ring
  have hlin : (71 : ℝ) / 100 * s + 1 / s ^ 2 ≤
      (1 - u) * ((71 : ℝ) / 100 * a + 1 / a ^ 2) + u * ((71 : ℝ) / 100 * b + 1 / b ^ 2) := by
    calc (71 : ℝ) / 100 * s + 1 / s ^ 2
        ≤ (71 : ℝ) / 100 * ((1 - u) * a + u * b) + ((1 - u) * (1 / a ^ 2) + u * (1 / b ^ 2)) := by
          rw [← hs_eq]; linarith
      _ = _ := by ring
  calc (71 : ℝ) / 100 * s + 1 / s ^ 2
      ≤ (1 - u) * max ((71 : ℝ) / 100 * a + 1 / a ^ 2) ((71 : ℝ) / 100 * b + 1 / b ^ 2) +
        u * max ((71 : ℝ) / 100 * a + 1 / a ^ 2) ((71 : ℝ) / 100 * b + 1 / b ^ 2) := by
        apply hlin.trans; apply add_le_add
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hu1
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hu0
    _ = _ := by ring

private lemma rat_pow_le_rat_pow_mul (a b c d n k : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a ^ n * d ^ k ≤ c ^ k * b ^ n) : ((a : ℝ) / b) ^ n ≤ ((c : ℝ) / d) ^ k := by
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private lemma F_lb_887_gt : (16 : ℝ) / 10 < F_lb ((887 : ℝ) / 1000) := by
  have h1 : ((13001 : ℝ) / 10000) ^ 21 ≤ 400 * ((887 : ℝ) / 1000) ^ 4 := by
    rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by norm_num : 13001 ^ 21 * 1000 ^ 4 ≤ 400 * 887 ^ 4 * 10000 ^ 21)
  have h2 : 400 * ((887 : ℝ) / 1000) ^ 4 ≤ ((6501 : ℝ) / 5000) ^ 21 := by
    rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by norm_num : 400 * 887 ^ 4 * 5000 ^ 21 ≤ 6501 ^ 21 * 1000 ^ 4)
  have h3 : 4 + ((887 : ℝ) / 1000) ^ 3 / (13001 / 10000) ≤ ((10747 : ℝ) / 10000) ^ 21 := by
    have hlhs : 4 + ((887 : ℝ) / 1000) ^ 3 / (13001 / 10000) =
        (4 * 1000 ^ 3 * 13001 + 887 ^ 3 * 10000 : ℕ) / (1000 ^ 3 * 13001 : ℕ) := by
      push_cast; norm_num
    rw [hlhs, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by norm_num :
      (4 * 1000 ^ 3 * 13001 + 887 ^ 3 * 10000) * 10000 ^ 21 ≤ 10747 ^ 21 * (1000 ^ 3 * 13001))
  have hF := F_lb_ge_of_rat (s := (887 : ℝ) / 1000) (u_lo := 13001 / 10000)
    (u_hi := 6501 / 5000) (q_hi := 10747 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 (by norm_num)
  dsimp only at hF
  exact (by norm_num : (16 : ℝ) / 10 < _).trans_le hF

private lemma F_lb_1_gt :
    max ((71 : ℝ) / 100 * 1 + 1 / 1 ^ 2) ((71 : ℝ) / 100 * 2 + 1 / 2 ^ 2) < F_lb 1 := by
  have h1 : ((13301 : ℝ) / 10000) ^ 21 ≤ 400 * (1 : ℝ) ^ 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast (by norm_num : 13301 ^ 21 ≤ 400 * 10000 ^ 21)
  have h2 : 400 * (1 : ℝ) ^ 4 ≤ ((6651 : ℝ) / 5000) ^ 21 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (by norm_num : 400 * 5000 ^ 21 ≤ 6651 ^ 21)
  have h3 : 4 + (1 : ℝ) ^ 3 / (13301 / 10000) ≤ ((10771 : ℝ) / 10000) ^ 21 := by
    have hlhs : 4 + (1 : ℝ) ^ 3 / (13301 / 10000) = (63204 : ℕ) / (13301 : ℕ) := by
      push_cast; norm_num
    rw [hlhs, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by norm_num : 63204 * 10000 ^ 21 ≤ 10771 ^ 21 * 13301)
  have hF := F_lb_ge_of_rat (s := 1) (u_lo := 13301 / 10000) (u_hi := 6651 / 5000)
    (q_hi := 10771 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 h2 h3 (by norm_num)
  dsimp only at hF
  exact (by norm_num : max ((71 : ℝ) / 100 * 1 + 1 / 1 ^ 2) ((71 : ℝ) / 100 * 2 + 1 / 2 ^ 2) < _).trans_le hF

private lemma F_lb_2_gt :
    max ((71 : ℝ) / 100 * 2 + 1 / 2 ^ 2) ((71 : ℝ) / 100 * 3 + 1 / 3 ^ 2) < F_lb 2 := by
  have h1 : ((15179 : ℝ) / 10000) ^ 21 ≤ 400 * (2 : ℝ) ^ 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast (by norm_num : 15179 ^ 21 ≤ 6400 * 10000 ^ 21)
  have h2 : 400 * (2 : ℝ) ^ 4 ≤ ((759 : ℝ) / 500) ^ 21 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (by norm_num : 6400 * 500 ^ 21 ≤ 759 ^ 21)
  have h3 : 4 + (2 : ℝ) ^ 3 / (15179 / 10000) ≤ ((11119 : ℝ) / 10000) ^ 21 := by
    have hlhs : 4 + (2 : ℝ) ^ 3 / (15179 / 10000) = (140716 : ℕ) / (15179 : ℕ) := by
      push_cast; norm_num
    rw [hlhs, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by norm_num : 140716 * 10000 ^ 21 ≤ 11119 ^ 21 * 15179)
  have hF := F_lb_ge_of_rat (s := 2) (u_lo := 15179 / 10000) (u_hi := 759 / 500)
    (q_hi := 11119 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 h2 h3 (by norm_num)
  dsimp only at hF
  exact (by norm_num : max ((71 : ℝ) / 100 * 2 + 1 / 2 ^ 2) ((71 : ℝ) / 100 * 3 + 1 / 3 ^ 2) < _).trans_le hF

private lemma F_lb_3_gt :
    max ((71 : ℝ) / 100 * 3 + 1 / 3 ^ 2) ((71 : ℝ) / 100 * 4 + 1 / 4 ^ 2) < F_lb 3 := by
  have h1 : ((16397 : ℝ) / 10000) ^ 21 ≤ 400 * (3 : ℝ) ^ 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast (by norm_num : 16397 ^ 21 ≤ 32400 * 10000 ^ 21)
  have h2 : 400 * (3 : ℝ) ^ 4 ≤ ((8199 : ℝ) / 5000) ^ 21 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (by norm_num : 32400 * 5000 ^ 21 ≤ 8199 ^ 21)
  have h3 : 4 + (3 : ℝ) ^ 3 / (16397 / 10000) ≤ ((5773 : ℝ) / 5000) ^ 21 := by
    have hlhs : 4 + (3 : ℝ) ^ 3 / (16397 / 10000) = (335588 : ℕ) / (16397 : ℕ) := by
      push_cast; norm_num
    rw [hlhs, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by norm_num : 335588 * 5000 ^ 21 ≤ 5773 ^ 21 * 16397)
  have hF := F_lb_ge_of_rat (s := 3) (u_lo := 16397 / 10000) (u_hi := 8199 / 5000)
    (q_hi := 5773 / 5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 h2 h3 (by norm_num)
  dsimp only at hF
  exact (by norm_num : max ((71 : ℝ) / 100 * 3 + 1 / 3 ^ 2) ((71 : ℝ) / 100 * 4 + 1 / 4 ^ 2) < _).trans_le hF

set_option maxHeartbeats 800000 in
lemma easy_regime_lt {p e : ℕ} (hp : 21 ≤ p) (he : 16 ≤ e)
    (h_rho : (7 : ℝ) / 10 < (e : ℝ) / (p : ℝ))
    (hs_le : ((e : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 3) ≤ 4) :
    let E : ℝ := (e : ℝ)
    let s : ℝ := (E / p) ^ ((1 : ℝ) / 3)
    let Δ : ℝ := E ^ p / (400 * s ^ 4)
    let w : ℕ := ⌊Δ⌋₊
    ((Finset.range (w + 1)).filter (fun i => ∃ d < e, HasRep p (e ^ p + i) d)).card <
    ((Finset.range (w + 1)).filter (fun i => HasRep p (e ^ p + i) e)).card := by
  intro E s Δ w
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have he_pos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hs3 : s ^ 3 = E / p := by
    dsimp [s]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; simp
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lb : (887 : ℝ) / 1000 < s := s_gt_887 (hs3.symm ▸ h_rho)
  have hρ_eq : E / p = s ^ 3 := hs3.symm
  set Norm : ℝ := E * (E + 1) * s ^ 2 * p / 42
  have hNorm_pos : 0 < Norm := by dsimp [Norm]; positivity
  have hrhs := candidate_card_ge hp he h_rho
  -- Set of LHS offsets and witness extraction
  let LHS := (Finset.range (w + 1)).filter (fun i => ∃ d < e, HasRep p (e ^ p + i) d)
  let pairs := (Finset.range e).biUnion fun a => (Finset.Ico a e).image fun b => (a, b)
  have hpairs_card : pairs.card = e * (e + 1) / 2 := by
    have : pairs.card = ∑ a ∈ Finset.range e, (e - a) := by
      dsimp [pairs]
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro a _
        rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Nat.card_Ico]
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        exact hne (h1.choose_spec.2.1.trans h2.choose_spec.2.1.symm)
    rw [this]
    have hsum : ∀ n : ℕ, 2 * ∑ a ∈ Finset.range n, (n - a) = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have h1 : ∀ a ∈ Finset.range m, m + 1 - (a + 1) = m - a := fun a _ => by omega
        rw [Finset.sum_congr rfl h1]
        have : m + 1 - 0 = m + 1 := by omega
        rw [this]; linarith
    have := hsum e
    omega
  -- Choose witness (a, b, c, d) for each i ∈ LHS
  have hwit : ∀ i ∈ LHS, ∃ a b c d : ℕ,
      a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d < e ∧ e ^ p + i = a ^ p + b ^ p + c ^ p + d ^ p := by
    intro i hi
    obtain ⟨_, d, hd, a, b, c, hab, hbc, hcd, heq⟩ := Finset.mem_filter.mp hi
    exact ⟨a, b, c, d, hab, hbc, hcd, hd, heq⟩
  -- Uniqueness of c given (a, b, d) for s ≤ 4
  have hc_unique : ∀ a b c₁ c₂ d₁ d₂ : ℕ,
      a ≤ b → b ≤ c₁ → c₁ ≤ d₁ → d₁ < e →
      a ≤ b → b ≤ c₂ → c₂ ≤ d₁ →
      e ^ p ≤ a ^ p + b ^ p + c₁ ^ p + d₁ ^ p →
      a ^ p + b ^ p + c₁ ^ p + d₁ ^ p ≤ e ^ p + w →
      e ^ p ≤ a ^ p + b ^ p + c₂ ^ p + d₁ ^ p →
      a ^ p + b ^ p + c₂ ^ p + d₁ ^ p ≤ e ^ p + w →
      c₁ = c₂ := by
    intro a b c₁ c₂ d₁ _ hab hbc1 hcd1 hd1 _ hbc2 hcd2 hlo1 hhi1 hlo2 hhi2
    wlog hlt : c₁ < c₂ generalizing c₁ c₂
    · by_cases heq : c₁ = c₂
      · exact heq
      · exact (this c₂ c₁ hbc2 hcd2 hbc1 hcd1 hlo2 hhi2 hlo1 hhi1 (by omega)).symm
    have hd_le : (d₁ : ℝ) ≤ E - 1 := by
      have : d₁ ≤ e - 1 := by omega
      have hcast : ((e - 1 : ℕ) : ℝ) = E - 1 := by simpa [E] using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ e)
      exact (show (d₁ : ℝ) ≤ (e - 1 : ℕ) by exact_mod_cast this).trans_eq hcast
    have hc1_lb : E ^ p / (3 * (s ^ 3 + 1)) ≤ (c₁ : ℝ) ^ p := by
      have h3c : (e ^ p : ℝ) - (d₁ : ℝ) ^ p ≤ 3 * (c₁ : ℝ) ^ p := by
        have h1 : (a : ℝ) ^ p ≤ (c₁ : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hab.trans hbc1)) p
        have h2 : (b : ℝ) ^ p ≤ (c₁ : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbc1) p
        have hlo_r : E ^ p ≤ (a : ℝ) ^ p + (b : ℝ) ^ p + (c₁ : ℝ) ^ p + (d₁ : ℝ) ^ p := by
          dsimp [E]; exact_mod_cast hlo1
        linarith
      have hsub : E ^ p / (s ^ 3 + 1) ≤ E ^ p - (E - 1) ^ p := by
        have hber := one_sub_pow_ge (u := 1 / E) (by positivity)
          (by rw [div_le_one he_pos]; exact_mod_cast (by omega : 1 ≤ e)) p
        have hrew : (1 - 1 / E) ^ p = (E - 1) ^ p / E ^ p := by
          rw [← div_pow]; congr 1; rw [sub_div, div_self he_pos.ne']
        rw [hrew] at hber
        have hfrac : (p : ℝ) * (1 / E) / (1 + (p : ℝ) * (1 / E)) = 1 / (s ^ 3 + 1) := by
          rw [show (p : ℝ) * (1 / E) = 1 / s ^ 3 by
            rw [hs3]; field_simp]
          field_simp
        rw [hfrac] at hber
        have : E ^ p * (1 / (s ^ 3 + 1)) ≤ E ^ p * (1 - (E - 1) ^ p / E ^ p) :=
          mul_le_mul_of_nonneg_left hber (by positivity)
        have h1 : E ^ p * (1 - (E - 1) ^ p / E ^ p) = E ^ p - (E - 1) ^ p := by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ (pow_pos he_pos p).ne']
        rw [h1] at this
        have h2 : E ^ p * (1 / (s ^ 3 + 1)) = E ^ p / (s ^ 3 + 1) := by ring
        linarith
      have hd_pow : (d₁ : ℝ) ^ p ≤ (E - 1) ^ p := pow_le_pow_left₀ (by positivity) hd_le p
      have h3c' : E ^ p - (d₁ : ℝ) ^ p ≤ 3 * (c₁ : ℝ) ^ p := h3c
      have hdiv3 : E ^ p / (3 * (s ^ 3 + 1)) = (E ^ p / (s ^ 3 + 1)) / 3 := by field_simp
      linarith
    have hpc_gt : Δ < (p : ℝ) * (c₁ : ℝ) ^ (p - 1) := by
      have hc1_pos : (0 : ℝ) < c₁ := by
        by_contra h0; push Not at h0
        have hc1_eq : c₁ = 0 := by exact_mod_cast (show (c₁ : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) c₁])
        have : (c₁ : ℝ) ^ p = 0 := by simp [hc1_eq, show p ≠ 0 by omega]
        rw [this] at hc1_lb
        linarith [show 0 < E ^ p / (3 * (s ^ 3 + 1)) by positivity]
      have hc1_le : (c₁ : ℝ) ≤ E := by dsimp [E]; exact_mod_cast (hcd1.trans hd1.le)
      have hpc1 : E ^ p * p / (3 * (s ^ 3 + 1) * E) ≤ (p : ℝ) * (c₁ : ℝ) ^ (p - 1) := by
        have hcpow : (c₁ : ℝ) ^ p = (c₁ : ℝ) * (c₁ : ℝ) ^ (p - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
        have hEc : (c₁ : ℝ) ^ p ≤ E * (c₁ : ℝ) ^ (p - 1) := by
          rw [hcpow]; exact mul_le_mul_of_nonneg_right hc1_le (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have h1 : E ^ p * (p : ℝ) ≤ (p : ℝ) * (c₁ : ℝ) ^ p * (3 * (s ^ 3 + 1)) := by
          have := mul_le_mul_of_nonneg_left hc1_lb (by positivity : (0 : ℝ) ≤ (p : ℝ) * (3 * (s ^ 3 + 1)))
          have hsimp : (p : ℝ) * (3 * (s ^ 3 + 1)) * (E ^ p / (3 * (s ^ 3 + 1))) = E ^ p * (p : ℝ) := by
            field_simp
          linarith only [this, hsimp]
        have h2 : (p : ℝ) * (c₁ : ℝ) ^ p * (3 * (s ^ 3 + 1)) ≤
            (p : ℝ) * (c₁ : ℝ) ^ (p - 1) * (3 * (s ^ 3 + 1) * E) := by
          have := mul_le_mul_of_nonneg_left hEc (by positivity : (0 : ℝ) ≤ (p : ℝ) * (3 * (s ^ 3 + 1)))
          linarith only [this]
        exact h1.trans h2
      have hΔ_lt' : Δ < E ^ p * p / (3 * (s ^ 3 + 1) * E) := by
        dsimp [Δ]
        have : E ^ p * p / (3 * (s ^ 3 + 1) * E) = E ^ p / (3 * (s ^ 3 + 1) * s ^ 3) := by
          have : E = p * s ^ 3 := by rw [hs3]; field_simp
          rw [this]; field_simp
        rw [this]
        apply div_lt_div_of_pos_left (by positivity) (by positivity)
        have hpoly : 3 * (s ^ 3 + 1) < 400 * s := by nlinarith [hs_lb, hs_le]
        nlinarith [pow_pos hs_pos 3]
      linarith
    have hdiff_ge : (p : ℝ) * (c₁ : ℝ) ^ (p - 1) ≤ (c₂ : ℝ) ^ p - (c₁ : ℝ) ^ p := by
      have h1 : (c₁ : ℝ) + 1 ≤ (c₂ : ℝ) := by exact_mod_cast (by omega : c₁ + 1 ≤ c₂)
      have hbd := (pow_sub_pow_bounds (by positivity : (0 : ℝ) ≤ c₁) (by linarith : (c₁ : ℝ) ≤ (c₁ : ℝ) + 1) (by omega : 1 ≤ p)).1
      have hpow := pow_le_pow_left₀ (by positivity) h1 p
      linarith
    have hdiff_le : (c₂ : ℝ) ^ p - (c₁ : ℝ) ^ p ≤ Δ := by
      have hlo_r : E ^ p ≤ (a : ℝ) ^ p + (b : ℝ) ^ p + (c₁ : ℝ) ^ p + (d₁ : ℝ) ^ p := by
        dsimp [E]; exact_mod_cast hlo1
      have hhi_r : (a : ℝ) ^ p + (b : ℝ) ^ p + (c₂ : ℝ) ^ p + (d₁ : ℝ) ^ p ≤ E ^ p + (w : ℝ) := by
        dsimp [E]; exact_mod_cast hhi2
      have hfl : (w : ℝ) ≤ Δ := Nat.floor_le (by dsimp [Δ]; positivity)
      linarith
    linarith
  -- Per-pair bound and global bound
  by_cases hs1 : s ≤ 1
  · -- Subcase s ≤ 1: d = e - 1 is unique!
    have hd_unique : ∀ a b c d : ℕ, a ≤ b → b ≤ c → c ≤ d → d < e →
        e ^ p ≤ a ^ p + b ^ p + c ^ p + d ^ p → d = e - 1 := by
      intro a b c d hab hbc hcd hd hlo
      by_contra hne
      have hd_le : d ≤ e - 2 := by omega
      have h4d : E ^ p ≤ 4 * (d : ℝ) ^ p := by
        have h1 : a ^ p ≤ d ^ p := Nat.pow_le_pow_left (by omega) p
        have h2 : b ^ p ≤ d ^ p := Nat.pow_le_pow_left (by omega) p
        have h3 : c ^ p ≤ d ^ p := Nat.pow_le_pow_left (by omega) p
        dsimp [E]; exact_mod_cast (show e ^ p ≤ 4 * d ^ p by omega)
      have hd_r : (d : ℝ) ≤ E - 2 := by
        have hcast : ((e - 2 : ℕ) : ℝ) = E - 2 := by simpa [E] using Nat.cast_sub (R := ℝ) (by omega : 2 ≤ e)
        exact (show (d : ℝ) ≤ (e - 2 : ℕ) by exact_mod_cast hd_le).trans_eq hcast
      have hep : (e : ℝ) ≤ p := by
        have : s ^ 3 ≤ 1 := pow_le_one₀ hs_pos.le hs1
        rw [hs3] at this; exact (div_le_one hp_pos).mp this
      have hdp : ((d : ℝ) / E) ^ p < 1 / 4 := by
        have h1 : (d : ℝ) / E ≤ 1 - 2 / (p : ℝ) := by
          calc (d : ℝ) / E ≤ (E - 2) / E := div_le_div_of_nonneg_right hd_r he_pos.le
            _ = 1 - 2 / E := by rw [sub_div, div_self he_pos.ne']
            _ ≤ 1 - 2 / (p : ℝ) := by
                have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) he_pos hep
                linarith only [this]
        have h2 : (1 - 2 / (p : ℝ)) ^ p ≤ Real.exp (-2) := by
          calc (1 - 2 / (p : ℝ)) ^ p
              ≤ (Real.exp (-(2 / (p : ℝ)))) ^ p :=
                pow_le_pow_left₀ (by
                  have : (2 : ℝ) / p ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast (by omega : 2 ≤ p)
                  linarith only [this]) (by linarith only [Real.add_one_le_exp (-(2 / (p : ℝ)))]) p
            _ = Real.exp ((p : ℝ) * (-(2 / (p : ℝ)))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (-2) := by congr 1; field_simp
        have h3 : Real.exp (-2) < 1 / 4 := by
          rw [Real.exp_neg, one_div]
          apply inv_strictAnti₀ (by norm_num)
          have he2 : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]; nlinarith only [he2]
        calc ((d : ℝ) / E) ^ p ≤ (1 - 2 / (p : ℝ)) ^ p := pow_le_pow_left₀ (by positivity) h1 p
          _ ≤ Real.exp (-2) := h2
          _ < 1 / 4 := h3
      rw [div_pow, div_lt_iff₀ (pow_pos he_pos p)] at hdp
      linarith only [hdp, h4d]
    -- Map LHS injectively into pairs
    have hcard_le : LHS.card ≤ pairs.card := by
      classical
      let f : ℕ → ℕ × ℕ := fun i =>
        if hi : i ∈ LHS then
          let h := hwit i hi
          (h.choose, h.choose_spec.choose)
        else (0, 0)
      apply Finset.card_le_card_of_injOn f
      · intro i hi
        have hi' : i ∈ LHS := Finset.mem_coe.mp hi
        dsimp only [f]; rw [dif_pos hi']
        have h := (hwit i hi').choose_spec.choose_spec.choose_spec.choose_spec
        simp only [Finset.mem_coe, pairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Ico,
          Prod.mk.injEq]
        refine ⟨(hwit i hi').choose, ?_, (hwit i hi').choose_spec.choose, ⟨h.1, ?_⟩, rfl, rfl⟩ <;> omega
      · intro i₁ hi₁ i₂ hi₂ heq
        have hi₁' : i₁ ∈ LHS := Finset.mem_coe.mp hi₁
        have hi₂' : i₂ ∈ LHS := Finset.mem_coe.mp hi₂
        dsimp only [f] at heq
        rw [dif_pos hi₁', dif_pos hi₂'] at heq
        have ⟨h1a, h1b⟩ := Prod.mk.inj heq
        set w1 := hwit i₁ hi₁'
        set w2 := hwit i₂ hi₂'
        set a1 := w1.choose; set b1 := w1.choose_spec.choose
        set c1 := w1.choose_spec.choose_spec.choose
        set d1 := w1.choose_spec.choose_spec.choose_spec.choose
        set a2 := w2.choose; set b2 := w2.choose_spec.choose
        set c2 := w2.choose_spec.choose_spec.choose
        set d2 := w2.choose_spec.choose_spec.choose_spec.choose
        have s1 : a1 ≤ b1 ∧ b1 ≤ c1 ∧ c1 ≤ d1 ∧ d1 < e ∧
            e ^ p + i₁ = a1 ^ p + b1 ^ p + c1 ^ p + d1 ^ p :=
          w1.choose_spec.choose_spec.choose_spec.choose_spec
        have s2 : a2 ≤ b2 ∧ b2 ≤ c2 ∧ c2 ≤ d2 ∧ d2 < e ∧
            e ^ p + i₂ = a2 ^ p + b2 ^ p + c2 ^ p + d2 ^ p :=
          w2.choose_spec.choose_spec.choose_spec.choose_spec
        change a1 = a2 at h1a
        change b1 = b2 at h1b
        have hd1 : d1 = e - 1 := hd_unique a1 b1 c1 d1 s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 (by omega)
        have hd2 : d2 = e - 1 := hd_unique a2 b2 c2 d2 s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 (by omega)
        have hhi1 : i₁ ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₁').1)
        have hhi2 : i₂ ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₂').1)
        have hc_eq : c1 = c2 := hc_unique a1 b1 c1 c2 d1 d1
          s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1
          s1.1 (h1b.symm ▸ s2.2.1) (by rw [hd1, ← hd2]; exact s2.2.2.1)
          (by omega) (by omega)
          (by rw [h1a, h1b, hd1, ← hd2]; omega)
          (by rw [h1a, h1b, hd1, ← hd2]; omega)
        have hi1_eq : i₁ = a1 ^ p + b1 ^ p + c1 ^ p + d1 ^ p - e ^ p := by omega
        have hi2_eq : i₂ = a2 ^ p + b2 ^ p + c2 ^ p + d2 ^ p - e ^ p := by omega
        rw [hi1_eq, hi2_eq, h1a, h1b, hc_eq, hd1, hd2]
    have hlhs_norm : (LHS.card : ℝ) / Norm ≤ 1 / ((887 : ℝ) / 1000) ^ 2 := by
      have hpairs_r : (pairs.card : ℝ) ≤ E * (E + 1) / 2 := by
        rw [hpairs_card]
        have : 2 * (e * (e + 1) / 2) ≤ e * (e + 1) := Nat.mul_div_le _ _
        have : (2 : ℝ) * (e * (e + 1) / 2 : ℕ) ≤ E * (E + 1) := by dsimp [E]; exact_mod_cast this
        linarith
      calc (LHS.card : ℝ) / Norm
          ≤ (E * (E + 1) / 2) / Norm := div_le_div_of_nonneg_right
              ((show (LHS.card : ℝ) ≤ pairs.card by exact_mod_cast hcard_le).trans hpairs_r) hNorm_pos.le
        _ = 21 / ((p : ℝ) * s ^ 2) := by
            have hNorm_eq : Norm = (E * (E + 1) / 2) * (s ^ 2 * (p : ℝ) / 21) := by dsimp [Norm]; ring
            have hE_ne : E ≠ 0 := he_pos.ne'
            have hE1 : E + 1 ≠ 0 := by linarith
            rw [hNorm_eq]; field_simp [hE_ne, hE1, hp_pos.ne', hs_pos.ne']
        _ ≤ 1 / s ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (21 : ℝ) ≤ p := by exact_mod_cast hp
            nlinarith [pow_pos hs_pos 2]
        _ ≤ 1 / ((887 : ℝ) / 1000) ^ 2 :=
            one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hs_lb.le 2)
    have hlt : (LHS.card : ℝ) / Norm <
        (((Finset.range (w + 1)).filter (fun i => HasRep p (e ^ p + i) e)).card : ℝ) / Norm := by
      calc (LHS.card : ℝ) / Norm
          ≤ 1 / ((887 : ℝ) / 1000) ^ 2 := hlhs_norm
        _ < (16 : ℝ) / 10 := by norm_num
        _ < F_lb ((887 : ℝ) / 1000) := F_lb_887_gt
        _ ≤ F_lb s := F_lb_mono (le_refl _) hs_lb.le
        _ ≤ _ := hrhs
    exact_mod_cast (div_lt_div_iff_of_pos_right hNorm_pos).mp hlt
  · -- Subcase 1 < s ≤ 4
    push Not at hs1
    -- For each pair (a, b), count of distinct d values is ≤ 1 + 0.71 * s^3
    have hd_range : ∀ a b c₁ d₁ c₂ d₂ : ℕ,
        a ≤ b → b ≤ c₁ → c₁ ≤ d₁ → d₁ < e →
        a ≤ b → b ≤ c₂ → c₂ ≤ d₂ → d₂ < e →
        e ^ p ≤ a ^ p + b ^ p + c₁ ^ p + d₁ ^ p →
        a ^ p + b ^ p + c₁ ^ p + d₁ ^ p ≤ e ^ p + w →
        e ^ p ≤ a ^ p + b ^ p + c₂ ^ p + d₂ ^ p →
        a ^ p + b ^ p + c₂ ^ p + d₂ ^ p ≤ e ^ p + w →
        (d₂ : ℝ) - d₁ ≤ (71 : ℝ) / 100 * s ^ 3 := by
      intro a b c₁ d₁ c₂ d₂ hab hbc1 hcd1 hd1 _ hbc2 hcd2 hd2 hlo1 _ _ hhi2
      by_cases hle : d₂ ≤ d₁
      · have : (d₂ : ℝ) - d₁ ≤ 0 := by linarith [show (d₂ : ℝ) ≤ d₁ by exact_mod_cast hle]
        linarith [pow_pos hs_pos 3]
      push Not at hle
      have h4d1 : E ^ p ≤ 4 * (d₁ : ℝ) ^ p := by
        have h1 : a ^ p ≤ d₁ ^ p := Nat.pow_le_pow_left (by omega) p
        have h2 : b ^ p ≤ d₁ ^ p := Nat.pow_le_pow_left (by omega) p
        have h3 : c₁ ^ p ≤ d₁ ^ p := Nat.pow_le_pow_left (by omega) p
        dsimp [E]; exact_mod_cast (show e ^ p ≤ 4 * d₁ ^ p by omega)
      have hd2_le : (d₂ : ℝ) ^ p ≤ 2 * (d₁ : ℝ) ^ p + Δ := by
        have h1 : (c₁ : ℝ) ^ p ≤ (d₁ : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcd1) p
        have hlo1_r : E ^ p ≤ (a : ℝ) ^ p + (b : ℝ) ^ p + (c₁ : ℝ) ^ p + (d₁ : ℝ) ^ p := by
          dsimp [E]; exact_mod_cast hlo1
        have hhi2_r : (a : ℝ) ^ p + (b : ℝ) ^ p + (c₂ : ℝ) ^ p + (d₂ : ℝ) ^ p ≤ E ^ p + (w : ℝ) := by
          dsimp [E]; exact_mod_cast hhi2
        have hfl : (w : ℝ) ≤ Δ := Nat.floor_le (by dsimp [Δ]; positivity)
        have hc2_nn : (0 : ℝ) ≤ (c₂ : ℝ) ^ p := by positivity
        linarith only [h1, hlo1_r, hhi2_r, hfl, hc2_nn]
      have hΔ_le : Δ ≤ (1 : ℝ) / 100 * (d₁ : ℝ) ^ p := by
        dsimp [Δ]
        have hs4 : 1 ≤ s ^ 4 := one_le_pow₀ hs1.le
        calc E ^ p / (400 * s ^ 4) ≤ E ^ p / 400 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hs4])
          _ ≤ (4 * (d₁ : ℝ) ^ p) / 400 := div_le_div_of_nonneg_right h4d1 (by norm_num)
          _ = (1 : ℝ) / 100 * (d₁ : ℝ) ^ p := by ring
      have hrat : (d₂ : ℝ) ^ p ≤ ((201 : ℝ) / 100) * (d₁ : ℝ) ^ p := by linarith only [hd2_le, hΔ_le]
      have hd1_ge : (d₂ : ℝ) * ((201 : ℝ) / 100) ^ (-(1 : ℝ) / p) ≤ (d₁ : ℝ) := by
        have hmul : (d₂ : ℝ) ^ p * ((201 : ℝ) / 100) ^ (-1 : ℝ) ≤ (d₁ : ℝ) ^ p := by
          rw [Real.rpow_neg_one]; linarith only [hrat]
        have hpow := Real.rpow_le_rpow (by positivity) hmul (by positivity : (0 : ℝ) ≤ 1 / p)
        rw [Real.mul_rpow (pow_nonneg (Nat.cast_nonneg d₂) p) (Real.rpow_nonneg (by norm_num) _),
            ← Real.rpow_natCast (d₂ : ℝ) p, ← Real.rpow_mul (Nat.cast_nonneg d₂),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 201 / 100),
            ← Real.rpow_natCast (d₁ : ℝ) p, ← Real.rpow_mul (Nat.cast_nonneg d₁)] at hpow
        have hpp : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp
        rw [hpp, Real.rpow_one, Real.rpow_one, show (-1 : ℝ) * (1 / p) = -(1 : ℝ) / p by ring] at hpow
        exact hpow
      have hsub := one_sub_rpow_neg_le (x := (201 : ℝ) / 100) (by norm_num) (by omega : 1 ≤ p)
      have hlog := log_201_100_lt
      have hd2_le_E : (d₂ : ℝ) ≤ E := by dsimp [E]; exact_mod_cast hd2.le
      calc (d₂ : ℝ) - d₁
          ≤ (d₂ : ℝ) * (1 - ((201 : ℝ) / 100) ^ (-(1 : ℝ) / p)) := by linarith only [hd1_ge]
        _ ≤ E * (Real.log ((201 : ℝ) / 100) / p) :=
            mul_le_mul hd2_le_E hsub (by
              have : ((201 : ℝ) / 100) ^ (-(1 : ℝ) / p) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
                  have h1p : (0 : ℝ) ≤ 1 / p := by positivity
                  rw [neg_div]; linarith only [h1p])
              linarith only [this]) he_pos.le
        _ ≤ E * ((71 : ℝ) / 100 / p) := by gcongr
        _ = (71 : ℝ) / 100 * (E / p) := by ring
        _ = (71 : ℝ) / 100 * s ^ 3 := by rw [hs3]
    -- Count LHS by fibering over (a, b) ∈ pairs, mapping each i to its d value
    classical
    let wit_ab : ℕ → ℕ × ℕ := fun i =>
      if hi : i ∈ LHS then ((hwit i hi).choose, (hwit i hi).choose_spec.choose) else (0, 0)
    let wit_d : ℕ → ℕ := fun i =>
      if hi : i ∈ LHS then (hwit i hi).choose_spec.choose_spec.choose_spec.choose else 0
    have hcard_ab : ∀ ab ∈ pairs,
        ((LHS.filter (fun i => wit_ab i = ab)).card : ℝ) ≤ 1 + (71 : ℝ) / 100 * s ^ 3 := by
      intro ab _
      set S := LHS.filter (fun i => wit_ab i = ab)
      by_cases hne : S.Nonempty
      · let D := S.image wit_d
        have hScard : S.card ≤ D.card := by
          apply Finset.card_le_card_of_injOn wit_d
          · intro i hi; exact Finset.mem_image_of_mem _ (Finset.mem_coe.mp hi)
          · intro i₁ hi₁ i₂ hi₂ hdeq
            obtain ⟨hl1, hab1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)
            obtain ⟨hl2, hab2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)
            have hab_eq : wit_ab i₁ = wit_ab i₂ := hab1.trans hab2.symm
            dsimp only [wit_ab] at hab_eq; rw [dif_pos hl1, dif_pos hl2] at hab_eq
            dsimp only [wit_d] at hdeq; rw [dif_pos hl1, dif_pos hl2] at hdeq
            obtain ⟨ha, hb⟩ := Prod.mk.inj hab_eq
            set w1 := hwit i₁ hl1; set w2 := hwit i₂ hl2
            set a1 := w1.choose; set b1 := w1.choose_spec.choose
            set c1 := w1.choose_spec.choose_spec.choose
            set d1 := w1.choose_spec.choose_spec.choose_spec.choose
            set a2 := w2.choose; set b2 := w2.choose_spec.choose
            set c2 := w2.choose_spec.choose_spec.choose
            set d2 := w2.choose_spec.choose_spec.choose_spec.choose
            have s1 : a1 ≤ b1 ∧ b1 ≤ c1 ∧ c1 ≤ d1 ∧ d1 < e ∧
                e ^ p + i₁ = a1 ^ p + b1 ^ p + c1 ^ p + d1 ^ p :=
              w1.choose_spec.choose_spec.choose_spec.choose_spec
            have s2 : a2 ≤ b2 ∧ b2 ≤ c2 ∧ c2 ≤ d2 ∧ d2 < e ∧
                e ^ p + i₂ = a2 ^ p + b2 ^ p + c2 ^ p + d2 ^ p :=
              w2.choose_spec.choose_spec.choose_spec.choose_spec
            change a1 = a2 at ha; change b1 = b2 at hb; change d1 = d2 at hdeq
            have hc := hc_unique a1 b1 c1 c2 d1 d1
              s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.1 (hb.symm ▸ s2.2.1) (hdeq.symm ▸ s2.2.2.1)
              (by omega) (by have := (Finset.mem_filter.mp hl1).1; rw [Finset.mem_range] at this; omega)
              (by rw [ha, hb, hdeq]; omega)
              (by rw [ha, hb, hdeq]; have := (Finset.mem_filter.mp hl2).1; rw [Finset.mem_range] at this; omega)
            rw [show i₁ = a1 ^ p + b1 ^ p + c1 ^ p + d1 ^ p - e ^ p by omega,
              show i₂ = a2 ^ p + b2 ^ p + c2 ^ p + d2 ^ p - e ^ p by omega,
              ha, hb, hc, hdeq]
        have hDne : D.Nonempty := hne.image _
        let dmin := D.min' hDne
        let dmax := D.max' hDne
        obtain ⟨i1, hi1, hdm1⟩ := Finset.mem_image.mp (Finset.min'_mem D hDne)
        obtain ⟨i2, hi2, hdm2⟩ := Finset.mem_image.mp (Finset.max'_mem D hDne)
        obtain ⟨hl1, hab1⟩ := Finset.mem_filter.mp hi1
        obtain ⟨hl2, hab2⟩ := Finset.mem_filter.mp hi2
        have hd_span : (dmax : ℝ) - dmin ≤ (71 : ℝ) / 100 * s ^ 3 := by
          have hab12 : wit_ab i1 = wit_ab i2 := hab1.trans hab2.symm
          dsimp only [wit_ab] at hab12; rw [dif_pos hl1, dif_pos hl2] at hab12
          dsimp only [wit_d] at hdm1 hdm2; rw [dif_pos hl1] at hdm1; rw [dif_pos hl2] at hdm2
          obtain ⟨ha, hb⟩ := Prod.mk.inj hab12
          set w1 := hwit i1 hl1; set w2 := hwit i2 hl2
          set a1 := w1.choose; set b1 := w1.choose_spec.choose
          set c1 := w1.choose_spec.choose_spec.choose
          set d1 := w1.choose_spec.choose_spec.choose_spec.choose
          set a2 := w2.choose; set b2 := w2.choose_spec.choose
          set c2 := w2.choose_spec.choose_spec.choose
          set d2 := w2.choose_spec.choose_spec.choose_spec.choose
          have s1 : a1 ≤ b1 ∧ b1 ≤ c1 ∧ c1 ≤ d1 ∧ d1 < e ∧
              e ^ p + i1 = a1 ^ p + b1 ^ p + c1 ^ p + d1 ^ p :=
            w1.choose_spec.choose_spec.choose_spec.choose_spec
          have s2 : a2 ≤ b2 ∧ b2 ≤ c2 ∧ c2 ≤ d2 ∧ d2 < e ∧
              e ^ p + i2 = a2 ^ p + b2 ^ p + c2 ^ p + d2 ^ p :=
            w2.choose_spec.choose_spec.choose_spec.choose_spec
          change a1 = a2 at ha; change b1 = b2 at hb
          change d1 = dmin at hdm1; change d2 = dmax at hdm2
          rw [← hdm1, ← hdm2]
          exact hd_range a1 b1 c1 d1 c2 d2 s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1
            s1.1 (hb.symm ▸ s2.2.1) s2.2.2.1 s2.2.2.2.1
            (by omega) (by have := (Finset.mem_filter.mp hl1).1; rw [Finset.mem_range] at this; omega)
            (by rw [ha, hb]; omega)
            (by rw [ha, hb]; have := (Finset.mem_filter.mp hl2).1; rw [Finset.mem_range] at this; omega)
        have hmin_le : dmin ≤ dmax := Finset.min'_le _ _ (Finset.max'_mem D hDne)
        have hDcard : D.card ≤ dmax - dmin + 1 := by
          calc D.card ≤ (Finset.Icc dmin dmax).card :=
                Finset.card_le_card fun d hd => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hd, Finset.le_max' _ _ hd⟩
            _ = dmax + 1 - dmin := Nat.card_Icc _ _
            _ = dmax - dmin + 1 := by omega
        have hcast_sub : ((dmax - dmin : ℕ) : ℝ) = (dmax : ℝ) - dmin := Nat.cast_sub hmin_le
        calc (S.card : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hScard
          _ ≤ ((dmax - dmin + 1 : ℕ) : ℝ) := by exact_mod_cast hDcard
          _ = (dmax : ℝ) - dmin + 1 := by push_cast; rw [hcast_sub]
          _ ≤ 1 + (71 : ℝ) / 100 * s ^ 3 := by linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum_card : LHS.card = ∑ ab ∈ pairs, (LHS.filter (fun i => wit_ab i = ab)).card := by
      have : LHS = pairs.biUnion (fun ab => LHS.filter (fun i => wit_ab i = ab)) := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hi
          refine ⟨wit_ab i, ?_, hi, rfl⟩
          dsimp only [wit_ab]; rw [dif_pos hi]
          have s1 := (hwit i hi).choose_spec.choose_spec.choose_spec.choose_spec
          simp only [pairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Ico,
            Prod.mk.injEq]
          exact ⟨_, by omega, _, ⟨s1.1, by omega⟩, rfl, rfl⟩
        · rintro ⟨_, _, hi, _⟩; exact hi
      conv_lhs => rw [this]
      rw [Finset.card_biUnion]
      intro a _ b _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hlhs_norm : (LHS.card : ℝ) / Norm ≤ (71 : ℝ) / 100 * s + 1 / s ^ 2 := by
      have htot : (LHS.card : ℝ) ≤ (E * (E + 1) / 2) * (1 + (71 : ℝ) / 100 * s ^ 3) := by
        have hpairs_r : (pairs.card : ℝ) ≤ E * (E + 1) / 2 := by
          rw [hpairs_card]
          have : 2 * (e * (e + 1) / 2) ≤ e * (e + 1) := Nat.mul_div_le _ _
          have : (2 : ℝ) * (e * (e + 1) / 2 : ℕ) ≤ E * (E + 1) := by dsimp [E]; exact_mod_cast this
          linarith
        calc (LHS.card : ℝ) = ∑ ab ∈ pairs, ((LHS.filter (fun i => wit_ab i = ab)).card : ℝ) := by
              rw [hsum_card]; push_cast; rfl
          _ ≤ ∑ _ab ∈ pairs, (1 + (71 : ℝ) / 100 * s ^ 3) := Finset.sum_le_sum hcard_ab
          _ = (pairs.card : ℝ) * (1 + (71 : ℝ) / 100 * s ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hpairs_r (by positivity)
      calc (LHS.card : ℝ) / Norm
          ≤ (E * (E + 1) / 2) * (1 + (71 : ℝ) / 100 * s ^ 3) / Norm :=
            div_le_div_of_nonneg_right htot hNorm_pos.le
        _ = (21 / (p : ℝ)) * ((71 : ℝ) / 100 * s + 1 / s ^ 2) := by
            have hNorm_eq : Norm = (E * (E + 1) / 2) * (s ^ 2 * (p : ℝ) / 21) := by dsimp [Norm]; ring
            have hE_ne : E ≠ 0 := he_pos.ne'
            have hE1 : E + 1 ≠ 0 := by linarith
            rw [hNorm_eq]; field_simp [hE_ne, hE1, hp_pos.ne', hs_pos.ne']; ring
        _ ≤ 1 * ((71 : ℝ) / 100 * s + 1 / s ^ 2) := by
            gcongr; rw [div_le_one hp_pos]; exact_mod_cast hp
        _ = _ := one_mul _
    -- Compare on [1, 2], [2, 3], [3, 4]
    have hlt_F : (71 : ℝ) / 100 * s + 1 / s ^ 2 < F_lb s := by
      by_cases h2 : s ≤ 2
      · have hcvx := convex_one_div_sq (a := 1) (b := 2) (by norm_num) hs1.le h2
        exact (hcvx.trans_lt F_lb_1_gt).trans_le (F_lb_mono (by norm_num) hs1.le)
      · push Not at h2
        by_cases h3 : s ≤ 3
        · have hcvx := convex_one_div_sq (a := 2) (b := 3) (by norm_num) h2.le h3
          exact (hcvx.trans_lt F_lb_2_gt).trans_le (F_lb_mono (by norm_num) h2.le)
        · push Not at h3
          have hcvx := convex_one_div_sq (a := 3) (b := 4) (by norm_num) h3.le hs_le
          exact (hcvx.trans_lt F_lb_3_gt).trans_le (F_lb_mono (by norm_num) h3.le)
    have hlt : (LHS.card : ℝ) / Norm <
        (((Finset.range (w + 1)).filter (fun i => HasRep p (e ^ p + i) e)).card : ℝ) / Norm :=
      hlhs_norm.trans_lt (hlt_F.trans_le hrhs)
    exact_mod_cast (div_lt_div_iff_of_pos_right hNorm_pos).mp hlt


/-! ## Section 4: Regime `s ≥ 4` — Pair Geometry & Retaining One `c` per `d` -/

namespace HardRegime

/-- Concave upper envelope `D(x) = (2 C^p - x^p)^(1/p)` for `x ∈ [0, C]`. -/
noncomputable def Dfn (p : ℕ) (C x : ℝ) : ℝ :=
  (2 * C ^ p - x ^ p) ^ ((1 : ℝ) / p)

lemma Dfn_pow {p : ℕ} (hp : 1 ≤ p) {C x : ℝ} (hC : 0 ≤ C) (hx0 : 0 ≤ x) (hxC : x ≤ C) :
    (Dfn p C x) ^ p = 2 * C ^ p - x ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hbase : 0 ≤ 2 * C ^ p - x ^ p := by
    have := pow_le_pow_left₀ hx0 hxC p
    have hCp : 0 ≤ C ^ p := pow_nonneg hC p
    linarith
  dsimp [Dfn]
  rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hbase]
  simp [hp_pos.ne']

lemma Dfn_ge_C {p : ℕ} (hp : 1 ≤ p) {C x : ℝ} (hC : 0 ≤ C) (hx0 : 0 ≤ x) (hxC : x ≤ C) :
    C ≤ Dfn p C x := by
  apply le_rpow_inv_of_pow_le (by omega) hC
  have := pow_le_pow_left₀ hx0 hxC p; linarith

lemma Dfn_anti {p : ℕ} (hp : 1 ≤ p) {C x₁ x₂ : ℝ} (hC : 0 ≤ C)
    (hx1 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (hx2 : x₂ ≤ C) :
    Dfn p C x₂ ≤ Dfn p C x₁ := by
  dsimp [Dfn]
  apply Real.rpow_le_rpow
  · have := pow_le_pow_left₀ (hx1.trans h12) hx2 p
    have hCp : 0 ≤ C ^ p := pow_nonneg hC p
    linarith
  · have := pow_le_pow_left₀ hx1 h12 p; linarith
  · positivity

lemma Dfn_lipschitz {p : ℕ} (hp : 1 ≤ p) {C x₁ x₂ : ℝ} (hC : 0 ≤ C)
    (hx1 : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (hx2 : x₂ ≤ C) :
    Dfn p C x₁ - Dfn p C x₂ ≤ x₂ - x₁ := by
  set y1 := Dfn p C x₁
  set y2 := Dfn p C x₂
  have hy2_ge : C ≤ y2 := Dfn_ge_C hp hC (hx1.trans h12) hx2
  have hy12 : y2 ≤ y1 := Dfn_anti hp hC hx1 h12 hx2
  have hsum : y1 ^ p - y2 ^ p = x₂ ^ p - x₁ ^ p := by
    rw [Dfn_pow hp hC hx1 (h12.trans hx2), Dfn_pow hp hC (hx1.trans h12) hx2]; ring
  have hlo := (pow_sub_pow_bounds (hC.trans hy2_ge) hy12 hp).1
  have hhi := (pow_sub_pow_bounds hx1 h12 hp).2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hx2_le_y2 : x₂ ^ (p - 1) ≤ y2 ^ (p - 1) :=
    pow_le_pow_left₀ (hx1.trans h12) (hx2.trans hy2_ge) (p - 1)
  have hcomb : (p : ℝ) * y2 ^ (p - 1) * (y1 - y2) ≤ (p : ℝ) * y2 ^ (p - 1) * (x₂ - x₁) := by
    calc (p : ℝ) * y2 ^ (p - 1) * (y1 - y2)
        ≤ y1 ^ p - y2 ^ p := hlo
      _ = x₂ ^ p - x₁ ^ p := hsum
      _ ≤ (p : ℝ) * x₂ ^ (p - 1) * (x₂ - x₁) := hhi
      _ ≤ (p : ℝ) * y2 ^ (p - 1) * (x₂ - x₁) := by
          gcongr
  by_cases hC0 : C = 0
  · subst hC0
    have hx10 : x₁ = 0 := le_antisymm (h12.trans hx2) hx1
    have hx20 : x₂ = 0 := le_antisymm hx2 (hx1.trans h12)
    subst hx10; subst hx20; simp [y1, y2]
  have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  have hfac_pos : 0 < (p : ℝ) * y2 ^ (p - 1) := by
    have hy2_pos : 0 < y2 := lt_of_lt_of_le hCpos hy2_ge
    positivity
  exact le_of_mul_le_mul_left hcomb hfac_pos

lemma Dfn_concave {p : ℕ} (hp : 1 ≤ p) {C x₁ x₂ t : ℝ} (hC : 0 ≤ C)
    (hx1 : 0 ≤ x₁) (hx1C : x₁ ≤ C) (hx2 : 0 ≤ x₂) (hx2C : x₂ ≤ C)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Dfn p C x₁ + t * Dfn p C x₂ ≤ Dfn p C ((1 - t) * x₁ + t * x₂) := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hcvx := convexOn_pow (𝕜 := ℝ) p
  have hx_le : (1 - t) * x₁ + t * x₂ ≤ C := by nlinarith
  have hx_nn : 0 ≤ (1 - t) * x₁ + t * x₂ := by positivity
  have hy1_nn : 0 ≤ Dfn p C x₁ := by
    dsimp [Dfn]
    apply Real.rpow_nonneg
    have := pow_le_pow_left₀ hx1 hx1C p
    linarith [pow_nonneg hC p]
  have hy2_nn : 0 ≤ Dfn p C x₂ := by
    dsimp [Dfn]
    apply Real.rpow_nonneg
    have := pow_le_pow_left₀ hx2 hx2C p
    linarith [pow_nonneg hC p]
  have hp_x : ((1 - t) * x₁ + t * x₂) ^ p ≤ (1 - t) * x₁ ^ p + t * x₂ ^ p :=
    hcvx.2 hx1 hx2 h1t ht0 (by ring)
  have hp_y : ((1 - t) * Dfn p C x₁ + t * Dfn p C x₂) ^ p ≤
      (1 - t) * (Dfn p C x₁) ^ p + t * (Dfn p C x₂) ^ p :=
    hcvx.2 hy1_nn hy2_nn h1t ht0 (by ring)
  apply le_rpow_inv_of_pow_le (by omega) (by positivity)
  have h1 := Dfn_pow hp hC hx1 hx1C
  have h2 := Dfn_pow hp hC hx2 hx2C
  rw [h1, h2] at hp_y
  linarith

/-- Three-point secant slope monotonicity for a concave function `f`:
    if `x₁ < x₂ < x₃`, then `(f x₃ - f x₂)/(x₃ - x₂) ≤ (f x₂ - f x₁)/(x₂ - x₁)`. -/
lemma concave_secant_le {f : ℝ → ℝ} {x₁ x₂ x₃ : ℝ}
    (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hconc : (x₃ - x₂) / (x₃ - x₁) * f x₁ + (x₂ - x₁) / (x₃ - x₁) * f x₃ ≤ f x₂) :
    (f x₃ - f x₂) / (x₃ - x₂) ≤ (f x₂ - f x₁) / (x₂ - x₁) := by
  have h13 : 0 < x₃ - x₁ := by linarith
  have h21 : 0 < x₂ - x₁ := by linarith
  have h32 : 0 < x₃ - x₂ := by linarith
  rw [div_le_div_iff₀ h32 h21]
  have hmul := mul_le_mul_of_nonneg_right hconc h13.le
  have hlhs : ((x₃ - x₂) / (x₃ - x₁) * f x₁ + (x₂ - x₁) / (x₃ - x₁) * f x₃) * (x₃ - x₁) =
      (x₃ - x₂) * f x₁ + (x₂ - x₁) * f x₃ := by field_simp
  linarith

lemma Dfn_secant_le {p : ℕ} (hp : 1 ≤ p) {C x₁ x₂ x₃ : ℝ} (hC : 0 ≤ C)
    (hx1 : 0 ≤ x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (hx3 : x₃ ≤ C) :
    (Dfn p C x₃ - Dfn p C x₂) / (x₃ - x₂) ≤ (Dfn p C x₂ - Dfn p C x₁) / (x₂ - x₁) := by
  have h13 : 0 < x₃ - x₁ := by linarith
  set t := (x₂ - x₁) / (x₃ - x₁)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one h13]; linarith
  have h1t : 1 - t = (x₃ - x₂) / (x₃ - x₁) := by dsimp [t]; field_simp; ring
  have hmid : (1 - t) * x₁ + t * x₃ = x₂ := by dsimp [t]; field_simp; ring
  have hc := Dfn_concave hp hC hx1 (by linarith) (by linarith) hx3 ht0 ht1
  rw [hmid, h1t] at hc
  exact concave_secant_le h12 h23 hc

/-- Four-point secant slope monotonicity for a concave function `Dfn`:
    for `0 ≤ x₁ < x₂ ≤ x₃ < x₄ ≤ C`,
    `(D(x₄) - D(x₃))/(x₄ - x₃) ≤ (D(x₂) - D(x₁))/(x₂ - x₁)`. -/
lemma Dfn_secant_le_four {p : ℕ} (hp : 1 ≤ p) {C x₁ x₂ x₃ x₄ : ℝ} (hC : 0 ≤ C)
    (hx1 : 0 ≤ x₁) (h12 : x₁ < x₂) (h23 : x₂ ≤ x₃) (h34 : x₃ < x₄) (hx4 : x₄ ≤ C) :
    (Dfn p C x₄ - Dfn p C x₃) / (x₄ - x₃) ≤ (Dfn p C x₂ - Dfn p C x₁) / (x₂ - x₁) := by
  by_cases heq : x₂ = x₃
  · subst heq; exact Dfn_secant_le hp hC hx1 h12 h34 hx4
  have h23' : x₂ < x₃ := lt_of_le_of_ne h23 heq
  exact (Dfn_secant_le hp hC (by linarith) h23' h34 hx4).trans
    (Dfn_secant_le hp hC hx1 h12 h23' (by linarith))

/-- Retaining one `c` per `d` costs at most `0.18 * s^2 * p / 21` extra points per active pair. -/
lemma extra_c_per_d_bound {p e : ℕ} (hp : 21 ≤ p) (he : 16 ≤ e)
    {s : ℝ} (hs3 : s ^ 3 = (e : ℝ) / (p : ℝ)) (hs_ge : 4 ≤ s)
    (a b : ℕ) (S_ab : Finset (ℕ × ℕ))
    (hS : ∀ cd ∈ S_ab, a ≤ b ∧ b ≤ cd.1 ∧ cd.1 ≤ cd.2 ∧ cd.2 < e ∧
      (e : ℝ) ^ p ≤ (a : ℝ) ^ p + (b : ℝ) ^ p + (cd.1 : ℝ) ^ p + (cd.2 : ℝ) ^ p ∧
      (a : ℝ) ^ p + (b : ℝ) ^ p + (cd.1 : ℝ) ^ p + (cd.2 : ℝ) ^ p ≤
        (e : ℝ) ^ p + (e : ℝ) ^ p / (400 * s ^ 4)) :
    let Dset := S_ab.image Prod.snd
    ((S_ab.card - Dset.card : ℕ) : ℝ) ≤ (18 : ℝ) / 100 * (s ^ 2 * (p : ℝ) / 21) := by
  intro Dset
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_r : (21 : ℝ) ≤ p := by exact_mod_cast hp
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := by linarith
  set E : ℝ := (e : ℝ)
  set ρ : ℝ := s ^ 3
  set Δ : ℝ := E ^ p / (400 * s ^ 4)
  have hρ_eq : E / p = ρ := hs3.symm
  have hE_eq : E = p * ρ := by rw [← hρ_eq]; field_simp
  -- For each d ∈ Dset, bound #(S_ab.filter (·.2 = d)) - 1
  have hfiber_le : ∀ d ∈ Dset,
      ((S_ab.filter (fun cd => cd.2 = d)).card - 1 : ℝ) ≤
        3 / (400 * s) * (1 + (ρ / ((e - d : ℕ) : ℝ)) ^ (1 - (1 : ℝ) / p)) ∧
      1 ≤ e - d ∧ ((e - d : ℕ) : ℝ) ≤ (14 : ℝ) / 10 * ρ := by
    intro d hd
    set Fd := S_ab.filter (fun cd => cd.2 = d)
    have hFne : Fd.Nonempty := by
      obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨cd, Finset.mem_filter.mpr ⟨hcd, rfl⟩⟩
    let Cd := Fd.image Prod.fst
    have hCne : Cd.Nonempty := hFne.image _
    have hFcard : Fd.card = Cd.card := by
      apply Finset.card_bij (fun cd _ => cd.1)
      · intro cd hcd; exact Finset.mem_image_of_mem _ hcd
      · intro cd1 h1 cd2 h2 heq
        ext
        · exact heq
        · exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
      · intro c hc
        obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨cd, hcd, rfl⟩
    let cmin := Cd.min' hCne
    let cmax := Cd.max' hCne
    obtain ⟨cd1, hcd1, hcm1⟩ := Finset.mem_image.mp (Finset.min'_mem Cd hCne)
    obtain ⟨cd2, hcd2, hcm2⟩ := Finset.mem_image.mp (Finset.max'_mem Cd hCne)
    obtain ⟨hs1, hd1⟩ := Finset.mem_filter.mp hcd1
    obtain ⟨hs2, hd2⟩ := Finset.mem_filter.mp hcd2
    have sp1 := hS cd1 hs1
    have sp2 := hS cd2 hs2
    have hde : d < e := hd1 ▸ sp1.2.2.2.1
    set j : ℕ := e - d
    have hj_pos : 1 ≤ j := by omega
    have hj_rpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj_pos
    have hd_eq : (d : ℝ) = E - j := by
      have : ((e - d : ℕ) : ℝ) = E - d := Nat.cast_sub hde.le
      dsimp [j]; linarith
    -- Bound j ≤ 1.4 * ρ from 4 d^p ≥ E^p
    have hj_le : (j : ℝ) ≤ (14 : ℝ) / 10 * ρ := by
      have h4d : E ^ p ≤ 4 * (d : ℝ) ^ p := by
        have h1 : (a : ℝ) ^ p ≤ (d : ℝ) ^ p :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (sp1.1.trans (sp1.2.1.trans (sp1.2.2.1.trans hd1.le)))) p
        have h2 : (b : ℝ) ^ p ≤ (d : ℝ) ^ p :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (sp1.2.1.trans (sp1.2.2.1.trans hd1.le))) p
        have h3 : (cd1.1 : ℝ) ^ p ≤ (d : ℝ) ^ p :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (sp1.2.2.1.trans hd1.le)) p
        have hlo := sp1.2.2.2.2.1; rw [hd1] at hlo; linarith
      have hd_ge : E * (4 : ℝ) ^ (-(1 : ℝ) / p) ≤ (d : ℝ) := by
        have h1 : E ^ p * (4 : ℝ) ^ (-1 : ℝ) ≤ (d : ℝ) ^ p := by rw [Real.rpow_neg_one]; linarith
        have := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / p)
        rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast E p, ← Real.rpow_mul he_pos.le,
            ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (d : ℝ) p, ← Real.rpow_mul (by positivity)] at this
        have hpp : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp
        rw [hpp, Real.rpow_one, Real.rpow_one, show (-1 : ℝ) * (1 / p) = -(1 : ℝ) / p by ring] at this
        exact this
      have hsub := one_sub_rpow_neg_le (x := 4) (by norm_num) (by omega : 1 ≤ p)
      have hlog4 := log_four_lt_14
      calc (j : ℝ) = E - d := by linarith
        _ ≤ E * (1 - (4 : ℝ) ^ (-(1 : ℝ) / p)) := by linarith
        _ ≤ E * (Real.log 4 / p) := mul_le_mul_of_nonneg_left hsub he_pos.le
        _ ≤ E * ((14 : ℝ) / 10 / p) := by gcongr
        _ = (14 : ℝ) / 10 * ρ := by rw [hE_eq]; field_simp
    -- Bound cmin^p ≥ E^p * j / (3 * (ρ + j))
    have hcmin_lb : E ^ p * (j : ℝ) / (3 * (ρ + j)) ≤ (cmin : ℝ) ^ p := by
      have h3c : E ^ p - (d : ℝ) ^ p ≤ 3 * (cmin : ℝ) ^ p := by
        have h1 : (a : ℝ) ^ p ≤ (cmin : ℝ) ^ p := by
          have : a ≤ cmin := sp1.1.trans (sp1.2.1.trans_eq hcm1)
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) p
        have h2 : (b : ℝ) ^ p ≤ (cmin : ℝ) ^ p := by
          have : b ≤ cmin := sp1.2.1.trans_eq hcm1
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) p
        have hlo := sp1.2.2.2.2.1; rw [hd1, hcm1] at hlo; linarith
      have hber := one_sub_pow_ge (u := (j : ℝ) / E) (by positivity)
        (by
          rw [div_le_one he_pos]
          dsimp [E, j]
          exact_mod_cast (Nat.sub_le e d)) p
      have hrew : (1 - (j : ℝ) / E) ^ p = (d : ℝ) ^ p / E ^ p := by
        rw [← div_pow]; congr 1; rw [hd_eq]; field_simp
      rw [hrew] at hber
      have hfrac : (p : ℝ) * ((j : ℝ) / E) / (1 + (p : ℝ) * ((j : ℝ) / E)) = (j : ℝ) / (ρ + j) := by
        have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
        rw [hE_eq]; field_simp
      rw [hfrac] at hber
      have hmul := mul_le_mul_of_nonneg_left hber (pow_nonneg he_pos.le p)
      have hsimp : E ^ p * (1 - (d : ℝ) ^ p / E ^ p) = E ^ p - (d : ℝ) ^ p := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ (pow_pos he_pos p).ne']
      rw [hsimp] at hmul
      have hdiv_eq : E ^ p * ((j : ℝ) / (ρ + j)) = E ^ p * (j : ℝ) / (ρ + j) := by ring
      have hdiv3 : E ^ p * (j : ℝ) / (3 * (ρ + j)) = (E ^ p * (j : ℝ) / (ρ + j)) / 3 := by
        field_simp
      linarith
    have hcmin_pos : (0 : ℝ) < cmin := by
      by_contra h0; push Not at h0
      have : (cmin : ℝ) ^ p = 0 := by
        have : cmin = 0 := by exact_mod_cast (le_antisymm h0 (Nat.cast_nonneg _))
        simp [this, show p ≠ 0 by omega]
      rw [this] at hcmin_lb
      linarith [show 0 < E ^ p * (j : ℝ) / (3 * (ρ + j)) by positivity]
    have hcdiff_le : (cmax : ℝ) - cmin ≤
        3 / (400 * s) * (1 + (ρ / (j : ℝ)) ^ (1 - (1 : ℝ) / p)) := by
      have hmin_le_max : cmin ≤ cmax := Finset.min'_le _ _ (Finset.max'_mem Cd hCne)
      have hdiff_p : (cmax : ℝ) ^ p - (cmin : ℝ) ^ p ≤ Δ := by
        have hlo := sp1.2.2.2.2.1; rw [hd1, hcm1] at hlo
        have hhi := sp2.2.2.2.2.2; rw [hd2, hcm2] at hhi
        linarith
      have hlo_p := (pow_sub_pow_bounds hcmin_pos.le (by exact_mod_cast hmin_le_max : (cmin : ℝ) ≤ cmax) (by omega : 1 ≤ p)).1
      have hpc : (p : ℝ) * (cmin : ℝ) ^ (p - 1) * ((cmax : ℝ) - cmin) ≤ Δ := hlo_p.trans hdiff_p
      have hcmin_p1 : ((cmin : ℝ) ^ p) ^ (1 - (1 : ℝ) / p) = (cmin : ℝ) ^ (p - 1) := by
        rw [← Real.rpow_natCast (cmin : ℝ) p, ← Real.rpow_mul hcmin_pos.le,
            ← Real.rpow_natCast (cmin : ℝ) (p - 1)]
        congr 1
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
        rw [hcast]; field_simp
      have hcmin_p1_lb :
          E ^ (p - 1) * ((j : ℝ) / (3 * (ρ + j))) ^ (1 - (1 : ℝ) / p) ≤ (cmin : ℝ) ^ (p - 1) := by
        rw [← hcmin_p1]
        have hrew : E ^ (p - 1) * ((j : ℝ) / (3 * (ρ + j))) ^ (1 - (1 : ℝ) / p) =
            (E ^ p * ((j : ℝ) / (3 * (ρ + j)))) ^ (1 - (1 : ℝ) / p) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast E p, ← Real.rpow_mul he_pos.le,
              ← Real.rpow_natCast E (p - 1)]
          congr 1
          have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
          rw [hcast]; field_simp
        rw [hrew]
        exact Real.rpow_le_rpow (by positivity) (by simpa [mul_div_assoc] using hcmin_lb)
          (by
            have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast (by omega : 1 ≤ p)
            linarith)
      have hα0 : 0 ≤ 1 - (1 : ℝ) / p := by
        have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast (by omega : 1 ≤ p)
        linarith
      have hα1 : 1 - (1 : ℝ) / p ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / p := by positivity
        linarith
      have hbound_inv : (3 * (ρ + j) / (j : ℝ)) ^ (1 - (1 : ℝ) / p) ≤
          3 * (1 + (ρ / (j : ℝ)) ^ (1 - (1 : ℝ) / p)) := by
        rw [show 3 * (ρ + j) / (j : ℝ) = 3 * (1 + ρ / j) by field_simp; ring]
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        have h3 : (3 : ℝ) ^ (1 - (1 : ℝ) / p) ≤ 3 := by
          calc (3 : ℝ) ^ (1 - (1 : ℝ) / p) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
            _ = 3 := Real.rpow_one 3
        have h1x := one_add_rpow_le_add_rpow (x := ρ / j) (by positivity) hα0 hα1
        exact mul_le_mul h3 h1x (by positivity) (by norm_num)
      have hden_pos : 0 < (p : ℝ) * (cmin : ℝ) ^ (p - 1) := by positivity
      calc (cmax : ℝ) - cmin
          ≤ Δ / ((p : ℝ) * (cmin : ℝ) ^ (p - 1)) := (le_div_iff₀' hden_pos).mpr hpc
        _ ≤ Δ / ((p : ℝ) * (E ^ (p - 1) * ((j : ℝ) / (3 * (ρ + j))) ^ (1 - (1 : ℝ) / p))) := by
            apply div_le_div_of_nonneg_left (by dsimp [Δ]; positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hcmin_p1_lb hp_pos.le
        _ = (1 / (400 * s)) * (3 * (ρ + j) / (j : ℝ)) ^ (1 - (1 : ℝ) / p) := by
            have hinv : (((j : ℝ) / (3 * (ρ + j))) ^ (1 - (1 : ℝ) / p))⁻¹ =
                (3 * (ρ + j) / (j : ℝ)) ^ (1 - (1 : ℝ) / p) := by
              rw [← Real.inv_rpow (by positivity), inv_div]
            have hpowE : E ^ p = E * E ^ (p - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
            have hcancel : Δ / ((p : ℝ) * (E ^ (p - 1) * ((j : ℝ) / (3 * (ρ + j))) ^ (1 - (1 : ℝ) / p))) =
                (E / (400 * s ^ 4 * (p : ℝ))) * (((j : ℝ) / (3 * (ρ + j))) ^ (1 - (1 : ℝ) / p))⁻¹ := by
              dsimp [Δ]; rw [hpowE]
              have hEp1 : E ^ (p - 1) ≠ 0 := (pow_pos he_pos (p - 1)).ne'
              field_simp [hEp1]
            rw [hcancel, hinv, hE_eq]; dsimp [ρ]; field_simp
        _ ≤ (1 / (400 * s)) * (3 * (1 + (ρ / (j : ℝ)) ^ (1 - (1 : ℝ) / p))) := by
            gcongr
        _ = 3 / (400 * s) * (1 + (ρ / (j : ℝ)) ^ (1 - (1 : ℝ) / p)) := by ring
    have hmin_le : cmin ≤ cmax := Finset.min'_le _ _ (Finset.max'_mem Cd hCne)
    have hCcard : Cd.card ≤ cmax - cmin + 1 := by
      calc Cd.card ≤ (Finset.Icc cmin cmax).card :=
            Finset.card_le_card fun c hc => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hc, Finset.le_max' _ _ hc⟩
        _ = cmax + 1 - cmin := Nat.card_Icc _ _
        _ = cmax - cmin + 1 := by omega
    have hcast_sub : ((cmax - cmin : ℕ) : ℝ) = (cmax : ℝ) - cmin := Nat.cast_sub hmin_le
    refine ⟨?_, hj_pos, hj_le⟩
    rw [hFcard]
    have hsub_le : ((Cd.card - 1 : ℕ) : ℝ) ≤ (cmax : ℝ) - cmin := by
      have h1 : Cd.card - 1 ≤ cmax - cmin := by omega
      exact (show ((Cd.card - 1 : ℕ) : ℝ) ≤ (cmax - cmin : ℕ) by exact_mod_cast h1).trans_eq hcast_sub
    have hcast_lhs : (Cd.card : ℝ) - 1 = ((Cd.card - 1 : ℕ) : ℝ) := by
      have hpos : 1 ≤ Cd.card := hCne.card_pos
      simpa using (Nat.cast_sub (R := ℝ) hpos).symm
    rw [hcast_lhs]
    exact hsub_le.trans hcdiff_le
  -- Sum over d ∈ Dset by reindexing j = e - d ∈ Icc 1 ⌊1.4 * ρ⌋₊
  set J : ℕ := ⌊(14 : ℝ) / 10 * ρ⌋₊
  have hS_eq : S_ab.card = ∑ d ∈ Dset, (S_ab.filter (fun cd => cd.2 = d)).card := by
    have : S_ab = Dset.biUnion (fun d => S_ab.filter (fun cd => cd.2 = d)) := by
      ext cd; simp only [Finset.mem_biUnion, Finset.mem_filter, Dset, Finset.mem_image]
      constructor
      · intro h; exact ⟨cd.2, ⟨cd, h, rfl⟩, h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    conv_lhs => rw [this]
    rw [Finset.card_biUnion]
    intro d1 _ d2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro cd h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hD_le_S : Dset.card ≤ S_ab.card := Finset.card_image_le
  have hsum_diff : ((S_ab.card - Dset.card : ℕ) : ℝ) =
      ∑ d ∈ Dset, (((S_ab.filter (fun cd => cd.2 = d)).card : ℝ) - 1) := by
    rw [Nat.cast_sub hD_le_S, hS_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast; rfl
  -- Telescope ∑_{j=1}^J j^(1/p - 1) ≤ p * J^(1/p)
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, (((k + 1 : ℕ) : ℝ) ^ (-(1 - (1 : ℝ) / p))) ≤
      (p : ℝ) * (n : ℝ) ^ ((1 : ℝ) / p) := by
    intro n
    induction n with
    | zero => simp; positivity
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep := rpow_inv_sub_ge (a := (m : ℝ)) (b := ((m + 1 : ℕ) : ℝ))
        (Nat.cast_nonneg _) (by push_cast; linarith) (by omega : 1 ≤ p)
      have hba : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [hba] at hstep
      have hrew : ((m + 1 : ℕ) : ℝ) ^ (-(1 - (1 : ℝ) / p)) =
          (((m + 1 : ℕ) : ℝ) ^ (1 - (1 : ℝ) / p))⁻¹ := Real.rpow_neg (by positivity) _
      rw [hrew]
      have hmul : (((m + 1 : ℕ) : ℝ) ^ (1 - (1 : ℝ) / p))⁻¹ ≤
          (p : ℝ) * (((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / p) - (m : ℝ) ^ ((1 : ℝ) / p)) := by
        have := mul_le_mul_of_nonneg_left hstep hp_pos.le
        have hcancel : (p : ℝ) * (1 / ((p : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (1 - (1 : ℝ) / p))) =
            (((m + 1 : ℕ) : ℝ) ^ (1 - (1 : ℝ) / p))⁻¹ := by field_simp
        rw [hcancel] at this; exact this
      linarith
  have hsum_j : ∑ d ∈ Dset, (1 + (ρ / ((e - d : ℕ) : ℝ)) ^ (1 - (1 : ℝ) / p)) ≤
      (14 : ℝ) / 10 * ρ + (p : ℝ) * ρ * ((14 : ℝ) / 10) ^ ((1 : ℝ) / p) := by
    have hinj : Set.InjOn (fun d : ℕ => e - d) (Dset : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      dsimp only at heq
      have h1 := (hfiber_le d1 (Finset.mem_coe.mp hd1)).2.1
      have h2 := (hfiber_le d2 (Finset.mem_coe.mp hd2)).2.1
      omega
    have hsub_Icc : Dset.image (fun d => e - d) ⊆ Finset.Icc 1 J := by
      intro j hj
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
      have ⟨_, h1, h2⟩ := hfiber_le d hd
      exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
    have hreidx : ∑ d ∈ Dset, (1 + (ρ / ((e - d : ℕ) : ℝ)) ^ (1 - (1 : ℝ) / p)) =
        ∑ j ∈ Dset.image (fun d => e - d), (1 + (ρ / (j : ℝ)) ^ (1 - (1 : ℝ) / p)) :=
      (Finset.sum_image (f := fun j : ℕ => 1 + (ρ / (j : ℝ)) ^ (1 - (1 : ℝ) / p)) hinj).symm
    rw [hreidx]
    calc ∑ j ∈ Dset.image (fun d => e - d), (1 + (ρ / (j : ℝ)) ^ (1 - (1 : ℝ) / p))
        ≤ ∑ j ∈ Finset.Icc 1 J, (1 + (ρ / (j : ℝ)) ^ (1 - (1 : ℝ) / p)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity)
      _ = (J : ℝ) + ρ ^ (1 - (1 : ℝ) / p) *
            ∑ k ∈ Finset.range J, (((k + 1 : ℕ) : ℝ) ^ (-(1 - (1 : ℝ) / p))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          congr 1
          rw [Finset.mul_sum]
          have hbij : ∑ j ∈ Finset.Icc 1 J, (ρ / (j : ℝ)) ^ (1 - (1 : ℝ) / p) =
              ∑ k ∈ Finset.range J, (ρ / ((k + 1 : ℕ) : ℝ)) ^ (1 - (1 : ℝ) / p) := by
            apply Finset.sum_bij (fun j _ => j - 1)
            · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
            · intro j1 h1 j2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
            · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
          rw [hbij]
          apply Finset.sum_congr rfl; intro k _
          rw [Real.div_rpow (by positivity) (by positivity),
              Real.rpow_neg (by positivity), div_eq_mul_inv]
      _ ≤ (14 : ℝ) / 10 * ρ + ρ ^ (1 - (1 : ℝ) / p) * ((p : ℝ) * (J : ℝ) ^ ((1 : ℝ) / p)) := by
          have hJ_le : (J : ℝ) ≤ (14 : ℝ) / 10 * ρ := Nat.floor_le (by positivity)
          linarith [mul_le_mul_of_nonneg_left (htele J) (show 0 ≤ ρ ^ (1 - (1 : ℝ) / p) by positivity)]
      _ ≤ (14 : ℝ) / 10 * ρ + ρ ^ (1 - (1 : ℝ) / p) * ((p : ℝ) * ((14 : ℝ) / 10 * ρ) ^ ((1 : ℝ) / p)) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = (14 : ℝ) / 10 * ρ + (p : ℝ) * ρ * ((14 : ℝ) / 10) ^ ((1 : ℝ) / p) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
          have hρ1 : ρ ^ (1 - (1 : ℝ) / p) * ρ ^ ((1 : ℝ) / p) = ρ := by
            rw [← Real.rpow_add (by positivity)]; simp
          calc (14 : ℝ) / 10 * ρ + ρ ^ (1 - (1 : ℝ) / p) * ((p : ℝ) * (((14 : ℝ) / 10) ^ ((1 : ℝ) / p) * ρ ^ ((1 : ℝ) / p)))
              = (14 : ℝ) / 10 * ρ + (p : ℝ) * (ρ ^ (1 - (1 : ℝ) / p) * ρ ^ ((1 : ℝ) / p)) * ((14 : ℝ) / 10) ^ ((1 : ℝ) / p) := by ring
            _ = _ := by rw [hρ1]
  have h14_ub : ((14 : ℝ) / 10) ^ ((1 : ℝ) / p) ≤ 102 / 100 := by
    calc ((14 : ℝ) / 10) ^ ((1 : ℝ) / p)
        ≤ ((14 : ℝ) / 10) ^ ((1 : ℝ) / 21) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (one_div_le_one_div_of_le (by norm_num) hp_r)
      _ ≤ 102 / 100 :=
          rpow_inv_le_of_le_pow (by decide : (21 : ℕ) ≠ 0) (by norm_num) (by norm_num) (by
            rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            exact_mod_cast (by norm_num : 14 * 100 ^ 21 ≤ 102 ^ 21 * 10))
  calc ((S_ab.card - Dset.card : ℕ) : ℝ)
      = ∑ d ∈ Dset, (((S_ab.filter (fun cd => cd.2 = d)).card : ℝ) - 1) := hsum_diff
    _ ≤ ∑ d ∈ Dset, 3 / (400 * s) * (1 + (ρ / ((e - d : ℕ) : ℝ)) ^ (1 - (1 : ℝ) / p)) :=
        Finset.sum_le_sum fun d hd => (hfiber_le d hd).1
    _ = 3 / (400 * s) * ∑ d ∈ Dset, (1 + (ρ / ((e - d : ℕ) : ℝ)) ^ (1 - (1 : ℝ) / p)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 3 / (400 * s) * ((14 : ℝ) / 10 * ρ + (p : ℝ) * ρ * ((14 : ℝ) / 10) ^ ((1 : ℝ) / p)) := by
        gcongr
    _ ≤ 3 / (400 * s) * ((14 : ℝ) / 10 * ρ + (p : ℝ) * ρ * (102 / 100)) := by gcongr
    _ = (3 / 400) * ((14 : ℝ) / 10 / p + 102 / 100) * (s ^ 2 * (p : ℝ)) := by
        dsimp [ρ]; field_simp
    _ ≤ (3 / 400) * ((14 : ℝ) / 10 / 21 + 102 / 100) * (s ^ 2 * (p : ℝ)) := by
        gcongr
    _ ≤ (18 : ℝ) / 100 * (s ^ 2 * (p : ℝ) / 21) := by
        nlinarith [mul_nonneg (sq_nonneg s) hp_pos.le]

end HardRegime
open HardRegime



/-! ## Section 5: Concave-Chain Edge Analysis, Gap Charging, and Curvature Bound -/

/-- Exact rational upper bound on `sum_{i=2}^K 1/i^2`. -/
lemma sum_inv_sq_le (K : ℕ) :
    ∑ i ∈ Finset.Icc 2 K, (1 : ℝ) / ((i : ℝ) ^ 2) ≤ (646 : ℝ) / 1000 := by
  have htail : ∀ n : ℕ, 5 ≤ n →
      ∑ i ∈ Finset.Icc 5 n, (1 : ℝ) / ((i : ℝ) ^ 2) ≤ 1 / ((4 : ℝ) + 1 / 2) - 1 / ((n : ℝ) + 1 / 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      norm_num [Finset.Icc_self]
    | succ m hm ih =>
      have hsplit : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / ((m : ℝ) + 1 / 2) - 1 / (((m + 1 : ℕ) : ℝ) + 1 / 2) := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 / 2 := by positivity
        have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
        have hm3 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
        rw [div_sub_div _ _ hm1.ne' hm2.ne', div_le_div_iff₀ hm3 (mul_pos hm1 hm2)]
        push_cast; nlinarith
      linarith
  by_cases hK : K ≤ 4
  · calc ∑ i ∈ Finset.Icc 2 K, (1 : ℝ) / ((i : ℝ) ^ 2)
        ≤ ∑ i ∈ Finset.Icc (2 : ℕ) 4, (1 : ℝ) / ((i : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hK) (fun _ _ _ => by positivity)
      _ = (1 : ℝ) / 4 + 1 / 9 + 1 / 16 := by
          have hI : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
          rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          norm_num
      _ ≤ (646 : ℝ) / 1000 := by norm_num
  · push Not at hK
    have hsplit : Finset.Icc 2 K = Finset.Icc 2 4 ∪ Finset.Icc 5 K := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 2 4) (Finset.Icc 5 K) := by
      rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ i ∈ Finset.Icc (2 : ℕ) 4, (1 : ℝ) / ((i : ℝ) ^ 2) = 1 / 4 + 1 / 9 + 1 / 16 := by
      have hI : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
      rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
    have ht := htail K hK
    have hneg : 0 ≤ 1 / ((K : ℝ) + 1 / 2) := by positivity
    linarith

/-- One-step MVT bound: for `i ≥ 5`, `log i / i^2 ≤ (log(i-1)+1)/(i-1) - (log i + 1)/i`. -/
lemma log_div_sq_step {i : ℕ} (hi : 5 ≤ i) :
    Real.log (i : ℝ) / ((i : ℝ) ^ 2) ≤
      (Real.log ((i - 1 : ℕ) : ℝ) + 1) / ((i - 1 : ℕ) : ℝ) - (Real.log (i : ℝ) + 1) / (i : ℝ) := by
  set a : ℝ := ((i - 1 : ℕ) : ℝ)
  set b : ℝ := (i : ℝ)
  have ha_ge : 4 ≤ a := by dsimp [a]; exact_mod_cast (by omega : 4 ≤ i - 1)
  have hab : a < b := by dsimp [a, b]; exact_mod_cast (by omega : i - 1 < i)
  have hba : b - a = 1 := by
    dsimp [a, b]
    have : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ i)
    linarith
  let G : ℝ → ℝ := fun x => -(Real.log x + 1) / x
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt G (Real.log x / x ^ 2) x := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    have h1 : HasDerivAt (fun t => -(Real.log t + 1)) (-x⁻¹) x :=
      ((Real.hasDerivAt_log hxpos.ne').add_const 1).neg
    have h2 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hq := h1.div h2 hxpos.ne'
    exact hq.congr_deriv (by
      have hxne : x ≠ 0 := hxpos.ne'
      rw [show -x⁻¹ * x = -1 by field_simp [hxne]]
      ring)
  have hcont : ContinuousOn G (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G (fun x => Real.log x / x ^ 2) hab hcont
    (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
  have hc_ge : 3 ≤ c := by linarith [hc.1]
  have hc_le : c ≤ b := hc.2.le
  -- Show log x / x^2 is antitone on [3, ∞) via MVT (derivative is (1 - 2 log x) / x^3 < 0)
  have hanti : Real.log b / b ^ 2 ≤ Real.log c / c ^ 2 := by
    by_cases hcb : c = b
    · subst hcb; exact le_refl _
    have hclt : c < b := lt_of_le_of_ne hc_le hcb
    let g : ℝ → ℝ := fun x => Real.log x / x ^ 2
    have hgderiv : ∀ x ∈ Set.Icc c b, HasDerivAt g ((1 - 2 * Real.log x) / x ^ 3) x := by
      intro x hx
      have hxpos : 0 < x := by linarith [hx.1]
      have h1 := Real.hasDerivAt_log hxpos.ne'
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hq := h1.div h2 (pow_pos hxpos 2).ne'
      exact hq.congr_deriv (by
        have hxne : x ≠ 0 := hxpos.ne'
        rw [show x⁻¹ * x ^ 2 = x by field_simp [hxne]]
        field_simp [hxne])
    have hgcont : ContinuousOn g (Set.Icc c b) :=
      fun x hx => (hgderiv x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hgs⟩ := exists_hasDerivAt_eq_slope g (fun x => (1 - 2 * Real.log x) / x ^ 3)
      hclt hgcont (fun x hx => hgderiv x (Set.Ioo_subset_Icc_self hx))
    have hξ_ge : 3 ≤ ξ := by linarith [hξ.1]
    have hlogξ : 1 < Real.log ξ := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
    have hneg : (1 - 2 * Real.log ξ) / ξ ^ 3 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [hgs, div_le_iff₀ (by linarith : 0 < b - c)] at hneg
    linarith
  rw [hba, div_one] at hslope
  dsimp [G] at hslope
  have hrhs_eq : (Real.log a + 1) / a - (Real.log b + 1) / b =
      -(Real.log b + 1) / b - -(Real.log a + 1) / a := by ring
  linarith

lemma sum_log_div_sq_le (K : ℕ) :
    ∑ i ∈ Finset.Icc 2 K, Real.log (i : ℝ) / ((i : ℝ) ^ 2) ≤ (98 : ℝ) / 100 := by
  have hlog2 : Real.log 2 < (6932 : ℝ) / 10000 := by linarith [Real.log_two_lt_d9]
  have hlog3 : Real.log 3 < (11 : ℝ) / 10 := log_three_lt_11
  have hlog4 : Real.log 4 < (13864 : ℝ) / 10000 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; linarith
  have htail : ∀ n : ℕ, 5 ≤ n →
      ∑ i ∈ Finset.Icc 5 n, Real.log (i : ℝ) / ((i : ℝ) ^ 2) ≤
        (Real.log 4 + 1) / 4 - (Real.log (n : ℝ) + 1) / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have := log_div_sq_step (i := 5) (by decide)
      simpa [Finset.Icc_self] using this
    | succ m hm ih =>
      have hsplit : Finset.Icc 5 (m + 1) = insert (m + 1) (Finset.Icc 5 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep := log_div_sq_step (i := m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      linarith
  have hhead : ∑ i ∈ Finset.Icc (2 : ℕ) 4, Real.log (i : ℝ) / ((i : ℝ) ^ 2) =
      Real.log 2 / 4 + Real.log 3 / 9 + Real.log 4 / 16 := by
    have hI : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
    rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
    ring
  by_cases hK : K ≤ 4
  · calc ∑ i ∈ Finset.Icc 2 K, Real.log (i : ℝ) / ((i : ℝ) ^ 2)
        ≤ ∑ i ∈ Finset.Icc (2 : ℕ) 4, Real.log (i : ℝ) / ((i : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hK)
            (fun i hi _ => div_nonneg (Real.log_nonneg (by
              have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
              exact_mod_cast (by omega : 1 ≤ i))) (by positivity))
      _ = Real.log 2 / 4 + Real.log 3 / 9 + Real.log 4 / 16 := hhead
      _ ≤ (98 : ℝ) / 100 := by linarith
  · push Not at hK
    have hsplit : Finset.Icc 2 K = Finset.Icc 2 4 ∪ Finset.Icc 5 K := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 2 4) (Finset.Icc 5 K) := by
      rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, hhead]
    have ht := htail K hK
    have hnn : 0 ≤ (Real.log (K : ℝ) + 1) / (K : ℝ) :=
      div_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ K by exact_mod_cast (by omega : 1 ≤ K))])
        (by positivity)
    linarith

lemma sum_inv_le_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ i ∈ Finset.Icc 2 K, (1 : ℝ) / (i : ℝ) ≤ Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [show Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = -Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) by
        rw [← Real.log_inv, inv_div]] at h1
      have h2 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
      linarith
    linarith

lemma log_div_le_inv_exp {u : ℝ} (hu : 0 < u) : Real.log u / u ≤ (368 : ℝ) / 1000 := by
  have he : Real.exp 1 > 2.718 := by linarith [Real.exp_one_gt_d9]
  have h1 : u / Real.exp 1 - 1 ≥ Real.log (u / Real.exp 1) :=
    Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  have h2 : Real.log u ≤ u / Real.exp 1 := by linarith
  have h3 : Real.log u / u ≤ 1 / Real.exp 1 := by
    rw [div_le_div_iff₀ hu (Real.exp_pos 1)]
    have := (le_div_iff₀ (Real.exp_pos 1)).mp h2
    linarith
  have h4 : 1 / Real.exp 1 ≤ (368 : ℝ) / 1000 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
  exact h3.trans h4

/-- Telescoping upper bound on `#{ (v, l) : 1 ≤ l ≤ v ≤ H, v * l ≤ Y }` (no integrals). -/
lemma hyperbola_count_le {H Y : ℝ} (hY : 1 ≤ Y) (hYH : Real.sqrt Y ≤ H) :
    let S := (Finset.Icc 1 ⌊H⌋₊ ×ˢ Finset.Icc 1 ⌊H⌋₊).filter
      (fun vl => vl.2 ≤ vl.1 ∧ ((vl.1 : ℝ) * vl.2) ≤ Y)
    (S.card : ℝ) ≤ Y * ((1 : ℝ) / 2 + Real.log (H / Real.sqrt Y)) + Real.sqrt Y := by
  intro S
  have hY_pos : 0 < Y := by linarith
  have hsq_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
  have hH_pos : 0 < H := lt_of_lt_of_le hsq_pos hYH
  set x0 : ℝ := Y / H
  have hx0_pos : 0 < x0 := div_pos hY_pos hH_pos
  have hx0_le : x0 ≤ Real.sqrt Y := by
    dsimp [x0]; rw [div_le_iff₀ hH_pos]
    calc Y = Real.sqrt Y * Real.sqrt Y := (Real.mul_self_sqrt hY_pos.le).symm
      _ ≤ Real.sqrt Y * H := by gcongr
  -- Define C^1 concave antiderivative Φ(x) of min(H, Y/x) - x
  let Φ : ℝ → ℝ := fun x =>
    if x ≤ x0 then H * x - x ^ 2 / 2
    else Y * (1 + Real.log (H * x / Y)) - x ^ 2 / 2
  have hΦ_step : ∀ x : ℝ, 0 ≤ x → x + 1 ≤ Real.sqrt Y →
      min H (Y / (x + 1)) - (x + 1) ≤ Φ (x + 1) - Φ x := by
    intro x hx0 hxs
    have hlog_le : ∀ u : ℝ, 0 < u → Real.log u ≤ u - 1 := fun u hu => Real.log_le_sub_one_of_pos hu
    by_cases h1 : x + 1 ≤ x0
    · have h2 : x ≤ x0 := by linarith
      have hmin : min H (Y / (x + 1)) ≤ H := min_le_left _ _
      simp only [Φ, if_pos h1, if_pos h2]
      linarith [show H * (x + 1) - (x + 1) ^ 2 / 2 - (H * x - x ^ 2 / 2) = H - x - 1 / 2 by ring]
    · by_cases h2 : x ≤ x0
      · push Not at h1
        have hmin : min H (Y / (x + 1)) ≤ Y / (x + 1) := min_le_right _ _
        simp only [Φ, if_neg (not_le.mpr h1), if_pos h2]
        have hratio_pos : 0 < Y / (H * (x + 1)) := by positivity
        have hlb : 1 - Y / (H * (x + 1)) ≤ Real.log (H * (x + 1) / Y) := by
          have := hlog_le (Y / (H * (x + 1))) hratio_pos
          rw [show Real.log (Y / (H * (x + 1))) = -Real.log (H * (x + 1) / Y) by
            rw [← Real.log_inv, inv_div]] at this
          linarith
        have hx0_eq : H * x0 = Y := by dsimp [x0]; field_simp
        have hpart1 : Y - H * x = H * (x0 - x) := by linarith
        have hpart2 : Y * (1 - Y / (H * (x + 1))) ≤ Y * (1 + Real.log (H * (x + 1) / Y)) - Y := by
          have := mul_le_mul_of_nonneg_left hlb hY_pos.le
          linarith
        have hdiff_ge : Y / (x + 1) ≤ H * (x0 - x) + Y * (1 - Y / (H * (x + 1))) := by
          have ht0 : 0 ≤ x0 - x := by linarith
          have ht1 : x0 - x ≤ 1 := by linarith
          have hclear : H * (x0 - x) + Y * (1 - Y / (H * (x + 1))) - Y / (x + 1) =
              H * (x0 - x) * (x + 1 - x0) / (x + 1) := by
            dsimp [x0]; field_simp; ring
          have : 0 ≤ H * (x0 - x) * (x + 1 - x0) / (x + 1) :=
            div_nonneg (mul_nonneg (mul_nonneg hH_pos.le ht0) (by linarith)) (by linarith)
          linarith
        linarith
      · push Not at h1 h2
        have hmin : min H (Y / (x + 1)) ≤ Y / (x + 1) := min_le_right _ _
        simp only [Φ, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
        have hlog_step : 1 / (x + 1) ≤ Real.log (H * (x + 1) / Y) - Real.log (H * x / Y) := by
          have hx_pos : 0 < x := lt_trans hx0_pos h2
          have hrew : Real.log (H * (x + 1) / Y) - Real.log (H * x / Y) =
              Real.log ((x + 1) / x) := by
            rw [← Real.log_div (by positivity) (by positivity)]
            congr 1; field_simp
          rw [hrew]
          have := hlog_le (x / (x + 1)) (by positivity)
          rw [show Real.log (x / (x + 1)) = -Real.log ((x + 1) / x) by
            rw [← Real.log_inv, inv_div]] at this
          have h1' : 1 - x / (x + 1) = 1 / (x + 1) := by field_simp; ring
          linarith
        have : Y / (x + 1) ≤ Y * (Real.log (H * (x + 1) / Y) - Real.log (H * x / Y)) := by
          have := mul_le_mul_of_nonneg_left hlog_step hY_pos.le
          simpa [div_eq_mul_inv] using this
        linarith
  have hΦ_eq : Φ (Real.sqrt Y) = Y * ((1 : ℝ) / 2 + Real.log (H / Real.sqrt Y)) := by
    have harg : H * Real.sqrt Y / Y = H / Real.sqrt Y := by
      calc H * Real.sqrt Y / Y = H * Real.sqrt Y / (Real.sqrt Y * Real.sqrt Y) := by
            rw [Real.mul_self_sqrt hY_pos.le]
        _ = H / Real.sqrt Y := by field_simp
    by_cases heq : Real.sqrt Y = x0
    · simp only [Φ, if_pos heq.le]
      have hHsq : H = Real.sqrt Y := by
        have h1 : Y = H * Real.sqrt Y := by dsimp [x0] at heq; rw [eq_div_iff hH_pos.ne'] at heq; linarith
        have h2 : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY_pos.le
        nlinarith
      have hYsq : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY_pos.le
      rw [hHsq, div_self hsq_pos.ne', Real.log_one, hYsq]
      linarith [hYsq]
    · simp only [Φ, if_neg (not_le.mpr (lt_of_le_of_ne hx0_le (Ne.symm heq)))]
      rw [harg, Real.sq_sqrt hY_pos.le]; ring
  have hΦ_mono : ∀ x : ℝ, 0 ≤ x → x ≤ Real.sqrt Y → Φ x ≤ Φ (Real.sqrt Y) := by
    intro x hx0 hxs
    rw [hΦ_eq]
    have hg_mono : ∀ u : ℝ, x0 ≤ u → u ≤ Real.sqrt Y →
        Y * (1 + Real.log (H * u / Y)) - u ^ 2 / 2 ≤
          Y * ((1 : ℝ) / 2 + Real.log (H / Real.sqrt Y)) := by
      intro u hu0 hus
      have hupos : 0 < u := lt_of_lt_of_le hx0_pos hu0
      have hlog : Real.log (H / Real.sqrt Y) - Real.log (H * u / Y) = Real.log (Real.sqrt Y / u) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp
        rw [Real.sq_sqrt hY_pos.le]
      have hlb2 : (1 - u ^ 2 / Y) / 2 ≤ Real.log (Real.sqrt Y / u) := by
        have hsq_eq : Real.log (Real.sqrt Y / u) = Real.log (Y / u ^ 2) / 2 := by
          have : (Real.sqrt Y / u) ^ 2 = Y / u ^ 2 := by rw [div_pow, Real.sq_sqrt hY_pos.le]
          rw [← this, Real.log_pow]; push_cast; ring
        rw [hsq_eq]
        have := Real.log_le_sub_one_of_pos (div_pos (pow_pos hupos 2) hY_pos)
        rw [show Real.log (u ^ 2 / Y) = -Real.log (Y / u ^ 2) by rw [← Real.log_inv, inv_div]] at this
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlb2 hY_pos.le
      have hsimp : Y * ((1 - u ^ 2 / Y) / 2) = Y / 2 - u ^ 2 / 2 := by field_simp
      rw [← hlog] at hmul
      linarith
    by_cases h1 : x ≤ x0
    · simp only [Φ, if_pos h1]
      have hstep1 : H * x - x ^ 2 / 2 ≤ H * x0 - x0 ^ 2 / 2 := by
        have : x0 ≤ H := hx0_le.trans hYH
        nlinarith
      have hstep2 : H * x0 - x0 ^ 2 / 2 = Y * (1 + Real.log (H * x0 / Y)) - x0 ^ 2 / 2 := by
        have hx0_mul : H * x0 = Y := by dsimp [x0]; field_simp
        rw [hx0_mul, div_self hY_pos.ne', Real.log_one]; ring
      exact hstep1.trans (hstep2.trans_le (hg_mono x0 le_rfl hx0_le))
    · push Not at h1
      simp only [Φ, if_neg (not_le.mpr h1)]
      exact hg_mono x h1.le hxs
  set L : ℕ := ⌊Real.sqrt Y⌋₊
  have hcard_sum : (S.card : ℝ) ≤ ∑ l ∈ Finset.Icc 1 L, (min H (Y / (l : ℝ)) - (l : ℝ) + 1) := by
    have hS_sub : S ⊆ (Finset.Icc 1 L).biUnion fun l =>
        (Finset.Icc l ⌊min H (Y / (l : ℝ))⌋₊).image fun v => (v, l) := by
      intro ⟨v, l⟩ hvl
      obtain ⟨hprod, hlv, hmul⟩ := Finset.mem_filter.mp hvl
      obtain ⟨hv, hl⟩ := Finset.mem_product.mp hprod
      rw [Finset.mem_Icc] at hv hl
      have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl.1
      have hl_le : l ≤ L := by
        apply Nat.le_floor
        rw [Real.le_sqrt (by positivity) hY_pos.le]
        have : (l : ℝ) * l ≤ (v : ℝ) * l := mul_le_mul_of_nonneg_right (by exact_mod_cast hlv) hl_pos.le
        rw [sq]; linarith
      have hv_le : v ≤ ⌊min H (Y / (l : ℝ))⌋₊ := by
        apply Nat.le_floor
        apply le_min
        · exact (show (v : ℝ) ≤ ⌊H⌋₊ by exact_mod_cast hv.2).trans (Nat.floor_le hH_pos.le)
        · rw [le_div_iff₀ hl_pos]; exact hmul
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl.1, hl_le⟩,
        Finset.mem_image.mpr ⟨v, Finset.mem_Icc.mpr ⟨hlv, hv_le⟩, rfl⟩⟩
    calc (S.card : ℝ)
        ≤ (((Finset.Icc 1 L).biUnion fun l =>
            (Finset.Icc l ⌊min H (Y / (l : ℝ))⌋₊).image fun v => (v, l)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hS_sub
      _ ≤ ∑ l ∈ Finset.Icc 1 L, (((Finset.Icc l ⌊min H (Y / (l : ℝ))⌋₊).image fun v => (v, l)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ l ∈ Finset.Icc 1 L, (min H (Y / (l : ℝ)) - (l : ℝ) + 1) := by
          apply Finset.sum_le_sum; intro l hl
          have hl1 := (Finset.mem_Icc.mp hl).1
          have hl_le : (l : ℝ) ≤ Real.sqrt Y :=
            (show (l : ℝ) ≤ L by exact_mod_cast (Finset.mem_Icc.mp hl).2).trans (Nat.floor_le hsq_pos.le)
          have hcard_le : ((Finset.Icc l ⌊min H (Y / (l : ℝ))⌋₊).image fun v => (v, l)).card ≤
              ⌊min H (Y / (l : ℝ))⌋₊ + 1 - l := by
            calc _ ≤ (Finset.Icc l ⌊min H (Y / (l : ℝ))⌋₊).card := Finset.card_image_le
              _ = ⌊min H (Y / (l : ℝ))⌋₊ + 1 - l := Nat.card_Icc _ _
          have hl_min : (l : ℝ) ≤ min H (Y / (l : ℝ)) := by
            apply le_min (hl_le.trans hYH)
            rw [le_div_iff₀ (Nat.cast_pos.mpr hl1)]
            calc (l : ℝ) * l ≤ Real.sqrt Y * Real.sqrt Y := by gcongr
              _ = Y := Real.mul_self_sqrt hY_pos.le
          have hl_fl : l ≤ ⌊min H (Y / (l : ℝ))⌋₊ := Nat.le_floor hl_min
          calc _ ≤ ((⌊min H (Y / (l : ℝ))⌋₊ + 1 - l : ℕ) : ℝ) := by exact_mod_cast hcard_le
            _ = (⌊min H (Y / (l : ℝ))⌋₊ : ℝ) - l + 1 := by
                rw [Nat.cast_sub (by omega : l ≤ ⌊min H (Y / (l : ℝ))⌋₊ + 1)]; push_cast; ring
            _ ≤ min H (Y / (l : ℝ)) - (l : ℝ) + 1 := by
                linarith [Nat.floor_le (le_trans (Nat.cast_nonneg l) hl_min)]
  have htele_sum : ∑ l ∈ Finset.Icc 1 L, (min H (Y / (l : ℝ)) - (l : ℝ)) ≤ Φ (L : ℝ) - Φ 0 := by
    have : ∀ n : ℕ, (n : ℝ) ≤ Real.sqrt Y →
        ∑ k ∈ Finset.range n, (min H (Y / ((k + 1 : ℕ) : ℝ)) - ((k + 1 : ℕ) : ℝ)) ≤ Φ (n : ℝ) - Φ 0 := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hm := ih (by push_cast at hn; linarith)
        have hst := hΦ_step (m : ℝ) (Nat.cast_nonneg _) (by push_cast at hn ⊢; exact hn)
        simpa only [Nat.cast_add, Nat.cast_one] using add_le_add hm hst |>.trans_eq (by ring)
    have hbij : ∑ l ∈ Finset.Icc 1 L, (min H (Y / (l : ℝ)) - (l : ℝ)) =
        ∑ k ∈ Finset.range L, (min H (Y / ((k + 1 : ℕ) : ℝ)) - ((k + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_bij (fun l _ => l - 1)
      · intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
      · intro l1 h1 l2 h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
      · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l hl; rw [Finset.mem_Icc] at hl; rw [show l - 1 + 1 = l by omega]
    rw [hbij]; exact this L (Nat.floor_le hsq_pos.le)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, if_pos hx0_pos.le]
  calc (S.card : ℝ)
      ≤ ∑ l ∈ Finset.Icc 1 L, (min H (Y / (l : ℝ)) - (l : ℝ)) + (L : ℝ) := by
        have := hcard_sum
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at this
        exact this
    _ ≤ Φ (L : ℝ) + (L : ℝ) := by linarith [hΦ0]
    _ ≤ Φ (Real.sqrt Y) + Real.sqrt Y := by
        linarith [hΦ_mono (L : ℝ) (Nat.cast_nonneg _) (Nat.floor_le hsq_pos.le),
                  Nat.floor_le hsq_pos.le]
    _ = _ := by rw [hΦ_eq]

/-- Per-pair bound on extra edges beyond the first on highest lines: `≤ 0.388 * s^2 / T`. -/
lemma extra_highest_edges_pair_le {s T : ℝ} (hs : 4 ≤ s) (hT0 : (49 : ℝ) / 100 ≤ T) (hT1 : T ≤ 1)
    (Dset : Finset (ℕ × ℕ)) (mult : ℕ × ℕ → ℕ)
    (hD : ∀ vl ∈ Dset, 1 ≤ vl.2 ∧ vl.2 ≤ vl.1 ∧ (vl.1 : ℝ) ≤ 24 * s)
    (hcurv : ∀ vl ∈ Dset, 2 ≤ mult vl →
      ((vl.1 : ℝ) * vl.2) * ((mult vl : ℝ) ^ 2) ≤ (85 : ℝ) / 1000 * s ^ 2 / T) :
    (∑ vl ∈ Dset, (mult vl - 1 : ℕ) : ℝ) ≤ (388 : ℝ) / 1000 * (s ^ 2 / T) := by
  have hs_pos : 0 < s := by linarith
  have hT_pos : 0 < T := by linarith
  set R : ℝ := (85 : ℝ) / 1000 * s ^ 2 / T
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set H : ℝ := 24 * s
  set K : ℕ := ⌊Real.sqrt R⌋₊
  -- Reindex ∑_{vl ∈ Dset} (mult vl - 1) = ∑_{i=2}^K #{vl ∈ Dset | i ≤ mult vl}
  have hsum_eq : (∑ vl ∈ Dset, (mult vl - 1)) =
      ∑ i ∈ Finset.Icc 2 K, (Dset.filter (fun vl => i ≤ mult vl)).card := by
    have h1 : ∀ vl ∈ Dset, mult vl - 1 = ((Finset.Icc 2 K).filter (fun i => i ≤ mult vl)).card := by
      intro vl hvl
      by_cases h2 : mult vl < 2
      · have hzero : mult vl - 1 = 0 := by omega
        rw [hzero]
        symm
        apply Finset.card_eq_zero.mpr
        rw [Finset.filter_eq_empty_iff]; intro i hi; rw [Finset.mem_Icc] at hi; omega
      · push Not at h2
        have hleK : mult vl ≤ K := by
          apply Nat.le_floor
          rw [Real.le_sqrt (by positivity) hR_pos.le]
          have h1' := hcurv vl hvl h2
          have hvl1 : (1 : ℝ) ≤ (vl.1 : ℝ) * vl.2 := by
            have := hD vl hvl
            exact_mod_cast Nat.mul_pos (by omega : 0 < vl.1) (by omega : 0 < vl.2)
          nlinarith [sq_nonneg (mult vl : ℝ)]
        have hfeq : (Finset.Icc 2 K).filter (fun i => i ≤ mult vl) = Finset.Icc 2 (mult vl) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfeq, Nat.card_Icc]; omega
    calc ∑ vl ∈ Dset, (mult vl - 1)
        = ∑ vl ∈ Dset, ((Finset.Icc 2 K).filter (fun i => i ≤ mult vl)).card := Finset.sum_congr rfl h1
      _ = ∑ vl ∈ Dset, ∑ i ∈ Finset.Icc 2 K, if i ≤ mult vl then 1 else 0 := by
          apply Finset.sum_congr rfl; intro vl _; rw [Finset.card_filter]
      _ = ∑ i ∈ Finset.Icc 2 K, ∑ vl ∈ Dset, if i ≤ mult vl then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 2 K, (Dset.filter (fun vl => i ≤ mult vl)).card := by
          apply Finset.sum_congr rfl; intro i _; rw [Finset.card_filter]
  -- Bound each slice by hyperbola_count_le
  have hslice : ∀ i ∈ Finset.Icc 2 K,
      ((Dset.filter (fun vl => i ≤ mult vl)).card : ℝ) ≤
        R * (((1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000))) / (i : ℝ) ^ 2 +
          Real.log (i : ℝ) / (i : ℝ) ^ 2) + Real.sqrt R / (i : ℝ) := by
    intro i hi
    have ⟨hi2, hiK⟩ := Finset.mem_Icc.mp hi
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    set Y : ℝ := R / (i : ℝ) ^ 2
    have hY_ge1 : 1 ≤ Y := by
      dsimp [Y]; rw [one_le_div (by positivity)]
      have hi_le : (i : ℝ) ≤ Real.sqrt R :=
        (show (i : ℝ) ≤ K by exact_mod_cast hiK).trans (Nat.floor_le (Real.sqrt_nonneg _))
      calc (i : ℝ) ^ 2 ≤ (Real.sqrt R) ^ 2 := by gcongr
        _ = R := Real.sq_sqrt hR_pos.le
    have hYH : Real.sqrt Y ≤ H := by
      dsimp [Y, H]
      rw [Real.sqrt_div hR_pos.le, Real.sqrt_sq hi_pos.le]
      have : Real.sqrt R ≤ s := by
        rw [Real.sqrt_le_iff]; refine ⟨hs_pos.le, ?_⟩
        dsimp [R]; rw [div_le_iff₀ hT_pos]; nlinarith [sq_nonneg s]
      have : Real.sqrt R / (i : ℝ) ≤ Real.sqrt R := div_le_self (Real.sqrt_nonneg _) (by exact_mod_cast (by omega : 1 ≤ i))
      linarith
    have hsub : Dset.filter (fun vl => i ≤ mult vl) ⊆
        (Finset.Icc 1 ⌊H⌋₊ ×ˢ Finset.Icc 1 ⌊H⌋₊).filter
          (fun vl => vl.2 ≤ vl.1 ∧ ((vl.1 : ℝ) * vl.2) ≤ Y) := by
      intro vl hvl
      obtain ⟨hmem, him⟩ := Finset.mem_filter.mp hvl
      have ⟨h1, h2, h3⟩ := hD vl hmem
      have h2r : (vl.2 : ℝ) ≤ (vl.1 : ℝ) := by exact_mod_cast h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor h3⟩,
        Finset.mem_Icc.mpr ⟨h1, Nat.le_floor (h2r.trans h3)⟩⟩, h2, ?_⟩
      have hcu := hcurv vl hmem (by omega)
      have hisq : (i : ℝ) ^ 2 ≤ (mult vl : ℝ) ^ 2 := pow_le_pow_left₀ hi_pos.le (by exact_mod_cast him) 2
      dsimp [Y]; rw [le_div_iff₀ (by positivity)]
      calc (vl.1 : ℝ) * vl.2 * (i : ℝ) ^ 2
          ≤ (vl.1 : ℝ) * vl.2 * (mult vl : ℝ) ^ 2 := by gcongr
        _ ≤ R := hcu
    have hhc := hyperbola_count_le hY_ge1 hYH
    have hlog_eq : Real.log (H / Real.sqrt Y) ≤
        Real.log (24 / Real.sqrt ((85 : ℝ) / 1000)) + Real.log (i : ℝ) := by
      have hsqY : Real.sqrt Y = Real.sqrt R / (i : ℝ) := by
        dsimp [Y]; rw [Real.sqrt_div hR_pos.le, Real.sqrt_sq hi_pos.le]
      have hsqR : Real.sqrt R = s * Real.sqrt ((85 : ℝ) / 1000) / Real.sqrt T := by
        dsimp [R]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hs_pos.le]; ring
      have hdiv : H / Real.sqrt Y = 24 / Real.sqrt ((85 : ℝ) / 1000) * (i : ℝ) * Real.sqrt T := by
        dsimp [H]; rw [hsqY, hsqR]; field_simp
      rw [hdiv]
      have hsqT : Real.sqrt T ≤ 1 := Real.sqrt_le_one.mpr hT1
      calc Real.log (24 / Real.sqrt ((85 : ℝ) / 1000) * (i : ℝ) * Real.sqrt T)
          ≤ Real.log (24 / Real.sqrt ((85 : ℝ) / 1000) * (i : ℝ)) := by
            apply Real.log_le_log (by positivity)
            nlinarith [show 0 ≤ 24 / Real.sqrt ((85 : ℝ) / 1000) * (i : ℝ) by positivity]
        _ = Real.log (24 / Real.sqrt ((85 : ℝ) / 1000)) + Real.log (i : ℝ) :=
            Real.log_mul (by positivity) hi_pos.ne'
    have hcard_le : ((Dset.filter (fun vl => i ≤ mult vl)).card : ℝ) ≤
        Y * ((1 : ℝ) / 2 + Real.log (H / Real.sqrt Y)) + Real.sqrt Y :=
      (show _ ≤ _ by exact_mod_cast Finset.card_le_card hsub).trans hhc
    have hsqY_eq : Real.sqrt Y = Real.sqrt R / (i : ℝ) := by
      dsimp [Y]; rw [Real.sqrt_div hR_pos.le, Real.sqrt_sq hi_pos.le]
    have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 + Real.log (H / Real.sqrt Y) ≤
        (1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000)) + Real.log (i : ℝ) by linarith)
      (by positivity : 0 ≤ Y)
    have hdist : Y * ((1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000)) + Real.log (i : ℝ)) =
        R * (((1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000))) / (i : ℝ) ^ 2 +
          Real.log (i : ℝ) / (i : ℝ) ^ 2) := by dsimp [Y]; ring
    linarith only [hcard_le, hsqY_eq, hmul, hdist]
  have hlog24 : Real.log (24 / Real.sqrt ((85 : ℝ) / 1000)) ≤ (445 : ℝ) / 100 := by
    have hsq_eq : (24 / Real.sqrt ((85 : ℝ) / 1000)) ^ 2 = 24 ^ 2 / ((85 : ℝ) / 1000) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hlt : (24 / Real.sqrt ((85 : ℝ) / 1000)) ^ 2 < Real.exp ((89 : ℝ) / 10) := by
      rw [hsq_eq]
      have he1 : (2718 : ℝ) / 1000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he9 : ((2718 : ℝ) / 1000) ^ 9 < Real.exp 9 := by
        rw [show Real.exp 9 = (Real.exp 1) ^ 9 by rw [← Real.exp_nat_mul]; norm_num]
        gcongr
      have hm01 : (9 : ℝ) / 10 ≤ Real.exp (-(1 : ℝ) / 10) := by
        linarith [Real.add_one_le_exp (-(1 : ℝ) / 10)]
      have h89 : Real.exp ((89 : ℝ) / 10) = Real.exp 9 * Real.exp (-(1 : ℝ) / 10) := by
        rw [← Real.exp_add]; norm_num
      rw [h89]
      have hrat : (24 : ℝ) ^ 2 / ((85 : ℝ) / 1000) < ((2718 : ℝ) / 1000) ^ 9 * ((9 : ℝ) / 10) := by
        norm_num
      nlinarith [Real.exp_pos 9, Real.exp_pos (-(1 : ℝ) / 10)]
    have hlog2 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hlt
    rw [Real.log_pow] at hlog2; push_cast at hlog2; linarith
  have hsqrt_sum : ∑ i ∈ Finset.Icc 2 K, Real.sqrt R / (i : ℝ) ≤ (368 : ℝ) / 1000 * R := by
    by_cases hK0 : K < 2
    · have : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; positivity
    push Not at hK0
    calc ∑ i ∈ Finset.Icc 2 K, Real.sqrt R / (i : ℝ)
        = Real.sqrt R * ∑ i ∈ Finset.Icc 2 K, (1 : ℝ) / (i : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ Real.sqrt R * Real.log (K : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_log K (by omega : 1 ≤ K)) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt R * Real.log (Real.sqrt R) :=
            mul_le_mul_of_nonneg_left
              (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (Real.sqrt_nonneg _)))
              (Real.sqrt_nonneg _)
      _ = R * (Real.log (Real.sqrt R) / Real.sqrt R) := by
            have hpos := Real.sqrt_pos.mpr hR_pos
            field_simp [hpos.ne']
            rw [Real.sq_sqrt hR_pos.le]; ring
      _ ≤ R * ((368 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_left (log_div_le_inv_exp (Real.sqrt_pos.mpr hR_pos)) hR_pos.le
      _ = (368 : ℝ) / 1000 * R := by ring
  have hinv_sum := sum_inv_sq_le K
  have hlog_sum := sum_log_div_sq_le K
  have hsum_cast : ((∑ vl ∈ Dset, (mult vl - 1) : ℕ) : ℝ) =
      ∑ i ∈ Finset.Icc 2 K, ((Dset.filter (fun vl => i ≤ mult vl)).card : ℝ) := by
    rw [hsum_eq]; simp only [Nat.cast_sum]
  rw [← Nat.cast_sum, hsum_cast]
  calc ∑ i ∈ Finset.Icc 2 K, ((Dset.filter (fun vl => i ≤ mult vl)).card : ℝ)
      ≤ ∑ i ∈ Finset.Icc 2 K,
          (R * (((1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000))) / (i : ℝ) ^ 2 +
            Real.log (i : ℝ) / (i : ℝ) ^ 2) + Real.sqrt R / (i : ℝ)) :=
        Finset.sum_le_sum hslice
    _ = R * (((1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000))) *
            ∑ i ∈ Finset.Icc 2 K, (1 : ℝ) / ((i : ℝ) ^ 2) +
          ∑ i ∈ Finset.Icc 2 K, Real.log (i : ℝ) / ((i : ℝ) ^ 2)) +
        ∑ i ∈ Finset.Icc 2 K, Real.sqrt R / (i : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hmul_sum : ∑ i ∈ Finset.Icc 2 K,
            ((1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000))) / ((i : ℝ) ^ 2) =
            ((1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000))) *
              ∑ i ∈ Finset.Icc 2 K, (1 : ℝ) / ((i : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        rw [hmul_sum]
    _ ≤ R * (((1 : ℝ) / 2 + (445 : ℝ) / 100) * ((646 : ℝ) / 1000) + (98 : ℝ) / 100) +
          (368 : ℝ) / 1000 * R := by
        have hpos_sum : 0 ≤ ∑ i ∈ Finset.Icc 2 K, (1 : ℝ) / ((i : ℝ) ^ 2) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hprod : ((1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000))) *
            ∑ i ∈ Finset.Icc 2 K, (1 : ℝ) / ((i : ℝ) ^ 2) ≤
            ((1 : ℝ) / 2 + (445 : ℝ) / 100) * ((646 : ℝ) / 1000) := by
          have hlog_nn : 0 ≤ (1 : ℝ) / 2 + Real.log (24 / Real.sqrt ((85 : ℝ) / 1000)) := by
            have : (1 : ℝ) ≤ 24 / Real.sqrt ((85 : ℝ) / 1000) := by
              rw [one_le_div (by positivity)]
              calc Real.sqrt ((85 : ℝ) / 1000) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
                _ = 1 := Real.sqrt_one
                _ ≤ 24 := by norm_num
            linarith [Real.log_nonneg this]
          exact mul_le_mul (by linarith) hinv_sum hpos_sum (by norm_num)
        have hinner := add_le_add hprod hlog_sum
        exact add_le_add (mul_le_mul_of_nonneg_left hinner hR_pos.le) hsqrt_sum
    _ ≤ (388 : ℝ) / 1000 * (s ^ 2 / T) := by
        have hconst : (85 : ℝ) / 1000 * (((1 : ℝ) / 2 + (445 : ℝ) / 100) * ((646 : ℝ) / 1000) + (98 : ℝ) / 100) +
            (368 : ℝ) / 1000 * ((85 : ℝ) / 1000) ≤ (388 : ℝ) / 1000 := by norm_num
        calc R * (((1 : ℝ) / 2 + (445 : ℝ) / 100) * ((646 : ℝ) / 1000) + (98 : ℝ) / 100) +
              (368 : ℝ) / 1000 * R
            = ((85 : ℝ) / 1000 * (((1 : ℝ) / 2 + (445 : ℝ) / 100) * ((646 : ℝ) / 1000) + (98 : ℝ) / 100) +
                (368 : ℝ) / 1000 * ((85 : ℝ) / 1000)) * (s ^ 2 / T) := by dsimp [R]; ring
          _ ≤ (388 : ℝ) / 1000 * (s ^ 2 / T) := mul_le_mul_of_nonneg_right hconst (by positivity)

/-- Averaging `1/T` over all `e*(e+1)/2` pairs gives `≤ 1 + 2.001 / 11`. -/
lemma sum_inv_T_le {p e : ℕ} (hp : 21 ≤ p) (he : 16 ≤ e)
    {s : ℝ} (hs3 : s ^ 3 = (e : ℝ) / (p : ℝ)) (hs_ge : 4 ≤ s)
    (pairs active : Finset (ℕ × ℕ))
    (hact_sub : active ⊆ pairs)
    (hpairs_eq : pairs = (Finset.range e).biUnion fun a => (Finset.Ico a e).image fun b => (a, b))
    (hact_bound : ∀ ab ∈ active, ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / (e : ℝ) ^ p ≤
      (1 : ℝ) / 2 + 1 / (800 * s ^ 4)) :
    ∑ ab ∈ active, (1 - ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / (e : ℝ) ^ p)⁻¹ ≤
      ((e : ℝ) * ((e : ℝ) + 1) / 2) * (1 + (2001 : ℝ) / 1000 / 11) := by
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := by linarith
  have hp_r : (21 : ℝ) ≤ p := by exact_mod_cast hp
  have hpoint : ∀ ab ∈ active, (1 - ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / (e : ℝ) ^ p)⁻¹ ≤
      1 + (2001 : ℝ) / 1000 * (((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / (e : ℝ) ^ p) := by
    intro ab hab
    set x := ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / (e : ℝ) ^ p
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx_le : x ≤ (1 : ℝ) / 2 + 1 / (800 * 256) := by
      have h1 := hact_bound ab hab
      have hs4 : (256 : ℝ) ≤ s ^ 4 := by
        calc (256 : ℝ) = 4 ^ 4 := by norm_num
          _ ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs_ge 4
      have : 1 / (800 * s ^ 4) ≤ 1 / (800 * 256) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h1x : 0 < 1 - x := by linarith
    rw [inv_le_iff_one_le_mul₀ h1x]
    nlinarith
  have hpairs_card : (pairs.card : ℝ) = (e : ℝ) * ((e : ℝ) + 1) / 2 := by
    have htri : ∀ n : ℕ, 2 * ∑ a ∈ Finset.range n, (n - a) = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have h1 : ∀ a ∈ Finset.range m, m + 1 - (a + 1) = m - a := fun a _ => by omega
        rw [Finset.sum_congr rfl h1]
        have : m + 1 - 0 = m + 1 := by omega
        rw [this]; linarith
    have hc : 2 * pairs.card = e * (e + 1) := by
      rw [hpairs_eq, Finset.card_biUnion]
      · have : ∀ a ∈ Finset.range e, ((Finset.Ico a e).image fun b => (a, b)).card = e - a := by
          intro a _
          rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Nat.card_Ico]
        rw [Finset.sum_congr rfl this]
        exact htri e
      · intro a1 _ a2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        exact hne (h1.choose_spec.2.1.trans h2.choose_spec.2.1.symm)
    have : (2 : ℝ) * pairs.card = (e : ℝ) * ((e : ℝ) + 1) := by exact_mod_cast hc
    linarith
  have hsum_pow : ∑ ab ∈ pairs, ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) ≤
      ((e : ℝ) + 1) * (e : ℝ) ^ (p + 1) / ((p : ℝ) + 1) := by
    have htele : ∑ k ∈ Finset.range e, (k : ℝ) ^ p ≤ (e : ℝ) ^ (p + 1) / ((p : ℝ) + 1) := by
      have : ∀ n : ℕ, ((p : ℝ) + 1) * ∑ k ∈ Finset.range n, (k : ℝ) ^ p ≤ (n : ℝ) ^ (p + 1) := by
        intro n
        induction n with
        | zero => simp [zero_pow (by omega : p + 1 ≠ 0)]
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add]
          have hst := (pow_sub_pow_bounds (Nat.cast_nonneg m) (by push_cast; linarith : (m : ℝ) ≤ (m + 1 : ℕ))
            (by omega : 1 ≤ p + 1)).1
          simp only [Nat.add_sub_cancel] at hst
          push_cast at hst ⊢
          have hsub : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
          rw [hsub, mul_one] at hst
          linarith
      exact (le_div_iff₀' (by positivity)).mpr (this e)
    -- Double-counting: ∑_{0≤a≤b<e} (a^p + b^p) = (e + 1) * ∑_{k<e} k^p
    have hdbl : ∑ ab ∈ pairs, ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) =
        ((e : ℝ) + 1) * ∑ k ∈ Finset.range e, (k : ℝ) ^ p := by
      rw [hpairs_eq, Finset.sum_biUnion]
      · have h1 : ∀ a ∈ Finset.range e,
            ∑ ab ∈ (Finset.Ico a e).image (fun b => (a, b)), ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) =
              ((e - a : ℕ) : ℝ) * (a : ℝ) ^ p + ∑ b ∈ Finset.Ico a e, (b : ℝ) ^ p := by
          intro a _
          rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
          rw [Finset.sum_add_distrib]
          dsimp only
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        have hswap : ∑ a ∈ Finset.range e, ∑ b ∈ Finset.Ico a e, (b : ℝ) ^ p =
            ∑ b ∈ Finset.range e, ((b + 1 : ℕ) : ℝ) * (b : ℝ) ^ p := by
          have : ∀ a ∈ Finset.range e, ∑ b ∈ Finset.Ico a e, (b : ℝ) ^ p =
              ∑ b ∈ Finset.range e, if a ≤ b then (b : ℝ) ^ p else 0 := by
            intro a _
            rw [← Finset.sum_filter]
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext b; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
          rw [Finset.sum_congr rfl this, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b hb
          rw [← Finset.sum_filter]
          have : (Finset.range e).filter (fun a => a ≤ b) = Finset.range (b + 1) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_range]
            have := Finset.mem_range.mp hb; omega
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k hk
        have hke : k ≤ e := (Finset.mem_range.mp hk).le
        have hcast : ((e - k : ℕ) : ℝ) = (e : ℝ) - k := Nat.cast_sub hke
        rw [hcast]; push_cast; ring
      · intro a1 _ a2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        exact hne (h1.choose_spec.2.1.trans h2.choose_spec.2.1.symm)
    rw [hdbl]
    have hmul := mul_le_mul_of_nonneg_left htele (by positivity : 0 ≤ (e : ℝ) + 1)
    have hmul_eq : ((e : ℝ) + 1) * ((e : ℝ) ^ (p + 1) / ((p : ℝ) + 1)) =
        ((e : ℝ) + 1) * (e : ℝ) ^ (p + 1) / ((p : ℝ) + 1) := by ring
    linarith
  calc ∑ ab ∈ active, (1 - ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / (e : ℝ) ^ p)⁻¹
      ≤ ∑ ab ∈ active, (1 + (2001 : ℝ) / 1000 * (((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / (e : ℝ) ^ p)) :=
        Finset.sum_le_sum hpoint
    _ ≤ ∑ ab ∈ pairs, (1 + (2001 : ℝ) / 1000 * (((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / (e : ℝ) ^ p)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hact_sub (fun _ _ _ => by positivity)
    _ = (pairs.card : ℝ) + (2001 : ℝ) / 1000 *
          ((∑ ab ∈ pairs, ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p)) / (e : ℝ) ^ p) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum, ← Finset.sum_div]
    _ ≤ (e : ℝ) * ((e : ℝ) + 1) / 2 + (2001 : ℝ) / 1000 *
          ((((e : ℝ) + 1) * (e : ℝ) ^ (p + 1) / ((p : ℝ) + 1)) / (e : ℝ) ^ p) := by
        rw [hpairs_card]; gcongr
    _ = ((e : ℝ) * ((e : ℝ) + 1) / 2) * (1 + (2001 : ℝ) / 1000 * (2 / ((p : ℝ) + 1))) := by
        rw [pow_succ]; field_simp
    _ ≤ ((e : ℝ) * ((e : ℝ) + 1) / 2) * (1 + (2001 : ℝ) / 1000 / 11) := by
        gcongr
        have : 2 / ((p : ℝ) + 1) ≤ 1 / 11 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith



/-! ## Section 7: Zero-Integral Band Deficit `P`, Horizontal/Vertical Costs, and 12 Intervals -/

/-- Exact telescoping step for upper sum of `max 0 (A - a * n)`. -/
lemma max_linear_le_sq_diff {A a x : ℝ} (ha : 0 < a) :
    max 0 (A - a * x) ≤
      ((max 0 (A - a * (x - 1 / 2))) ^ 2 - (max 0 (A - a * (x + 1 / 2))) ^ 2) / (2 * a) := by
  rw [le_div_iff₀ (by positivity)]
  set t := A - a * x
  set d := a / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have h1 : A - a * (x - 1 / 2) = t + d := by dsimp [t, d]; ring
  have h2 : A - a * (x + 1 / 2) = t - d := by dsimp [t, d]; ring
  have h4 : 2 * a = 4 * d := by dsimp [d]; ring
  rw [h1, h2, h4]
  by_cases hA : t ≤ -d
  · simp [max_eq_left (by linarith : t ≤ 0), max_eq_left (by linarith : t + d ≤ 0),
          max_eq_left (by linarith : t - d ≤ 0)]
  · by_cases hB : t ≤ 0
    · simp [max_eq_left hB, max_eq_right (by linarith : 0 ≤ t + d),
            max_eq_left (by linarith : t - d ≤ 0)]
      positivity
    · by_cases hC : t ≤ d
      · simp [max_eq_right (by linarith : 0 ≤ t), max_eq_right (by linarith : 0 ≤ t + d),
              max_eq_left (by linarith : t - d ≤ 0)]
        nlinarith [sq_nonneg (t - d)]
      · simp [max_eq_right (by linarith : 0 ≤ t), max_eq_right (by linarith : 0 ≤ t + d),
              max_eq_right (by linarith : 0 ≤ t - d)]
        nlinarith

/-- Exact telescoping step for upper sum of `(max 0 (B - c * l))^2`. -/
lemma max_sq_le_cube_diff {B c x : ℝ} (hc : 0 < c) :
    (max 0 (B - c * x)) ^ 2 ≤
      ((max 0 (B - c * (x - 1 / 2))) ^ 3 - (max 0 (B - c * (x + 1 / 2))) ^ 3) / (3 * c) := by
  rw [le_div_iff₀ (by positivity)]
  set t := B - c * x
  set d := c / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have h1 : B - c * (x - 1 / 2) = t + d := by dsimp [t, d]; ring
  have h2 : B - c * (x + 1 / 2) = t - d := by dsimp [t, d]; ring
  have h6 : 3 * c = 6 * d := by dsimp [d]; ring
  rw [h1, h2, h6]
  by_cases hB : t ≤ 0
  · simp only [max_eq_left hB, max_eq_left (by linarith : t - d ≤ 0)]
    norm_num
  · push Not at hB
    by_cases hC : t ≤ d
    · simp only [max_eq_right hB.le, max_eq_right (by linarith : 0 ≤ t + d),
                 max_eq_left (by linarith : t - d ≤ 0)]
      have hid : (t + d) ^ 3 - 6 * d * t ^ 2 =
          t * (t - 2 * d) ^ 2 + d * (t - d) ^ 2 + d ^ 2 * t := by ring
      have hnn : 0 ≤ t * (t - 2 * d) ^ 2 + d * (t - d) ^ 2 + d ^ 2 * t := by positivity
      linarith
    · push Not at hC
      simp only [max_eq_right hB.le, max_eq_right (by linarith : 0 ≤ t + d),
                 max_eq_right (by linarith : 0 ≤ t - d)]
      nlinarith [pow_pos hd 3]

/-- Exact telescoping step for lower sum of `max 0 (A - c * n)`. -/
lemma max_linear_ge_sq_diff {A c x : ℝ} (hc : 0 < c) :
    ((max 0 (A - c * x)) ^ 2 - (max 0 (A - c * (x + 1))) ^ 2) / (2 * c) ≤ max 0 (A - c * x) := by
  rw [div_le_iff₀ (by positivity)]
  set t := A - c * x
  have h2 : A - c * (x + 1) = t - c := by dsimp [t]; ring
  rw [h2]
  by_cases hA : t ≤ 0
  · simp [max_eq_left hA, max_eq_left (by linarith : t - c ≤ 0)]
  · push Not at hA
    by_cases hB : t ≤ c
    · simp only [max_eq_right hA.le, max_eq_left (by linarith : t - c ≤ 0)]
      nlinarith
    · push Not at hB
      simp only [max_eq_right hA.le, max_eq_right (by linarith : 0 ≤ t - c)]
      nlinarith [sq_nonneg c]

/-- Exact telescoping step for lower sum of `(max 0 (B - c * l))^2`. -/
lemma max_sq_ge_cube_diff {B c x : ℝ} (hc : 0 < c) :
    ((max 0 (B - c * x)) ^ 3 - (max 0 (B - c * (x + 1))) ^ 3) / (3 * c) ≤ (max 0 (B - c * x)) ^ 2 := by
  rw [div_le_iff₀ (by positivity)]
  set t := B - c * x
  have h2 : B - c * (x + 1) = t - c := by dsimp [t]; ring
  rw [h2]
  by_cases hA : t ≤ 0
  · simp [max_eq_left hA, max_eq_left (by linarith : t - c ≤ 0)]
  · push Not at hA
    by_cases hB : t ≤ c
    · simp only [max_eq_right hA.le, max_eq_left (by linarith : t - c ≤ 0)]
      nlinarith [sq_nonneg t]
    · push Not at hB
      simp only [max_eq_right hA.le, max_eq_right (by linarith : 0 ≤ t - c)]
      nlinarith [sq_nonneg c]

/-- General telescoping lemma for decreasing nonnegative real sequences. -/
lemma sum_le_tele {f g : ℕ → ℝ} (l n : ℕ) (hstep : ∀ k, f k ≤ g k - g (k + 1)) (hgnn : 0 ≤ g (l + n)) :
    ∑ k ∈ Finset.Ico l (l + n), f k ≤ g l := by
  induction n with
  | zero => simp; exact hgnn
  | succ m ih =>
    have hsplit : Finset.Ico l (l + (m + 1)) = insert (l + m) (Finset.Ico l (l + m)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 := hstep (l + m)
    rw [show l + (m + 1) = l + m + 1 by omega] at hgnn
    have h2 : ∑ k ∈ Finset.Ico l (l + m), f k ≤ g l - g (l + m) := by
      clear h1 hgnn ih hsplit
      induction m with
      | zero => simp
      | succ j ihj =>
        have hsp : Finset.Ico l (l + (j + 1)) = insert (l + j) (Finset.Ico l (l + j)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hj := hstep (l + j)
        rw [show l + (j + 1) = l + j + 1 by omega]
        linarith
    linarith

lemma sum_ge_tele {f g : ℕ → ℝ} (l n : ℕ) (hstep : ∀ k, g k - g (k + 1) ≤ f k) (hzero : g (l + n) = 0) :
    g l ≤ ∑ k ∈ Finset.Ico l (l + n), f k := by
  have hdiff : g l - g (l + n) ≤ ∑ k ∈ Finset.Ico l (l + n), f k := by
    clear hzero
    induction n with
    | zero => simp
    | succ m ih =>
      have hsp : Finset.Ico l (l + (m + 1)) = insert (l + m) (Finset.Ico l (l + m)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp)]
      have hm := hstep (l + m)
      rw [show l + (m + 1) = l + m + 1 by omega]
      linarith
  linarith

/-- Zero-integral polynomial-telescoping upper bound on the primitive band deficit sum. -/
lemma band_deficit_sum_le {h m s : ℝ} (hh : 0 < h) (hm : 0 < m) (hs : 0 < s)
    (D : Finset (ℕ × ℕ))
    (hD : ∀ vl ∈ D, 1 ≤ vl.2 ∧ vl.2 ≤ vl.1 ∧ Nat.Coprime vl.1 vl.2) :
    ∑ vl ∈ D, max 0 (1 - (vl.1 : ℝ) / (h * s) - (vl.2 : ℝ) / (m * s)) ≤
      s ^ 2 * ((h ^ 2 * m) / (6 * (h + m))) *
        ((max 0 (1 + (1 / h - 1 / m) / (2 * s))) ^ 3 -
          (max 0 (1 - 2 * (1 / h + 1 / m) / s)) ^ 3 / 4) := by
  set a : ℝ := 1 / (h * s)
  set b : ℝ := 1 / (m * s)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : 0 < a + b := by linarith
  set N : ℕ := ⌈1 / min a b⌉₊ + 4
  have hN_a : 1 ≤ a * (N : ℝ) := by
    have : 1 / a ≤ 1 / min a b := one_div_le_one_div_of_le (lt_min ha hb) (min_le_left _ _)
    have : 1 / min a b ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / min a b⌉₊ ≤ N))
    exact (div_le_iff₀' ha).mp (by linarith)
  have hN_b : 1 ≤ b * (N : ℝ) := by
    have : 1 / b ≤ 1 / min a b := one_div_le_one_div_of_le (lt_min ha hb) (min_le_right _ _)
    have : 1 / min a b ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / min a b⌉₊ ≤ N))
    exact (div_le_iff₀' hb).mp (by linarith)
  let box : Finset (ℕ × ℕ) :=
    (Finset.Ico 1 (1 + 2 * N)).biUnion fun l => (Finset.Ico l (l + 2 * N)).image fun v => (v, l)
  let evenBox : Finset (ℕ × ℕ) :=
    (Finset.Ico 1 (1 + N)).biUnion fun l => (Finset.Ico l (l + N)).image fun v => (2 * v, 2 * l)
  have hD_sub : D.filter (fun vl => 0 < 1 - a * vl.1 - b * vl.2) ⊆ box \ evenBox := by
    intro ⟨v, l⟩ hvl
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hvl
    have ⟨hl1, hlv, hcop⟩ := hD (v, l) hmem
    have hv_pos : 0 < v := by omega
    have hl_lt : l < 1 + 2 * N := by
      have : b * (l : ℝ) < 1 := by
        have hv0 : 0 < a * (v : ℝ) := mul_pos ha (Nat.cast_pos.mpr hv_pos)
        linarith
      have : (l : ℝ) < N := by nlinarith
      have : l < N := by exact_mod_cast this
      omega
    have hv_lt : v < l + 2 * N := by
      have : a * (v : ℝ) < 1 := by
        have hl0 : 0 < b * (l : ℝ) := mul_pos hb (Nat.cast_pos.mpr (by omega : 0 < l))
        linarith
      have : (v : ℝ) < N := by nlinarith
      have : v < N := by exact_mod_cast this
      omega
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Ico.mpr ⟨hl1, hl_lt⟩,
        Finset.mem_image.mpr ⟨v, Finset.mem_Ico.mpr ⟨hlv, hv_lt⟩, rfl⟩⟩
    · intro hev
      simp only [evenBox, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at hev
      obtain ⟨l', _, v', _, hv', hl'⟩ := hev
      have hdvd : 2 ∣ Nat.gcd v l := Nat.dvd_gcd ⟨v', by omega⟩ ⟨l', by omega⟩
      rw [hcop.gcd_eq_one] at hdvd; omega
  have hev_sub : evenBox ⊆ box := by
    intro ⟨v, l⟩ hvl
    simp only [evenBox, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image, Prod.mk.injEq] at hvl
    obtain ⟨l', hl', v', hv', rfl, rfl⟩ := hvl
    refine Finset.mem_biUnion.mpr ⟨2 * l', Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      Finset.mem_image.mpr ⟨2 * v', Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩⟩
  have hsum_box_le :
      ∑ vl ∈ box, max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) ≤
        (max 0 (1 + (a - b) / 2)) ^ 3 / (6 * a * (a + b)) := by
    rw [show box = (Finset.Ico 1 (1 + 2 * N)).biUnion fun l =>
        (Finset.Ico l (l + 2 * N)).image fun v => (v, l) from rfl, Finset.sum_biUnion]
    · have hinner : ∀ l : ℕ,
          ∑ vl ∈ (Finset.Ico l (l + 2 * N)).image (fun v => (v, l)),
            max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) ≤
          (max 0 ((1 + a / 2) - (a + b) * (l : ℝ))) ^ 2 / (2 * a) := by
        intro l
        rw [Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
        let g : ℕ → ℝ := fun v => (max 0 ((1 - b * l) - a * ((v : ℝ) - 1 / 2))) ^ 2 / (2 * a)
        have hstep : ∀ v : ℕ, max 0 (1 - a * (v : ℝ) - b * (l : ℝ)) ≤ g v - g (v + 1) := by
          intro v
          have h := max_linear_le_sq_diff (A := 1 - b * l) (a := a) (x := v) ha
          dsimp [g]
          rw [show (1 - b * (l : ℝ)) - a * ((v : ℝ)) = 1 - a * v - b * l by ring] at h
          rw [show ((v + 1 : ℕ) : ℝ) - 1 / 2 = (v : ℝ) + 1 / 2 by push_cast; ring, ← sub_div]
          exact h
        have hgnn : 0 ≤ g (l + 2 * N) := by dsimp [g]; positivity
        have ht := sum_le_tele l (2 * N) hstep hgnn
        have hgl : g l = (max 0 ((1 + a / 2) - (a + b) * (l : ℝ))) ^ 2 / (2 * a) := by
          dsimp [g]; congr 3; ring
        linarith
      calc ∑ l ∈ Finset.Ico 1 (1 + 2 * N),
              ∑ vl ∈ (Finset.Ico l (l + 2 * N)).image (fun v => (v, l)),
                max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ))
          ≤ ∑ l ∈ Finset.Ico 1 (1 + 2 * N),
              (max 0 ((1 + a / 2) - (a + b) * (l : ℝ))) ^ 2 / (2 * a) :=
            Finset.sum_le_sum fun l _ => hinner l
        _ = (∑ l ∈ Finset.Ico 1 (1 + 2 * N),
              (max 0 ((1 + a / 2) - (a + b) * (l : ℝ))) ^ 2) / (2 * a) :=
            (Finset.sum_div _ _ _).symm
        _ ≤ ((max 0 (1 + (a - b) / 2)) ^ 3 / (3 * (a + b))) / (2 * a) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            let g : ℕ → ℝ := fun l =>
              (max 0 ((1 + a / 2) - (a + b) * ((l : ℝ) - 1 / 2))) ^ 3 / (3 * (a + b))
            have hstep : ∀ l : ℕ,
                (max 0 ((1 + a / 2) - (a + b) * (l : ℝ))) ^ 2 ≤ g l - g (l + 1) := by
              intro l
              have h := max_sq_le_cube_diff (B := 1 + a / 2) (c := a + b) (x := l) hab
              dsimp [g]
              rw [show ((l + 1 : ℕ) : ℝ) - 1 / 2 = (l : ℝ) + 1 / 2 by push_cast; ring, ← sub_div]
              exact h
            have hgnn : 0 ≤ g (1 + 2 * N) := by
              dsimp [g]; exact div_nonneg (pow_nonneg (le_max_left 0 _) 3) (by positivity)
            have ht := sum_le_tele 1 (2 * N) hstep hgnn
            have hg1 : g 1 ≤ (max 0 (1 + (a - b) / 2)) ^ 3 / (3 * (a + b)) := by
              dsimp [g]
              apply div_le_div_of_nonneg_right _ (by positivity)
              apply pow_le_pow_left₀ (le_max_left 0 _)
              apply max_le_max_left
              push_cast; linarith
            linarith
        _ = _ := by field_simp; ring
    · intro l1 _ l2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ⟨v, l⟩ h1 h2
      simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
      exact hne (h1.choose_spec.2.2.trans h2.choose_spec.2.2.symm)
  have hsum_even_ge :
      (max 0 (1 - 2 * (a + b))) ^ 3 / (24 * a * (a + b)) ≤
        ∑ vl ∈ evenBox, max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) := by
    rw [show evenBox = (Finset.Ico 1 (1 + N)).biUnion fun l =>
        (Finset.Ico l (l + N)).image fun v => (2 * v, 2 * l) from rfl, Finset.sum_biUnion]
    · set a2 := 2 * a
      set b2 := 2 * b
      have ha2 : 0 < a2 := by dsimp [a2]; linarith
      have hab2 : 0 < a2 + b2 := by dsimp [a2, b2]; linarith
      have hinner : ∀ l : ℕ,
          (max 0 (1 - (a2 + b2) * (l : ℝ))) ^ 2 / (2 * a2) ≤
            ∑ vl ∈ (Finset.Ico l (l + N)).image (fun v : ℕ => (2 * v, 2 * l)),
              max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) := by
        intro l
        have hinj_v : Set.InjOn (fun v : ℕ => (2 * v, 2 * l)) (Finset.Ico l (l + N)) := by
          intro v1 _ v2 _ h
          have := (Prod.mk.inj h).1; omega
        rw [Finset.sum_image hinj_v]
        dsimp only
        let g : ℕ → ℝ := fun v => (max 0 ((1 - b2 * l) - a2 * (v : ℝ))) ^ 2 / (2 * a2)
        have hstep : ∀ v : ℕ, g v - g (v + 1) ≤ max 0 (1 - a * ((2 * v : ℕ) : ℝ) - b * ((2 * l : ℕ) : ℝ)) := by
          intro v
          have h := max_linear_ge_sq_diff (A := 1 - b2 * l) (c := a2) (x := v) ha2
          dsimp [g]
          rw [show (1 - b2 * (l : ℝ)) - a2 * (v : ℝ) =
              1 - a * ((2 * v : ℕ) : ℝ) - b * ((2 * l : ℕ) : ℝ) by dsimp [a2, b2]; push_cast; ring] at h
          rw [show ((v + 1 : ℕ) : ℝ) = (v : ℝ) + 1 by push_cast; ring, ← sub_div]
          rw [show (1 - b2 * (l : ℝ)) - a2 * (v : ℝ) =
              1 - a * ((2 * v : ℕ) : ℝ) - b * ((2 * l : ℕ) : ℝ) by dsimp [a2, b2]; push_cast; ring]
          exact h
        have hzero : g (l + N) = 0 := by
          dsimp [g]
          have hle0 : (1 - b2 * (l : ℝ)) - a2 * ((l + N : ℕ) : ℝ) ≤ 0 := by
            push_cast; dsimp [a2, b2]
            have : 0 ≤ b * (l : ℝ) := by positivity
            have : 0 ≤ a * (l : ℝ) := by positivity
            nlinarith [hN_a]
          rw [max_eq_left hle0]; norm_num
        have ht := sum_ge_tele l N hstep hzero
        have hgl : g l = (max 0 (1 - (a2 + b2) * (l : ℝ))) ^ 2 / (2 * a2) := by
          dsimp [g]; congr 3; ring
        rw [← hgl]; exact ht
      calc (max 0 (1 - 2 * (a + b))) ^ 3 / (24 * a * (a + b))
          = ((max 0 (1 - (a2 + b2))) ^ 3 / (3 * (a2 + b2))) / (2 * a2) := by
            dsimp [a2, b2]; field_simp; ring
        _ ≤ (∑ l ∈ Finset.Ico 1 (1 + N), (max 0 (1 - (a2 + b2) * (l : ℝ))) ^ 2) / (2 * a2) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            let g : ℕ → ℝ := fun l => (max 0 (1 - (a2 + b2) * (l : ℝ))) ^ 3 / (3 * (a2 + b2))
            have hstep : ∀ l : ℕ, g l - g (l + 1) ≤ (max 0 (1 - (a2 + b2) * (l : ℝ))) ^ 2 := by
              intro l
              have h := max_sq_ge_cube_diff (B := 1) (c := a2 + b2) (x := l) hab2
              dsimp [g]
              rw [show ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 by push_cast; ring, ← sub_div]
              exact h
            have hzero : g (1 + N) = 0 := by
              dsimp [g]
              have hle0 : 1 - (a2 + b2) * ((1 + N : ℕ) : ℝ) ≤ 0 := by
                push_cast; dsimp [a2, b2]; nlinarith [hN_a, hN_b]
              rw [max_eq_left hle0]; norm_num
            have ht := sum_ge_tele 1 N hstep hzero
            have hg1 : g 1 = (max 0 (1 - (a2 + b2))) ^ 3 / (3 * (a2 + b2)) := by
              dsimp [g]; simp
            linarith
        _ = ∑ l ∈ Finset.Ico 1 (1 + N), (max 0 (1 - (a2 + b2) * (l : ℝ))) ^ 2 / (2 * a2) :=
            Finset.sum_div _ _ _
        _ ≤ _ := Finset.sum_le_sum fun l _ => hinner l
    · intro l1 _ l2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ⟨v, l⟩ h1 h2
      simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
      have hll : 2 * l1 = 2 * l2 := h1.choose_spec.2.2.trans h2.choose_spec.2.2.symm
      exact hne (by omega)
  have hfilt_eq : ∑ vl ∈ D, max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) =
      ∑ vl ∈ D.filter (fun vl => 0 < 1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)),
        max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro vl hmem hnot
    have : ¬ (0 < 1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) := fun hp => hnot (Finset.mem_filter.mpr ⟨hmem, hp⟩)
    exact max_eq_left (by linarith)
  have hdiff_eq : ∑ vl ∈ box \ evenBox, max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) =
      ∑ vl ∈ box, max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) -
        ∑ vl ∈ evenBox, max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) := by
    have := Finset.sum_sdiff (f := fun vl : ℕ × ℕ => max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ))) hev_sub
    linarith
  have hrewrite :
      (max 0 (1 + (a - b) / 2)) ^ 3 / (6 * a * (a + b)) -
        (max 0 (1 - 2 * (a + b))) ^ 3 / (24 * a * (a + b)) =
      s ^ 2 * ((h ^ 2 * m) / (6 * (h + m))) *
        ((max 0 (1 + (1 / h - 1 / m) / (2 * s))) ^ 3 -
          (max 0 (1 - 2 * (1 / h + 1 / m) / s)) ^ 3 / 4) := by
    have ha_eq : (a - b) / 2 = (1 / h - 1 / m) / (2 * s) := by dsimp [a, b]; field_simp
    have hab_eq : 2 * (a + b) = 2 * (1 / h + 1 / m) / s := by dsimp [a, b]; field_simp
    have hc_eq : 1 / (6 * a * (a + b)) = s ^ 2 * ((h ^ 2 * m) / (6 * (h + m))) := by
      dsimp [a, b]; field_simp; ring
    rw [ha_eq, hab_eq]
    have hsplit : (max 0 (1 + (1 / h - 1 / m) / (2 * s))) ^ 3 / (6 * a * (a + b)) -
        (max 0 (1 - 2 * (1 / h + 1 / m) / s)) ^ 3 / (24 * a * (a + b)) =
        (1 / (6 * a * (a + b))) *
          ((max 0 (1 + (1 / h - 1 / m) / (2 * s))) ^ 3 -
            (max 0 (1 - 2 * (1 / h + 1 / m) / s)) ^ 3 / 4) := by field_simp; ring
    rw [hsplit, hc_eq]
  have hrew_lhs : ∑ vl ∈ D, max 0 (1 - (vl.1 : ℝ) / (h * s) - (vl.2 : ℝ) / (m * s)) =
      ∑ vl ∈ D, max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) :=
    Finset.sum_congr rfl fun vl _ => by dsimp [a, b]; ring_nf
  rw [hrew_lhs, hfilt_eq]
  have hsub_le : ∑ vl ∈ D.filter (fun vl => 0 < 1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)),
        max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) ≤
      ∑ vl ∈ box \ evenBox, max 0 (1 - a * (vl.1 : ℝ) - b * (vl.2 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hD_sub (fun _ _ _ => le_max_left _ _)
  linarith

/-- Horizontal cost upper bound `A_ub(s)` with rational 21st-power cuts `r₁ = 10/11`, `r₂ = 26/33`. -/
noncomputable def A_ub (s : ℝ) : ℝ :=
  21 * ((1 : ℝ) / 3 - (2 / 9) * (10 / 11) - (5 / 72) * (26 / 33) -
    (1 / 24) * (1 / (3 * (s ^ 3 + 1))) ^ ((1 : ℝ) / 21))

lemma A_ub_le_of_rat {s s_R B_lo : ℝ} (hs : 0 < s) (hsR : s ≤ s_R)
    (hBlo0 : 0 ≤ B_lo) (hBlo : B_lo ^ 21 ≤ 1 / (3 * (s_R ^ 3 + 1))) :
    A_ub s ≤ 21 * ((1 : ℝ) / 3 - (2 / 9) * (10 / 11) - (5 / 72) * (26 / 33) - (1 / 24) * B_lo) := by
  unfold A_ub
  have hB1 : 1 / (3 * (s_R ^ 3 + 1)) ≤ 1 / (3 * (s ^ 3 + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hB2 : B_lo ≤ (1 / (3 * (s_R ^ 3 + 1))) ^ ((1 : ℝ) / 21) :=
    le_rpow_inv_of_pow_le (by decide : (21 : ℕ) ≠ 0) hBlo0 hBlo
  have hsR_pos : 0 < s_R := lt_of_lt_of_le hs hsR
  have hB3 : (1 / (3 * (s_R ^ 3 + 1))) ^ ((1 : ℝ) / 21) ≤ (1 / (3 * (s ^ 3 + 1))) ^ ((1 : ℝ) / 21) :=
    Real.rpow_le_rpow (by positivity) hB1 (by norm_num)
  linarith

lemma A_ub_le_inf (s : ℝ) (hs : 0 < s) :
    A_ub s ≤ 21 * ((1 : ℝ) / 3 - (2 / 9) * (10 / 11) - (5 / 72) * (26 / 33)) := by
  unfold A_ub
  have : 0 ≤ (1 / (3 * (s ^ 3 + 1))) ^ ((1 : ℝ) / 21) := by positivity
  linarith

/-- For `1 ≤ y ≤ x`, `p ↦ x^(1/p) - y^(1/p)` is antitone for `p ≥ 21`. -/
lemma rpow_inv_sub_anti_p {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) {p : ℕ} (hp : 21 ≤ p) :
    x ^ ((1 : ℝ) / p) - y ^ ((1 : ℝ) / p) ≤ x ^ ((1 : ℝ) / 21) - y ^ ((1 : ℝ) / 21) := by
  have hy_pos : 0 < y := by linarith
  have hexp : (1 : ℝ) / p ≤ 1 / 21 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have hfac1 : y ^ ((1 : ℝ) / p) ≤ y ^ ((1 : ℝ) / 21) := Real.rpow_le_rpow_of_exponent_le hy hexp
  have hfac2 : (x / y) ^ ((1 : ℝ) / p) - 1 ≤ (x / y) ^ ((1 : ℝ) / 21) - 1 := by
    have hxy : 1 ≤ x / y := (one_le_div hy_pos).mpr hyx
    have hpow := Real.rpow_le_rpow_of_exponent_le hxy hexp
    linarith
  have hrew : ∀ e : ℝ, x ^ e - y ^ e = y ^ e * ((x / y) ^ e - 1) := by
    intro e
    have hxy0 : 0 ≤ x / y := div_nonneg (by linarith) hy_pos.le
    rw [mul_sub, mul_one, ← Real.mul_rpow hy_pos.le hxy0, mul_div_cancel₀ x hy_pos.ne']
  rw [hrew, hrew]
  have hnn2 : 0 ≤ (x / y) ^ ((1 : ℝ) / p) - 1 := by
    have := Real.one_le_rpow (show 1 ≤ x / y by rw [one_le_div hy_pos]; exact hyx) (by positivity : (0 : ℝ) ≤ 1 / p)
    linarith
  exact mul_le_mul hfac1 hfac2 hnn2 (by positivity)

/-- Normalized vertical cost bound `≤ 0.575`. -/
lemma vertical_cost_const_le {p : ℕ} (hp : 21 ≤ p) :
    let β₁ : ℝ := ((10 : ℝ) / 11) ^ 21
    let β₂ : ℝ := ((26 : ℝ) / 33) ^ 21
    21 * (((2 - β₁) ^ ((1 : ℝ) / p) - 1) / 3 +
          ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) * 4 +
          ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) * 25) ≤ (575 : ℝ) / 1000 := by
  intro β₁ β₂
  have hb1_lt1 : β₁ < 1 := by dsimp [β₁]; norm_num
  have hb2_lt1 : β₂ < β₁ := by dsimp [β₁, β₂]; norm_num
  have hb2_pos : 0 < β₂ := by dsimp [β₂]; positivity
  have h1 := rpow_inv_sub_anti_p (y := 1) (x := 2 - β₁) (by linarith) (by linarith) hp
  have h2 := rpow_inv_sub_anti_p (y := 2 - β₁) (x := 2 - β₂) (by linarith) (by linarith) hp
  have h3 := rpow_inv_sub_anti_p (y := 2 - β₂) (x := 2) (by linarith) (by linarith) hp
  rw [Real.one_rpow] at h1
  have hv1 : (25753 : ℝ) / 25000 ≤ (2 - β₁) ^ ((1 : ℝ) / 21) :=
    le_rpow_inv_of_pow_le (by decide : (21 : ℕ) ≠ 0) (by norm_num) (by dsimp [β₁]; norm_num)
  have hv2 : (103339 : ℝ) / 100000 ≤ (2 - β₂) ^ ((1 : ℝ) / 21) :=
    le_rpow_inv_of_pow_le (by decide : (21 : ℕ) ≠ 0) (by norm_num) (by dsimp [β₂]; norm_num)
  have hv3 : (2 : ℝ) ^ ((1 : ℝ) / 21) ≤ 25839 / 25000 :=
    rpow_inv_le_of_le_pow (by decide : (21 : ℕ) ≠ 0) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Band deficit formula `P(h, m, s)`. -/
noncomputable def P_fn (h m s : ℝ) : ℝ :=
  (h ^ 2 * m) / (6 * (h + m)) *
    ((max 0 (1 + (1 / h - 1 / m) / (2 * s))) ^ 3 -
      (max 0 (1 - 2 * (1 / h + 1 / m) / s)) ^ 3 / 4)

lemma P_fn_le_interval {h m s s_L s_R : ℝ} (hh : 0 < h) (hm : 0 < m) (hdiff : 1 / h - 1 / m ≤ 0)
    (hsL : 0 < s_L) (hLs : s_L ≤ s) (hsR : s ≤ s_R) :
    P_fn h m s ≤ (h ^ 2 * m) / (6 * (h + m)) *
      ((max 0 (1 + (1 / h - 1 / m) / (2 * s_R))) ^ 3 -
        (max 0 (1 - 2 * (1 / h + 1 / m) / s_L)) ^ 3 / 4) := by
  unfold P_fn
  have hfac : 0 ≤ (h ^ 2 * m) / (6 * (h + m)) := by positivity
  apply mul_le_mul_of_nonneg_left _ hfac
  have ht1 : max 0 (1 + (1 / h - 1 / m) / (2 * s)) ≤ max 0 (1 + (1 / h - 1 / m) / (2 * s_R)) := by
    apply max_le_max_left
    have hdiv : (1 / h - 1 / m) / (2 * s) ≤ (1 / h - 1 / m) / (2 * s_R) := by
      have hnn : 0 ≤ -(1 / h - 1 / m) := by linarith
      have hd := div_le_div_of_nonneg_left hnn (by linarith : 0 < 2 * s) (by linarith : 2 * s ≤ 2 * s_R)
      rw [neg_div, neg_div] at hd
      linarith
    linarith
  have ht2 : max 0 (1 - 2 * (1 / h + 1 / m) / s_L) ≤ max 0 (1 - 2 * (1 / h + 1 / m) / s) := by
    apply max_le_max_left
    have : 2 * (1 / h + 1 / m) / s ≤ 2 * (1 / h + 1 / m) / s_L :=
      div_le_div_of_nonneg_left (by positivity) hsL hLs
    linarith
  have hc1 := pow_le_pow_left₀ (le_max_left 0 _) ht1 3
  have hc2 := pow_le_pow_left₀ (le_max_left 0 _) ht2 3
  linarith

lemma P_fn_le_inf {h m s s_L : ℝ} (hh : 0 < h) (hm : 0 < m) (hdiff : 1 / h - 1 / m ≤ 0)
    (hsL : 0 < s_L) (hLs : s_L ≤ s) :
    P_fn h m s ≤ (h ^ 2 * m) / (6 * (h + m)) *
      (1 - (max 0 (1 - 2 * (1 / h + 1 / m) / s_L)) ^ 3 / 4) := by
  unfold P_fn
  have hfac : 0 ≤ (h ^ 2 * m) / (6 * (h + m)) := by positivity
  apply mul_le_mul_of_nonneg_left _ hfac
  have hs : 0 < s := lt_of_lt_of_le hsL hLs
  have ht1 : max 0 (1 + (1 / h - 1 / m) / (2 * s)) ≤ 1 := by
    apply max_le (by norm_num)
    have : (1 / h - 1 / m) / (2 * s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hdiff (by positivity)
    linarith
  have ht2 : max 0 (1 - 2 * (1 / h + 1 / m) / s_L) ≤ max 0 (1 - 2 * (1 / h + 1 / m) / s) := by
    apply max_le_max_left
    have := div_le_div_of_nonneg_left (show 0 ≤ 2 * (1 / h + 1 / m) by positivity) hsL hLs
    linarith
  have hc1 : (max 0 (1 + (1 / h - 1 / m) / (2 * s))) ^ 3 ≤ 1 := by
    calc _ ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ (le_max_left 0 _) ht1 3
      _ = 1 := one_pow 3
  have hc2 := pow_le_pow_left₀ (le_max_left 0 _) ht2 3
  linarith

/-- One finite-interval comparison helper: shows `UB(s) < F_lb(s)` on `[s_L, s_R]`. -/
lemma hard_interval_lt {s s_L s_R u_lo u_hi q_hi B_lo : ℝ}
    (hsL : 4 ≤ s_L) (hLs : s_L ≤ s) (hsR : s ≤ s_R)
    (hu_lo : 0 < u_lo) (hu_hi : 0 < u_hi) (hq_hi : 0 < q_hi) (hBlo0 : 0 ≤ B_lo)
    (h1 : u_lo ^ 21 ≤ 400 * s_L ^ 4) (h2 : 400 * s_L ^ 4 ≤ u_hi ^ 21)
    (h3 : 4 + s_L ^ 3 / u_lo ≤ q_hi ^ 21) (hX : 1 < 21 * s_L ^ 3 / u_hi)
    (hB : B_lo ^ 21 ≤ 1 / (3 * (s_R ^ 3 + 1)))
    (hnum :
      21 * ((1 : ℝ) / 3 - (2 / 9) * (10 / 11) - (5 / 72) * (26 / 33) - (1 / 24) * B_lo) +
      ((3 ^ 2 * 3) / (6 * (3 + 3)) * ((max 0 (1 + ((1 : ℝ) / 3 - 1 / 3) / (2 * s_R))) ^ 3 -
          (max 0 (1 - 2 * ((1 : ℝ) / 3 + 1 / 3) / s_L)) ^ 3 / 4) +
       (9 ^ 2 * (1 / 4)) / (6 * (9 + 1 / 4)) * ((max 0 (1 + ((1 : ℝ) / 9 - 4) / (2 * s_R))) ^ 3 -
          (max 0 (1 - 2 * ((1 : ℝ) / 9 + 4) / s_L)) ^ 3 / 4) +
       (24 ^ 2 * (1 / 25)) / (6 * (24 + 1 / 25)) * ((max 0 (1 + ((1 : ℝ) / 24 - 25) / (2 * s_R))) ^ 3 -
          (max 0 (1 - 2 * ((1 : ℝ) / 24 + 25) / s_L)) ^ 3 / 4)) +
      (575 : ℝ) / 1000 + (3 : ℝ) / 10 / s_L ^ 4 + 3 / s_L ^ 2 + (46 : ℝ) / 100 + (18 : ℝ) / 100 <
      7 * (21 * s_L ^ 3 / u_hi - 1) ^ 3 / (q_hi ^ 3 * (21 * s_L ^ 3) * (21 * s_L ^ 3 + 1) * s_L ^ 2 * 21)) :
    A_ub s + (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) +
      (575 : ℝ) / 1000 + (3 : ℝ) / 10 / s ^ 4 + 3 / s ^ 2 + (46 : ℝ) / 100 + (18 : ℝ) / 100 < F_lb s := by
  have hs_pos : 0 < s := by linarith
  have hsL_pos : 0 < s_L := by linarith
  have hA := A_ub_le_of_rat hs_pos hsR hBlo0 hB
  have hP1 := P_fn_le_interval (h := 3) (m := 3) (by norm_num) (by norm_num) (by norm_num) hsL_pos hLs hsR
  have hP2 := P_fn_le_interval (h := 9) (m := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hsL_pos hLs hsR
  have hP3 := P_fn_le_interval (h := 24) (m := 1 / 25) (by norm_num) (by norm_num) (by norm_num) hsL_pos hLs hsR
  have hd4 : (3 : ℝ) / 10 / s ^ 4 ≤ (3 : ℝ) / 10 / s_L ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hsL_pos.le hLs 4)
  have hd2 : 3 / s ^ 2 ≤ 3 / s_L ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hsL_pos.le hLs 2)
  have hF1 := F_lb_ge_of_rat hsL_pos hu_lo hu_hi hq_hi h1 h2 h3 hX
  have hF2 := F_lb_mono (by linarith : (887 : ℝ) / 1000 ≤ s_L) hLs
  dsimp only at hF1
  have hP2' : P_fn 9 (1 / 4) s ≤ (9 ^ 2 * (1 / 4)) / (6 * (9 + 1 / 4)) *
      ((max 0 (1 + ((1 : ℝ) / 9 - 4) / (2 * s_R))) ^ 3 -
        (max 0 (1 - 2 * ((1 : ℝ) / 9 + 4) / s_L)) ^ 3 / 4) := by norm_num at hP2 ⊢; linarith
  have hP3' : P_fn 24 (1 / 25) s ≤ (24 ^ 2 * (1 / 25)) / (6 * (24 + 1 / 25)) *
      ((max 0 (1 + ((1 : ℝ) / 24 - 25) / (2 * s_R))) ^ 3 -
        (max 0 (1 - 2 * ((1 : ℝ) / 24 + 25) / s_L)) ^ 3 / 4) := by norm_num at hP3 ⊢; linarith
  linarith

/-- All 12 intervals combined: for every `s ≥ 4`, `UB(s) < F_lb(s)`. -/
lemma hard_ineq_all {s : ℝ} (hs : 4 ≤ s) :
    A_ub s + (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) +
      (575 : ℝ) / 1000 + (3 : ℝ) / 10 / s ^ 4 + 3 / s ^ 2 + (46 : ℝ) / 100 + (18 : ℝ) / 100 < F_lb s := by
  by_cases h5 : s ≤ 5
  · exact hard_interval_lt (s_L := 4) (s_R := 5) (u_lo := 17321/10000) (u_hi := 8661/5000)
      (q_hi := 5967/5000) (B_lo := 3769/5000) (by norm_num) hs h5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h5
  by_cases h8 : s ≤ 8
  · exact hard_interval_lt (s_L := 5) (s_R := 8) (u_lo := 18073/10000) (u_hi := 9037/5000)
      (q_hi := 12269/10000) (B_lo := 141/200) (by norm_num) h5.le h8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h8
  by_cases h15 : s ≤ 15
  · exact hard_interval_lt (s_L := 8) (s_R := 15) (u_lo := 9883/5000) (u_hi := 19767/10000)
      (q_hi := 13039/10000) (B_lo := 1289/2000) (by norm_num) h8.le h15
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h15
  by_cases h32 : s ≤ 32
  · exact hard_interval_lt (s_L := 15) (s_R := 32) (u_lo := 557/250) (u_hi := 22281/10000)
      (q_hi := 567/400) (B_lo := 723/1250) (by norm_num) h15.le h32
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h32
  by_cases h64 : s ≤ 64
  · exact hard_interval_lt (s_L := 32) (s_R := 64) (u_lo := 25739/10000) (u_hi := 1287/500)
      (q_hi := 3137/2000) (B_lo := 5239/10000) (by norm_num) h32.le h64
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h64
  by_cases h128 : s ≤ 128
  · exact hard_interval_lt (s_L := 64) (s_R := 128) (u_lo := 7343/2500) (u_hi := 29373/10000)
      (q_hi := 17209/10000) (B_lo := 949/2000) (by norm_num) h64.le h128
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h128
  by_cases h256 : s ≤ 256
  · exact hard_interval_lt (s_L := 128) (s_R := 256) (u_lo := 16759/5000) (u_hi := 33519/10000)
      (q_hi := 18881/10000) (B_lo := 4297/10000) (by norm_num) h128.le h256
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h256
  by_cases h512 : s ≤ 512
  · exact hard_interval_lt (s_L := 256) (s_R := 512) (u_lo := 4781/1250) (u_hi := 38249/10000)
      (q_hi := 5179/2500) (B_lo := 973/2500) (by norm_num) h256.le h512
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h512
  by_cases h1024 : s ≤ 1024
  · exact hard_interval_lt (s_L := 512) (s_R := 1024) (u_lo := 43647/10000) (u_hi := 2728/625)
      (q_hi := 22729/10000) (B_lo := 141/400) (by norm_num) h512.le h1024
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h1024
  by_cases h4096 : s ≤ 4096
  · exact hard_interval_lt (s_L := 1024) (s_R := 4096) (u_lo := 49807/10000) (u_hi := 3113/625)
      (q_hi := 24937/10000) (B_lo := 723/2500) (by norm_num) h1024.le h4096
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h4096
  by_cases h100k : s ≤ 100000
  · exact hard_interval_lt (s_L := 4096) (s_R := 100000) (u_lo := 64859/10000) (u_hi := 3243/500)
      (q_hi := 30019/10000) (B_lo := 229/1250) (by norm_num) h4096.le h100k
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push Not at h100k
  -- [100000, ∞)
  have hs_pos : 0 < s := by linarith
  have hA := A_ub_le_inf s hs_pos
  have hP1 := P_fn_le_inf (h := 3) (m := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 100000) h100k.le
  have hP2 := P_fn_le_inf (h := 9) (m := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 100000) h100k.le
  have hP3 := P_fn_le_inf (h := 24) (m := 1 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 100000) h100k.le
  have hd4 : (3 : ℝ) / 10 / s ^ 4 ≤ (3 : ℝ) / 10 / (100000 : ℝ) ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) h100k.le 4)
  have hd2 : 3 / s ^ 2 ≤ 3 / (100000 : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) h100k.le 2)
  have hF1 := F_lb_ge_of_rat (s := 100000) (u_lo := 119203/10000) (u_hi := 29801/2500)
    (q_hi := 4603/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hF2 := F_lb_mono (by norm_num : (887 : ℝ) / 1000 ≤ 100000) h100k.le
  dsimp only at hF1
  have hnum : 21 * ((1 : ℝ) / 3 - (2 / 9) * (10 / 11) - (5 / 72) * (26 / 33)) +
      ((3 ^ 2 * 3) / (6 * (3 + 3)) * (1 - (max 0 (1 - 2 * ((1 : ℝ) / 3 + 1 / 3) / 100000)) ^ 3 / 4) +
       (9 ^ 2 * (1 / 4)) / (6 * (9 + 1 / 4)) * (1 - (max 0 (1 - 2 * ((1 : ℝ) / 9 + 4) / 100000)) ^ 3 / 4) +
       (24 ^ 2 * (1 / 25)) / (6 * (24 + 1 / 25)) * (1 - (max 0 (1 - 2 * ((1 : ℝ) / 24 + 25) / 100000)) ^ 3 / 4)) +
      (575 : ℝ) / 1000 + (3 : ℝ) / 10 / 100000 ^ 4 + 3 / 100000 ^ 2 + (46 : ℝ) / 100 + (18 : ℝ) / 100 <
      7 * (21 * 100000 ^ 3 / (29801 / 2500) - 1) ^ 3 /
        ((4603 / 1000) ^ 3 * (21 * 100000 ^ 3) * (21 * 100000 ^ 3 + 1) * 100000 ^ 2 * 21) := by
    norm_num
  have hP2' : P_fn 9 (1 / 4) s ≤ (9 ^ 2 * (1 / 4)) / (6 * (9 + 1 / 4)) *
      (1 - (max 0 (1 - 2 * ((1 : ℝ) / 9 + 4) / 100000)) ^ 3 / 4) := by norm_num at hP2 ⊢; linarith
  have hP3' : P_fn 24 (1 / 25) s ≤ (24 ^ 2 * (1 / 25)) / (6 * (24 + 1 / 25)) *
      (1 - (max 0 (1 - 2 * ((1 : ℝ) / 24 + 25) / 100000)) ^ 3 / 4) := by norm_num at hP3 ⊢; linarith
  linarith



/-! ## Section 5b: Concave-Chain Edge Analysis, Disjoint Gap Charging, and Curvature Bound -/

private def ptAt_fn (pts : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  if h : i < pts.length then pts.get ⟨i, h⟩ else (0, 0)

private def eu_fn (pts : List (ℕ × ℕ)) (i : Fin (pts.length - 1)) : ℕ :=
  (ptAt_fn pts (i.val + 1)).1 - (ptAt_fn pts i.val).1

private def ew_fn (pts : List (ℕ × ℕ)) (i : Fin (pts.length - 1)) : ℕ :=
  (ptAt_fn pts i.val).2 - (ptAt_fn pts (i.val + 1)).2

private def egcd_fn (pts : List (ℕ × ℕ)) (i : Fin (pts.length - 1)) : ℕ :=
  Nat.gcd (eu_fn pts i) (ew_fn pts i)

private def dir_fn (pts : List (ℕ × ℕ)) (i : Fin (pts.length - 1)) : ℕ × ℕ :=
  (eu_fn pts i / egcd_fn pts i, ew_fn pts i / egcd_fn pts i)

private def intI_fn (vl pt : ℕ × ℕ) : ℕ := pt.2 * vl.1 + pt.1 * vl.2

private def isShort_fn (s : ℝ) (pts : List (ℕ × ℕ)) (i : Fin (pts.length - 1)) : Prop :=
  (eu_fn pts i : ℝ) ≤ 48 * s

private noncomputable def ψ_fn (p : ℕ) (C : ℝ) (vl : ℕ × ℕ) (x : ℝ) : ℝ :=
  Dfn p C x + ((vl.2 : ℝ) / (vl.1 : ℝ)) * x

open Classical in
private noncomputable def Long_fn (s : ℝ) (pts : List (ℕ × ℕ)) : Finset (Fin (pts.length - 1)) :=
  Finset.univ.filter (fun i => ¬ isShort_fn s pts i)

open Classical in
private noncomputable def BigDir_fn (s : ℝ) (pts : List (ℕ × ℕ)) : Finset (Fin (pts.length - 1)) :=
  Finset.univ.filter (fun i => isShort_fn s pts i ∧ 24 * s < ((dir_fn pts i).1 : ℝ))

open Classical in
private noncomputable def SmallShort_fn (s : ℝ) (pts : List (ℕ × ℕ)) : Finset (Fin (pts.length - 1)) :=
  Finset.univ.filter (fun i => isShort_fn s pts i ∧ ((dir_fn pts i).1 : ℝ) ≤ 24 * s)

open Classical in
private noncomputable def smallDirs_fn (s : ℝ) (pts : List (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (SmallShort_fn s pts).image (dir_fn pts)

open Classical in
private noncomputable def Sdir_fn (s : ℝ) (pts : List (ℕ × ℕ)) (vl : ℕ × ℕ) : Finset (Fin (pts.length - 1)) :=
  (SmallShort_fn s pts).filter (fun i => dir_fn pts i = vl)

open Classical in
private noncomputable def Imax_fn' (s : ℝ) (pts : List (ℕ × ℕ)) (vl : ℕ × ℕ) : ℕ :=
  if h : (Sdir_fn s pts vl).Nonempty then
    ((Sdir_fn s pts vl).image (fun i => intI_fn vl (ptAt_fn pts i.val))).max' (h.image _)
  else 0

open Classical in
private noncomputable def High_fn (s : ℝ) (pts : List (ℕ × ℕ)) (vl : ℕ × ℕ) : Finset (Fin (pts.length - 1)) :=
  (Sdir_fn s pts vl).filter (fun i => intI_fn vl (ptAt_fn pts i.val) = Imax_fn' s pts vl)

open Classical in
private noncomputable def Low_fn (s : ℝ) (pts : List (ℕ × ℕ)) (vl : ℕ × ℕ) : Finset (Fin (pts.length - 1)) :=
  (Sdir_fn s pts vl).filter (fun i => intI_fn vl (ptAt_fn pts i.val) < Imax_fn' s pts vl)

open Classical in
private noncomputable def spanLong_fn (s : ℝ) (pts : List (ℕ × ℕ)) (vl : ℕ × ℕ) : Finset (Fin (pts.length - 1)) :=
  if h : (Sdir_fn s pts vl).Nonempty then
    (Long_fn s pts).filter (fun t => (Sdir_fn s pts vl).min' h < t ∧ t < (Sdir_fn s pts vl).max' h)
  else ∅

set_option maxHeartbeats 600000 in
/-- Left-side lower-line short edges are charged to their forward long-edge gaps. -/
private lemma pair_low_left_bound {p : ℕ} {s C : ℝ} (hs_pos : 0 < s) (hC_pos : 0 < C)
    {pts : List (ℕ × ℕ)} (hpts_ne : pts.length ≥ 1)
    (hpt_c_lt : ∀ i j : ℕ, i < j → j < pts.length → (ptAt_fn pts i).1 < (ptAt_fn pts j).1)
    (hpt_bounds : ∀ pt ∈ pts, (pt.1 : ℝ) ≤ C)
    (hdir_prop : ∀ i : Fin (pts.length - 1),
      1 ≤ (dir_fn pts i).2 ∧ (dir_fn pts i).2 ≤ (dir_fn pts i).1 ∧
      Nat.Coprime (dir_fn pts i).1 (dir_fn pts i).2 ∧
      (dir_fn pts i).1 ≤ eu_fn pts i ∧ (dir_fn pts i).2 ≤ ew_fn pts i ∧
      eu_fn pts i = egcd_fn pts i * (dir_fn pts i).1 ∧
      ew_fn pts i = egcd_fn pts i * (dir_fn pts i).2)
    (hintI_edge : ∀ i : Fin (pts.length - 1),
      intI_fn (dir_fn pts i) (ptAt_fn pts i.val) = intI_fn (dir_fn pts i) (ptAt_fn pts (i.val + 1)))
    (hψ_secant : ∀ vl : ℕ × ℕ, ∀ x₁ x₂ x₃ : ℝ,
      0 ≤ x₁ → x₁ < x₂ → x₂ < x₃ → x₃ ≤ C →
      (ψ_fn p C vl x₃ - ψ_fn p C vl x₂) / (x₃ - x₂) ≤ (ψ_fn p C vl x₂ - ψ_fn p C vl x₁) / (x₂ - x₁))
    (hψ_bounds : ∀ vl : ℕ × ℕ, 1 ≤ vl.1 → ∀ j : ℕ, j < pts.length →
      ψ_fn p C vl (ptAt_fn pts j).1 - (1 / (100 * s)) ≤ (intI_fn vl (ptAt_fn pts j) : ℝ) / vl.1 ∧
      (intI_fn vl (ptAt_fn pts j) : ℝ) / vl.1 ≤ ψ_fn p C vl (ptAt_fn pts j).1)
    (hdir_block : ∀ vl : ℕ × ℕ, ∀ i j k : Fin (pts.length - 1), i < j → j < k →
      dir_fn pts i = vl → dir_fn pts k = vl →
      isShort_fn s pts i → isShort_fn s pts j → isShort_fn s pts k → dir_fn pts j = vl)
    (hno_valley : ∀ vl ∈ smallDirs_fn s pts, ∀ i1 i2 i3 : Fin (pts.length - 1),
      i1 ∈ Sdir_fn s pts vl → i2 ∈ Sdir_fn s pts vl → i3 ∈ Sdir_fn s pts vl →
      i1 < i2 → i2 < i3 →
      ¬ (intI_fn vl (ptAt_fn pts i2.val) < intI_fn vl (ptAt_fn pts i1.val) ∧
         intI_fn vl (ptAt_fn pts i2.val) < intI_fn vl (ptAt_fn pts i3.val)))
    (vl : ℕ × ℕ) (hvl : vl ∈ smallDirs_fn s pts)
    (hSne : (Sdir_fn s pts vl).Nonempty) (hHne : (High_fn s pts vl).Nonempty)
    (hvp_nat : 1 ≤ vl.1) (hv_le : (vl.1 : ℝ) ≤ 24 * s) :
    let m := pts.length - 1
    let i_hi := (High_fn s pts vl).min' hHne
    let LowL := (Low_fn s pts vl).filter (fun i => i < i_hi)
    let spanL := (spanLong_fn s pts vl).filter (fun t => t < i_hi)
    (LowL.card : ℝ) ≤ ∑ t ∈ spanL, (eu_fn pts t : ℝ) / (48 * s) := by
  classical
  intro m i_hi LowL spanL
  set δ : ℝ := 1 / (100 * s)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hvp : (0 : ℝ) < vl.1 := Nat.cast_pos.mpr hvp_nat
  have hgap_pos : δ < 1 / (vl.1 : ℝ) := by
    dsimp [δ]; exact one_div_lt_one_div_of_lt hvp (by linarith only [hv_le, hs_pos])
  have hi_hi_S : i_hi ∈ Sdir_fn s pts vl := (Finset.mem_filter.mp (Finset.min'_mem (High_fn s pts vl) hHne)).1
  have hi_hi_I : intI_fn vl (ptAt_fn pts i_hi.val) = Imax_fn' s pts vl :=
    (Finset.mem_filter.mp (Finset.min'_mem (High_fn s pts vl) hHne)).2
  have hlen : pts.length = m + 1 := by omega
  let Ks := LowL.image (fun i => intI_fn vl ((ptAt_fn pts) i.val))
  let Rk : ℕ → Finset (Fin m) := fun K => LowL.filter (fun i => intI_fn vl ((ptAt_fn pts) i.val) = K)
  have hmonoL : ∀ i1 i2 : Fin m, i1 ∈ LowL → i2 ∈ LowL → i1 < i2 →
      intI_fn vl ((ptAt_fn pts) i1.val) ≤ intI_fn vl ((ptAt_fn pts) i2.val) := by
    intro i1 i2 h1 h2 hlt
    by_contra hgt; push Not at hgt
    have h1S := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have h2S := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
    have h2I := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    exact hno_valley vl hvl i1 i2 i_hi h1S h2S hi_hi_S hlt (Finset.mem_filter.mp h2).2
      ⟨hgt, by omega⟩
  let gapL : ℕ → Finset (Fin m) := fun K =>
    if hK : (Rk K).Nonempty then
      let bK := (Rk K).max' hK
      let nextS := ((Sdir_fn s pts) vl).filter (fun j => bK < j ∧ K < intI_fn vl ((ptAt_fn pts) j.val))
      if hN : nextS.Nonempty then
        spanL.filter (fun t => bK < t ∧ t < nextS.min' hN)
      else ∅
    else ∅
  have hgapL_disj : ∀ K1 ∈ Ks, ∀ K2 ∈ Ks, K1 ≠ K2 → Disjoint (gapL K1) (gapL K2) := by
    intro K1 h1 K2 h2 hne
    wlog hlt : K1 < K2 generalizing K1 K2
    · exact (this K2 h2 K1 h1 hne.symm (by omega)).symm
    rw [Finset.disjoint_left]; intro t ht1 ht2
    dsimp only [gapL] at ht1 ht2
    split_ifs at ht1 ht2 with hK1 hN1 hK2 hN2
    · have ⟨_, _, ht1_hi⟩ := Finset.mem_filter.mp ht1
      have ⟨_, ht2_lo, _⟩ := Finset.mem_filter.mp ht2
      have ha2_mem : (Rk K2).min' hK2 ∈ (Sdir_fn s pts) vl :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem (Rk K2) hK2)).1).1).1
      have ha2_K : intI_fn vl ((ptAt_fn pts) ((Rk K2).min' hK2).val) = K2 :=
        (Finset.mem_filter.mp (Finset.min'_mem (Rk K2) hK2)).2
      have hb1_lt_a2 : (Rk K1).max' hK1 < (Rk K2).min' hK2 := by
        by_contra hge; push Not at hge
        have hm := hmonoL _ _ (Finset.mem_filter.mp (Finset.min'_mem (Rk K2) hK2)).1
          (Finset.mem_filter.mp (Finset.max'_mem (Rk K1) hK1)).1
        have hb1_K := (Finset.mem_filter.mp (Finset.max'_mem (Rk K1) hK1)).2
        rcases lt_or_eq_of_le hge with hlt' | heq'
        · have := hm hlt'; omega
        · rw [heq'] at ha2_K; omega
      have hnext_le_a2 : (((Sdir_fn s pts) vl).filter (fun j => (Rk K1).max' hK1 < j ∧ K1 < intI_fn vl ((ptAt_fn pts) j.val))).min' hN1 ≤
          (Rk K2).min' hK2 :=
        Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ha2_mem, hb1_lt_a2, by omega⟩)
      have ha2_le_b2 : (Rk K2).min' hK2 ≤ (Rk K2).max' hK2 :=
        Finset.min'_le _ _ (Finset.max'_mem (Rk K2) hK2)
      omega
    all_goals exact (Finset.notMem_empty _ (by assumption))
  have hgapL_le : ∀ K ∈ Ks, ((Rk K).card : ℝ) ≤ ∑ t ∈ gapL K, ((eu_fn pts) t : ℝ) / (48 * s) := by
    intro K hK_mem
    have hKne : (Rk K).Nonempty := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hK_mem
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    let aK := (Rk K).min' hKne
    let bK := (Rk K).max' hKne
    have haK_mem := Finset.mem_filter.mp (Finset.min'_mem (Rk K) hKne)
    have hbK_mem := Finset.mem_filter.mp (Finset.max'_mem (Rk K) hKne)
    have hbK_lt_ihi : bK < i_hi := (Finset.mem_filter.mp hbK_mem.1).2
    have hK_lt_max : K < (Imax_fn' s pts) vl := by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hbK_mem.1).1).2
      rw [hbK_mem.2] at this; exact this
    let nextS := ((Sdir_fn s pts) vl).filter (fun j => bK < j ∧ K < intI_fn vl ((ptAt_fn pts) j.val))
    have hNne : nextS.Nonempty := ⟨i_hi, Finset.mem_filter.mpr ⟨hi_hi_S, hbK_lt_ihi, by omega⟩⟩
    let nx := nextS.min' hNne
    have hnx_mem := Finset.mem_filter.mp (Finset.min'_mem nextS hNne)
    have hnx_le_ihi : nx ≤ i_hi := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hi_hi_S, hbK_lt_ihi, by omega⟩)
    have hgap_eq : gapL K = Finset.univ.filter (fun t : Fin m => bK < t ∧ t < nx) := by
      dsimp only [gapL]; rw [dif_pos hKne, dif_pos hNne]
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, spanL, spanLong_fn, dif_pos hSne]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro ⟨h1, h2⟩
        refine ⟨⟨⟨?_, lt_of_le_of_lt (Finset.min'_le _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp hbK_mem.1).1).1) h1,
          lt_of_lt_of_le h2 (hnx_le_ihi.trans (Finset.le_max' _ _ hi_hi_S))⟩,
          lt_of_lt_of_le h2 hnx_le_ihi⟩, h1, h2⟩
        -- Prove t ∈ (Long_fn s pts)!
        simp only [Long_fn, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hst
        have hbK_S := (Finset.mem_filter.mp (Finset.mem_filter.mp hbK_mem.1).1).1
        have hdt := hdir_block vl bK t nx h1 h2
          (Finset.mem_filter.mp hbK_S).2 (Finset.mem_filter.mp hnx_mem.1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hbK_S).1).2.1 hst
          (Finset.mem_filter.mp (Finset.mem_filter.mp hnx_mem.1).1).2.1
        have ht_S : t ∈ (Sdir_fn s pts) vl := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, by
          rw [hdt]; exact hv_le⟩, hdt⟩
        have ht_lt_ihi : t < i_hi := lt_of_lt_of_le h2 hnx_le_ihi
        have ht_le_K : intI_fn vl ((ptAt_fn pts) t.val) ≤ K := by
          by_contra hgt; push Not at hgt
          have := Finset.min'_le nextS t (Finset.mem_filter.mpr ⟨ht_S, h1, hgt⟩)
          omega
        have ht_ge_K : K ≤ intI_fn vl ((ptAt_fn pts) t.val) := by
          by_contra hlt; push Not at hlt
          have hbK_I : intI_fn vl ((ptAt_fn pts) bK.val) = K := hbK_mem.2
          have hnx_I : K + 1 ≤ intI_fn vl ((ptAt_fn pts) nx.val) := hnx_mem.2.2
          exact hno_valley vl hvl bK t nx hbK_S ht_S hnx_mem.1 h1 h2
            ⟨by omega, by omega⟩
        have ht_K : intI_fn vl ((ptAt_fn pts) t.val) = K := le_antisymm ht_le_K ht_ge_K
        have ht_Rk : t ∈ Rk K := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht_S, by omega⟩, ht_lt_ihi⟩, ht_K⟩
        have := Finset.le_max' (Rk K) t ht_Rk
        omega
    -- Gap span equals sum of u_t over gapL K
    have hgap_span : ∑ t ∈ gapL K, ((eu_fn pts) t : ℝ) = (((ptAt_fn pts) nx.val).1 : ℝ) - ((ptAt_fn pts) (bK.val + 1)).1 := by
      rw [hgap_eq]
      have hIco : (Finset.univ.filter fun t : Fin m => bK < t ∧ t < nx) =
          (Finset.Ico (bK.val + 1) nx.val).attach.image (fun x => ⟨x.1, by
            have := (Finset.mem_Ico.mp x.2).2; omega⟩) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_Ico, Fin.ext_iff]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨t.val, ⟨by omega, h2⟩, rfl⟩
        · rintro ⟨x, ⟨h1, h2⟩, hx⟩
          change bK.val < t.val ∧ t.val < nx.val; omega
      have hsum_nat : ∀ r : ℕ, bK.val + 1 + r ≤ m →
          ∑ k ∈ Finset.Ico (bK.val + 1) (bK.val + 1 + r),
            ((((ptAt_fn pts) (k + 1)).1 : ℝ) - ((ptAt_fn pts) k).1) =
          (((ptAt_fn pts) (bK.val + 1 + r)).1 : ℝ) - ((ptAt_fn pts) (bK.val + 1)).1 := by
        intro r hr
        induction r with
        | zero => simp
        | succ r' ihr =>
          have hsp : Finset.Ico (bK.val + 1) (bK.val + 1 + (r' + 1)) =
              insert (bK.val + 1 + r') (Finset.Ico (bK.val + 1) (bK.val + 1 + r')) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp), ihr (by omega)]
          rw [show bK.val + 1 + (r' + 1) = bK.val + 1 + r' + 1 by omega]; ring
      rw [hIco, Finset.sum_image (fun x _ y _ heq => by
        ext; exact congrArg Fin.val heq)]
      have hrew : ∑ x ∈ (Finset.Ico (bK.val + 1) nx.val).attach,
          ((eu_fn pts) ⟨x.1, by have := (Finset.mem_Ico.mp x.2).2; omega⟩ : ℝ) =
          ∑ k ∈ Finset.Ico (bK.val + 1) nx.val, ((((ptAt_fn pts) (k + 1)).1 : ℝ) - ((ptAt_fn pts) k).1) := by
        rw [← Finset.sum_attach (Finset.Ico (bK.val + 1) nx.val)]
        apply Finset.sum_congr rfl; intro x _
        have hx := (Finset.mem_Ico.mp x.2).2
        have hclt := hpt_c_lt x.1 (x.1 + 1) (by omega) (by omega)
        dsimp [eu_fn]; exact Nat.cast_sub hclt.le
      rw [hrew]
      have := hsum_nat (nx.val - (bK.val + 1)) (by omega)
      rw [show bK.val + 1 + (nx.val - (bK.val + 1)) = nx.val by omega] at this
      exact this
    -- L_span ≥ (Rk K).card * vl.1
    have hL_span : ((Rk K).card : ℝ) * vl.1 ≤ (((ptAt_fn pts) (bK.val + 1)).1 : ℝ) - ((ptAt_fn pts) aK.val).1 := by
      have hsum_rk : ∑ i ∈ Rk K, (eu_fn pts) i ≤ ((ptAt_fn pts) (bK.val + 1)).1 - ((ptAt_fn pts) aK.val).1 := by
        have hsub : Rk K ⊆ Finset.univ.filter (fun i : Fin m => aK ≤ i ∧ i ≤ bK) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
        calc ∑ i ∈ Rk K, (eu_fn pts) i
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => aK ≤ i ∧ i ≤ bK), (eu_fn pts) i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          _ = ((ptAt_fn pts) (bK.val + 1)).1 - ((ptAt_fn pts) aK.val).1 := by
              have hsum_nat : ∀ r : ℕ, aK.val + r ≤ m →
                  ∑ k ∈ Finset.Ico aK.val (aK.val + r), (((ptAt_fn pts) (k + 1)).1 - ((ptAt_fn pts) k).1) =
                    ((ptAt_fn pts) (aK.val + r)).1 - ((ptAt_fn pts) aK.val).1 := by
                intro r hr
                induction r with
                | zero => simp
                | succ r' ihr =>
                  have hsp : Finset.Ico aK.val (aK.val + (r' + 1)) =
                      insert (aK.val + r') (Finset.Ico aK.val (aK.val + r')) := by
                    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                  rw [hsp, Finset.sum_insert (by simp), ihr (by omega)]
                  have h1 : ((ptAt_fn pts) aK.val).1 ≤ ((ptAt_fn pts) (aK.val + r')).1 := by
                    rcases Nat.eq_zero_or_pos r' with h0 | hpos
                    · rw [h0, Nat.add_zero]
                    · exact (hpt_c_lt aK.val (aK.val + r') (by omega) (by omega)).le
                  have h2 := hpt_c_lt (aK.val + r') (aK.val + r' + 1) (by omega) (by omega)
                  have : aK.val + (r' + 1) = aK.val + r' + 1 := by omega
                  rw [this]; omega
              have hle : aK.val ≤ bK.val := Finset.min'_le _ _ (Finset.max'_mem (Rk K) hKne)
              have := hsum_nat (bK.val + 1 - aK.val) (by omega)
              rw [show aK.val + (bK.val + 1 - aK.val) = bK.val + 1 by omega] at this
              calc ∑ i ∈ Finset.univ.filter (fun i : Fin m => aK ≤ i ∧ i ≤ bK), (eu_fn pts) i
                  = ∑ k ∈ Finset.Ico aK.val (bK.val + 1), (((ptAt_fn pts) (k + 1)).1 - ((ptAt_fn pts) k).1) := by
                    apply Finset.sum_bij (fun i _ => i.val)
                    · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2; exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
                    · intro i1 _ i2 _ heq; exact Fin.ext heq
                    · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_of_le_val hk.1, Fin.mk_le_of_le_val (by omega)⟩, rfl⟩
                    · intro _ _; rfl
                _ = _ := this
      have hcard_eu : (Rk K).card * vl.1 ≤ ∑ i ∈ Rk K, (eu_fn pts) i := by
        calc (Rk K).card * vl.1 = ∑ _i ∈ Rk K, vl.1 := by simp
          _ ≤ ∑ i ∈ Rk K, (eu_fn pts) i := Finset.sum_le_sum fun i hi => by
              have hdi := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1).2
              have hle := (hdir_prop i).2.2.2.1; rw [hdi] at hle; exact hle
      have ha_le_b1 : ((ptAt_fn pts) aK.val).1 ≤ ((ptAt_fn pts) (bK.val + 1)).1 :=
        (hpt_c_lt aK.val (bK.val + 1) (by
          have : aK.val ≤ bK.val := Finset.min'_le _ _ (Finset.max'_mem (Rk K) hKne); omega) (by omega)).le
      have : ((Rk K).card * vl.1 : ℝ) ≤ (((ptAt_fn pts) (bK.val + 1)).1 - ((ptAt_fn pts) aK.val).1 : ℕ) := by
        exact_mod_cast hcard_eu.trans hsum_rk
      rw [Nat.cast_sub ha_le_b1] at this; exact this
    -- Concavity of (ψ_fn p C) on aK < bK+1 < nx gives G_span ≥ 76 * (Rk K).card * s
    have hG_lb : 76 * ((Rk K).card : ℝ) * s ≤ (((ptAt_fn pts) nx.val).1 : ℝ) - ((ptAt_fn pts) (bK.val + 1)).1 := by
      have hc12 := hpt_c_lt aK.val (bK.val + 1) (by
        have : aK.val ≤ bK.val := Finset.min'_le _ _ (Finset.max'_mem (Rk K) hKne); omega) (by omega)
      have hbk_lt_nx : bK.val < nx.val := Fin.lt_def.mp hnx_mem.2.1
      have hIb : intI_fn vl ((ptAt_fn pts) (bK.val + 1)) = K := by
        have hbK_d := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbK_mem.1).1).1).2
        rw [← hbK_d, ← hintI_edge bK, hbK_d]; exact hbK_mem.2
      have hIa : intI_fn vl ((ptAt_fn pts) aK.val) = K := haK_mem.2
      have hIn : K + 1 ≤ intI_fn vl ((ptAt_fn pts) nx.val) := hnx_mem.2.2
      have hne_bn : bK.val + 1 ≠ nx.val := fun heq => by rw [heq] at hIb; omega
      have hc23 := hpt_c_lt (bK.val + 1) nx.val (by omega) (by omega)
      have hbnx := hpt_bounds ((ptAt_fn pts) nx.val) (by simp only [ptAt_fn, dif_pos (by omega : nx.val < pts.length)]; exact List.get_mem _ _)
      have hsec := hψ_secant vl ((ptAt_fn pts) aK.val).1 ((ptAt_fn pts) (bK.val + 1)).1 ((ptAt_fn pts) nx.val).1
        (Nat.cast_nonneg _) (by exact_mod_cast hc12) (by exact_mod_cast hc23) hbnx
      have hψa := hψ_bounds vl hvp_nat aK.val (by omega)
      have hψb := hψ_bounds vl hvp_nat (bK.val + 1) (by omega)
      have hψn := hψ_bounds vl hvp_nat nx.val (by omega)
      have hrise_L : (ψ_fn p C) vl ((ptAt_fn pts) (bK.val + 1)).1 - (ψ_fn p C) vl ((ptAt_fn pts) aK.val).1 ≤ δ := by
        rw [hIa] at hψa; rw [hIb] at hψb; linarith only [hψb.1, hψa.2]
      have hrise_G : 1 / (vl.1 : ℝ) - δ ≤ (ψ_fn p C) vl ((ptAt_fn pts) nx.val).1 - (ψ_fn p C) vl ((ptAt_fn pts) (bK.val + 1)).1 := by
        rw [hIb] at hψb
        have hdiv : (K : ℝ) / vl.1 + 1 / vl.1 ≤ (intI_fn vl ((ptAt_fn pts) nx.val) : ℝ) / vl.1 := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hIn) hvp.le
        linarith only [hψb.1, hψn.2, hdiv]
      set Lsp := (((ptAt_fn pts) (bK.val + 1)).1 : ℝ) - ((ptAt_fn pts) aK.val).1
      set Gsp := (((ptAt_fn pts) nx.val).1 : ℝ) - ((ptAt_fn pts) (bK.val + 1)).1
      have hLpos : 0 < Lsp := by linarith only [show (((ptAt_fn pts) aK.val).1 : ℝ) < ((ptAt_fn pts) (bK.val + 1)).1 by exact_mod_cast hc12]
      have hGpos : 0 < Gsp := by linarith only [show (((ptAt_fn pts) (bK.val + 1)).1 : ℝ) < ((ptAt_fn pts) nx.val).1 by exact_mod_cast hc23]
      have h1 : (1 / (vl.1 : ℝ) - δ) / Gsp ≤ δ / Lsp :=
        (div_le_div_of_nonneg_right hrise_G hGpos.le).trans (hsec.trans (div_le_div_of_nonneg_right hrise_L hLpos.le))
      rw [div_le_div_iff₀ hGpos hLpos] at h1
      have h2 : (1 / (vl.1 : ℝ) - δ) * (((Rk K).card : ℝ) * vl.1) ≤ δ * Gsp :=
        (mul_le_mul_of_nonneg_left hL_span (by linarith only [hgap_pos])).trans h1
      have h3 : ((Rk K).card : ℝ) * (1 - δ * vl.1) ≤ δ * Gsp := by
        have hv_ne : (vl.1 : ℝ) ≠ 0 := hvp.ne'
        have heq3 : (1 / (vl.1 : ℝ) - δ) * (((Rk K).card : ℝ) * vl.1) = ((Rk K).card : ℝ) * (1 - δ * vl.1) := by
          rw [sub_mul, show (1 / (vl.1 : ℝ)) * (((Rk K).card : ℝ) * vl.1) = ((Rk K).card : ℝ) * ((1 / vl.1) * vl.1) by ring,
            one_div_mul_cancel hv_ne]; ring
        linarith only [h2, heq3]
      have h4 : (76 : ℝ) / 100 ≤ 1 - δ * vl.1 := by
        have hmul := mul_le_mul_of_nonneg_left hv_le hδ_pos.le
        have h24 : δ * (24 * s) = 24 / 100 := by dsimp [δ]; field_simp
        linarith only [hmul, h24]
      have h5 : (76 : ℝ) / 100 * ((Rk K).card : ℝ) ≤ δ * Gsp :=
        (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)).trans (by linarith only [h3])
      have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 100 * s by positivity)
      have hδs : δ * Gsp * (100 * s) = Gsp := by dsimp [δ]; field_simp
      linarith only [h6, hδs]
    calc ((Rk K).card : ℝ)
        ≤ (76 * ((Rk K).card : ℝ) * s) / (48 * s) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 48 * ((Rk K).card : ℝ) * s ≤ 76 * ((Rk K).card : ℝ) * s := by
            have := mul_le_mul_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 76)
              (mul_nonneg (Nat.cast_nonneg (Rk K).card) hs_pos.le)
            linarith only [this]
          linarith only [h1]
      _ ≤ ((((ptAt_fn pts) nx.val).1 : ℝ) - ((ptAt_fn pts) (bK.val + 1)).1) / (48 * s) :=
          div_le_div_of_nonneg_right hG_lb (by positivity)
      _ = (∑ t ∈ gapL K, ((eu_fn pts) t : ℝ)) / (48 * s) := by rw [hgap_span]
      _ = ∑ t ∈ gapL K, ((eu_fn pts) t : ℝ) / (48 * s) := Finset.sum_div _ _ _
  have hgapL_sub : ∀ K ∈ Ks, gapL K ⊆ spanL := by
    intro K _ t ht; dsimp only [gapL] at ht
    split_ifs at ht with hK hN
    · exact (Finset.mem_filter.mp ht).1
    all_goals exact False.elim (Finset.notMem_empty _ ht)
  have hLowL_card : LowL.card = ∑ K ∈ Ks, (Rk K).card := by
    have : LowL = Ks.biUnion Rk := by
      ext i; simp only [Finset.mem_biUnion, Ks, Rk, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hi; exact ⟨_, ⟨i, hi, rfl⟩, hi, rfl⟩
      · rintro ⟨_, _, hi, _⟩; exact hi
    conv_lhs => rw [this]
    rw [Finset.card_biUnion]
    intro K1 _ K2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc (LowL.card : ℝ) = ∑ K ∈ Ks, ((Rk K).card : ℝ) := by rw [hLowL_card]; push_cast; rfl
    _ ≤ ∑ K ∈ Ks, ∑ t ∈ gapL K, ((eu_fn pts) t : ℝ) / (48 * s) := Finset.sum_le_sum hgapL_le
    _ = ∑ t ∈ Ks.biUnion gapL, ((eu_fn pts) t : ℝ) / (48 * s) := (Finset.sum_biUnion hgapL_disj).symm
    _ ≤ ∑ t ∈ spanL, ((eu_fn pts) t : ℝ) / (48 * s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hgapL_sub) (fun _ _ _ => by positivity)
-- Right side (symmetric): charge each K ∈ LowR.image intI_fn to its preceding gap


set_option maxHeartbeats 600000 in
/-- Right-side lower-line short edges are charged to their preceding long-edge gaps. -/
private lemma pair_low_right_bound {p : ℕ} {s C : ℝ} (hs_pos : 0 < s) (hC_pos : 0 < C)
    {pts : List (ℕ × ℕ)} (hpts_ne : pts.length ≥ 1)
    (hpt_c_lt : ∀ i j : ℕ, i < j → j < pts.length → (ptAt_fn pts i).1 < (ptAt_fn pts j).1)
    (hpt_bounds : ∀ pt ∈ pts, (pt.1 : ℝ) ≤ C)
    (hdir_prop : ∀ i : Fin (pts.length - 1),
      1 ≤ (dir_fn pts i).2 ∧ (dir_fn pts i).2 ≤ (dir_fn pts i).1 ∧
      Nat.Coprime (dir_fn pts i).1 (dir_fn pts i).2 ∧
      (dir_fn pts i).1 ≤ eu_fn pts i ∧ (dir_fn pts i).2 ≤ ew_fn pts i ∧
      eu_fn pts i = egcd_fn pts i * (dir_fn pts i).1 ∧
      ew_fn pts i = egcd_fn pts i * (dir_fn pts i).2)
    (hintI_edge : ∀ i : Fin (pts.length - 1),
      intI_fn (dir_fn pts i) (ptAt_fn pts i.val) = intI_fn (dir_fn pts i) (ptAt_fn pts (i.val + 1)))
    (hψ_secant : ∀ vl : ℕ × ℕ, ∀ x₁ x₂ x₃ : ℝ,
      0 ≤ x₁ → x₁ < x₂ → x₂ < x₃ → x₃ ≤ C →
      (ψ_fn p C vl x₃ - ψ_fn p C vl x₂) / (x₃ - x₂) ≤ (ψ_fn p C vl x₂ - ψ_fn p C vl x₁) / (x₂ - x₁))
    (hψ_bounds : ∀ vl : ℕ × ℕ, 1 ≤ vl.1 → ∀ j : ℕ, j < pts.length →
      ψ_fn p C vl (ptAt_fn pts j).1 - (1 / (100 * s)) ≤ (intI_fn vl (ptAt_fn pts j) : ℝ) / vl.1 ∧
      (intI_fn vl (ptAt_fn pts j) : ℝ) / vl.1 ≤ ψ_fn p C vl (ptAt_fn pts j).1)
    (hdir_block : ∀ vl : ℕ × ℕ, ∀ i j k : Fin (pts.length - 1), i < j → j < k →
      dir_fn pts i = vl → dir_fn pts k = vl →
      isShort_fn s pts i → isShort_fn s pts j → isShort_fn s pts k → dir_fn pts j = vl)
    (hno_valley : ∀ vl ∈ smallDirs_fn s pts, ∀ i1 i2 i3 : Fin (pts.length - 1),
      i1 ∈ Sdir_fn s pts vl → i2 ∈ Sdir_fn s pts vl → i3 ∈ Sdir_fn s pts vl →
      i1 < i2 → i2 < i3 →
      ¬ (intI_fn vl (ptAt_fn pts i2.val) < intI_fn vl (ptAt_fn pts i1.val) ∧
         intI_fn vl (ptAt_fn pts i2.val) < intI_fn vl (ptAt_fn pts i3.val)))
    (vl : ℕ × ℕ) (hvl : vl ∈ smallDirs_fn s pts)
    (hSne : (Sdir_fn s pts vl).Nonempty) (hHne : (High_fn s pts vl).Nonempty)
    (hvp_nat : 1 ≤ vl.1) (hv_le : (vl.1 : ℝ) ≤ 24 * s) :
    let m := pts.length - 1
    let j_hi := (High_fn s pts vl).max' hHne
    let LowR := (Low_fn s pts vl).filter (fun i => j_hi < i)
    let spanR := (spanLong_fn s pts vl).filter (fun t => j_hi < t)
    (LowR.card : ℝ) ≤ ∑ t ∈ spanR, (eu_fn pts t : ℝ) / (48 * s) := by
  classical
  intro m j_hi LowR spanR
  set δ : ℝ := 1 / (100 * s)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hvp : (0 : ℝ) < vl.1 := Nat.cast_pos.mpr hvp_nat
  have hgap_pos : δ < 1 / (vl.1 : ℝ) := by
    dsimp [δ]; exact one_div_lt_one_div_of_lt hvp (by linarith only [hv_le, hs_pos])
  have hj_hi_S : j_hi ∈ Sdir_fn s pts vl := (Finset.mem_filter.mp (Finset.max'_mem (High_fn s pts vl) hHne)).1
  have hj_hi_I : intI_fn vl (ptAt_fn pts j_hi.val) = Imax_fn' s pts vl :=
    (Finset.mem_filter.mp (Finset.max'_mem (High_fn s pts vl) hHne)).2
  have hlen : pts.length = m + 1 := by omega
  let Ks := LowR.image (fun i => intI_fn vl ((ptAt_fn pts) i.val))
  let Rk : ℕ → Finset (Fin m) := fun K => LowR.filter (fun i => intI_fn vl ((ptAt_fn pts) i.val) = K)
  have hmonoR : ∀ i1 i2 : Fin m, i1 ∈ LowR → i2 ∈ LowR → i1 < i2 →
      intI_fn vl ((ptAt_fn pts) i2.val) ≤ intI_fn vl ((ptAt_fn pts) i1.val) := by
    intro i1 i2 h1 h2 hlt
    by_contra hgt; push Not at hgt
    have h1S := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have h2S := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
    have h1I := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    exact hno_valley vl hvl j_hi i1 i2 hj_hi_S h1S h2S (Finset.mem_filter.mp h1).2 hlt
      ⟨by omega, hgt⟩
  let gapR : ℕ → Finset (Fin m) := fun K =>
    if hK : (Rk K).Nonempty then
      let aK := (Rk K).min' hK
      let prevS := ((Sdir_fn s pts) vl).filter (fun j => j < aK ∧ K < intI_fn vl ((ptAt_fn pts) j.val))
      if hP : prevS.Nonempty then
        spanR.filter (fun t => prevS.max' hP < t ∧ t < aK)
      else ∅
    else ∅
  have hgapR_disj : ∀ K1 ∈ Ks, ∀ K2 ∈ Ks, K1 ≠ K2 → Disjoint (gapR K1) (gapR K2) := by
    intro K1 h1 K2 h2 hne
    wlog hlt : K1 < K2 generalizing K1 K2
    · exact (this K2 h2 K1 h1 hne.symm (by omega)).symm
    rw [Finset.disjoint_left]; intro t ht1 ht2
    dsimp only [gapR] at ht1 ht2
    split_ifs at ht1 ht2 with hK1 hP1 hK2 hP2
    · have ⟨_, ht1_lo, _⟩ := Finset.mem_filter.mp ht1
      have ⟨_, _, ht2_hi⟩ := Finset.mem_filter.mp ht2
      have hb2_mem : (Rk K2).max' hK2 ∈ (Sdir_fn s pts) vl :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem (Rk K2) hK2)).1).1).1
      have hb2_K : intI_fn vl ((ptAt_fn pts) ((Rk K2).max' hK2).val) = K2 :=
        (Finset.mem_filter.mp (Finset.max'_mem (Rk K2) hK2)).2
      have hb2_lt_a1 : (Rk K2).max' hK2 < (Rk K1).min' hK1 := by
        by_contra hge; push Not at hge
        have hm := hmonoR _ _ (Finset.mem_filter.mp (Finset.min'_mem (Rk K1) hK1)).1
          (Finset.mem_filter.mp (Finset.max'_mem (Rk K2) hK2)).1
        have ha1_K := (Finset.mem_filter.mp (Finset.min'_mem (Rk K1) hK1)).2
        rcases lt_or_eq_of_le hge with hlt' | heq'
        · have := hm hlt'; omega
        · rw [heq'] at ha1_K; omega
      have hb2_le_prev : (Rk K2).max' hK2 ≤
          (((Sdir_fn s pts) vl).filter (fun j => j < (Rk K1).min' hK1 ∧ K1 < intI_fn vl ((ptAt_fn pts) j.val))).max' hP1 :=
        Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hb2_mem, hb2_lt_a1, by omega⟩)
      have ha2_le_b2 : (Rk K2).min' hK2 ≤ (Rk K2).max' hK2 :=
        Finset.min'_le _ _ (Finset.max'_mem (Rk K2) hK2)
      omega
    all_goals exact (Finset.notMem_empty _ (by assumption))
  have hgapR_le : ∀ K ∈ Ks, ((Rk K).card : ℝ) ≤ ∑ t ∈ gapR K, ((eu_fn pts) t : ℝ) / (48 * s) := by
    intro K hK_mem
    have hKne : (Rk K).Nonempty := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hK_mem
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    let aK := (Rk K).min' hKne
    let bK := (Rk K).max' hKne
    have haK_mem := Finset.mem_filter.mp (Finset.min'_mem (Rk K) hKne)
    have hbK_mem := Finset.mem_filter.mp (Finset.max'_mem (Rk K) hKne)
    have hjhi_lt_aK : j_hi < aK := (Finset.mem_filter.mp haK_mem.1).2
    have hK_lt_max : K < (Imax_fn' s pts) vl := by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp haK_mem.1).1).2
      rw [haK_mem.2] at this; exact this
    let prevS := ((Sdir_fn s pts) vl).filter (fun j => j < aK ∧ K < intI_fn vl ((ptAt_fn pts) j.val))
    have hPne : prevS.Nonempty := ⟨j_hi, Finset.mem_filter.mpr ⟨hj_hi_S, hjhi_lt_aK, by omega⟩⟩
    let pv := prevS.max' hPne
    have hpv_mem := Finset.mem_filter.mp (Finset.max'_mem prevS hPne)
    have hjhi_le_pv : j_hi ≤ pv := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hj_hi_S, hjhi_lt_aK, by omega⟩)
    have hgap_eq : gapR K = Finset.univ.filter (fun t : Fin m => pv < t ∧ t < aK) := by
      dsimp only [gapR]; rw [dif_pos hKne, dif_pos hPne]
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, spanR, spanLong_fn, dif_pos hSne]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro ⟨h1, h2⟩
        refine ⟨⟨⟨?_, lt_of_le_of_lt ((Finset.min'_le _ _ hj_hi_S).trans hjhi_le_pv) h1,
          lt_of_lt_of_le h2 (Finset.le_max' _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp haK_mem.1).1).1)⟩,
          lt_of_le_of_lt hjhi_le_pv h1⟩, h1, h2⟩
        simp only [Long_fn, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hst
        have haK_S := (Finset.mem_filter.mp (Finset.mem_filter.mp haK_mem.1).1).1
        have hdt := hdir_block vl pv t aK h1 h2
          (Finset.mem_filter.mp hpv_mem.1).2 (Finset.mem_filter.mp haK_S).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hpv_mem.1).1).2.1 hst
          (Finset.mem_filter.mp (Finset.mem_filter.mp haK_S).1).2.1
        have ht_S : t ∈ (Sdir_fn s pts) vl := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, by
          rw [hdt]; exact hv_le⟩, hdt⟩
        have hjhi_lt_t : j_hi < t := lt_of_le_of_lt hjhi_le_pv h1
        have ht_le_K : intI_fn vl ((ptAt_fn pts) t.val) ≤ K := by
          by_contra hgt; push Not at hgt
          have := Finset.le_max' prevS t (Finset.mem_filter.mpr ⟨ht_S, h2, hgt⟩)
          omega
        have ht_ge_K : K ≤ intI_fn vl ((ptAt_fn pts) t.val) := by
          by_contra hlt; push Not at hlt
          have hpv_I : K + 1 ≤ intI_fn vl ((ptAt_fn pts) pv.val) := hpv_mem.2.2
          have haK_I : intI_fn vl ((ptAt_fn pts) aK.val) = K := haK_mem.2
          exact hno_valley vl hvl pv t aK hpv_mem.1 ht_S haK_S h1 h2
            ⟨by omega, by omega⟩
        have ht_K : intI_fn vl ((ptAt_fn pts) t.val) = K := le_antisymm ht_le_K ht_ge_K
        have ht_Rk : t ∈ Rk K := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht_S, by omega⟩, hjhi_lt_t⟩, ht_K⟩
        have := Finset.min'_le (Rk K) t ht_Rk
        omega
    have hgap_span : ∑ t ∈ gapR K, ((eu_fn pts) t : ℝ) = (((ptAt_fn pts) aK.val).1 : ℝ) - ((ptAt_fn pts) (pv.val + 1)).1 := by
      rw [hgap_eq]
      have hsum_nat : ∀ r : ℕ, pv.val + 1 + r ≤ m →
          ∑ k ∈ Finset.Ico (pv.val + 1) (pv.val + 1 + r),
            ((((ptAt_fn pts) (k + 1)).1 : ℝ) - ((ptAt_fn pts) k).1) =
          (((ptAt_fn pts) (pv.val + 1 + r)).1 : ℝ) - ((ptAt_fn pts) (pv.val + 1)).1 := by
        intro r hr
        induction r with
        | zero => simp
        | succ r' ihr =>
          have hsp : Finset.Ico (pv.val + 1) (pv.val + 1 + (r' + 1)) =
              insert (pv.val + 1 + r') (Finset.Ico (pv.val + 1) (pv.val + 1 + r')) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp), ihr (by omega)]
          rw [show pv.val + 1 + (r' + 1) = pv.val + 1 + r' + 1 by omega]; ring
      have hpv_lt_aK : pv.val < aK.val := Fin.lt_def.mp hpv_mem.2.1
      have := hsum_nat (aK.val - (pv.val + 1)) (by omega)
      rw [show pv.val + 1 + (aK.val - (pv.val + 1)) = aK.val by omega] at this
      rw [← this]
      apply Finset.sum_bij (fun t _ => t.val)
      · intro t ht; have ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2; exact Finset.mem_Ico.mpr ⟨by omega, h2⟩
      · intro t1 _ t2 _ heq; exact Fin.ext heq
      · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by change pv.val < k; omega), Fin.lt_def.mpr hk.2⟩, rfl⟩
      · intro t _; dsimp [eu_fn]; exact Nat.cast_sub (hpt_c_lt t.val (t.val + 1) (by omega) (by omega)).le
    have hL_span : ((Rk K).card : ℝ) * vl.1 ≤ (((ptAt_fn pts) (bK.val + 1)).1 : ℝ) - ((ptAt_fn pts) aK.val).1 := by
      have hsum_rk : ∑ i ∈ Rk K, (eu_fn pts) i ≤ ((ptAt_fn pts) (bK.val + 1)).1 - ((ptAt_fn pts) aK.val).1 := by
        have hsub : Rk K ⊆ Finset.univ.filter (fun i : Fin m => aK ≤ i ∧ i ≤ bK) := fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
        calc ∑ i ∈ Rk K, (eu_fn pts) i
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => aK ≤ i ∧ i ≤ bK), (eu_fn pts) i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          _ = ((ptAt_fn pts) (bK.val + 1)).1 - ((ptAt_fn pts) aK.val).1 := by
              have hsum_nat : ∀ r : ℕ, aK.val + r ≤ m →
                  ∑ k ∈ Finset.Ico aK.val (aK.val + r), (((ptAt_fn pts) (k + 1)).1 - ((ptAt_fn pts) k).1) =
                    ((ptAt_fn pts) (aK.val + r)).1 - ((ptAt_fn pts) aK.val).1 := by
                intro r hr
                induction r with
                | zero => simp
                | succ r' ihr =>
                  have hsp : Finset.Ico aK.val (aK.val + (r' + 1)) =
                      insert (aK.val + r') (Finset.Ico aK.val (aK.val + r')) := by
                    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                  rw [hsp, Finset.sum_insert (by simp), ihr (by omega)]
                  have h1 : ((ptAt_fn pts) aK.val).1 ≤ ((ptAt_fn pts) (aK.val + r')).1 := by
                    rcases Nat.eq_zero_or_pos r' with h0 | hpos
                    · rw [h0, Nat.add_zero]
                    · exact (hpt_c_lt aK.val (aK.val + r') (by omega) (by omega)).le
                  have h2 := hpt_c_lt (aK.val + r') (aK.val + r' + 1) (by omega) (by omega)
                  rw [show aK.val + (r' + 1) = aK.val + r' + 1 by omega]; omega
              have hle : aK.val ≤ bK.val := Finset.min'_le _ _ (Finset.max'_mem (Rk K) hKne)
              have := hsum_nat (bK.val + 1 - aK.val) (by omega)
              rw [show aK.val + (bK.val + 1 - aK.val) = bK.val + 1 by omega] at this
              rw [← this]
              apply Finset.sum_bij (fun i _ => i.val)
              · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2; exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
              · intro i1 _ i2 _ heq; exact Fin.ext heq
              · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_of_le_val hk.1, Fin.mk_le_of_le_val (by omega)⟩, rfl⟩
              · intro _ _; rfl
      have hcard_eu : (Rk K).card * vl.1 ≤ ∑ i ∈ Rk K, (eu_fn pts) i := by
        calc (Rk K).card * vl.1 = ∑ _i ∈ Rk K, vl.1 := by simp
          _ ≤ ∑ i ∈ Rk K, (eu_fn pts) i := Finset.sum_le_sum fun i hi => by
              have hdi := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1).1).2
              have hle := (hdir_prop i).2.2.2.1; rw [hdi] at hle; exact hle
      have ha_le_b1 : ((ptAt_fn pts) aK.val).1 ≤ ((ptAt_fn pts) (bK.val + 1)).1 :=
        (hpt_c_lt aK.val (bK.val + 1) (by
          have : aK.val ≤ bK.val := Finset.min'_le _ _ (Finset.max'_mem (Rk K) hKne); omega) (by omega)).le
      have : ((Rk K).card * vl.1 : ℝ) ≤ (((ptAt_fn pts) (bK.val + 1)).1 - ((ptAt_fn pts) aK.val).1 : ℕ) := by
        exact_mod_cast hcard_eu.trans hsum_rk
      rw [Nat.cast_sub ha_le_b1] at this; exact this
    have hG_lb : 76 * ((Rk K).card : ℝ) * s ≤ (((ptAt_fn pts) aK.val).1 : ℝ) - ((ptAt_fn pts) (pv.val + 1)).1 := by
      have hpv_lt_aK : pv.val < aK.val := Fin.lt_def.mp hpv_mem.2.1
      have hIp : K + 1 ≤ intI_fn vl ((ptAt_fn pts) (pv.val + 1)) := by
        have hpv_d := (Finset.mem_filter.mp hpv_mem.1).2
        rw [← hpv_d, ← hintI_edge pv, hpv_d]; exact hpv_mem.2.2
      have hIa : intI_fn vl ((ptAt_fn pts) aK.val) = K := haK_mem.2
      have hIb : intI_fn vl ((ptAt_fn pts) (bK.val + 1)) = K := by
        have hbK_d := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hbK_mem.1).1).1).2
        rw [← hbK_d, ← hintI_edge bK, hbK_d]; exact hbK_mem.2
      have hne_pa : pv.val + 1 ≠ aK.val := fun heq => by rw [heq] at hIp; omega
      have hc12 := hpt_c_lt (pv.val + 1) aK.val (by omega) (by omega)
      have hc23 := hpt_c_lt aK.val (bK.val + 1) (by
        have : aK.val ≤ bK.val := Finset.min'_le _ _ (Finset.max'_mem (Rk K) hKne); omega) (by omega)
      have hbb := hpt_bounds ((ptAt_fn pts) (bK.val + 1)) (by simp only [ptAt_fn, dif_pos (by omega : bK.val + 1 < pts.length)]; exact List.get_mem _ _)
      have hsec := hψ_secant vl ((ptAt_fn pts) (pv.val + 1)).1 ((ptAt_fn pts) aK.val).1 ((ptAt_fn pts) (bK.val + 1)).1
        (Nat.cast_nonneg _) (by exact_mod_cast hc12) (by exact_mod_cast hc23) hbb
      have hψp := hψ_bounds vl hvp_nat (pv.val + 1) (by omega)
      have hψa := hψ_bounds vl hvp_nat aK.val (by omega)
      have hψb := hψ_bounds vl hvp_nat (bK.val + 1) (by omega)
      have hfall_L : -δ ≤ (ψ_fn p C) vl ((ptAt_fn pts) (bK.val + 1)).1 - (ψ_fn p C) vl ((ptAt_fn pts) aK.val).1 := by
        rw [hIa] at hψa; rw [hIb] at hψb; linarith only [hψa.1, hψb.2]
      have hfall_G : (ψ_fn p C) vl ((ptAt_fn pts) aK.val).1 - (ψ_fn p C) vl ((ptAt_fn pts) (pv.val + 1)).1 ≤ δ - 1 / (vl.1 : ℝ) := by
        rw [hIa] at hψa
        have hdiv : (K : ℝ) / vl.1 + 1 / vl.1 ≤ (intI_fn vl ((ptAt_fn pts) (pv.val + 1)) : ℝ) / vl.1 := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hIp) hvp.le
        linarith only [hψa.1, hψp.2, hdiv]
      set Lsp := (((ptAt_fn pts) (bK.val + 1)).1 : ℝ) - ((ptAt_fn pts) aK.val).1
      set Gsp := (((ptAt_fn pts) aK.val).1 : ℝ) - ((ptAt_fn pts) (pv.val + 1)).1
      have hLpos : 0 < Lsp := by linarith only [show (((ptAt_fn pts) aK.val).1 : ℝ) < ((ptAt_fn pts) (bK.val + 1)).1 by exact_mod_cast hc23]
      have hGpos : 0 < Gsp := by linarith only [show (((ptAt_fn pts) (pv.val + 1)).1 : ℝ) < ((ptAt_fn pts) aK.val).1 by exact_mod_cast hc12]
      have h1 : -δ / Lsp ≤ (δ - 1 / (vl.1 : ℝ)) / Gsp :=
        (div_le_div_of_nonneg_right hfall_L hLpos.le).trans (hsec.trans (div_le_div_of_nonneg_right hfall_G hGpos.le))
      rw [div_le_div_iff₀ hLpos hGpos] at h1
      have h2 : (1 / (vl.1 : ℝ) - δ) * (((Rk K).card : ℝ) * vl.1) ≤ δ * Gsp := by
        have h1' : (1 / (vl.1 : ℝ) - δ) * Lsp ≤ δ * Gsp := by linarith only [h1]
        exact (mul_le_mul_of_nonneg_left hL_span (by linarith only [hgap_pos])).trans h1'
      have h3 : ((Rk K).card : ℝ) * (1 - δ * vl.1) ≤ δ * Gsp := by
        have hv_ne : (vl.1 : ℝ) ≠ 0 := hvp.ne'
        have heq3 : (1 / (vl.1 : ℝ) - δ) * (((Rk K).card : ℝ) * vl.1) = ((Rk K).card : ℝ) * (1 - δ * vl.1) := by
          rw [sub_mul, show (1 / (vl.1 : ℝ)) * (((Rk K).card : ℝ) * vl.1) = ((Rk K).card : ℝ) * ((1 / vl.1) * vl.1) by ring,
            one_div_mul_cancel hv_ne]; ring
        linarith only [h2, heq3]
      have h4 : (76 : ℝ) / 100 ≤ 1 - δ * vl.1 := by
        have hmul := mul_le_mul_of_nonneg_left hv_le hδ_pos.le
        have h24 : δ * (24 * s) = 24 / 100 := by dsimp [δ]; field_simp
        linarith only [hmul, h24]
      have h5 : (76 : ℝ) / 100 * ((Rk K).card : ℝ) ≤ δ * Gsp :=
        (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)).trans (by linarith only [h3])
      have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 100 * s by positivity)
      have hδs : δ * Gsp * (100 * s) = Gsp := by dsimp [δ]; field_simp
      linarith only [h6, hδs]
    calc ((Rk K).card : ℝ)
        ≤ (76 * ((Rk K).card : ℝ) * s) / (48 * s) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : 48 * ((Rk K).card : ℝ) * s ≤ 76 * ((Rk K).card : ℝ) * s := by
            have := mul_le_mul_of_nonneg_right (by norm_num : (48 : ℝ) ≤ 76)
              (mul_nonneg (Nat.cast_nonneg (Rk K).card) hs_pos.le)
            linarith only [this]
          linarith only [h1]
      _ ≤ ((((ptAt_fn pts) aK.val).1 : ℝ) - ((ptAt_fn pts) (pv.val + 1)).1) / (48 * s) :=
          div_le_div_of_nonneg_right hG_lb (by positivity)
      _ = (∑ t ∈ gapR K, ((eu_fn pts) t : ℝ)) / (48 * s) := by rw [hgap_span]
      _ = ∑ t ∈ gapR K, ((eu_fn pts) t : ℝ) / (48 * s) := Finset.sum_div _ _ _
  have hgapR_sub : ∀ K ∈ Ks, gapR K ⊆ spanR := by
    intro K _ t ht; dsimp only [gapR] at ht
    split_ifs at ht with hK hP
    · exact (Finset.mem_filter.mp ht).1
    all_goals exact False.elim (Finset.notMem_empty _ ht)
  have hLowR_card : LowR.card = ∑ K ∈ Ks, (Rk K).card := by
    have : LowR = Ks.biUnion Rk := by
      ext i; simp only [Finset.mem_biUnion, Ks, Rk, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hi; exact ⟨_, ⟨i, hi, rfl⟩, hi, rfl⟩
      · rintro ⟨_, _, hi, _⟩; exact hi
    conv_lhs => rw [this]
    rw [Finset.card_biUnion]
    intro K1 _ K2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc (LowR.card : ℝ) = ∑ K ∈ Ks, ((Rk K).card : ℝ) := by rw [hLowR_card]; push_cast; rfl
    _ ≤ ∑ K ∈ Ks, ∑ t ∈ gapR K, ((eu_fn pts) t : ℝ) / (48 * s) := Finset.sum_le_sum hgapR_le
    _ = ∑ t ∈ Ks.biUnion gapR, ((eu_fn pts) t : ℝ) / (48 * s) := (Finset.sum_biUnion hgapR_disj).symm
    _ ≤ ∑ t ∈ spanR, ((eu_fn pts) t : ℝ) / (48 * s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hgapR_sub) (fun _ _ _ => by positivity)


set_option maxHeartbeats 600000 in
/-- Curvature bound on collinear highest-line edges of a single small direction `vl`. -/
private lemma pair_curv_bound {p e : ℕ} (hp : 21 ≤ p) (he : 16 ≤ e)
    {s : ℝ} (hs3 : s ^ 3 = (e : ℝ) / (p : ℝ)) (hs_ge : 4 ≤ s)
    (a b : ℕ) {pts : List (ℕ × ℕ)} (hpts_ne : pts.length ≥ 1)
    (hpts_mem : ∀ pt ∈ pts, b ≤ pt.1 ∧ pt.1 ≤ pt.2 ∧ pt.2 < e ∧
      (e : ℝ) ^ p ≤ (a : ℝ) ^ p + (b : ℝ) ^ p + (pt.1 : ℝ) ^ p + (pt.2 : ℝ) ^ p ∧
      (a : ℝ) ^ p + (b : ℝ) ^ p + (pt.1 : ℝ) ^ p + (pt.2 : ℝ) ^ p ≤
        (e : ℝ) ^ p + (e : ℝ) ^ p / (400 * s ^ 4))
    (hpts_d_anti : ∀ i j : Fin pts.length, i < j → (pts.get j).2 < (pts.get i).2)
    (hpt_c_lt : ∀ i j : ℕ, i < j → j < pts.length → (ptAt_fn pts i).1 < (ptAt_fn pts j).1)
    (hpt_bounds : ∀ pt ∈ pts,
      (pt.1 : ℝ) ≤ (((1 - ((a : ℝ) ^ p + (b : ℝ) ^ p) / (e : ℝ) ^ p) * (e : ℝ) ^ p + (e : ℝ) ^ p / (400 * s ^ 4)) / 2) ^ ((1 : ℝ) / p) ∧
      Dfn p ((((1 - ((a : ℝ) ^ p + (b : ℝ) ^ p) / (e : ℝ) ^ p) * (e : ℝ) ^ p + (e : ℝ) ^ p / (400 * s ^ 4)) / 2) ^ ((1 : ℝ) / p)) (pt.1 : ℝ) - 1 / (100 * s) ≤ (pt.2 : ℝ) ∧
      (pt.2 : ℝ) ≤ Dfn p ((((1 - ((a : ℝ) ^ p + (b : ℝ) ^ p) / (e : ℝ) ^ p) * (e : ℝ) ^ p + (e : ℝ) ^ p / (400 * s ^ 4)) / 2) ^ ((1 : ℝ) / p)) (pt.1 : ℝ) ∧
      (e : ℝ) ^ p / 4 ≤ (pt.2 : ℝ) ^ p ∧
      (1 - ((a : ℝ) ^ p + (b : ℝ) ^ p) / (e : ℝ) ^ p) * (e : ℝ) ^ p / 2 ≤ (pt.2 : ℝ) ^ p ∧
      (1 / (3 * (s ^ 3 + 1))) * (e : ℝ) ^ p ≤ (pt.1 : ℝ) ^ p ∧
      (1 / (3 * (s ^ 3 + 1))) * ((((1 - ((a : ℝ) ^ p + (b : ℝ) ^ p) / (e : ℝ) ^ p) * (e : ℝ) ^ p + (e : ℝ) ^ p / (400 * s ^ 4)) / 2) ^ ((1 : ℝ) / p)) ^ p ≤ (pt.1 : ℝ) ^ p ∧
      1 ≤ pt.1)
    (hdir_prop : ∀ i : Fin (pts.length - 1),
      1 ≤ (dir_fn pts i).2 ∧ (dir_fn pts i).2 ≤ (dir_fn pts i).1 ∧
      Nat.Coprime (dir_fn pts i).1 (dir_fn pts i).2 ∧
      (dir_fn pts i).1 ≤ eu_fn pts i ∧ (dir_fn pts i).2 ≤ ew_fn pts i ∧
      eu_fn pts i = egcd_fn pts i * (dir_fn pts i).1 ∧
      ew_fn pts i = egcd_fn pts i * (dir_fn pts i).2)
    (hintI_edge : ∀ i : Fin (pts.length - 1),
      intI_fn (dir_fn pts i) (ptAt_fn pts i.val) = intI_fn (dir_fn pts i) (ptAt_fn pts (i.val + 1)))
    (hT_49 : (49 : ℝ) / 100 ≤ 1 - ((a : ℝ) ^ p + (b : ℝ) ^ p) / (e : ℝ) ^ p)
    (vl : ℕ × ℕ) (hvl : vl ∈ smallDirs_fn s pts) (hcard2 : 2 ≤ (High_fn s pts vl).card) :
    ((vl.1 : ℝ) * vl.2) * (((High_fn s pts vl).card : ℝ) ^ 2) ≤
      (85 : ℝ) / 1000 * s ^ 2 / (1 - ((a : ℝ) ^ p + (b : ℝ) ^ p) / (e : ℝ) ^ p) := by
  classical
  let E : ℝ := (e : ℝ)
  let Δ : ℝ := E ^ p / (400 * s ^ 4)
  let T : ℝ := 1 - ((a : ℝ) ^ p + (b : ℝ) ^ p) / E ^ p
  let C : ℝ := ((T * E ^ p + Δ) / 2) ^ ((1 : ℝ) / p)
  set δ : ℝ := 1 / (100 * s)
  set m : ℕ := pts.length - 1
  have hlen : pts.length = m + 1 := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_r : (21 : ℝ) ≤ p := by exact_mod_cast hp
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := by linarith only [hs_ge]
  have hE_eq : E = p * s ^ 3 := by dsimp [E]; rw [hs3]; field_simp
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 400 := by dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hs_ge])
  have hT_pos : 0 < T := by linarith only [hT_49]
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set n := ((High_fn s pts) vl).card
  have hHne : ((High_fn s pts) vl).Nonempty := Finset.card_pos.mp (by omega)
  let sortedH := ((High_fn s pts) vl).sort (· ≤ ·)
  have hlenH : sortedH.length = n := Finset.length_sort _
  have hsorted_strict : ∀ r1 r2 : ℕ, (h12 : r1 < r2) → (h2 : r2 < n) →
      sortedH.get ⟨r1, by rw [hlenH]; omega⟩ < sortedH.get ⟨r2, by rw [hlenH]; omega⟩ := by
    intro r1 r2 hlt h2
    have hpw := ((High_fn s pts) vl).pairwise_sort (· ≤ ·)
    have hle := List.pairwise_iff_get.mp hpw ⟨r1, by rw [hlenH]; omega⟩ ⟨r2, by rw [hlenH]; omega⟩ hlt
    have hnd := ((High_fn s pts) vl).sort_nodup (· ≤ ·)
    have hne : sortedH.get ⟨r1, by rw [hlenH]; omega⟩ ≠ sortedH.get ⟨r2, by rw [hlenH]; omega⟩ := fun heq =>
      by have := (List.nodup_iff_injective_get.mp hnd) heq; simp at this; omega
    exact lt_of_le_of_ne hle hne
  have hget_H : ∀ r : ℕ, (hr : r < n) → sortedH.get ⟨r, by rw [hlenH]; omega⟩ ∈ (High_fn s pts) vl := fun r hr =>
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
  have hI_eq : ∀ r : ℕ, (hr : r < n) → intI_fn vl ((ptAt_fn pts) (sortedH.get ⟨r, by rw [hlenH]; omega⟩).val) = (Imax_fn' s pts) vl :=
    fun r hr => (Finset.mem_filter.mp (hget_H r hr)).2
  have hI_end_eq : ∀ r : ℕ, (hr : r < n) →
      intI_fn vl ((ptAt_fn pts) ((sortedH.get ⟨r, by rw [hlenH]; omega⟩).val + 1)) = (Imax_fn' s pts) vl := by
    intro r hr
    have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp (hget_H r hr)).1).2
    have he := hintI_edge (sortedH.get ⟨r, by rw [hlenH]; omega⟩)
    rw [hd] at he
    exact he.symm.trans (hI_eq r hr)
  -- Middle index k = n / 2
  set k : ℕ := n / 2
  let i0 := sortedH.get ⟨0, by rw [hlenH]; omega⟩
  let ik := sortedH.get ⟨k, by rw [hlenH]; omega⟩
  let in_ := sortedH.get ⟨n - 1, by rw [hlenH]; omega⟩
  have hik_le_in : ik.val ≤ in_.val := by
    by_cases hkn : k = n - 1
    · simp only [ik, in_, hkn, le_refl]
    · exact (Fin.lt_def.mp (hsorted_strict k (n - 1) (by omega) (by omega))).le
  have hv_nat : 1 ≤ vl.1 := by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvl; have := hdir_prop i; omega
  have hl_nat : 1 ≤ vl.2 := by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvl; have := hdir_prop i; omega
  have hcop : Nat.Coprime vl.1 vl.2 := by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvl; exact (hdir_prop i).2.2.1
  -- Points (cL, dL) = (ptAt_fn pts) i0, (cM, dM) = (ptAt_fn pts) ik, (cR, dR) = (ptAt_fn pts) (in_ + 1) are all collinear!
  let cL := ((ptAt_fn pts) i0.val).1; let dL := ((ptAt_fn pts) i0.val).2
  let cM := ((ptAt_fn pts) ik.val).1; let dM := ((ptAt_fn pts) ik.val).2
  let cR := ((ptAt_fn pts) (in_.val + 1)).1; let dR := ((ptAt_fn pts) (in_.val + 1)).2
  have hlinL : dL * vl.1 + cL * vl.2 = (Imax_fn' s pts) vl := hI_eq 0 (by omega)
  have hlinM : dM * vl.1 + cM * vl.2 = (Imax_fn' s pts) vl := hI_eq k (by omega)
  have hlinR : dR * vl.1 + cR * vl.2 = (Imax_fn' s pts) vl := hI_end_eq (n - 1) (by omega)
  have hcLM : cL < cM := hpt_c_lt i0.val ik.val (Fin.lt_def.mp (hsorted_strict 0 k (by omega) (by omega))) (by omega)
  have hcMR : cM < cR := hpt_c_lt ik.val (in_.val + 1) (by omega) (by omega)
  -- Step sizes A = (cM - cL)/v ≥ k, B = (cR - cM)/v ≥ n - k
  have hdvd_A : vl.1 ∣ (cM - cL) := by
    have h1 : (cM - cL) * vl.2 = (dL - dM) * vl.1 := by
      have hdLM : dM ≤ dL := by
        have := hpts_d_anti ⟨i0.val, by omega⟩ ⟨ik.val, by omega⟩
          (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (hsorted_strict 0 k (by omega) (by omega))))
        simp only [dL, dM, ptAt_fn, dif_pos (by omega : i0.val < pts.length), dif_pos (by omega : ik.val < pts.length)]
        omega
      zify [hcLM.le, hdLM] at hlinL hlinM ⊢; linarith only [hlinL, hlinM]
    exact hcop.dvd_of_dvd_mul_right ⟨dL - dM, by linarith only [h1]⟩
  have hdvd_B : vl.1 ∣ (cR - cM) := by
    have h1 : (cR - cM) * vl.2 = (dM - dR) * vl.1 := by
      have hdMR : dR ≤ dM := by
        have := hpts_d_anti ⟨ik.val, by omega⟩ ⟨in_.val + 1, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        simp only [dM, dR, ptAt_fn, dif_pos (by omega : ik.val < pts.length), dif_pos (by omega : in_.val + 1 < pts.length)]
        omega
      zify [hcMR.le, hdMR] at hlinM hlinR ⊢; linarith only [hlinM, hlinR]
    exact hcop.dvd_of_dvd_mul_right ⟨dM - dR, by linarith only [h1]⟩
  set A : ℕ := (cM - cL) / vl.1
  set B_step : ℕ := (cR - cM) / vl.1
  have hcL_eq : cM = cL + A * vl.1 := by
    have h1 := (Nat.mul_div_cancel' hdvd_A).symm
    rw [mul_comm] at h1
    dsimp [A]; omega
  have hcR_eq : cR = cM + B_step * vl.1 := by
    have h1 := (Nat.mul_div_cancel' hdvd_B).symm
    rw [mul_comm] at h1
    dsimp [B_step]; omega
  have hdL_eq : dL = dM + A * vl.2 := by
    have hdLM : dM ≤ dL := by
      have := hpts_d_anti ⟨i0.val, by omega⟩ ⟨ik.val, by omega⟩
        (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (hsorted_strict 0 k (by omega) (by omega))))
      simp only [dL, dM, ptAt_fn, dif_pos (by omega : i0.val < pts.length), dif_pos (by omega : ik.val < pts.length)]
      omega
    have : (dL - dM) * vl.1 = (A * vl.2) * vl.1 := by
      zify [hdLM] at hlinL hlinM hcL_eq ⊢; nlinarith only [hlinL, hlinM, hcL_eq]
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < vl.1) this; omega
  have hdR_eq : dM = dR + B_step * vl.2 := by
    have hdMR : dR ≤ dM := by
      have := hpts_d_anti ⟨ik.val, by omega⟩ ⟨in_.val + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega))
      simp only [dM, dR, ptAt_fn, dif_pos (by omega : ik.val < pts.length), dif_pos (by omega : in_.val + 1 < pts.length)]
      omega
    have : (dM - dR) * vl.1 = (B_step * vl.2) * vl.1 := by
      zify [hdMR] at hlinM hlinR hcR_eq ⊢; nlinarith only [hlinM, hlinR, hcR_eq]
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < vl.1) this; omega
  -- Lower bounds A ≥ k, B_step ≥ n - k by summing edge lengths
  have hsum_step : ∀ lo hi : ℕ, (hlo : lo ≤ hi) → (hhi : hi < n) →
      (hi - lo) * vl.1 ≤ ((ptAt_fn pts) (sortedH.get ⟨hi, by rw [hlenH]; omega⟩).val).1 -
        ((ptAt_fn pts) (sortedH.get ⟨lo, by rw [hlenH]; omega⟩).val).1 := by
    intro lo hi hlo hhi
    induction hi, hlo using Nat.le_induction with
    | base => simp
    | succ r hlr ih =>
      have ih' := ih (by omega)
      let ir := sortedH.get ⟨r, by rw [hlenH]; omega⟩
      let ir1 := sortedH.get ⟨r + 1, by rw [hlenH]; omega⟩
      have hlt := hsorted_strict r (r + 1) (Nat.lt_succ_self r) (by omega)
      have hlt_val : ir.val < ir1.val := Fin.lt_def.mp hlt
      have hd_ir := (Finset.mem_filter.mp (Finset.mem_filter.mp (hget_H r (by omega))).1).2
      have hstep_u : vl.1 ≤ ((ptAt_fn pts) (ir.val + 1)).1 - ((ptAt_fn pts) ir.val).1 := by
        have := (hdir_prop ir).2.2.2.1; rw [hd_ir] at this; exact this
      have hmid_le : ((ptAt_fn pts) (ir.val + 1)).1 ≤ ((ptAt_fn pts) ir1.val).1 := by
        by_cases heq : ir.val + 1 = ir1.val
        · rw [heq]
        · exact (hpt_c_lt (ir.val + 1) ir1.val (by omega) (by omega)).le
      by_cases h : lo = r
      · subst h; simp only [Nat.add_sub_cancel_left, one_mul]
        have := hpt_c_lt ir.val (ir.val + 1) (by omega) (by omega)
        dsimp only [ir, ir1] at hstep_u hmid_le this; omega
      · have h1_le := (hpt_c_lt (sortedH.get ⟨lo, by rw [hlenH]; omega⟩).val ir.val
          (Fin.lt_def.mp (hsorted_strict lo r (by omega) (by omega))) (by omega)).le
        have hclt := hpt_c_lt ir.val (ir.val + 1) (by omega) (by omega)
        have : (r + 1 - lo) * vl.1 = (r - lo) * vl.1 + vl.1 := by
          rw [show r + 1 - lo = (r - lo) + 1 by omega]; ring
        dsimp only [ir, ir1] at hstep_u hmid_le h1_le hclt; omega
  have hA_ge : k ≤ A := by
    have hs := hsum_step 0 k (by omega) (by omega)
    simp only [Nat.sub_zero] at hs
    rw [show ((ptAt_fn pts) (sortedH.get ⟨k, by rw [hlenH]; omega⟩).val).1 - ((ptAt_fn pts) (sortedH.get ⟨0, by rw [hlenH]; omega⟩).val).1 =
        cM - cL from rfl, hcL_eq, Nat.add_sub_cancel_left] at hs
    exact Nat.le_of_mul_le_mul_right hs (by omega)
  have hB_ge : n - k ≤ B_step := by
    have hs := hsum_step k (n - 1) (by omega) (by omega)
    let il := sortedH.get ⟨n - 1, by rw [hlenH]; omega⟩
    change (n - 1 - k) * vl.1 ≤ ((ptAt_fn pts) il.val).1 - cM at hs
    have hd_il := (Finset.mem_filter.mp (Finset.mem_filter.mp (hget_H (n - 1) (by omega))).1).2
    have hlast : vl.1 ≤ cR - ((ptAt_fn pts) il.val).1 := by
      have := (hdir_prop il).2.2.2.1; rw [hd_il] at this; exact this
    have hmid : ((ptAt_fn pts) il.val).1 ≤ cR := (hpt_c_lt il.val (il.val + 1) (by omega) (by omega)).le
    have hlo_mid : cM ≤ ((ptAt_fn pts) il.val).1 := by
      by_cases h : k = n - 1
      · simp only [cM, ik, il, h, le_refl]
      · exact (hpt_c_lt ik.val il.val (Fin.lt_def.mp (hsorted_strict k (n - 1) (by omega) (by omega))) (by omega)).le
    have htot : (n - k) * vl.1 ≤ cR - cM := by
      have hrew : (n - k) * vl.1 = (n - 1 - k) * vl.1 + vl.1 := by
        rw [show n - k = (n - 1 - k) + 1 by omega]; ring
      omega
    rw [hcR_eq, Nat.add_sub_cancel_left] at htot
    exact Nat.le_of_mul_le_mul_right htot (by omega)
  -- Weight bound A * B_step^2 / (A + B_step) ≥ n^2 / 8
  have hk_rpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hA_rpos : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have hB_rpos : (0 : ℝ) < B_step := by exact_mod_cast (by omega : 0 < B_step)
  have hAB_wt : (n : ℝ) ^ 2 / 8 ≤ (A : ℝ) * (B_step : ℝ) ^ 2 / ((A : ℝ) + B_step) := by
    have hmono_A : (k : ℝ) * (B_step : ℝ) ^ 2 / ((k : ℝ) + B_step) ≤
        (A : ℝ) * (B_step : ℝ) ^ 2 / ((A : ℝ) + B_step) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hkA : (k : ℝ) ≤ A := by exact_mod_cast hA_ge
      have hdiff : (A : ℝ) * (B_step : ℝ) ^ 2 * ((k : ℝ) + B_step) -
          (k : ℝ) * (B_step : ℝ) ^ 2 * ((A : ℝ) + B_step) =
          ((A : ℝ) - k) * (B_step : ℝ) ^ 3 := by ring
      have hnn : 0 ≤ ((A : ℝ) - k) * (B_step : ℝ) ^ 3 :=
        mul_nonneg (sub_nonneg.mpr hkA) (pow_nonneg hB_rpos.le 3)
      linarith only [hdiff, hnn]
    have hmono_B : (k : ℝ) * ((n - k : ℕ) : ℝ) ^ 2 / ((k : ℝ) + (n - k : ℕ)) ≤
        (k : ℝ) * (B_step : ℝ) ^ 2 / ((k : ℝ) + B_step) := by
      have hd1 : 0 < (k : ℝ) + ((n - k : ℕ) : ℝ) := by linarith only [hk_rpos, Nat.cast_nonneg (α := ℝ) (n - k)]
      rw [div_le_div_iff₀ hd1 (by positivity)]
      have h1 : ((n - k : ℕ) : ℝ) ≤ B_step := by exact_mod_cast hB_ge
      have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (n - k : ℕ) := Nat.cast_nonneg _
      have hdiff : (k : ℝ) * (B_step : ℝ) ^ 2 * ((k : ℝ) + ((n - k : ℕ) : ℝ)) -
          (k : ℝ) * ((n - k : ℕ) : ℝ) ^ 2 * ((k : ℝ) + B_step) =
          (k : ℝ) * ((B_step : ℝ) - ((n - k : ℕ) : ℝ)) *
            ((k : ℝ) * ((B_step : ℝ) + ((n - k : ℕ) : ℝ)) + (B_step : ℝ) * ((n - k : ℕ) : ℝ)) := by ring
      have hnn : 0 ≤ (k : ℝ) * ((B_step : ℝ) - ((n - k : ℕ) : ℝ)) *
          ((k : ℝ) * ((B_step : ℝ) + ((n - k : ℕ) : ℝ)) + (B_step : ℝ) * ((n - k : ℕ) : ℝ)) :=
        mul_nonneg (mul_nonneg h2 (sub_nonneg.mpr h1))
          (add_nonneg (mul_nonneg h2 (add_nonneg hB_rpos.le h3)) (mul_nonneg hB_rpos.le h3))
      linarith only [hdiff, hnn]
    have hbase : (n : ℝ) ^ 2 / 8 ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) ^ 2 / ((k : ℝ) + (n - k : ℕ)) := by
      have hkn : (k : ℝ) + ((n - k : ℕ) : ℝ) = n := by exact_mod_cast Nat.add_sub_cancel' (by omega : k ≤ n)
      rw [hkn, div_le_div_iff₀ (by norm_num) (by exact_mod_cast (by omega : 0 < n))]
      have h1 : (n : ℝ) = 2 * (k : ℝ) ∨ (n : ℝ) = 2 * (k : ℝ) + 1 := by
        have : n = 2 * k ∨ n = 2 * k + 1 := by omega
        rcases this with hn | hn
        · left; exact_mod_cast hn
        · right; exact_mod_cast hn
      have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub (by omega : k ≤ n)
      rw [hsub]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rcases h1 with heq | heq
      · rw [heq]
        have : (k : ℝ) * (2 * (k : ℝ) - (k : ℝ)) ^ 2 * 8 - (2 * (k : ℝ)) ^ 2 * (2 * (k : ℝ)) = 0 := by ring
        linarith only [this]
      · rw [heq]
        have hpoly : (k : ℝ) * (2 * (k : ℝ) + 1 - (k : ℝ)) ^ 2 * 8 - (2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) =
            4 * ((k : ℝ) - 1) ^ 2 + 10 * ((k : ℝ) - 1) + 5 := by ring
        have hnn : 0 ≤ 4 * ((k : ℝ) - 1) ^ 2 + 10 * ((k : ℝ) - 1) + 5 := by
          have : 0 ≤ (k : ℝ) - 1 := by linarith only [hk1]
          positivity
        linarith only [hpoly, hnn]
    exact hbase.trans (hmono_B.trans hmono_A)
  -- Left-chord and weighted-average convexity bounds
  have hmL := hpts_mem ((ptAt_fn pts) i0.val) (by simp only [ptAt_fn, dif_pos (by omega : i0.val < pts.length)]; exact List.get_mem _ _)
  have hmM := hpts_mem ((ptAt_fn pts) ik.val) (by simp only [ptAt_fn, dif_pos (by omega : ik.val < pts.length)]; exact List.get_mem _ _)
  have hmR := hpts_mem ((ptAt_fn pts) (in_.val + 1)) (by simp only [ptAt_fn, dif_pos (by omega : in_.val + 1 < pts.length)]; exact List.get_mem _ _)
  have hbM := hpt_bounds ((ptAt_fn pts) ik.val) (by simp only [ptAt_fn, dif_pos (by omega : ik.val < pts.length)]; exact List.get_mem _ _)
  have hfL_hi : (cL : ℝ) ^ p + (dL : ℝ) ^ p ≤ (cM : ℝ) ^ p + (dM : ℝ) ^ p + Δ := by
    linarith only [hmL.2.2.2.2, hmM.2.2.2.1]
  have hfR_hi : (cR : ℝ) ^ p + (dR : ℝ) ^ p ≤ (cM : ℝ) ^ p + (dM : ℝ) ^ p + Δ := by
    linarith only [hmR.2.2.2.2, hmM.2.2.2.1]
  have hcM_ge1 : (1 : ℝ) ≤ cM := by exact_mod_cast hbM.2.2.2.2.2.2.2
  have hleft_chord : (p : ℝ) * (dM : ℝ) ^ (p - 1) * (vl.2 : ℝ) * (1 - δ) ≤
      (p : ℝ) * (cM : ℝ) ^ (p - 1) * (vl.1 : ℝ) := by
    have h1 : (p : ℝ) * (dM : ℝ) ^ (p - 1) * ((A : ℝ) * vl.2) ≤ (dL : ℝ) ^ p - (dM : ℝ) ^ p := by
      have hd_le : (dM : ℝ) ≤ (dL : ℝ) := by rw [hdL_eq]; push_cast; linarith only [show 0 ≤ (A : ℝ) * vl.2 by positivity]
      have := (pow_sub_pow_bounds (by positivity : (0 : ℝ) ≤ dM) hd_le (by omega : 1 ≤ p)).1
      rw [show (dL : ℝ) - dM = (A : ℝ) * vl.2 by rw [hdL_eq]; push_cast; ring] at this
      exact this
    have h2 : (cM : ℝ) ^ p - (cL : ℝ) ^ p ≤ (p : ℝ) * (cM : ℝ) ^ (p - 1) * ((A : ℝ) * vl.1) := by
      have hc_le : (cL : ℝ) ≤ (cM : ℝ) := by rw [hcL_eq]; push_cast; linarith only [show 0 ≤ (A : ℝ) * vl.1 by positivity]
      have := (pow_sub_pow_bounds (by positivity : (0 : ℝ) ≤ cL) hc_le (by omega : 1 ≤ p)).2
      rw [show (cM : ℝ) - cL = (A : ℝ) * vl.1 by rw [hcL_eq]; push_cast; ring] at this
      exact this
    have h3 : (p : ℝ) * (dM : ℝ) ^ (p - 1) * ((A : ℝ) * vl.2) - Δ ≤
        (p : ℝ) * (cM : ℝ) ^ (p - 1) * ((A : ℝ) * vl.1) := by linarith only [h1, h2, hfL_hi]
    have hΔ_bd : Δ ≤ δ * ((p : ℝ) * (dM : ℝ) ^ (p - 1) * ((A : ℝ) * vl.2)) := by
      have hpowE : E ^ p = E * E ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
      have hpowd : (dM : ℝ) ^ p = (dM : ℝ) * (dM : ℝ) ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
      have hpd_lb : E ^ (p - 1) / 4 ≤ (dM : ℝ) ^ (p - 1) := by
        have hdE : (dM : ℝ) ≤ E := by dsimp [dM, E]; exact_mod_cast hmM.2.2.1.le
        have h4d := hbM.2.2.2.1
        have h1' : E ^ p / 4 ≤ E * (dM : ℝ) ^ (p - 1) := by
          calc E ^ p / 4 ≤ (dM : ℝ) ^ p := h4d
            _ = (dM : ℝ) * (dM : ℝ) ^ (p - 1) := hpowd
            _ ≤ E * (dM : ℝ) ^ (p - 1) := mul_le_mul_of_nonneg_right hdE (by positivity)
        rw [hpowE] at h1'
        have h2' : E * (E ^ (p - 1) / 4) ≤ E * (dM : ℝ) ^ (p - 1) := by linarith only [h1']
        exact le_of_mul_le_mul_left h2' he_pos
      have hAvl : (1 : ℝ) ≤ (A : ℝ) * vl.2 := by
        have hA1 : 1 ≤ A := by omega
        exact_mod_cast (Nat.mul_pos hA1 hl_nat)
      have hδ_eq : Δ = δ * ((p : ℝ) * (E ^ (p - 1) / 4)) := by
        dsimp [Δ, δ]; rw [hpowE, hE_eq]; field_simp; ring
      calc Δ = δ * ((p : ℝ) * (E ^ (p - 1) / 4)) := hδ_eq
        _ ≤ δ * ((p : ℝ) * (dM : ℝ) ^ (p - 1) * 1) :=
            mul_le_mul_of_nonneg_left (by
              have := mul_le_mul_of_nonneg_left hpd_lb hp_pos.le
              linarith only [this]) hδ_pos.le
        _ ≤ δ * ((p : ℝ) * (dM : ℝ) ^ (p - 1) * ((A : ℝ) * vl.2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAvl (by positivity)) hδ_pos.le
    have hA_mul : (A : ℝ) * ((p : ℝ) * (dM : ℝ) ^ (p - 1) * (vl.2 : ℝ) * (1 - δ)) ≤
        (A : ℝ) * ((p : ℝ) * (cM : ℝ) ^ (p - 1) * (vl.1 : ℝ)) := by linarith only [h3, hΔ_bd]
    exact le_of_mul_le_mul_left hA_mul hA_rpos
  have hd_cvx : (dM : ℝ) ^ p ≤ ((B_step : ℝ) * (dL : ℝ) ^ p + (A : ℝ) * (dR : ℝ) ^ p) / ((A : ℝ) + B_step) := by
    have hcomb : (B_step : ℝ) / ((A : ℝ) + B_step) * (dL : ℝ) + (A : ℝ) / ((A : ℝ) + B_step) * (dR : ℝ) = dM := by
      have hL : (dL : ℝ) = dM + (A : ℝ) * vl.2 := by rw [hdL_eq]; push_cast; ring
      have hR : (dR : ℝ) = dM - (B_step : ℝ) * vl.2 := by rw [show dM = dR + B_step * vl.2 from hdR_eq]; push_cast; ring
      rw [hL, hR]; field_simp; ring
    have hcvx := (convexOn_pow p).2 (by positivity : (0 : ℝ) ≤ dL) (by positivity : (0 : ℝ) ≤ dR)
      (by positivity : 0 ≤ (B_step : ℝ) / ((A : ℝ) + B_step))
      (by positivity : 0 ≤ (A : ℝ) / ((A : ℝ) + B_step))
      (by field_simp; ring)
    simp only [smul_eq_mul] at hcvx
    rw [hcomb] at hcvx
    have : (B_step : ℝ) / ((A : ℝ) + B_step) * (dL : ℝ) ^ p + (A : ℝ) / ((A : ℝ) + B_step) * (dR : ℝ) ^ p =
        ((B_step : ℝ) * (dL : ℝ) ^ p + (A : ℝ) * (dR : ℝ) ^ p) / ((A : ℝ) + B_step) := by ring
    linarith only [hcvx, this]
  have hc_cvx_lo : (cM : ℝ) ^ p - (p : ℝ) * (cM : ℝ) ^ (p - 1) * ((A : ℝ) * vl.1) ≤ (cL : ℝ) ^ p := by
    have hc_le : (cL : ℝ) ≤ (cM : ℝ) := by rw [hcL_eq]; push_cast; linarith only [show 0 ≤ (A : ℝ) * vl.1 by positivity]
    have := (pow_sub_pow_bounds (by positivity : (0 : ℝ) ≤ cL) hc_le (by omega : 1 ≤ p)).2
    rw [show (cM : ℝ) - cL = (A : ℝ) * vl.1 by rw [hcL_eq]; push_cast; ring] at this
    linarith only [this]
  have hc_cvx_hi : (cM : ℝ) ^ p + (p : ℝ) * (cM : ℝ) ^ (p - 1) * ((B_step : ℝ) * vl.1) +
      ((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * ((B_step : ℝ) * vl.1) ^ 2 ≤ (cR : ℝ) ^ p := by
    have hrew : (cR : ℝ) = (cM : ℝ) + (B_step : ℝ) * vl.1 := by rw [hcR_eq]; push_cast; ring
    rw [hrew]
    exact pow_add_ge_quad (by positivity) (by positivity) (by omega : 2 ≤ p)
  have hquad_Δ : ((A : ℝ) * (B_step : ℝ) ^ 2 / ((A : ℝ) + B_step)) *
      ((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) ^ 2 ≤ Δ := by
    have hwtd : ((B_step : ℝ) * ((cL : ℝ) ^ p + (dL : ℝ) ^ p) +
        (A : ℝ) * ((cR : ℝ) ^ p + (dR : ℝ) ^ p)) / ((A : ℝ) + B_step) ≤ (cM : ℝ) ^ p + (dM : ℝ) ^ p + Δ := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hfL_hi hB_rpos.le
      have h2 := mul_le_mul_of_nonneg_left hfR_hi hA_rpos.le
      linarith only [h1, h2]
    have hlin_c : (cM : ℝ) ^ p +
        ((A : ℝ) * (B_step : ℝ) ^ 2 / ((A : ℝ) + B_step)) *
          ((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) ^ 2 ≤
        ((B_step : ℝ) * (cL : ℝ) ^ p + (A : ℝ) * (cR : ℝ) ^ p) / ((A : ℝ) + B_step) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hc_cvx_lo hB_rpos.le
      have h2 := mul_le_mul_of_nonneg_left hc_cvx_hi hA_rpos.le
      have hcancel : (A : ℝ) * (B_step : ℝ) ^ 2 / ((A : ℝ) + B_step) *
          ((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) ^ 2 * ((A : ℝ) + B_step) =
          (A : ℝ) * (((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * ((B_step : ℝ) * vl.1) ^ 2) := by
        field_simp
      linarith only [h1, h2, hcancel]
    have hsplit_AB : ((B_step : ℝ) * ((cL : ℝ) ^ p + (dL : ℝ) ^ p) +
        (A : ℝ) * ((cR : ℝ) ^ p + (dR : ℝ) ^ p)) / ((A : ℝ) + B_step) =
        ((B_step : ℝ) * (cL : ℝ) ^ p + (A : ℝ) * (cR : ℝ) ^ p) / ((A : ℝ) + B_step) +
        ((B_step : ℝ) * (dL : ℝ) ^ p + (A : ℝ) * (dR : ℝ) ^ p) / ((A : ℝ) + B_step) := by ring
    linarith only [hwtd, hlin_c, hd_cvx, hsplit_AB]
  -- Chain with hleft_chord, hAB_wt, dM^(p-1) ≥ T * E^(p-1) / 2, and cM ≤ E
  have hc_pow_eq : (cM : ℝ) ^ (p - 1) = (cM : ℝ) * (cM : ℝ) ^ (p - 2) := by
    conv_lhs => rw [show p - 1 = (p - 2) + 1 by omega, pow_succ']
  have hcv_lb : (p : ℝ) * (dM : ℝ) ^ (p - 1) * (vl.2 : ℝ) * (1 - δ) / E ≤
      (p : ℝ) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) := by
    have hcM_le_E : (cM : ℝ) ≤ E := by dsimp [cM, E]; exact_mod_cast (hmM.2.1.trans hmM.2.2.1.le)
    rw [div_le_iff₀ he_pos]
    calc (p : ℝ) * (dM : ℝ) ^ (p - 1) * (vl.2 : ℝ) * (1 - δ)
        ≤ (p : ℝ) * (cM : ℝ) ^ (p - 1) * (vl.1 : ℝ) := hleft_chord
      _ = (p : ℝ) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) * (cM : ℝ) := by rw [hc_pow_eq]; ring
      _ ≤ (p : ℝ) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) * E := by gcongr
  have hd_p1_lb : T * E ^ (p - 1) / 2 ≤ (dM : ℝ) ^ (p - 1) := by
    have hpowE : E ^ p = E * E ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
    have hpowd : (dM : ℝ) ^ p = (dM : ℝ) * (dM : ℝ) ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
    have hdE : (dM : ℝ) ≤ E := by dsimp [dM, E]; exact_mod_cast hmM.2.2.1.le
    have hTd := hbM.2.2.2.2.1
    have h1' : T * E ^ p / 2 ≤ E * (dM : ℝ) ^ (p - 1) := by
      calc T * E ^ p / 2 ≤ (dM : ℝ) ^ p := hTd
        _ = (dM : ℝ) * (dM : ℝ) ^ (p - 1) := hpowd
        _ ≤ E * (dM : ℝ) ^ (p - 1) := mul_le_mul_of_nonneg_right hdE (by positivity)
    rw [hpowE] at h1'
    have h2' : E * (T * E ^ (p - 1) / 2) ≤ E * (dM : ℝ) ^ (p - 1) := by linarith only [h1']
    exact le_of_mul_le_mul_left h2' he_pos
  have hprod_lb : ((n : ℝ) ^ 2 / 16) * ((p : ℝ) - 1) * ((p : ℝ) * (T * E ^ (p - 1) / 2) * (1 - δ) / E) *
      ((vl.1 : ℝ) * vl.2) ≤ Δ := by
    have h1 : (p : ℝ) * (T * E ^ (p - 1) / 2) * (1 - δ) / E * (vl.2 : ℝ) ≤
        (p : ℝ) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) := by
      calc _ ≤ (p : ℝ) * (dM : ℝ) ^ (p - 1) * (vl.2 : ℝ) * (1 - δ) / E := by
            rw [show (p : ℝ) * (T * E ^ (p - 1) / 2) * (1 - δ) / E * (vl.2 : ℝ) =
              (p : ℝ) * (T * E ^ (p - 1) / 2) * (vl.2 : ℝ) * (1 - δ) / E by ring]
            gcongr; linarith only [hδ_le]
        _ ≤ _ := hcv_lb
    have h2_nn : 0 ≤ ((n : ℝ) ^ 2 / 16) * ((p : ℝ) - 1) * (vl.1 : ℝ) :=
      mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (by linarith only [hp_r])) (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 h2_nn
    have h3 : ((n : ℝ) ^ 2 / 16) * ((p : ℝ) - 1) * (vl.1 : ℝ) * ((p : ℝ) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ)) ≤
        ((A : ℝ) * (B_step : ℝ) ^ 2 / ((A : ℝ) + B_step)) *
          ((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) ^ 2 := by
      have hfac_nn : (0 : ℝ) ≤ ((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hp_pos.le (by linarith only [hp_r])) (by norm_num))
          (pow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)
      have hmul_wt := mul_le_mul_of_nonneg_right hAB_wt hfac_nn
      have hL_eq : ((n : ℝ) ^ 2 / 16) * ((p : ℝ) - 1) * (vl.1 : ℝ) * ((p : ℝ) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ)) =
          (n : ℝ) ^ 2 / 8 * (((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) ^ 2) := by ring
      have hR_eq : ((A : ℝ) * (B_step : ℝ) ^ 2 / ((A : ℝ) + B_step)) *
          ((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) ^ 2 =
          ((A : ℝ) * (B_step : ℝ) ^ 2 / ((A : ℝ) + B_step)) *
            (((p : ℝ) * ((p : ℝ) - 1) / 2) * (cM : ℝ) ^ (p - 2) * (vl.1 : ℝ) ^ 2) := by ring
      linarith only [hmul_wt, hL_eq, hR_eq]
    have hL_eq2 : ((n : ℝ) ^ 2 / 16) * ((p : ℝ) - 1) * ((p : ℝ) * (T * E ^ (p - 1) / 2) * (1 - δ) / E) *
        ((vl.1 : ℝ) * vl.2) =
        ((n : ℝ) ^ 2 / 16) * ((p : ℝ) - 1) * (vl.1 : ℝ) *
          ((p : ℝ) * (T * E ^ (p - 1) / 2) * (1 - δ) / E * (vl.2 : ℝ)) := by ring
    linarith only [h2, h3, hquad_Δ, hL_eq2]
  -- Simplify constant: (2/25) * (p/(p-1)) / (1 - δ) ≤ 85/1000
  have hpowE : E ^ p = E * E ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
  have hcoeff : ((p : ℝ) * ((p : ℝ) - 1) * (1 - δ) * T * E ^ (p - 1)) / (32 * E) =
      ((p : ℝ) - 1) * (p : ℝ) * (1 - δ) * T * E ^ p / (32 * E ^ 2) := by
    rw [hpowE]; field_simp
  have hfinal : ((vl.1 : ℝ) * vl.2) * (n : ℝ) ^ 2 ≤
      (32 / 400) * ((p : ℝ) / ((p : ℝ) - 1)) / (1 - δ) * (s ^ 2 / T) := by
    have hden_pos : 0 < ((p : ℝ) - 1) * (p : ℝ) * (1 - δ) * T * E ^ (p - 1) / (32 * E) := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp_r]
      have : 0 < 1 - δ := by linarith only [hδ_le]
      positivity
    have hrewrite : ((n : ℝ) ^ 2 / 16) * ((p : ℝ) - 1) * ((p : ℝ) * (T * E ^ (p - 1) / 2) * (1 - δ) / E) *
        ((vl.1 : ℝ) * vl.2) =
        (((vl.1 : ℝ) * vl.2) * (n : ℝ) ^ 2) *
          (((p : ℝ) - 1) * (p : ℝ) * (1 - δ) * T * E ^ (p - 1) / (32 * E)) := by ring
    rw [hrewrite] at hprod_lb
    have hdiv := (le_div_iff₀ hden_pos).mpr hprod_lb
    have heq_rhs : Δ / (((p : ℝ) - 1) * (p : ℝ) * (1 - δ) * T * E ^ (p - 1) / (32 * E)) =
        (32 / 400) * ((p : ℝ) / ((p : ℝ) - 1)) / (1 - δ) * (s ^ 2 / T) := by
      dsimp [Δ]; rw [hpowE, hE_eq]; field_simp
    rwa [heq_rhs] at hdiv
  have hconst : (32 / 400 : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) / (1 - δ) ≤ (85 : ℝ) / 1000 := by
    have hp_rat : (p : ℝ) / ((p : ℝ) - 1) ≤ 21 / 20 := by
      rw [div_le_div_iff₀ (by linarith only [hp_r]) (by norm_num)]; linarith only [hp_r]
    have h1d : (399 : ℝ) / 400 ≤ 1 - δ := by linarith only [hδ_le]
    rw [div_le_iff₀ (by linarith only [h1d])]
    nlinarith only [hp_rat, h1d]
  exact (hfinal.trans (mul_le_mul_of_nonneg_right hconst (div_nonneg (sq_nonneg s) hT_pos.le))).trans_eq
    (by dsimp [T, E]; ring)


set_option maxHeartbeats 600000 in
/-- Three-band charging combining horizontal, vertical, band-deficit, and curvature bounds. -/
private lemma pair_three_band_charge {p e : ℕ} (hp : 21 ≤ p) (he : 16 ≤ e)
    {s : ℝ} (hs3 : s ^ 3 = (e : ℝ) / (p : ℝ)) (hs_ge : 4 ≤ s)
    (T C : ℝ) (hT_49 : (49 : ℝ) / 100 ≤ T) (hT_le1 : T ≤ 1)
    (hC_pos : 0 < C) (hC_lt_E : C < (e : ℝ))
    {pts : List (ℕ × ℕ)} (hpts_ne : pts.length ≥ 1)
    (hpt_c_lt : ∀ i j : ℕ, i < j → j < pts.length → (ptAt_fn pts i).1 < (ptAt_fn pts j).1)
    (hpt_bounds : ∀ pt ∈ pts,
      (pt.1 : ℝ) ≤ C ∧
      Dfn p C (pt.1 : ℝ) - 1 / (100 * s) ≤ (pt.2 : ℝ) ∧
      (pt.2 : ℝ) ≤ Dfn p C (pt.1 : ℝ) ∧
      (e : ℝ) ^ p / 4 ≤ (pt.2 : ℝ) ^ p ∧
      T * (e : ℝ) ^ p / 2 ≤ (pt.2 : ℝ) ^ p ∧
      (1 / (3 * (s ^ 3 + 1))) * (e : ℝ) ^ p ≤ (pt.1 : ℝ) ^ p ∧
      (1 / (3 * (s ^ 3 + 1))) * C ^ p ≤ (pt.1 : ℝ) ^ p ∧
      1 ≤ pt.1)
    (heu_pos : ∀ i : Fin (pts.length - 1), 1 ≤ eu_fn pts i)
    (hew_pos : ∀ i : Fin (pts.length - 1), 1 ≤ ew_fn pts i)
    (hdir_prop : ∀ i : Fin (pts.length - 1),
      1 ≤ (dir_fn pts i).2 ∧ (dir_fn pts i).2 ≤ (dir_fn pts i).1 ∧
      Nat.Coprime (dir_fn pts i).1 (dir_fn pts i).2 ∧
      (dir_fn pts i).1 ≤ eu_fn pts i ∧ (dir_fn pts i).2 ≤ ew_fn pts i ∧
      eu_fn pts i = egcd_fn pts i * (dir_fn pts i).1 ∧
      ew_fn pts i = egcd_fn pts i * (dir_fn pts i).2)
    (hlow_bound : (∑ vl ∈ smallDirs_fn s pts, (Low_fn s pts vl).card : ℝ) ≤
      ∑ i ∈ Long_fn s pts, (eu_fn pts i : ℝ) / (48 * s))
    (hcurv : ∀ vl ∈ smallDirs_fn s pts, 2 ≤ (High_fn s pts vl).card →
      ((vl.1 : ℝ) * vl.2) * (((High_fn s pts vl).card : ℝ) ^ 2) ≤ (85 : ℝ) / 1000 * s ^ 2 / T) :
    let β₁ : ℝ := ((10 : ℝ) / 11) ^ 21
    let β₂ : ℝ := ((26 : ℝ) / 33) ^ 21
    let B : ℝ := 1 / (3 * (s ^ 3 + 1))
    (pts.length : ℝ) ≤
      3 +
      (C * (1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
       C * (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
       C * (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s)) +
      ((C * ((2 - β₁) ^ ((1 : ℝ) / p) - 1) + 1 / (100 * s)) / (3 * s) +
       (C * ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) + 1 / (100 * s)) * 4 / s +
       (C * ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) + 1 / (100 * s)) * 25 / s) +
      (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) * s ^ 2 +
      (388 : ℝ) / 1000 * (s ^ 2 / T) := by
  classical
  intro β₁ β₂ B
  set δ : ℝ := 1 / (100 * s)
  set m : ℕ := pts.length - 1
  have hlen : pts.length = m + 1 := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_r : (21 : ℝ) ≤ p := by exact_mod_cast hp
  have hs_pos : 0 < s := by linarith only [hs_ge]
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hT_pos : 0 < T := by linarith only [hT_49]
  -- Step 3: 3-band charging!
  -- Band cutoffs in c-coordinate
  let c1 : ℝ := C * β₁ ^ ((1 : ℝ) / p)
  let c2 : ℝ := C * β₂ ^ ((1 : ℝ) / p)
  have hβ1_lt1 : β₁ < 1 := by dsimp [β₁]; norm_num
  have hβ2_lt1 : β₂ < β₁ := by dsimp [β₁, β₂]; norm_num
  have hB_lt2 : B < β₂ := by
    dsimp [B, β₂]
    have hs3_ge : (64 : ℝ) ≤ s ^ 3 := by
      calc (64 : ℝ) = 4 ^ 3 := by norm_num
        _ ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs_ge 3
    have h195 : 1 / (3 * (s ^ 3 + 1)) ≤ 1 / 195 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 195) (by linarith only [hs3_ge])
    have : (1 : ℝ) / 195 < ((26 : ℝ) / 33) ^ 21 := by norm_num
    linarith only [h195, this]
  have hc2_lt_c1 : c2 < c1 := by
    dsimp [c1, c2]; apply mul_lt_mul_of_pos_left _ hC_pos
    exact Real.rpow_lt_rpow (by dsimp [β₂]; positivity) hβ2_lt1 (by positivity)
  have hc1_lt_C : c1 < C := by
    dsimp [c1]
    have : β₁ ^ ((1 : ℝ) / p) < 1 := Real.rpow_lt_one (by dsimp [β₁]; positivity) hβ1_lt1 (by positivity)
    exact mul_lt_of_lt_one_right hC_pos this
  have hB_le_c : ∀ j : ℕ, j < pts.length → C * B ^ ((1 : ℝ) / p) ≤ ((ptAt_fn pts) j).1 := by
    intro j hj
    have hb := hpt_bounds ((ptAt_fn pts) j) (by simp only [ptAt_fn, dif_pos hj]; exact List.get_mem _ _)
    have hrew : C * B ^ ((1 : ℝ) / p) = (B * C ^ p) ^ ((1 : ℝ) / p) := by
      rw [Real.mul_rpow (by dsimp [B]; positivity) (by positivity),
          ← Real.rpow_natCast C p, ← Real.rpow_mul hC_pos.le]
      simp [hp_pos.ne']; ring
    rw [hrew]
    calc (B * C ^ p) ^ ((1 : ℝ) / p) ≤ (((ptAt_fn pts) j).1 ^ p) ^ ((1 : ℝ) / p) :=
          Real.rpow_le_rpow (by dsimp [B]; positivity) hb.2.2.2.2.2.2.1 (by positivity)
      _ = ((ptAt_fn pts) j).1 := by
          rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (by positivity)]
          simp [hp_pos.ne']
  -- Classify each edge i : Fin m by band:
  let inB1 : Fin m → Prop := fun i => c1 ≤ ((ptAt_fn pts) i.val).1
  let inB2 : Fin m → Prop := fun i => c2 ≤ ((ptAt_fn pts) i.val).1 ∧ (((ptAt_fn pts) (i.val + 1)).1 : ℝ) < c1
  let inB3 : Fin m → Prop := fun i => (((ptAt_fn pts) (i.val + 1)).1 : ℝ) < c2
  let Cross : Finset (Fin m) := Finset.univ.filter (fun i => ¬ inB1 i ∧ ¬ inB2 i ∧ ¬ inB3 i)
  -- At most 2 edges cross c1 or c2 (since c is strictly increasing)
  have hCross_le2 : Cross.card ≤ 2 := by
    let C1 := Finset.univ.filter (fun i : Fin m => (((ptAt_fn pts) i.val).1 : ℝ) < c1 ∧ c1 ≤ (((ptAt_fn pts) (i.val + 1)).1 : ℝ))
    let C2 := Finset.univ.filter (fun i : Fin m => (((ptAt_fn pts) i.val).1 : ℝ) < c2 ∧ c2 ≤ (((ptAt_fn pts) (i.val + 1)).1 : ℝ))
    have hsub : Cross ⊆ C1 ∪ C2 := by
      intro i hi
      have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hi).2
      dsimp [inB1, inB2, inB3] at h1 h2 h3
      push Not at h1 h2 h3
      by_cases ha : (((ptAt_fn pts) i.val).1 : ℝ) < c2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h3⟩)
      · push Not at ha
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2 ha⟩)
    have hC1_le1 : C1.card ≤ 1 := Finset.card_le_one.mpr fun i1 h1 i2 h2 => by
      have ⟨a1, b1⟩ := (Finset.mem_filter.mp h1).2
      have ⟨a2, b2⟩ := (Finset.mem_filter.mp h2).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' := Fin.lt_def.mp hlt
        have : ((ptAt_fn pts) (i1.val + 1)).1 ≤ ((ptAt_fn pts) i2.val).1 := by
          by_cases heq : i1.val + 1 = i2.val
          · rw [heq]
          · exact (hpt_c_lt _ _ (by omega) (by omega)).le
        linarith only [b1, a2, show (((ptAt_fn pts) (i1.val + 1)).1 : ℝ) ≤ ((ptAt_fn pts) i2.val).1 by exact_mod_cast this]
      · have hgt' := Fin.lt_def.mp hgt
        have : ((ptAt_fn pts) (i2.val + 1)).1 ≤ ((ptAt_fn pts) i1.val).1 := by
          by_cases heq : i2.val + 1 = i1.val
          · rw [heq]
          · exact (hpt_c_lt _ _ (by omega) (by omega)).le
        linarith only [b2, a1, show (((ptAt_fn pts) (i2.val + 1)).1 : ℝ) ≤ ((ptAt_fn pts) i1.val).1 by exact_mod_cast this]
    have hC2_le1 : C2.card ≤ 1 := Finset.card_le_one.mpr fun i1 h1 i2 h2 => by
      have ⟨a1, b1⟩ := (Finset.mem_filter.mp h1).2
      have ⟨a2, b2⟩ := (Finset.mem_filter.mp h2).2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' := Fin.lt_def.mp hlt
        have : ((ptAt_fn pts) (i1.val + 1)).1 ≤ ((ptAt_fn pts) i2.val).1 := by
          by_cases heq : i1.val + 1 = i2.val
          · rw [heq]
          · exact (hpt_c_lt _ _ (by omega) (by omega)).le
        linarith only [b1, a2, show (((ptAt_fn pts) (i1.val + 1)).1 : ℝ) ≤ ((ptAt_fn pts) i2.val).1 by exact_mod_cast this]
      · have hgt' := Fin.lt_def.mp hgt
        have : ((ptAt_fn pts) (i2.val + 1)).1 ≤ ((ptAt_fn pts) i1.val).1 := by
          by_cases heq : i2.val + 1 = i1.val
          · rw [heq]
          · exact (hpt_c_lt _ _ (by omega) (by omega)).le
        linarith only [b2, a1, show (((ptAt_fn pts) (i2.val + 1)).1 : ℝ) ≤ ((ptAt_fn pts) i1.val).1 by exact_mod_cast this]
    calc Cross.card ≤ (C1 ∪ C2).card := Finset.card_le_card hsub
      _ ≤ C1.card + C2.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hC1_le1 hC2_le1
      _ = 2 := by norm_num
  -- Horizontal credit hcred(i) := overlap(i, B1)/(3s) + overlap(i, B2)/(9s) + overlap(i, B3)/(24s)
  let ovl : ℝ → ℝ → ℝ → ℝ → ℝ := fun lo hi x y => max 0 (min y hi - max x lo)
  let hcred : Fin m → ℝ := fun i =>
    ovl c1 C ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (3 * s) +
    ovl c2 c1 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (9 * s) +
    ovl (C * B ^ ((1 : ℝ) / p)) c2 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (24 * s)
  -- Sum of ovl over disjoint increasing intervals telescopes into interval length
  have hovl_sum : ∀ lo hi : ℝ, lo ≤ hi →
      ∑ i : Fin m, ovl lo hi ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 ≤ hi - lo := by
    intro lo hi hle
    have htele : ∀ n : ℕ, n ≤ m →
        ∑ k ∈ Finset.range n, ovl lo hi ((ptAt_fn pts) k).1 ((ptAt_fn pts) (k + 1)).1 ≤
          max 0 (min (((ptAt_fn pts) n).1 : ℝ) hi - lo) - max 0 (min (((ptAt_fn pts) 0).1 : ℝ) hi - lo) := by
      intro n hn
      induction n with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ]
        have hstep := ih (by omega)
        have hxy : (((ptAt_fn pts) r).1 : ℝ) ≤ ((ptAt_fn pts) (r + 1)).1 :=
          (hpt_c_lt r (r + 1) (by omega) (by omega)).le |> Nat.cast_le.mpr
        have hinc : ovl lo hi ((ptAt_fn pts) r).1 ((ptAt_fn pts) (r + 1)).1 ≤
            max 0 (min (((ptAt_fn pts) (r + 1)).1 : ℝ) hi - lo) - max 0 (min (((ptAt_fn pts) r).1 : ℝ) hi - lo) := by
          dsimp [ovl]
          set x := (((ptAt_fn pts) r).1 : ℝ); set y := (((ptAt_fn pts) (r + 1)).1 : ℝ)
          by_cases hx1 : x ≤ lo
          · rw [max_eq_right hx1]
            by_cases hy1 : y ≤ lo
            · have hm1 : min y hi - lo ≤ 0 := by linarith only [hy1, min_le_left y hi]
              have hm2 : min x hi - lo ≤ 0 := by linarith only [hx1, min_le_left x hi]
              rw [max_eq_left hm1, max_eq_left hm2]
              norm_num
            · push Not at hy1
              by_cases hy2 : y ≤ hi
              · have hm2 : min x hi - lo ≤ 0 := by linarith only [hx1, min_le_left x hi]
                rw [min_eq_left hy2, max_eq_right (by linarith only [hy1]), max_eq_left hm2]
                linarith only [hy1]
              · push Not at hy2
                have hm2 : min x hi - lo ≤ 0 := by linarith only [hx1, min_le_left x hi]
                rw [min_eq_right hy2.le, max_eq_right (by linarith only [hle]), max_eq_left hm2]
                linarith only [hle]
          · push Not at hx1
            rw [max_eq_left hx1.le]
            by_cases hx2 : x ≤ hi
            · rw [min_eq_left hx2]
              have hxl : 0 ≤ x - lo := by linarith only [hx1]
              by_cases hy2 : y ≤ hi
              · rw [min_eq_left hy2, max_eq_right (by linarith only [hxy]),
                    max_eq_right (by linarith only [hx1, hxy]), max_eq_right hxl]
                linarith only []
              · push Not at hy2
                rw [min_eq_right hy2.le, max_eq_right (by linarith only [hx2]),
                    max_eq_right (by linarith only [hle]), max_eq_right hxl]
                linarith only []
            · push Not at hx2
              have hy_ge : hi ≤ y := by linarith only [hx2, hxy]
              rw [min_eq_right hx2.le, min_eq_right hy_ge, max_eq_left (by linarith only [hx2])]
              linarith only []
        linarith only [hstep, hinc]
    have h1 := htele m le_rfl
    have hsum_eq : ∑ i : Fin m, ovl lo hi ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 =
        ∑ k ∈ Finset.range m, ovl lo hi ((ptAt_fn pts) k).1 ((ptAt_fn pts) (k + 1)).1 :=
      Fin.sum_univ_eq_sum_range (fun k => ovl lo hi ((ptAt_fn pts) k).1 ((ptAt_fn pts) (k + 1)).1) m
    rw [hsum_eq]
    have htop : max 0 (min (((ptAt_fn pts) m).1 : ℝ) hi - lo) ≤ hi - lo :=
      max_le (by linarith only [hle]) (by linarith only [min_le_right (((ptAt_fn pts) m).1 : ℝ) hi])
    have hbot : 0 ≤ max 0 (min (((ptAt_fn pts) 0).1 : ℝ) hi - lo) := le_max_left _ _
    linarith only [h1, htop, hbot]
  have hhcred_sum : ∑ i : Fin m, hcred i ≤
      C * (1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
      C * (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
      C * (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s) := by
    dsimp [hcred]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
    have h1 := hovl_sum c1 C hc1_lt_C.le
    have h2 := hovl_sum c2 c1 hc2_lt_c1.le
    have h3 := hovl_sum (C * B ^ ((1 : ℝ) / p)) c2 (by
      dsimp [c2]; apply mul_le_mul_of_nonneg_left _ hC_pos.le
      exact Real.rpow_le_rpow (by dsimp [B]; positivity) hB_lt2.le (by positivity))
    have he1 : C - c1 = C * (1 - β₁ ^ ((1 : ℝ) / p)) := by dsimp [c1]; ring
    have he2 : c1 - c2 = C * (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) := by dsimp [c1, c2]; ring
    have he3 : c2 - C * B ^ ((1 : ℝ) / p) = C * (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) := by dsimp [c2]; ring
    rw [he1] at h1; rw [he2] at h2; rw [he3] at h3
    gcongr
  -- Horizontal credit lower bound on each edge
  have hhcred_ge_24 : ∀ i : Fin m, ((eu_fn pts) i : ℝ) / (24 * s) ≤ hcred i := by
    intro i
    have h0 := hB_le_c i.val (by omega)
    have h1 := (hpt_bounds ((ptAt_fn pts) (i.val + 1)) (by simp only [ptAt_fn, dif_pos (by omega : i.val + 1 < pts.length)]; exact List.get_mem _ _)).1
    have hxy := (hpt_c_lt i.val (i.val + 1) (by omega) (by omega)).le
    have hB_le_c2 : C * B ^ ((1 : ℝ) / p) ≤ c2 := by
      dsimp [c2]; apply mul_le_mul_of_nonneg_left _ hC_pos.le
      exact Real.rpow_le_rpow (by dsimp [B]; positivity) hB_lt2.le (by positivity)
    have hsum_ovl : ovl c1 C ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 +
        ovl c2 c1 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 +
        ovl (C * B ^ ((1 : ℝ) / p)) c2 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 = ((eu_fn pts) i : ℝ) := by
      dsimp [ovl, eu_fn]
      have hcast : ((((ptAt_fn pts) (i.val + 1)).1 - ((ptAt_fn pts) i.val).1 : ℕ) : ℝ) = ((ptAt_fn pts) (i.val + 1)).1 - ((ptAt_fn pts) i.val).1 :=
        Nat.cast_sub hxy
      rw [hcast]
      set x := (((ptAt_fn pts) i.val).1 : ℝ); set y := (((ptAt_fn pts) (i.val + 1)).1 : ℝ)
      have hxy' : x ≤ y := Nat.cast_le.mpr hxy
      by_cases hx1 : c1 ≤ x
      · rw [min_eq_left h1, max_eq_left hx1, max_eq_right (by linarith),
            max_eq_left (by linarith [min_le_right y c1, le_max_left x c2]),
            max_eq_left (by linarith [min_le_right y c2, le_max_left x (C * B ^ ((1 : ℝ) / p))])]
        ring
      · by_cases hy1 : y ≤ c1
        · rw [max_eq_left (by linarith [min_le_left y C, le_max_right x c1])]
          by_cases hx2 : c2 ≤ x
          · rw [min_eq_left hy1, max_eq_left hx2, max_eq_right (by linarith),
                max_eq_left (by linarith [min_le_right y c2, le_max_left x (C * B ^ ((1 : ℝ) / p))])]
            ring
          · by_cases hy2 : y ≤ c2
            · rw [max_eq_left (by linarith [min_le_left y c1, le_max_right x c2]),
                  min_eq_left hy2, max_eq_left h0, max_eq_right (by linarith)]
              ring
            · rw [min_eq_left hy1, max_eq_right (le_of_not_ge hx2), max_eq_right (by linarith [le_of_not_ge hy2]),
                  min_eq_right (le_of_not_ge hy2), max_eq_left h0, max_eq_right (by linarith [le_of_not_ge hx2])]
              ring
        · push Not at hx1 hy1
          rw [min_eq_left h1, max_eq_right hx1.le, max_eq_right (by linarith)]
          by_cases hx2 : c2 ≤ x
          · rw [min_eq_right hy1.le, max_eq_left hx2, max_eq_right (by linarith),
                max_eq_left (by linarith [min_le_right y c2, le_max_left x (C * B ^ ((1 : ℝ) / p))])]
            ring
          · push Not at hx2
            rw [min_eq_right hy1.le, max_eq_right hx2.le, max_eq_right (by linarith),
                min_eq_right (by linarith : c2 ≤ y), max_eq_left h0, max_eq_right (by linarith)]
            ring
    dsimp [hcred]
    have hnn1 : 0 ≤ ovl c1 C ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 := le_max_left _ _
    have hnn2 : 0 ≤ ovl c2 c1 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 := le_max_left _ _
    have hnn3 : 0 ≤ ovl (C * B ^ ((1 : ℝ) / p)) c2 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 := le_max_left _ _
    have hd1 : ovl c1 C ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (24 * s) ≤
        ovl c1 C ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (3 * s) :=
      div_le_div_of_nonneg_left hnn1 (by positivity) (by linarith)
    have hd2 : ovl c2 c1 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (24 * s) ≤
        ovl c2 c1 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (9 * s) :=
      div_le_div_of_nonneg_left hnn2 (by positivity) (by linarith)
    rw [← hsum_ovl, add_div, add_div]; linarith
  -- Vertical credit for internal edges in each band
  let vcred : Fin m → ℝ := fun i =>
    if inB1 i then ((ew_fn pts) i : ℝ) / (3 * s)
    else if inB2 i then ((ew_fn pts) i : ℝ) * 4 / s
    else if inB3 i then ((ew_fn pts) i : ℝ) * 25 / s
    else 0
  have hvcred_band_sum : ∀ (S : Finset (Fin m)) (lo hi : ℝ),
      0 ≤ lo → lo ≤ hi → hi ≤ C →
      (∀ i ∈ S, lo ≤ ((ptAt_fn pts) i.val).1 ∧ (((ptAt_fn pts) (i.val + 1)).1 : ℝ) ≤ hi) →
      ∑ i ∈ S, ((ew_fn pts) i : ℝ) ≤ Dfn p C lo - Dfn p C hi + δ := by
    intro S lo hi hlo0 hlh hhiC hS
    by_cases hSne : S.Nonempty
    · let aS := S.min' hSne
      let bS := S.max' hSne
      have hsub : S ⊆ Finset.univ.filter (fun i : Fin m => aS ≤ i ∧ i ≤ bS) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
      have hsum_w : ∑ i ∈ S, ((ew_fn pts) i : ℝ) ≤ (((ptAt_fn pts) aS.val).2 : ℝ) - ((ptAt_fn pts) (bS.val + 1)).2 := by
        calc ∑ i ∈ S, ((ew_fn pts) i : ℝ)
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => aS ≤ i ∧ i ≤ bS), ((ew_fn pts) i : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = (((ptAt_fn pts) aS.val).2 : ℝ) - ((ptAt_fn pts) (bS.val + 1)).2 := by
              have hle : aS.val ≤ bS.val := Finset.min'_le _ _ (Finset.max'_mem S hSne)
              have hsum_nat : ∀ r : ℕ, aS.val + r ≤ m →
                  ∑ k ∈ Finset.Ico aS.val (aS.val + r), ((((ptAt_fn pts) k).2 : ℝ) - ((ptAt_fn pts) (k + 1)).2) =
                    (((ptAt_fn pts) aS.val).2 : ℝ) - ((ptAt_fn pts) (aS.val + r)).2 := by
                intro r hr
                induction r with
                | zero => simp
                | succ r' ihr =>
                  have hsp : Finset.Ico aS.val (aS.val + (r' + 1)) =
                      insert (aS.val + r') (Finset.Ico aS.val (aS.val + r')) := by
                    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                  rw [hsp, Finset.sum_insert (by simp), ihr (by omega)]
                  rw [show aS.val + (r' + 1) = aS.val + r' + 1 by omega]; ring
              have := hsum_nat (bS.val + 1 - aS.val) (by omega)
              rw [show aS.val + (bS.val + 1 - aS.val) = bS.val + 1 by omega] at this
              rw [← this]
              apply Finset.sum_bij (fun i _ => i.val)
              · intro i hi; have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2; have h2' : i.val ≤ bS.val := h2; exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
              · intro i1 _ i2 _ heq; exact Fin.ext heq
              · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr hk.1, Fin.le_def.mpr (by change k ≤ bS.val; omega)⟩, rfl⟩
              · intro i _; dsimp [ew_fn]
                exact Nat.cast_sub (by have := hew_pos i; dsimp [ew_fn] at this; omega)
      have ha_bd := hpt_bounds ((ptAt_fn pts) aS.val) (by simp only [ptAt_fn, dif_pos (by omega : aS.val < pts.length)]; exact List.get_mem _ _)
      have hb_bd := hpt_bounds ((ptAt_fn pts) (bS.val + 1)) (by simp only [ptAt_fn, dif_pos (by omega : bS.val + 1 < pts.length)]; exact List.get_mem _ _)
      have ha_lo := (hS aS (Finset.min'_mem S hSne)).1
      have hb_hi := (hS bS (Finset.max'_mem S hSne)).2
      have hDa := Dfn_anti (p := p) (by omega) hC_pos.le hlo0 ha_lo ha_bd.1
      have hDb := Dfn_anti (p := p) (by omega) hC_pos.le (Nat.cast_nonneg _) hb_hi hhiC
      linarith only [hsum_w, ha_bd.2.2.1, hb_bd.2.1, hDa, hDb]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
      linarith only [Dfn_anti (p := p) (by omega) hC_pos.le hlo0 hlh hhiC, hδ_pos]
  have hvcred_sum : ∑ i : Fin m, vcred i ≤
      (C * ((2 - β₁) ^ ((1 : ℝ) / p) - 1) + δ) / (3 * s) +
      (C * ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) + δ) * 4 / s +
      (C * ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) + δ) * 25 / s := by
    let B1 := Finset.univ.filter inB1
    let B2 := Finset.univ.filter inB2
    let B3 := Finset.univ.filter inB3
    have hD_eval : ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
        Dfn p C (C * β ^ ((1 : ℝ) / p)) = C * (2 - β) ^ ((1 : ℝ) / p) := by
      intro β h0 h1
      dsimp [Dfn]
      have hβp : (β ^ ((1 : ℝ) / p)) ^ p = β := by
        rw [← Real.rpow_natCast (β ^ ((1 : ℝ) / p)) p, ← Real.rpow_mul h0,
            show ((1 : ℝ) / p) * (p : ℕ) = 1 by field_simp, Real.rpow_one]
      rw [mul_pow, hβp,
          show 2 * C ^ p - C ^ p * β = C ^ p * (2 - β) by ring,
          Real.mul_rpow (by positivity) (by linarith only [h1]),
          ← Real.rpow_natCast C p, ← Real.rpow_mul hC_pos.le,
          show (p : ℕ) * ((1 : ℝ) / p) = 1 by field_simp, Real.rpow_one]
    have hDC : Dfn p C C = C := by
      dsimp [Dfn]; rw [show 2 * C ^ p - C ^ p = C ^ p by ring,
        ← Real.rpow_natCast C p, ← Real.rpow_mul hC_pos.le]
      simp [hp_pos.ne']
    have hD0 : Dfn p C 0 = C * (2 : ℝ) ^ ((1 : ℝ) / p) := by
      have h0 := hD_eval 0 le_rfl (by norm_num)
      rw [Real.zero_rpow (by positivity : (1 : ℝ) / p ≠ 0), mul_zero, sub_zero] at h0
      exact h0
    have hb1 := hvcred_band_sum B1 c1 C (by dsimp [c1]; positivity) hc1_lt_C.le le_rfl (fun i hi => by
      have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (hpt_bounds ((ptAt_fn pts) (i.val + 1)) (by simp only [ptAt_fn, dif_pos (by omega : i.val + 1 < pts.length)]; exact List.get_mem _ _)).1
      exact ⟨h1, h2⟩)
    have hb2 := hvcred_band_sum B2 c2 c1 (by dsimp [c2]; positivity) hc2_lt_c1.le hc1_lt_C.le (fun i hi => by
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2; exact ⟨h1, h2.le⟩)
    have hb3 := hvcred_band_sum B3 0 c2 le_rfl (by dsimp [c2]; positivity) (hc2_lt_c1.le.trans hc1_lt_C.le) (fun i hi => by
      have h1 := (Finset.mem_filter.mp hi).2; exact ⟨by positivity, h1.le⟩)
    rw [show c1 = C * β₁ ^ ((1 : ℝ) / p) from rfl, hD_eval β₁ (by dsimp [β₁]; positivity) hβ1_lt1.le, hDC] at hb1
    rw [show c2 = C * β₂ ^ ((1 : ℝ) / p) from rfl, show c1 = C * β₁ ^ ((1 : ℝ) / p) from rfl,
        hD_eval β₂ (by dsimp [β₂]; positivity) (hβ2_lt1.le.trans hβ1_lt1.le),
        hD_eval β₁ (by dsimp [β₁]; positivity) hβ1_lt1.le] at hb2
    rw [hD0, show c2 = C * β₂ ^ ((1 : ℝ) / p) from rfl,
        hD_eval β₂ (by dsimp [β₂]; positivity) (hβ2_lt1.le.trans hβ1_lt1.le)] at hb3
    have hsplit : ∑ i : Fin m, vcred i =
        (∑ i ∈ B1, ((ew_fn pts) i : ℝ)) / (3 * s) +
        (∑ i ∈ B2, ((ew_fn pts) i : ℝ)) * 4 / s +
        (∑ i ∈ B3, ((ew_fn pts) i : ℝ)) * 25 / s := by
      have h1 : ∀ i : Fin m, vcred i =
          (if inB1 i then ((ew_fn pts) i : ℝ) else 0) / (3 * s) +
          (if inB2 i then ((ew_fn pts) i : ℝ) else 0) * 4 / s +
          (if inB3 i then ((ew_fn pts) i : ℝ) else 0) * 25 / s := by
        intro i; dsimp [vcred]
        have hlt : (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 :=
          by exact_mod_cast hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
        by_cases ha : inB1 i
        · have hb : ¬ inB2 i := fun ⟨_, h⟩ => by linarith only [ha, h, hlt]
          have hc : ¬ inB3 i := fun h => by linarith only [ha, h, hc2_lt_c1, hlt]
          simp [ha, hb, hc]
        · by_cases hb : inB2 i
          · have hc : ¬ inB3 i := fun h => by linarith only [hb.1, h, hlt]
            simp [ha, hb, hc]
          · by_cases hc : inB3 i <;> simp [ha, hb, hc]
      have hs1 : ∑ i : Fin m, (if inB1 i then ((ew_fn pts) i : ℝ) else 0) = ∑ i ∈ B1, ((ew_fn pts) i : ℝ) := by
        simp [B1, Finset.sum_filter]
      have hs2 : ∑ i : Fin m, (if inB2 i then ((ew_fn pts) i : ℝ) else 0) = ∑ i ∈ B2, ((ew_fn pts) i : ℝ) := by
        simp [B2, Finset.sum_filter]
      have hs3 : ∑ i : Fin m, (if inB3 i then ((ew_fn pts) i : ℝ) else 0) = ∑ i ∈ B3, ((ew_fn pts) i : ℝ) := by
        simp [B3, Finset.sum_filter]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hs1, hs2, hs3]
    rw [hsplit]
    have hs1' : (∑ i ∈ B1, ((ew_fn pts) i : ℝ)) / (3 * s) ≤ (C * ((2 - β₁) ^ ((1 : ℝ) / p) - 1) + δ) / (3 * s) := by
      gcongr; linarith
    have hs2' : (∑ i ∈ B2, ((ew_fn pts) i : ℝ)) * 4 / s ≤ (C * ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) + δ) * 4 / s := by
      gcongr; linarith
    have hs3' : (∑ i ∈ B3, ((ew_fn pts) i : ℝ)) * 25 / s ≤ (C * ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) + δ) * 25 / s := by
      gcongr; linarith
    linarith
  -- Step 4: Count every edge i : Fin m!
  let HighAll : Finset (Fin m) := (smallDirs_fn s pts).biUnion (High_fn s pts)
  let LowAll : Finset (Fin m) := (smallDirs_fn s pts).biUnion (Low_fn s pts)
  have hHigh_disj : ∀ vl1 ∈ (smallDirs_fn s pts), ∀ vl2 ∈ (smallDirs_fn s pts), vl1 ≠ vl2 → Disjoint ((High_fn s pts) vl1) ((High_fn s pts) vl2) := by
    intro vl1 _ vl2 _ hne; rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
  have hLow_disj : ∀ vl1 ∈ (smallDirs_fn s pts), ∀ vl2 ∈ (smallDirs_fn s pts), vl1 ≠ vl2 → Disjoint ((Low_fn s pts) vl1) ((Low_fn s pts) vl2) := by
    intro vl1 _ vl2 _ hne; rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
  have huniv_sub : (Finset.univ : Finset (Fin m)) ⊆ (Long_fn s pts) ∪ (BigDir_fn s pts) ∪ Cross ∪ LowAll ∪
      ((HighAll.filter inB1) ∪ (HighAll.filter inB2) ∪ (HighAll.filter inB3)) := by
    intro i _
    by_cases hL : (isShort_fn s pts) i
    · by_cases hD : (((dir_fn pts) i).1 : ℝ) ≤ 24 * s
      · have hiSS : i ∈ (SmallShort_fn s pts) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hD⟩
        have hdi : (dir_fn pts) i ∈ (smallDirs_fn s pts) := Finset.mem_image_of_mem _ hiSS
        have hiS : i ∈ (Sdir_fn s pts) ((dir_fn pts) i) := Finset.mem_filter.mpr ⟨hiSS, rfl⟩
        have hle_max : intI_fn (dir_fn pts i) (ptAt_fn pts i.val) ≤ Imax_fn' s pts (dir_fn pts i) := by
          unfold Imax_fn'
          have hne : (Sdir_fn s pts (dir_fn pts i)).Nonempty := ⟨i, hiS⟩
          rw [dif_pos hne]
          apply Finset.le_max'
          exact Finset.mem_image.mpr ⟨i, hiS, rfl⟩
        rcases lt_or_eq_of_le hle_max with hlt | heq
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(dir_fn pts) i, hdi, Finset.mem_filter.mpr ⟨hiS, hlt⟩⟩))
        · have hiH : i ∈ HighAll := Finset.mem_biUnion.mpr ⟨(dir_fn pts) i, hdi, Finset.mem_filter.mpr ⟨hiS, heq⟩⟩
          by_cases b1 : inB1 i
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiH, b1⟩)))
          · by_cases b2 : inB2 i
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiH, b2⟩)))
            · by_cases b3 : inB3 i
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiH, b3⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b1, b2, b3⟩)))
      · push Not at hD
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hD⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩))))
  -- Bound each band's internal (High_fn s pts) edges:
  -- #(HighAll ∩ Bk) ≤ ∑_{i ∈ HighAll ∩ Bk} (hcred i + vcred i) + P_k + ∑_{vl ∈ (smallDirs_fn s pts)} (((High_fn s pts) vl ∩ Bk).card - 1)
  have hband_high : ∀ (pred : Fin m → Prop) (h_b m_b : ℝ),
      0 < h_b → 0 < m_b →
      (∀ i : Fin m, pred i → ((dir_fn pts) i).1 / (h_b * s) ≤ hcred i ∧ ((dir_fn pts) i).2 / (m_b * s) ≤ vcred i) →
      ((HighAll.filter pred).card : ℝ) ≤
        ∑ i ∈ HighAll.filter pred, (hcred i + vcred i) +
        P_fn h_b m_b s * s ^ 2 +
        ∑ vl ∈ (smallDirs_fn s pts), ((((High_fn s pts) vl).filter pred).card - 1 : ℕ) := by
    intro pred h_b m_b hhb hmb hcred_lb
    let HB := HighAll.filter pred
    let Hdirs := HB.image (dir_fn pts)
    have hcard_eq : HB.card = ∑ vl ∈ Hdirs, (((High_fn s pts) vl).filter pred).card := by
      have : HB = Hdirs.biUnion (fun vl => ((High_fn s pts) vl).filter pred) := by
        ext i; simp only [HB, Hdirs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, HighAll]
        constructor
        · rintro ⟨⟨vl, hvl, hiH⟩, hp⟩
          have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hiH).1).2
          exact ⟨vl, ⟨i, ⟨⟨vl, hvl, hiH⟩, hp⟩, hd⟩, hiH, hp⟩
        · rintro ⟨vl, ⟨i', ⟨⟨vl', hvl', hi'⟩, _⟩, hd'⟩, hiH, hp⟩
          exact ⟨⟨vl, by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).2
            rw [this] at hd'; rw [← hd']; exact hvl', hiH⟩, hp⟩
      conv_lhs => rw [this]
      rw [Finset.card_biUnion]
      intro vl1 _ vl2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro i h1 h2
      exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2)
    have hsum_dir : ∑ i ∈ HB, (hcred i + vcred i) ≥
        ∑ vl ∈ Hdirs, ∑ i ∈ ((High_fn s pts) vl).filter pred, (hcred i + vcred i) := by
      have hdisj : ∀ vl1 ∈ Hdirs, ∀ vl2 ∈ Hdirs, vl1 ≠ vl2 →
          Disjoint (((High_fn s pts) vl1).filter pred) (((High_fn s pts) vl2).filter pred) := by
        intro vl1 _ vl2 _ hne; rw [Finset.disjoint_left]; intro i h1 h2
        exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2)
      rw [ge_iff_le, ← Finset.sum_biUnion hdisj]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => add_nonneg
        (by dsimp [hcred, ovl]; positivity)
        (by dsimp [vcred]; split_ifs <;> positivity))
      apply Finset.biUnion_subset.mpr; intro vl hvl i hi
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hvl
      have ⟨hi'H, _⟩ := Finset.mem_filter.mp hi'
      obtain ⟨vl', hvl', hi'H'⟩ := Finset.mem_biUnion.mp hi'H
      have hd' := (Finset.mem_filter.mp (Finset.mem_filter.mp hi'H').1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨(dir_fn pts) i', by rw [hd']; exact hvl', (Finset.mem_filter.mp hi).1⟩, (Finset.mem_filter.mp hi).2⟩
    have hper_dir : ∀ vl ∈ Hdirs,
        ((((High_fn s pts) vl).filter pred).card : ℝ) ≤
          ∑ i ∈ ((High_fn s pts) vl).filter pred, (hcred i + vcred i) +
          max 0 (1 - (vl.1 : ℝ) / (h_b * s) - (vl.2 : ℝ) / (m_b * s)) +
          ((((High_fn s pts) vl).filter pred).card - 1 : ℕ) := by
      intro vl hvl
      set Hvl := ((High_fn s pts) vl).filter pred
      have hne : Hvl.Nonempty := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvl
        have ⟨hiH, hp⟩ := Finset.mem_filter.mp hi
        obtain ⟨vl', _, hiH'⟩ := Finset.mem_biUnion.mp hiH
        have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hiH').1).2
        exact ⟨i, Finset.mem_filter.mpr ⟨by rw [hd]; exact hiH', hp⟩⟩
      obtain ⟨i0, hi0⟩ := hne
      have ⟨hcr0, vcr0⟩ := hcred_lb i0 (Finset.mem_filter.mp hi0).2
      have hdi0 : (dir_fn pts) i0 = vl := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi0).1).1).2
      rw [hdi0] at hcr0 vcr0
      have hcr_nn : ∀ i : Fin m, 0 ≤ hcred i + vcred i := fun i => add_nonneg
        (by dsimp [hcred, ovl]; positivity) (by dsimp [vcred]; split_ifs <;> positivity)
      have h1 : hcred i0 + vcred i0 ≤ ∑ i ∈ Hvl, (hcred i + vcred i) :=
        Finset.single_le_sum (fun i _ => hcr_nn i) hi0
      have hcard_ge1 : 1 ≤ Hvl.card := Finset.card_pos.mpr ⟨i0, hi0⟩
      have hsub_cast : (Hvl.card : ℝ) = 1 + ((Hvl.card - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hcard_ge1]; ring
      have hdef : (1 : ℝ) ≤ hcred i0 + vcred i0 + max 0 (1 - (vl.1 : ℝ) / (h_b * s) - (vl.2 : ℝ) / (m_b * s)) := by
        linarith only [hcr0, vcr0, le_max_right 0 (1 - (vl.1 : ℝ) / (h_b * s) - (vl.2 : ℝ) / (m_b * s))]
      linarith only [h1, hsub_cast, hdef]
    have hHdirs_sub : Hdirs ⊆ (smallDirs_fn s pts) := by
      intro vl hvl
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvl
      obtain ⟨vl', hvl', hiH'⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hi).1
      have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hiH').1).2
      rw [hd]; exact hvl'
    have hP_le := band_deficit_sum_le hhb hmb hs_pos Hdirs (fun vl hvl => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hHdirs_sub hvl)
      have hp := hdir_prop i; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩)
    rw [hcard_eq, Nat.cast_sum]
    calc ∑ vl ∈ Hdirs, ((((High_fn s pts) vl).filter pred).card : ℝ)
        ≤ ∑ vl ∈ Hdirs, (∑ i ∈ ((High_fn s pts) vl).filter pred, (hcred i + vcred i) +
            max 0 (1 - (vl.1 : ℝ) / (h_b * s) - (vl.2 : ℝ) / (m_b * s)) +
            ((((High_fn s pts) vl).filter pred).card - 1 : ℕ)) := Finset.sum_le_sum hper_dir
      _ = ∑ vl ∈ Hdirs, ∑ i ∈ ((High_fn s pts) vl).filter pred, (hcred i + vcred i) +
          ∑ vl ∈ Hdirs, max 0 (1 - (vl.1 : ℝ) / (h_b * s) - (vl.2 : ℝ) / (m_b * s)) +
          ∑ vl ∈ Hdirs, ((((High_fn s pts) vl).filter pred).card - 1 : ℕ) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Nat.cast_sum]
      _ ≤ ∑ i ∈ HB, (hcred i + vcred i) + P_fn h_b m_b s * s ^ 2 +
          ∑ vl ∈ (smallDirs_fn s pts), ((((High_fn s pts) vl).filter pred).card - 1 : ℕ) := by
          have hex_r : (∑ vl ∈ Hdirs, (((((High_fn s pts) vl).filter pred).card - 1 : ℕ) : ℝ)) ≤
              (∑ vl ∈ (smallDirs_fn s pts), (((((High_fn s pts) vl).filter pred).card - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hHdirs_sub (fun _ _ _ => Nat.cast_nonneg _)
          have hP_le' : ∑ vl ∈ Hdirs, max 0 (1 - (vl.1 : ℝ) / (h_b * s) - (vl.2 : ℝ) / (m_b * s)) ≤
              P_fn h_b m_b s * s ^ 2 := by
            have hcomm : s ^ 2 * (h_b ^ 2 * m_b / (6 * (h_b + m_b))) *
                (max 0 (1 + (1 / h_b - 1 / m_b) / (2 * s)) ^ 3 - max 0 (1 - 2 * (1 / h_b + 1 / m_b) / s) ^ 3 / 4) =
                P_fn h_b m_b s * s ^ 2 := by unfold P_fn; ring
            linarith only [hP_le, hcomm]
          have hsum_dir' : ∑ vl ∈ Hdirs, ∑ i ∈ ((High_fn s pts) vl).filter pred, (hcred i + vcred i) ≤
              ∑ i ∈ HB, (hcred i + vcred i) := hsum_dir
          rw [Nat.cast_sum, Nat.cast_sum]
          linarith only [hsum_dir', hP_le', hex_r]
  -- Apply hband_high to each of the 3 bands (note: ((High_fn s pts) vl ∩ B1), B2, B3 are pairwise disjoint!)
  have hHB_extra_sum : ∀ vl : ℕ × ℕ,
      ((((High_fn s pts) vl).filter inB1).card - 1) + ((((High_fn s pts) vl).filter inB2).card - 1) +
        ((((High_fn s pts) vl).filter inB3).card - 1) ≤ ((High_fn s pts) vl).card - 1 := by
    intro vl
    have hdisj12 : Disjoint (((High_fn s pts) vl).filter inB1) (((High_fn s pts) vl).filter inB2) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2.2
      have := hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
      linarith [show (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 by exact_mod_cast this]
    have hdisj13 : Disjoint (((High_fn s pts) vl).filter inB1) (((High_fn s pts) vl).filter inB3) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
      have := hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
      linarith [show (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 by exact_mod_cast this]
    have hdisj23 : Disjoint (((High_fn s pts) vl).filter inB2) (((High_fn s pts) vl).filter inB3) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have h1' := (Finset.mem_filter.mp h1).2.1; have h2' := (Finset.mem_filter.mp h2).2
      have := hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
      linarith [show (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 by exact_mod_cast this]
    have hsum_le : (((High_fn s pts) vl).filter inB1).card + (((High_fn s pts) vl).filter inB2).card +
        (((High_fn s pts) vl).filter inB3).card ≤ ((High_fn s pts) vl).card := by
      have hsub : ((High_fn s pts) vl).filter inB1 ∪ ((High_fn s pts) vl).filter inB2 ∪ ((High_fn s pts) vl).filter inB3 ⊆ (High_fn s pts) vl :=
        Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
      rw [← Finset.card_union_of_disjoint hdisj12,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)]
      exact Finset.card_le_card hsub
    -- Careful! (a - 1) + (b - 1) + (c - 1) ≤ a + b + c - 1 ALWAYS holds in ℕ!
    omega
  have hB1_cr : ∀ i : Fin m, inB1 i → ((dir_fn pts) i).1 / (3 * s) ≤ hcred i ∧ ((dir_fn pts) i).2 / (3 * s) ≤ vcred i := by
    intro i hi
    have hxy := (hpt_c_lt i.val (i.val + 1) (by omega) (by omega)).le
    have hxy' : (((ptAt_fn pts) i.val).1 : ℝ) ≤ ((ptAt_fn pts) (i.val + 1)).1 := Nat.cast_le.mpr hxy
    have h1 := (hpt_bounds ((ptAt_fn pts) (i.val + 1)) (by simp only [ptAt_fn, dif_pos (by omega : i.val + 1 < pts.length)]; exact List.get_mem _ _)).1
    have hdp := hdir_prop i
    constructor
    · have hovl : ovl c1 C ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 = ((eu_fn pts) i : ℝ) := by
        dsimp [ovl, eu_fn]
        have hi' : c1 ≤ (((ptAt_fn pts) i.val).1 : ℝ) := hi
        rw [min_eq_left h1, max_eq_left hi', max_eq_right (sub_nonneg.mpr hxy')]
        exact (Nat.cast_sub hxy).symm
      dsimp [hcred]; rw [hovl]
      have hd1 : ((dir_fn pts) i).1 / (3 * s) ≤ ((eu_fn pts) i : ℝ) / (3 * s) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdp.2.2.2.1) (by positivity)
      have hn2 : 0 ≤ ovl c2 c1 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (9 * s) := by
        dsimp [ovl]; positivity
      have hn3 : 0 ≤ ovl (C * B ^ ((1 : ℝ) / p)) c2 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (24 * s) := by
        dsimp [ovl]; positivity
      linarith only [hd1, hn2, hn3]
    · dsimp [vcred]; rw [if_pos hi]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hdp.2.2.2.2.1) (by positivity)
  have hB2_cr : ∀ i : Fin m, inB2 i → ((dir_fn pts) i).1 / (9 * s) ≤ hcred i ∧ ((dir_fn pts) i).2 / ((1 / 4) * s) ≤ vcred i := by
    intro i hi
    have hxy := (hpt_c_lt i.val (i.val + 1) (by omega) (by omega)).le
    have hxy' : (((ptAt_fn pts) i.val).1 : ℝ) ≤ ((ptAt_fn pts) (i.val + 1)).1 := Nat.cast_le.mpr hxy
    have hdp := hdir_prop i
    have hnot1 : ¬ inB1 i := fun h1 => by
      have hlt : (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 :=
        by exact_mod_cast hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
      linarith only [h1, hi.2, hlt]
    constructor
    · have hovl : ovl c2 c1 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 = ((eu_fn pts) i : ℝ) := by
        dsimp [ovl, eu_fn]
        rw [min_eq_left hi.2.le, max_eq_left hi.1, max_eq_right (sub_nonneg.mpr hxy')]
        exact (Nat.cast_sub hxy).symm
      dsimp [hcred]; rw [hovl]
      have hd1 : ((dir_fn pts) i).1 / (9 * s) ≤ ((eu_fn pts) i : ℝ) / (9 * s) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdp.2.2.2.1) (by positivity)
      have hn1 : 0 ≤ ovl c1 C ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (3 * s) := by
        dsimp [ovl]; positivity
      have hn3 : 0 ≤ ovl (C * B ^ ((1 : ℝ) / p)) c2 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (24 * s) := by
        dsimp [ovl]; positivity
      linarith only [hd1, hn1, hn3]
    · dsimp [vcred]; rw [if_neg hnot1, if_pos hi]
      rw [show ((dir_fn pts) i).2 / ((1 / 4) * s) = ((dir_fn pts) i).2 * 4 / s by field_simp]
      have hle : (((dir_fn pts) i).2 : ℝ) ≤ (ew_fn pts) i := by exact_mod_cast hdp.2.2.2.2.1
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by norm_num)) hs_pos.le
  have hB3_cr : ∀ i : Fin m, inB3 i → ((dir_fn pts) i).1 / (24 * s) ≤ hcred i ∧ ((dir_fn pts) i).2 / ((1 / 25) * s) ≤ vcred i := by
    intro i hi
    have hxy := (hpt_c_lt i.val (i.val + 1) (by omega) (by omega)).le
    have hxy' : (((ptAt_fn pts) i.val).1 : ℝ) ≤ ((ptAt_fn pts) (i.val + 1)).1 := Nat.cast_le.mpr hxy
    have h0 := hB_le_c i.val (by omega)
    have hdp := hdir_prop i
    have hnot1 : ¬ inB1 i := fun h1 => by
      have hlt : (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 :=
        by exact_mod_cast hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
      linarith only [h1, hi, hc2_lt_c1, hlt]
    have hnot2 : ¬ inB2 i := fun h2 => by
      have hlt : (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 :=
        by exact_mod_cast hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
      linarith only [hi, h2.1, hlt]
    constructor
    · have hovl : ovl (C * B ^ ((1 : ℝ) / p)) c2 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 = ((eu_fn pts) i : ℝ) := by
        dsimp [ovl, eu_fn]
        rw [min_eq_left hi.le, max_eq_left h0, max_eq_right (sub_nonneg.mpr hxy')]
        exact (Nat.cast_sub hxy).symm
      dsimp [hcred]; rw [hovl]
      have hd1 : ((dir_fn pts) i).1 / (24 * s) ≤ ((eu_fn pts) i : ℝ) / (24 * s) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdp.2.2.2.1) (by positivity)
      have hn1 : 0 ≤ ovl c1 C ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (3 * s) := by
        dsimp [ovl]; positivity
      have hn2 : 0 ≤ ovl c2 c1 ((ptAt_fn pts) i.val).1 ((ptAt_fn pts) (i.val + 1)).1 / (9 * s) := by
        dsimp [ovl]; positivity
      linarith only [hd1, hn1, hn2]
    · dsimp [vcred]; rw [if_neg hnot1, if_neg hnot2, if_pos hi]
      rw [show ((dir_fn pts) i).2 / ((1 / 25) * s) = ((dir_fn pts) i).2 * 25 / s by field_simp]
      have hle : (((dir_fn pts) i).2 : ℝ) ≤ (ew_fn pts) i := by exact_mod_cast hdp.2.2.2.2.1
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by norm_num)) hs_pos.le
  have hbh1 := hband_high inB1 3 3 (by norm_num) (by norm_num) hB1_cr
  have hbh2 := hband_high inB2 9 (1 / 4) (by norm_num) (by norm_num) hB2_cr
  have hbh3 := hband_high inB3 24 (1 / 25) (by norm_num) (by norm_num) hB3_cr
  have hextra := extra_highest_edges_pair_le hs_ge hT_49 hT_le1 (smallDirs_fn s pts) (fun vl => ((High_fn s pts) vl).card)
    (fun vl hvl => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvl
      exact ⟨(hdir_prop i).1, (hdir_prop i).2.1, (Finset.mem_filter.mp hi).2.2⟩)
    hcurv
  have hLong_Low : ((Long_fn s pts).card : ℝ) + (LowAll.card : ℝ) ≤ ∑ i ∈ (Long_fn s pts), (hcred i + vcred i) := by
    have hL_cr : ∀ i ∈ (Long_fn s pts), 1 + ((eu_fn pts) i : ℝ) / (48 * s) ≤ hcred i + vcred i := by
      intro i hi
      have hgt : 48 * s < ((eu_fn pts) i : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hi).2
      have h1 := hhcred_ge_24 i
      have hv_nn : 0 ≤ vcred i := by dsimp [vcred]; split_ifs <;> positivity
      have hge1 : 1 ≤ ((eu_fn pts) i : ℝ) / (48 * s) := (one_le_div (by positivity)).mpr hgt.le
      have h2eq : ((eu_fn pts) i : ℝ) / (48 * s) + ((eu_fn pts) i : ℝ) / (48 * s) = ((eu_fn pts) i : ℝ) / (24 * s) := by
        ring
      linarith only [hge1, h2eq, h1, hv_nn]
    have hsum_L := Finset.sum_le_sum hL_cr
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_L
    have hLow_eq : (LowAll.card : ℝ) = ∑ vl ∈ (smallDirs_fn s pts), (((Low_fn s pts) vl).card : ℝ) := by
      rw [show LowAll = (smallDirs_fn s pts).biUnion (Low_fn s pts) from rfl, Finset.card_biUnion hLow_disj, Nat.cast_sum]
    have hlow_bound' : ∑ vl ∈ (smallDirs_fn s pts), (((Low_fn s pts) vl).card : ℝ) ≤
        ∑ i ∈ (Long_fn s pts), ((eu_fn pts) i : ℝ) / (48 * s) := by
      simpa only [Nat.cast_sum] using hlow_bound
    linarith only [hsum_L, hLow_eq, hlow_bound']
  have hBig_cr : ((BigDir_fn s pts).card : ℝ) ≤ ∑ i ∈ (BigDir_fn s pts), (hcred i + vcred i) := by
    calc ((BigDir_fn s pts).card : ℝ) = ∑ _i ∈ (BigDir_fn s pts), (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ (BigDir_fn s pts), (hcred i + vcred i) := Finset.sum_le_sum fun i hi => by
          have hgt : 24 * s < (((dir_fn pts) i).1 : ℝ) := (Finset.mem_filter.mp hi).2.2
          have hle := (hdir_prop i).2.2.2.1
          have hv_nn : 0 ≤ vcred i := by dsimp [vcred]; split_ifs <;> positivity
          have hh1 : 1 ≤ ((eu_fn pts) i : ℝ) / (24 * s) := by
            rw [one_le_div (by positivity)]; exact hgt.le.trans (by exact_mod_cast hle)
          linarith [hhcred_ge_24 i]
  -- Combine disjoint credit sums over (Long_fn s pts), (BigDir_fn s pts), HighAll ∩ B1, B2, B3
  have hcr_total : ∑ i ∈ (Long_fn s pts), (hcred i + vcred i) + ∑ i ∈ (BigDir_fn s pts), (hcred i + vcred i) +
      ∑ i ∈ HighAll.filter inB1, (hcred i + vcred i) +
      ∑ i ∈ HighAll.filter inB2, (hcred i + vcred i) +
      ∑ i ∈ HighAll.filter inB3, (hcred i + vcred i) ≤ ∑ i : Fin m, (hcred i + vcred i) := by
    have hnn : ∀ i : Fin m, 0 ≤ hcred i + vcred i := fun i => add_nonneg
      (by dsimp [hcred]; positivity) (by dsimp [vcred]; split_ifs <;> positivity)
    have hd_LB : Disjoint (Long_fn s pts) (BigDir_fn s pts) := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
    have hd_LH : Disjoint (Long_fn s pts) HighAll := Finset.disjoint_left.mpr fun i h1 h2 => by
      obtain ⟨vl, _, hiH⟩ := Finset.mem_biUnion.mp h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hiH).1).1).2.1
    have hd_BH : Disjoint (BigDir_fn s pts) HighAll := Finset.disjoint_left.mpr fun i h1 h2 => by
      obtain ⟨vl, _, hiH⟩ := Finset.mem_biUnion.mp h2
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hiH).1).1).2.2
      linarith
    have hd_12 : Disjoint (HighAll.filter inB1) (HighAll.filter inB2) := Finset.disjoint_left.mpr fun i h1 h2 => by
      have := hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.2,
                show (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 by exact_mod_cast this]
    have hd_13 : Disjoint (HighAll.filter inB1) (HighAll.filter inB3) := Finset.disjoint_left.mpr fun i h1 h2 => by
      have := hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2,
                show (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 by exact_mod_cast this]
    have hd_23 : Disjoint (HighAll.filter inB2) (HighAll.filter inB3) := Finset.disjoint_left.mpr fun i h1 h2 => by
      have := hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
      linarith [(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2,
                show (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 by exact_mod_cast this]
    have hdisj_all :
        ∑ i ∈ (Long_fn s pts) ∪ (BigDir_fn s pts) ∪ HighAll.filter inB1 ∪ HighAll.filter inB2 ∪ HighAll.filter inB3,
          (hcred i + vcred i) =
        ∑ i ∈ (Long_fn s pts), (hcred i + vcred i) + ∑ i ∈ (BigDir_fn s pts), (hcred i + vcred i) +
        ∑ i ∈ HighAll.filter inB1, (hcred i + vcred i) +
        ∑ i ∈ HighAll.filter inB2, (hcred i + vcred i) +
        ∑ i ∈ HighAll.filter inB3, (hcred i + vcred i) := by
      rw [Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union hd_LB]
      · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd_LH,
          Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd_BH⟩
      · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd_LH,
           Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd_BH⟩, hd_12⟩
      · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd_LH,
           Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hd_BH⟩, hd_13⟩, hd_23⟩
    rw [← hdisj_all]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hnn i)
  have hm_card : (m : ℝ) ≤ (Long_fn s pts).card + (BigDir_fn s pts).card + Cross.card + LowAll.card +
      (HighAll.filter inB1).card + (HighAll.filter inB2).card + (HighAll.filter inB3).card := by
    have := Finset.card_le_card huniv_sub
    have h1 := Finset.card_union_le ((Long_fn s pts) ∪ (BigDir_fn s pts) ∪ Cross ∪ LowAll)
      (HighAll.filter inB1 ∪ HighAll.filter inB2 ∪ HighAll.filter inB3)
    have h2 := Finset.card_union_le ((Long_fn s pts) ∪ (BigDir_fn s pts) ∪ Cross) LowAll
    have h3 := Finset.card_union_le ((Long_fn s pts) ∪ (BigDir_fn s pts)) Cross
    have h4 := Finset.card_union_le (Long_fn s pts) (BigDir_fn s pts)
    have h5 := Finset.card_union_le (HighAll.filter inB1 ∪ HighAll.filter inB2) (HighAll.filter inB3)
    have h6 := Finset.card_union_le (HighAll.filter inB1) (HighAll.filter inB2)
    have hfin : m ≤ (Long_fn s pts).card + (BigDir_fn s pts).card + Cross.card + LowAll.card +
        (HighAll.filter inB1).card + (HighAll.filter inB2).card + (HighAll.filter inB3).card := by
      have : (Finset.univ : Finset (Fin m)).card = m := Finset.card_fin m
      omega
    exact_mod_cast hfin
  have hex_tot : (∑ vl ∈ (smallDirs_fn s pts), ((((High_fn s pts) vl).filter inB1).card - 1 : ℕ) : ℝ) +
      (∑ vl ∈ (smallDirs_fn s pts), ((((High_fn s pts) vl).filter inB2).card - 1 : ℕ) : ℝ) +
      (∑ vl ∈ (smallDirs_fn s pts), ((((High_fn s pts) vl).filter inB3).card - 1 : ℕ) : ℝ) ≤
      (∑ vl ∈ (smallDirs_fn s pts), (((High_fn s pts) vl).card - 1 : ℕ) : ℝ) := by
    have hnat : ∑ vl ∈ (smallDirs_fn s pts), ((((High_fn s pts) vl).filter inB1).card - 1) +
        ∑ vl ∈ (smallDirs_fn s pts), ((((High_fn s pts) vl).filter inB2).card - 1) +
        ∑ vl ∈ (smallDirs_fn s pts), ((((High_fn s pts) vl).filter inB3).card - 1) ≤
        ∑ vl ∈ (smallDirs_fn s pts), (((High_fn s pts) vl).card - 1) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun vl _ => hHB_extra_sum vl
    exact_mod_cast hnat
  have hsum_hv : ∑ i : Fin m, (hcred i + vcred i) = ∑ i : Fin m, hcred i + ∑ i : Fin m, vcred i :=
    Finset.sum_add_distrib
  rw [hlen]; push_cast
  have hCross_r : (Cross.card : ℝ) ≤ 2 := by exact_mod_cast hCross_le2
  simp only [Nat.cast_sum] at hbh1 hbh2 hbh3
  have hP_dist : (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) * s ^ 2 =
      P_fn 3 3 s * s ^ 2 + P_fn 9 (1 / 4) s * s ^ 2 + P_fn 24 (1 / 25) s * s ^ 2 := by ring
  have hstep_A : (m : ℝ) ≤
      ((Long_fn s pts).card : ℝ) + (LowAll.card : ℝ) + ((BigDir_fn s pts).card : ℝ) +
      ((HighAll.filter inB1).card : ℝ) + ((HighAll.filter inB2).card : ℝ) + ((HighAll.filter inB3).card : ℝ) +
      (Cross.card : ℝ) := by
    have hr : ((Long_fn s pts).card : ℝ) + ((BigDir_fn s pts).card : ℝ) + (Cross.card : ℝ) + (LowAll.card : ℝ) +
        ((HighAll.filter inB1).card : ℝ) + ((HighAll.filter inB2).card : ℝ) + ((HighAll.filter inB3).card : ℝ) =
        ((Long_fn s pts).card : ℝ) + (LowAll.card : ℝ) + ((BigDir_fn s pts).card : ℝ) +
        ((HighAll.filter inB1).card : ℝ) + ((HighAll.filter inB2).card : ℝ) + ((HighAll.filter inB3).card : ℝ) +
        (Cross.card : ℝ) := by ring
    exact hm_card.trans_eq hr
  have hstep_B :
      ((Long_fn s pts).card : ℝ) + (LowAll.card : ℝ) + ((BigDir_fn s pts).card : ℝ) +
      ((HighAll.filter inB1).card : ℝ) + ((HighAll.filter inB2).card : ℝ) + ((HighAll.filter inB3).card : ℝ) +
      (Cross.card : ℝ) ≤
      (∑ i ∈ (Long_fn s pts), (hcred i + vcred i) + ∑ i ∈ (BigDir_fn s pts), (hcred i + vcred i) +
       ∑ i ∈ HighAll.filter inB1, (hcred i + vcred i) +
       ∑ i ∈ HighAll.filter inB2, (hcred i + vcred i) +
       ∑ i ∈ HighAll.filter inB3, (hcred i + vcred i)) +
      (P_fn 3 3 s * s ^ 2 + P_fn 9 (1 / 4) s * s ^ 2 + P_fn 24 (1 / 25) s * s ^ 2) +
      ((∑ vl ∈ smallDirs_fn s pts, (((((High_fn s pts) vl).filter inB1).card - 1 : ℕ) : ℝ)) +
       (∑ vl ∈ smallDirs_fn s pts, (((((High_fn s pts) vl).filter inB2).card - 1 : ℕ) : ℝ)) +
       (∑ vl ∈ smallDirs_fn s pts, (((((High_fn s pts) vl).filter inB3).card - 1 : ℕ) : ℝ))) + 2 := by
    have ha := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hLong_Low hBig_cr) hbh1) hbh2) hbh3) hCross_r
    have hfiltB2 : @Finset.filter (Fin m) inB2 (fun a => Classical.propDecidable (inB2 a)) HighAll =
        HighAll.filter inB2 := by ext x; simp only [Finset.mem_filter]
    have hfiltB2_x : ∀ vl, @Finset.filter (Fin m) inB2 (fun a => Classical.propDecidable (inB2 a)) (High_fn s pts vl) =
        (High_fn s pts vl).filter inB2 := fun _ => by ext x; simp only [Finset.mem_filter]
    simp_rw [hfiltB2, hfiltB2_x] at ha
    refine le_trans ha (le_of_eq ?_)
    ring
  have hstep_C :
      (∑ i ∈ (Long_fn s pts), (hcred i + vcred i) + ∑ i ∈ (BigDir_fn s pts), (hcred i + vcred i) +
       ∑ i ∈ HighAll.filter inB1, (hcred i + vcred i) +
       ∑ i ∈ HighAll.filter inB2, (hcred i + vcred i) +
       ∑ i ∈ HighAll.filter inB3, (hcred i + vcred i)) +
      (P_fn 3 3 s * s ^ 2 + P_fn 9 (1 / 4) s * s ^ 2 + P_fn 24 (1 / 25) s * s ^ 2) +
      ((∑ vl ∈ smallDirs_fn s pts, (((((High_fn s pts) vl).filter inB1).card - 1 : ℕ) : ℝ)) +
       (∑ vl ∈ smallDirs_fn s pts, (((((High_fn s pts) vl).filter inB2).card - 1 : ℕ) : ℝ)) +
       (∑ vl ∈ smallDirs_fn s pts, (((((High_fn s pts) vl).filter inB3).card - 1 : ℕ) : ℝ))) + 2 ≤
      (∑ i : Fin m, hcred i + ∑ i : Fin m, vcred i) +
      (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) * s ^ 2 +
      (388 : ℝ) / 1000 * (s ^ 2 / T) + 2 := by
    rw [← hsum_hv, hP_dist]
    have hx := hex_tot.trans hextra
    exact add_le_add_left (add_le_add (add_le_add_left hcr_total _) hx) 2
  have hstep_D :
      (∑ i : Fin m, hcred i + ∑ i : Fin m, vcred i) +
      (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) * s ^ 2 +
      (388 : ℝ) / 1000 * (s ^ 2 / T) + 2 ≤
      ((C * (1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
        C * (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
        C * (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s)) +
       ((C * ((2 - β₁) ^ ((1 : ℝ) / p) - 1) + δ) / (3 * s) +
        (C * ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) + δ) * 4 / s +
        (C * ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) + δ) * 25 / s)) +
      (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) * s ^ 2 +
      (388 : ℝ) / 1000 * (s ^ 2 / T) + 2 :=
    add_le_add_left (add_le_add_left (add_le_add_left (add_le_add hhcred_sum hvcred_sum) _) _) 2
  have htot := hstep_A.trans (hstep_B.trans (hstep_C.trans hstep_D))
  exact (add_le_add_left htot 1).trans_eq (by ring)


set_option maxHeartbeats 600000 in
/-- For a single active pair `(a, b)` with `s ≥ 4`, given its sorted retained points
    `pts = [(c₀, d₀), ..., (c_m, d_m)]` (`pts.length = m + 1`),
    bound `pts.length` by:
      `3 + horiz_credit + vert_credit + ∑_{k=1..3} band_deficit_k + extra_highest_edges`. -/
lemma pair_retained_count_bound {p e : ℕ} (hp : 21 ≤ p) (he : 16 ≤ e)
    {s : ℝ} (hs3 : s ^ 3 = (e : ℝ) / (p : ℝ)) (hs_ge : 4 ≤ s)
    (a b : ℕ) (hab : a ≤ b)
    (pts : List (ℕ × ℕ)) (hpts_ne : pts.length ≥ 1)
    (hpts_mem : ∀ pt ∈ pts, b ≤ pt.1 ∧ pt.1 ≤ pt.2 ∧ pt.2 < e ∧
      (e : ℝ) ^ p ≤ (a : ℝ) ^ p + (b : ℝ) ^ p + (pt.1 : ℝ) ^ p + (pt.2 : ℝ) ^ p ∧
      (a : ℝ) ^ p + (b : ℝ) ^ p + (pt.1 : ℝ) ^ p + (pt.2 : ℝ) ^ p ≤
        (e : ℝ) ^ p + (e : ℝ) ^ p / (400 * s ^ 4))
    (hpts_d_anti : ∀ i j : Fin pts.length, i < j → (pts.get j).2 < (pts.get i).2) :
    let E : ℝ := (e : ℝ)
    let Δ : ℝ := E ^ p / (400 * s ^ 4)
    let T : ℝ := 1 - ((a : ℝ) ^ p + (b : ℝ) ^ p) / E ^ p
    let C : ℝ := ((T * E ^ p + Δ) / 2) ^ ((1 : ℝ) / p)
    let β₁ : ℝ := ((10 : ℝ) / 11) ^ 21
    let β₂ : ℝ := ((26 : ℝ) / 33) ^ 21
    let B : ℝ := 1 / (3 * (s ^ 3 + 1))
    (49 : ℝ) / 100 ≤ T ∧ T ≤ 1 ∧ C < E ∧
    (pts.length : ℝ) ≤
      3 +
      (C * (1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
       C * (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
       C * (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s)) +
      ((C * ((2 - β₁) ^ ((1 : ℝ) / p) - 1) + 1 / (100 * s)) / (3 * s) +
       (C * ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) + 1 / (100 * s)) * 4 / s +
       (C * ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) + 1 / (100 * s)) * 25 / s) +
      (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) * s ^ 2 +
      (388 : ℝ) / 1000 * (s ^ 2 / T) := by
  intro E Δ T C β₁ β₂ B
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_r : (21 : ℝ) ≤ p := by exact_mod_cast hp
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have hs_pos : 0 < s := by linarith
  have hE_eq : E = p * s ^ 3 := by dsimp [E]; rw [hs3]; field_simp
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  set δ : ℝ := 1 / (100 * s)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 400 := by
    dsimp [δ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hΔ_div : Δ / E ^ p = 1 / (400 * s ^ 4) := by
    have hEp : E ^ p ≠ 0 := (pow_pos he_pos p).ne'
    dsimp [Δ]; field_simp [hEp]
  -- Pick first point to establish T, C bounds
  let p0 := pts.get ⟨0, by omega⟩
  have hp0 := hpts_mem p0 (List.get_mem _ _)
  have hT_lb : (1 - Δ / E ^ p) / 2 ≤ T := by
    have h1 : (a : ℝ) ^ p ≤ (p0.1 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hab.trans hp0.1)) p
    have h2 : (b : ℝ) ^ p ≤ (p0.2 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hp0.1.trans hp0.2.1)) p
    have hhi := hp0.2.2.2.2
    have : 2 * ((a : ℝ) ^ p + (b : ℝ) ^ p) ≤ E ^ p + Δ := by linarith
    dsimp [T]
    have hEp : E ^ p ≠ 0 := (pow_pos he_pos p).ne'
    have hdiv : 2 * ((a : ℝ) ^ p + (b : ℝ) ^ p) / E ^ p ≤ (E ^ p + Δ) / E ^ p :=
      div_le_div_of_nonneg_right this (pow_pos he_pos p).le
    have h1' : (E ^ p + Δ) / E ^ p = 1 + Δ / E ^ p := by field_simp [hEp]
    have h2' : 2 * ((a : ℝ) ^ p + (b : ℝ) ^ p) / E ^ p = 2 * (((a : ℝ) ^ p + (b : ℝ) ^ p) / E ^ p) := by ring
    linarith only [hdiv, h1', h2']
  have hT_49 : (49 : ℝ) / 100 ≤ T := by
    rw [hΔ_div] at hT_lb
    have hs4 : (256 : ℝ) ≤ s ^ 4 := by
      calc (256 : ℝ) = 4 ^ 4 := by norm_num
        _ ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs_ge 4
    have : 1 / (400 * s ^ 4) ≤ 1 / (400 * 256) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith only [hT_lb, this]
  have hT_le1 : T ≤ 1 := by
    dsimp [T]
    have : 0 ≤ ((a : ℝ) ^ p + (b : ℝ) ^ p) / E ^ p := by positivity
    linarith only [this]
  have hT_pos : 0 < T := by linarith only [hT_49]
  have hCp : C ^ p = (T * E ^ p + Δ) / 2 := by
    dsimp [C]
    rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (by positivity)]
    simp [hp_pos.ne']
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hC_lt_E : C < E := by
    have hCp_lt : C ^ p < E ^ p := by
      rw [hCp]
      have h1 : (T * E ^ p + Δ) / 2 ≤ (E ^ p + Δ) / 2 := by
        have := mul_le_mul_of_nonneg_right hT_le1 (pow_pos he_pos p).le
        linarith only [this]
      have h2 : Δ < E ^ p := by
        rw [← div_lt_one (pow_pos he_pos p), hΔ_div]
        have hs4 : (256 : ℝ) ≤ s ^ 4 := by
          calc (256 : ℝ) = 4 ^ 4 := by norm_num
            _ ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs_ge 4
        rw [div_lt_one (by positivity)]; linarith only [hs4]
      linarith only [h1, h2]
    by_contra hge; push Not at hge
    exact hCp_lt.not_ge (pow_le_pow_left₀ he_pos.le hge p)
  have hTE_eq : T * E ^ p = E ^ p - (a : ℝ) ^ p - (b : ℝ) ^ p := by
    have hEp : E ^ p ≠ 0 := (pow_pos he_pos p).ne'
    dsimp [T]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hEp]; ring
  -- Per-point properties: c ≤ C, D(c) - δ ≤ d ≤ D(c), d^p ≥ E^p/4, d^p ≥ T*E^p/2, c^p ≥ B*E^p
  have hpt_bounds : ∀ pt ∈ pts,
      (pt.1 : ℝ) ≤ C ∧
      Dfn p C (pt.1 : ℝ) - δ ≤ (pt.2 : ℝ) ∧
      (pt.2 : ℝ) ≤ Dfn p C (pt.1 : ℝ) ∧
      E ^ p / 4 ≤ (pt.2 : ℝ) ^ p ∧
      T * E ^ p / 2 ≤ (pt.2 : ℝ) ^ p ∧
      B * E ^ p ≤ (pt.1 : ℝ) ^ p ∧
      B * C ^ p ≤ (pt.1 : ℝ) ^ p ∧
      1 ≤ pt.1 := by
    intro pt hpt
    have sp := hpts_mem pt hpt
    have hcd_sum_lo : T * E ^ p ≤ (pt.1 : ℝ) ^ p + (pt.2 : ℝ) ^ p := by
      linarith only [hTE_eq, sp.2.2.2.1]
    have hcd_sum_hi : (pt.1 : ℝ) ^ p + (pt.2 : ℝ) ^ p ≤ 2 * C ^ p := by
      linarith only [hCp, hTE_eq, sp.2.2.2.2]
    have hc_le_C : (pt.1 : ℝ) ≤ C := by
      have hcp : (pt.1 : ℝ) ^ p ≤ C ^ p := by
        have := pow_le_pow_left₀ (by positivity) (by exact_mod_cast sp.2.1 : (pt.1 : ℝ) ≤ pt.2) p
        linarith only [this, hcd_sum_hi]
      by_contra hgt; push Not at hgt
      exact hcp.not_gt (pow_lt_pow_left₀ hgt hC_pos.le (by omega))
    have hd_le_D : (pt.2 : ℝ) ≤ Dfn p C (pt.1 : ℝ) := by
      apply le_rpow_inv_of_pow_le (by omega) (by positivity)
      linarith only [hcd_sum_hi]
    have h4d : E ^ p / 4 ≤ (pt.2 : ℝ) ^ p := by
      have h1 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hab.trans (sp.1.trans sp.2.1)) : (a : ℝ) ≤ pt.2) p
      have h2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (sp.1.trans sp.2.1) : (b : ℝ) ≤ pt.2) p
      have h3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast sp.2.1 : (pt.1 : ℝ) ≤ pt.2) p
      linarith only [h1, h2, h3, sp.2.2.2.1]
    have hTd : T * E ^ p / 2 ≤ (pt.2 : ℝ) ^ p := by
      have h3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast sp.2.1 : (pt.1 : ℝ) ≤ pt.2) p
      linarith only [h3, hcd_sum_lo]
    have hd_ge_D : Dfn p C (pt.1 : ℝ) - δ ≤ (pt.2 : ℝ) := by
      have hdiff_p : (Dfn p C (pt.1 : ℝ)) ^ p - (pt.2 : ℝ) ^ p ≤ Δ := by
        rw [Dfn_pow (by omega) hC_pos.le (by positivity) hc_le_C]
        linarith only [hCp, hTE_eq, sp.2.2.2.1]
      have hlo := (pow_sub_pow_bounds (by positivity) hd_le_D (by omega : 1 ≤ p)).1
      have hpowE : E ^ p = E * E ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
      have hpowd : (pt.2 : ℝ) ^ p = (pt.2 : ℝ) * (pt.2 : ℝ) ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p), pow_succ']
      have hpd_lb : (p : ℝ) * E ^ (p - 1) / 4 ≤ (p : ℝ) * (pt.2 : ℝ) ^ (p - 1) := by
        have hdE : (pt.2 : ℝ) ≤ E := by dsimp [E]; exact_mod_cast sp.2.2.1.le
        have h1 : E * (pt.2 : ℝ) ^ (p - 1) ≥ E ^ p / 4 := by
          calc E * (pt.2 : ℝ) ^ (p - 1) ≥ (pt.2 : ℝ) * (pt.2 : ℝ) ^ (p - 1) :=
                mul_le_mul_of_nonneg_right hdE (by positivity)
            _ = (pt.2 : ℝ) ^ p := hpowd.symm
            _ ≥ E ^ p / 4 := h4d
        rw [hpowE] at h1
        have h2 : E ^ (p - 1) / 4 ≤ (pt.2 : ℝ) ^ (p - 1) := by
          have : E * (E ^ (p - 1) / 4) ≤ E * (pt.2 : ℝ) ^ (p - 1) := by linarith only [h1]
          exact le_of_mul_le_mul_left this he_pos
        have h3 := mul_le_mul_of_nonneg_left h2 hp_pos.le
        linarith only [h3]
      have hδ_eq : Δ / ((p : ℝ) * E ^ (p - 1) / 4) = δ := by
        dsimp [Δ, δ]; rw [hpowE, hE_eq]
        have hEp1 : E ^ (p - 1) ≠ 0 := (pow_pos he_pos (p - 1)).ne'
        field_simp [hEp1]; ring
      have hmul1 := mul_le_mul_of_nonneg_right hpd_lb (sub_nonneg.mpr hd_le_D)
      have hbd : (p : ℝ) * E ^ (p - 1) / 4 * (Dfn p C (pt.1 : ℝ) - (pt.2 : ℝ)) ≤ Δ := by
        linarith only [hmul1, hlo, hdiff_p]
      rw [← hδ_eq]
      have hpos_den : 0 < (p : ℝ) * E ^ (p - 1) / 4 := by positivity
      have hdiv := (le_div_iff₀' hpos_den).mpr hbd
      linarith only [hdiv]
    have hc_B : B * E ^ p ≤ (pt.1 : ℝ) ^ p := by
      have hd_le : (pt.2 : ℝ) ≤ E - 1 := by
        have : pt.2 ≤ e - 1 := by omega
        have hcast : ((e - 1 : ℕ) : ℝ) = E - 1 := by dsimp [E]; simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ e)
        exact (show (pt.2 : ℝ) ≤ (e - 1 : ℕ) by exact_mod_cast this).trans_eq hcast
      have h3c : E ^ p - (E - 1) ^ p ≤ 3 * (pt.1 : ℝ) ^ p := by
        have h1 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hab.trans sp.1) : (a : ℝ) ≤ pt.1) p
        have h2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast sp.1 : (b : ℝ) ≤ pt.1) p
        have h3 := pow_le_pow_left₀ (by positivity) hd_le p
        linarith only [h1, h2, h3, sp.2.2.2.1]
      have hber := one_sub_pow_ge (u := 1 / E) (by positivity)
        (by rw [div_le_one he_pos]; exact_mod_cast (by omega : 1 ≤ e)) p
      have hrew : (1 - 1 / E) ^ p = (E - 1) ^ p / E ^ p := by
        have hE_ne : E ≠ 0 := he_pos.ne'
        rw [← div_pow]; congr 1; field_simp [hE_ne]
      rw [hrew] at hber
      have hfrac : (p : ℝ) * (1 / E) / (1 + (p : ℝ) * (1 / E)) = 1 / (s ^ 3 + 1) := by
        rw [hE_eq]; field_simp
      rw [hfrac] at hber
      have hmul := mul_le_mul_of_nonneg_left hber (pow_nonneg he_pos.le p)
      have hEp : E ^ p ≠ 0 := (pow_pos he_pos p).ne'
      have hsimp : E ^ p * (1 - (E - 1) ^ p / E ^ p) = E ^ p - (E - 1) ^ p := by field_simp [hEp]
      rw [hsimp] at hmul
      have hB_eq : E ^ p * (1 / (s ^ 3 + 1)) = 3 * (B * E ^ p) := by dsimp [B]; field_simp
      linarith only [hmul, hB_eq, h3c]
    have hc_BC : B * C ^ p ≤ (pt.1 : ℝ) ^ p := by
      have : C ^ p ≤ E ^ p := pow_le_pow_left₀ hC_pos.le hC_lt_E.le p
      nlinarith [show 0 ≤ B by dsimp [B]; positivity]
    have hc_ge1 : 1 ≤ pt.1 := by
      by_contra h0; have : pt.1 = 0 := by omega
      simp [this, show p ≠ 0 by omega] at hc_B
      linarith [show 0 < B * E ^ p by dsimp [B]; positivity]
    exact ⟨hc_le_C, hd_ge_D, hd_le_D, h4d, hTd, hc_B, hc_BC, hc_ge1⟩
  -- Number of edges m := pts.length - 1
  set m : ℕ := pts.length - 1
  have hlen : pts.length = m + 1 := by omega
  -- Strict monotonicity of c and d along (ptAt_fn pts)
  have hpt_c_lt : ∀ i j : ℕ, i < j → j < pts.length → ((ptAt_fn pts) i).1 < ((ptAt_fn pts) j).1 := by
    intro i j hij hj
    simp only [ptAt_fn, dif_pos (lt_trans hij hj), dif_pos hj]
    have hd_lt : (pts.get ⟨j, hj⟩).2 < (pts.get ⟨i, lt_trans hij hj⟩).2 :=
      hpts_d_anti ⟨i, lt_trans hij hj⟩ ⟨j, hj⟩ hij
    have hb_i := hpt_bounds (pts.get ⟨i, lt_trans hij hj⟩) (List.get_mem _ _)
    have hb_j := hpt_bounds (pts.get ⟨j, hj⟩) (List.get_mem _ _)
    have hD_lt : Dfn p C (pts.get ⟨j, hj⟩).1 < Dfn p C (pts.get ⟨i, lt_trans hij hj⟩).1 := by
      have : ((pts.get ⟨j, hj⟩).2 : ℝ) + 1 ≤ (pts.get ⟨i, lt_trans hij hj⟩).2 := by exact_mod_cast hd_lt
      linarith only [hb_i.2.2.1, hb_j.2.1, hδ_le, this]
    by_contra hge; push Not at hge
    have hD_ge := Dfn_anti (p := p) (by omega) hC_pos.le (Nat.cast_nonneg (pts.get ⟨j, hj⟩).1) (by exact_mod_cast hge) hb_i.1
    linarith only [hD_lt, hD_ge]
  -- Edge definitions
  have heu_pos : ∀ i : Fin m, 1 ≤ (eu_fn pts) i := fun i => by
    have := hpt_c_lt i.val (i.val + 1) (by omega) (by omega)
    dsimp [eu_fn]; omega
  have hew_pos : ∀ i : Fin m, 1 ≤ (ew_fn pts) i := fun i => by
    have h1 : i.val < pts.length := by omega
    have h2 : i.val + 1 < pts.length := by omega
    have := hpts_d_anti ⟨i.val, h1⟩ ⟨i.val + 1, h2⟩ (by exact Nat.lt_succ_self _)
    simp only [ew_fn, ptAt_fn, dif_pos h1, dif_pos h2]; omega
  have hew_le_eu : ∀ i : Fin m, (ew_fn pts) i ≤ (eu_fn pts) i := fun i => by
    have h1 : i.val < pts.length := by omega
    have h2 : i.val + 1 < pts.length := by omega
    have hbi := hpt_bounds ((ptAt_fn pts) i.val) (by simp only [ptAt_fn, dif_pos h1]; exact List.get_mem _ _)
    have hbj := hpt_bounds ((ptAt_fn pts) (i.val + 1)) (by simp only [ptAt_fn, dif_pos h2]; exact List.get_mem _ _)
    have hclt := hpt_c_lt i.val (i.val + 1) (by omega) h2
    have hlip := Dfn_lipschitz (p := p) (by omega) hC_pos.le (Nat.cast_nonneg _) (by exact_mod_cast hclt.le) hbj.1
    have hreal : ((ew_fn pts) i : ℝ) < ((eu_fn pts) i : ℝ) + 1 := by
      dsimp [eu_fn, ew_fn]
      rw [Nat.cast_sub hclt.le, Nat.cast_sub (by have := hew_pos i; dsimp [ew_fn] at this; omega : ((ptAt_fn pts) (i.val + 1)).2 ≤ ((ptAt_fn pts) i.val).2)]
      linarith only [hbi.2.2.1, hbj.2.1, hlip, hδ_le]
    have : (ew_fn pts) i < (eu_fn pts) i + 1 := by exact_mod_cast hreal
    omega
  -- Short vs long edges
  have hdir_prop : ∀ i : Fin m,
      1 ≤ ((dir_fn pts) i).2 ∧ ((dir_fn pts) i).2 ≤ ((dir_fn pts) i).1 ∧ Nat.Coprime ((dir_fn pts) i).1 ((dir_fn pts) i).2 ∧
      ((dir_fn pts) i).1 ≤ (eu_fn pts) i ∧ ((dir_fn pts) i).2 ≤ (ew_fn pts) i ∧
      (eu_fn pts) i = (egcd_fn pts) i * ((dir_fn pts) i).1 ∧ (ew_fn pts) i = (egcd_fn pts) i * ((dir_fn pts) i).2 := by
    intro i
    have hu := heu_pos i
    have hw := hew_pos i
    have hle := hew_le_eu i
    have hg_pos : 0 < (egcd_fn pts) i := Nat.gcd_pos_of_pos_left _ hu
    have hdvdu : (egcd_fn pts) i ∣ (eu_fn pts) i := Nat.gcd_dvd_left _ _
    have hdvdw : (egcd_fn pts) i ∣ (ew_fn pts) i := Nat.gcd_dvd_right _ _
    have hequ : (eu_fn pts) i = (egcd_fn pts) i * ((dir_fn pts) i).1 := (Nat.mul_div_cancel' hdvdu).symm
    have heqw : (ew_fn pts) i = (egcd_fn pts) i * ((dir_fn pts) i).2 := (Nat.mul_div_cancel' hdvdw).symm
    refine ⟨?_, ?_, Nat.coprime_div_gcd_div_gcd hg_pos, Nat.div_le_self _ _, Nat.div_le_self _ _, hequ, heqw⟩
    · have : 0 < (ew_fn pts) i / (egcd_fn pts) i := Nat.div_pos (Nat.le_of_dvd hw hdvdw) hg_pos
      dsimp [dir_fn]; omega
    · dsimp [dir_fn]; exact Nat.div_le_div_right hle
  -- Slope monotonicity across all short edges
  have hslope_mono : ∀ i j : Fin m, i < j → (isShort_fn s pts) i → (isShort_fn s pts) j →
      (ew_fn pts) i * (eu_fn pts) j ≤ (ew_fn pts) j * (eu_fn pts) i := by
    intro i j hij hsi hsj
    have hi1 : i.val < pts.length := by omega
    have hi2 : i.val + 1 < pts.length := by omega
    have hj1 : j.val < pts.length := by omega
    have hj2 : j.val + 1 < pts.length := by omega
    have hbi1 := hpt_bounds ((ptAt_fn pts) i.val) (by simp only [ptAt_fn, dif_pos hi1]; exact List.get_mem _ _)
    have hbi2 := hpt_bounds ((ptAt_fn pts) (i.val + 1)) (by simp only [ptAt_fn, dif_pos hi2]; exact List.get_mem _ _)
    have hbj1 := hpt_bounds ((ptAt_fn pts) j.val) (by simp only [ptAt_fn, dif_pos hj1]; exact List.get_mem _ _)
    have hbj2 := hpt_bounds ((ptAt_fn pts) (j.val + 1)) (by simp only [ptAt_fn, dif_pos hj2]; exact List.get_mem _ _)
    have hc12 := hpt_c_lt i.val (i.val + 1) (by omega) hi2
    have hc34 := hpt_c_lt j.val (j.val + 1) (by omega) hj2
    have hc23 : ((ptAt_fn pts) (i.val + 1)).1 ≤ ((ptAt_fn pts) j.val).1 := by
      by_cases heq : i.val + 1 = j.val
      · rw [heq]
      · exact (hpt_c_lt (i.val + 1) j.val (by omega) hj1).le
    have hsec := Dfn_secant_le_four (p := p) (by omega) hC_pos.le (Nat.cast_nonneg ((ptAt_fn pts) i.val).1)
      (show (((ptAt_fn pts) i.val).1 : ℝ) < ((ptAt_fn pts) (i.val + 1)).1 by exact_mod_cast hc12)
      (show (((ptAt_fn pts) (i.val + 1)).1 : ℝ) ≤ ((ptAt_fn pts) j.val).1 by exact_mod_cast hc23)
      (show (((ptAt_fn pts) j.val).1 : ℝ) < ((ptAt_fn pts) (j.val + 1)).1 by exact_mod_cast hc34) hbj2.1
    have hui_r : ((eu_fn pts) i : ℝ) = (((ptAt_fn pts) (i.val + 1)).1 : ℝ) - ((ptAt_fn pts) i.val).1 := Nat.cast_sub hc12.le
    have hwi_r : ((ew_fn pts) i : ℝ) = (((ptAt_fn pts) i.val).2 : ℝ) - ((ptAt_fn pts) (i.val + 1)).2 :=
      Nat.cast_sub (by have := hew_pos i; dsimp [ew_fn] at this; omega)
    have huj_r : ((eu_fn pts) j : ℝ) = (((ptAt_fn pts) (j.val + 1)).1 : ℝ) - ((ptAt_fn pts) j.val).1 := Nat.cast_sub hc34.le
    have hwj_r : ((ew_fn pts) j : ℝ) = (((ptAt_fn pts) j.val).2 : ℝ) - ((ptAt_fn pts) (j.val + 1)).2 :=
      Nat.cast_sub (by have := hew_pos j; dsimp [ew_fn] at this; omega)
    have hwi_ub : ((ew_fn pts) i : ℝ) ≤ Dfn p C ((ptAt_fn pts) i.val).1 - Dfn p C ((ptAt_fn pts) (i.val + 1)).1 + δ := by
      linarith only [hwi_r, hbi1.2.2.1, hbi2.2.1]
    have hwj_lb : Dfn p C ((ptAt_fn pts) j.val).1 - Dfn p C ((ptAt_fn pts) (j.val + 1)).1 - δ ≤ ((ew_fn pts) j : ℝ) := by
      linarith only [hwj_r, hbj1.2.1, hbj2.2.2.1]
    have huip : (0 : ℝ) < (eu_fn pts) i := Nat.cast_pos.mpr (heu_pos i)
    have hujp : (0 : ℝ) < (eu_fn pts) j := Nat.cast_pos.mpr (heu_pos j)
    have hrat_le : ((ew_fn pts) i : ℝ) / (eu_fn pts) i - δ / (eu_fn pts) i ≤ ((ew_fn pts) j : ℝ) / (eu_fn pts) j + δ / (eu_fn pts) j := by
      have h1 : ((ew_fn pts) i : ℝ) / (eu_fn pts) i - δ / (eu_fn pts) i ≤ (Dfn p C ((ptAt_fn pts) i.val).1 - Dfn p C ((ptAt_fn pts) (i.val + 1)).1) / (eu_fn pts) i := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith only [hwi_ub]) huip.le
      have h2 : (Dfn p C ((ptAt_fn pts) j.val).1 - Dfn p C ((ptAt_fn pts) (j.val + 1)).1) / (eu_fn pts) j ≤ ((ew_fn pts) j : ℝ) / (eu_fn pts) j + δ / (eu_fn pts) j := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hwj_lb]) hujp.le
      rw [← hui_r, ← huj_r] at hsec
      have hsec' := neg_le_neg hsec
      rw [← neg_div, ← neg_div, neg_sub, neg_sub] at hsec'
      linarith only [h1, h2, hsec']
    have hcross : ((ew_fn pts) i : ℝ) * (eu_fn pts) j < ((ew_fn pts) j : ℝ) * (eu_fn pts) i + 1 := by
      have hmul := mul_le_mul_of_nonneg_right hrat_le (mul_pos huip hujp).le
      have hL : (((ew_fn pts) i : ℝ) / (eu_fn pts) i - δ / (eu_fn pts) i) * ((eu_fn pts) i * (eu_fn pts) j) = ((ew_fn pts) i : ℝ) * (eu_fn pts) j - δ * (eu_fn pts) j := by field_simp
      have hR : (((ew_fn pts) j : ℝ) / (eu_fn pts) j + δ / (eu_fn pts) j) * ((eu_fn pts) i * (eu_fn pts) j) = ((ew_fn pts) j : ℝ) * (eu_fn pts) i + δ * (eu_fn pts) i := by field_simp
      have hsum : δ * ((eu_fn pts) i + (eu_fn pts) j) < 1 := by
        dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
        dsimp [isShort_fn] at hsi hsj; linarith only [hsi, hsj, hs_pos]
      linarith only [hmul, hL, hR, hsum]
    have hnat : (ew_fn pts) i * (eu_fn pts) j < (ew_fn pts) j * (eu_fn pts) i + 1 := by exact_mod_cast hcross
    omega
  -- Partition of Fin m edges:
  classical
  -- Integer scaled intercept
  have hintI_edge : ∀ i : Fin m, intI_fn ((dir_fn pts) i) ((ptAt_fn pts) i.val) = intI_fn ((dir_fn pts) i) ((ptAt_fn pts) (i.val + 1)) := by
    intro i
    have h1 : i.val < pts.length := by omega
    have h2 : i.val + 1 < pts.length := by omega
    have hdp := hdir_prop i
    have hclt := hpt_c_lt i.val (i.val + 1) (by omega) h2
    have hdw : ((ptAt_fn pts) (i.val + 1)).2 ≤ ((ptAt_fn pts) i.val).2 := by
      have := hew_pos i; dsimp [ew_fn] at this; omega
    have hc_eq : ((ptAt_fn pts) (i.val + 1)).1 = ((ptAt_fn pts) i.val).1 + (egcd_fn pts) i * ((dir_fn pts) i).1 := by
      have : (eu_fn pts) i = ((ptAt_fn pts) (i.val + 1)).1 - ((ptAt_fn pts) i.val).1 := rfl
      omega
    have hd_eq : ((ptAt_fn pts) i.val).2 = ((ptAt_fn pts) (i.val + 1)).2 + (egcd_fn pts) i * ((dir_fn pts) i).2 := by
      have : (ew_fn pts) i = ((ptAt_fn pts) i.val).2 - ((ptAt_fn pts) (i.val + 1)).2 := rfl
      omega
    dsimp [intI_fn]; rw [hc_eq, hd_eq]; ring
  -- Concave auxiliary function (ψ_fn p C)(x) = D(x) + (l/v) * x
  have hψ_secant : ∀ vl : ℕ × ℕ, ∀ x₁ x₂ x₃ : ℝ,
      0 ≤ x₁ → x₁ < x₂ → x₂ < x₃ → x₃ ≤ C →
      ((ψ_fn p C) vl x₃ - (ψ_fn p C) vl x₂) / (x₃ - x₂) ≤ ((ψ_fn p C) vl x₂ - (ψ_fn p C) vl x₁) / (x₂ - x₁) := by
    intro vl x₁ x₂ x₃ hx1 h12 h23 hx3
    have hs := Dfn_secant_le (p := p) (by omega) hC_pos.le hx1 h12 h23 hx3
    dsimp [ψ_fn]
    have h32 : x₃ - x₂ ≠ 0 := by linarith only [h23]
    have h21 : x₂ - x₁ ≠ 0 := by linarith only [h12]
    have h1 : (Dfn p C x₃ + (vl.2 : ℝ) / vl.1 * x₃ - (Dfn p C x₂ + (vl.2 : ℝ) / vl.1 * x₂)) / (x₃ - x₂) =
        (Dfn p C x₃ - Dfn p C x₂) / (x₃ - x₂) + (vl.2 : ℝ) / vl.1 := by
      have : Dfn p C x₃ + (vl.2 : ℝ) / vl.1 * x₃ - (Dfn p C x₂ + (vl.2 : ℝ) / vl.1 * x₂) =
          (Dfn p C x₃ - Dfn p C x₂) + (vl.2 : ℝ) / vl.1 * (x₃ - x₂) := by ring
      rw [this, add_div, mul_div_cancel_right₀ _ h32]
    have h2 : (Dfn p C x₂ + (vl.2 : ℝ) / vl.1 * x₂ - (Dfn p C x₁ + (vl.2 : ℝ) / vl.1 * x₁)) / (x₂ - x₁) =
        (Dfn p C x₂ - Dfn p C x₁) / (x₂ - x₁) + (vl.2 : ℝ) / vl.1 := by
      have : Dfn p C x₂ + (vl.2 : ℝ) / vl.1 * x₂ - (Dfn p C x₁ + (vl.2 : ℝ) / vl.1 * x₁) =
          (Dfn p C x₂ - Dfn p C x₁) + (vl.2 : ℝ) / vl.1 * (x₂ - x₁) := by ring
      rw [this, add_div, mul_div_cancel_right₀ _ h21]
    linarith only [hs, h1, h2]
  have hψ_bounds : ∀ vl : ℕ × ℕ, 1 ≤ vl.1 → ∀ j : ℕ, j < pts.length →
      (ψ_fn p C) vl ((ptAt_fn pts) j).1 - δ ≤ (intI_fn vl ((ptAt_fn pts) j) : ℝ) / vl.1 ∧
      (intI_fn vl ((ptAt_fn pts) j) : ℝ) / vl.1 ≤ (ψ_fn p C) vl ((ptAt_fn pts) j).1 := by
    intro vl hv1 j hj
    have hb := hpt_bounds ((ptAt_fn pts) j) (by simp only [ptAt_fn, dif_pos hj]; exact List.get_mem _ _)
    have hvp : (0 : ℝ) < vl.1 := Nat.cast_pos.mpr hv1
    have hrew : (intI_fn vl ((ptAt_fn pts) j) : ℝ) / vl.1 = (((ptAt_fn pts) j).2 : ℝ) + ((vl.2 : ℝ) / vl.1) * ((ptAt_fn pts) j).1 := by
      dsimp [intI_fn]; push_cast; field_simp
    rw [hrew]; dsimp [ψ_fn]; exact ⟨by linarith only [hb.2.1], by linarith only [hb.2.2.1]⟩
  -- For each small direction vl, define its edges S_vl, highest intercept Imax, High_vl, Low_vl
  -- Direction-interval disjointness: short edges of equal direction form contiguous blocks among short edges
  have hdir_block : ∀ vl : ℕ × ℕ, ∀ i j k : Fin m, i < j → j < k →
      (dir_fn pts) i = vl → (dir_fn pts) k = vl → (isShort_fn s pts) i → (isShort_fn s pts) j → (isShort_fn s pts) k → (dir_fn pts) j = vl := by
    intro vl i j k hij hjk hi hk hsi hsj hsk
    have h1 := hslope_mono i j hij hsi hsj
    have h2 := hslope_mono j k hjk hsj hsk
    have hdi := hdir_prop i; have hdj := hdir_prop j; have hdk := hdir_prop k
    rw [hi] at hdi; rw [hk] at hdk
    have hgi : 0 < (egcd_fn pts) i := Nat.gcd_pos_of_pos_left _ (heu_pos i)
    have hgj : 0 < (egcd_fn pts) j := Nat.gcd_pos_of_pos_left _ (heu_pos j)
    have hgk : 0 < (egcd_fn pts) k := Nat.gcd_pos_of_pos_left _ (heu_pos k)
    have hle1 : vl.2 * ((dir_fn pts) j).1 ≤ ((dir_fn pts) j).2 * vl.1 := by
      have : (egcd_fn pts) i * (egcd_fn pts) j * (vl.2 * ((dir_fn pts) j).1) ≤ (egcd_fn pts) i * (egcd_fn pts) j * (((dir_fn pts) j).2 * vl.1) := by
        calc (egcd_fn pts) i * (egcd_fn pts) j * (vl.2 * ((dir_fn pts) j).1) = ((egcd_fn pts) i * vl.2) * ((egcd_fn pts) j * ((dir_fn pts) j).1) := by ring
          _ = (ew_fn pts) i * (eu_fn pts) j := by rw [← hdi.2.2.2.2.2.2, ← hdj.2.2.2.2.2.1]
          _ ≤ (ew_fn pts) j * (eu_fn pts) i := h1
          _ = ((egcd_fn pts) j * ((dir_fn pts) j).2) * ((egcd_fn pts) i * vl.1) := by rw [hdj.2.2.2.2.2.2, hdi.2.2.2.2.2.1]
          _ = (egcd_fn pts) i * (egcd_fn pts) j * (((dir_fn pts) j).2 * vl.1) := by ring
      exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos hgi hgj)
    have hle2 : ((dir_fn pts) j).2 * vl.1 ≤ vl.2 * ((dir_fn pts) j).1 := by
      have : (egcd_fn pts) j * (egcd_fn pts) k * (((dir_fn pts) j).2 * vl.1) ≤ (egcd_fn pts) j * (egcd_fn pts) k * (vl.2 * ((dir_fn pts) j).1) := by
        calc (egcd_fn pts) j * (egcd_fn pts) k * (((dir_fn pts) j).2 * vl.1) = ((egcd_fn pts) j * ((dir_fn pts) j).2) * ((egcd_fn pts) k * vl.1) := by ring
          _ = (ew_fn pts) j * (eu_fn pts) k := by rw [← hdj.2.2.2.2.2.2, ← hdk.2.2.2.2.2.1]
          _ ≤ (ew_fn pts) k * (eu_fn pts) j := h2
          _ = ((egcd_fn pts) k * vl.2) * ((egcd_fn pts) j * ((dir_fn pts) j).1) := by rw [hdk.2.2.2.2.2.2, hdj.2.2.2.2.2.1]
          _ = (egcd_fn pts) j * (egcd_fn pts) k * (vl.2 * ((dir_fn pts) j).1) := by ring
      exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos hgj hgk)
    have heq_cross : ((dir_fn pts) j).2 * vl.1 = vl.2 * ((dir_fn pts) j).1 := le_antisymm hle2 hle1
    have hcop_j := hdj.2.2.1
    have hcop_v : Nat.Coprime vl.1 vl.2 := hdi.2.2.1
    have hv_eq : ((dir_fn pts) j).1 = vl.1 := by
      have hd1 : ((dir_fn pts) j).1 ∣ vl.1 := hcop_j.dvd_of_dvd_mul_left ⟨vl.2, by linarith⟩
      have hd2 : vl.1 ∣ ((dir_fn pts) j).1 := hcop_v.dvd_of_dvd_mul_left ⟨((dir_fn pts) j).2, by linarith⟩
      exact Nat.dvd_antisymm hd1 hd2
    have hl_eq : ((dir_fn pts) j).2 = vl.2 := by
      have hv_pos : 0 < vl.1 := by have := hdi.1; have := hdi.2.1; omega
      have hmul_eq : ((dir_fn pts) j).2 * vl.1 = vl.2 * vl.1 := by rw [← hv_eq] at heq_cross ⊢; exact heq_cross
      exact Nat.eq_of_mul_eq_mul_right hv_pos hmul_eq
    exact Prod.ext hv_eq hl_eq
  -- No strict valley for any small direction vl
  have hno_valley : ∀ vl ∈ (smallDirs_fn s pts), ∀ i1 i2 i3 : Fin m,
      i1 ∈ (Sdir_fn s pts) vl → i2 ∈ (Sdir_fn s pts) vl → i3 ∈ (Sdir_fn s pts) vl →
      i1 < i2 → i2 < i3 →
      ¬ (intI_fn vl ((ptAt_fn pts) i2.val) < intI_fn vl ((ptAt_fn pts) i1.val) ∧
         intI_fn vl ((ptAt_fn pts) i2.val) < intI_fn vl ((ptAt_fn pts) i3.val)) := by
    intro vl hvl i1 i2 i3 _ _ _ h12 h23 ⟨hlt1, hlt3⟩
    obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hvl
    have hvp : (0 : ℝ) < ((dir_fn pts) i0).1 := Nat.cast_pos.mpr (by have := hdir_prop i0; omega)
    have hv_le : (((dir_fn pts) i0).1 : ℝ) ≤ 24 * s := (Finset.mem_filter.mp hi0).2.2
    have hgap_pos : δ < 1 / (((dir_fn pts) i0).1 : ℝ) := by
      dsimp [δ]; exact one_div_lt_one_div_of_lt hvp (by linarith only [hv_le, hs_pos])
    have hψ1 := hψ_bounds ((dir_fn pts) i0) (by have := hdir_prop i0; omega) i1.val (by omega)
    have hψ2 := hψ_bounds ((dir_fn pts) i0) (by have := hdir_prop i0; omega) i2.val (by omega)
    have hψ3 := hψ_bounds ((dir_fn pts) i0) (by have := hdir_prop i0; omega) i3.val (by omega)
    have hi1 : (intI_fn ((dir_fn pts) i0) ((ptAt_fn pts) i2.val) : ℝ) + 1 ≤ intI_fn ((dir_fn pts) i0) ((ptAt_fn pts) i1.val) := by exact_mod_cast hlt1
    have hi3 : (intI_fn ((dir_fn pts) i0) ((ptAt_fn pts) i2.val) : ℝ) + 1 ≤ intI_fn ((dir_fn pts) i0) ((ptAt_fn pts) i3.val) := by exact_mod_cast hlt3
    have hrise1 : (ψ_fn p C) ((dir_fn pts) i0) ((ptAt_fn pts) i2.val).1 < (ψ_fn p C) ((dir_fn pts) i0) ((ptAt_fn pts) i1.val).1 := by
      have hdiv : (intI_fn ((dir_fn pts) i0) ((ptAt_fn pts) i2.val) : ℝ) / ((dir_fn pts) i0).1 + 1 / ((dir_fn pts) i0).1 ≤
          (intI_fn ((dir_fn pts) i0) ((ptAt_fn pts) i1.val) : ℝ) / ((dir_fn pts) i0).1 := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hi1 hvp.le
      linarith only [hψ1.2, hψ2.1, hdiv, hgap_pos]
    have hrise3 : (ψ_fn p C) ((dir_fn pts) i0) ((ptAt_fn pts) i2.val).1 < (ψ_fn p C) ((dir_fn pts) i0) ((ptAt_fn pts) i3.val).1 := by
      have hdiv : (intI_fn ((dir_fn pts) i0) ((ptAt_fn pts) i2.val) : ℝ) / ((dir_fn pts) i0).1 + 1 / ((dir_fn pts) i0).1 ≤
          (intI_fn ((dir_fn pts) i0) ((ptAt_fn pts) i3.val) : ℝ) / ((dir_fn pts) i0).1 := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hi3 hvp.le
      linarith only [hψ3.2, hψ2.1, hdiv, hgap_pos]
    have hc12 := hpt_c_lt i1.val i2.val h12 (by omega)
    have hc23 := hpt_c_lt i2.val i3.val h23 (by omega)
    have hb3 := hpt_bounds ((ptAt_fn pts) i3.val) (by simp only [ptAt_fn, dif_pos (by omega : i3.val < pts.length)]; exact List.get_mem _ _)
    have hsec := hψ_secant ((dir_fn pts) i0) ((ptAt_fn pts) i1.val).1 ((ptAt_fn pts) i2.val).1 ((ptAt_fn pts) i3.val).1
      (Nat.cast_nonneg _) (by exact_mod_cast hc12) (by exact_mod_cast hc23) hb3.1
    have hpos_L : 0 < ((ψ_fn p C) ((dir_fn pts) i0) ((ptAt_fn pts) i3.val).1 - (ψ_fn p C) ((dir_fn pts) i0) ((ptAt_fn pts) i2.val).1) /
        (((ptAt_fn pts) i3.val).1 - ((ptAt_fn pts) i2.val).1) :=
      div_pos (by linarith only [hrise3]) (by linarith only [show (((ptAt_fn pts) i2.val).1 : ℝ) < ((ptAt_fn pts) i3.val).1 by exact_mod_cast hc23])
    have hneg_R : ((ψ_fn p C) ((dir_fn pts) i0) ((ptAt_fn pts) i2.val).1 - (ψ_fn p C) ((dir_fn pts) i0) ((ptAt_fn pts) i1.val).1) /
        (((ptAt_fn pts) i2.val).1 - ((ptAt_fn pts) i1.val).1) < 0 :=
      div_neg_of_neg_of_pos (by linarith only [hrise1]) (by linarith only [show (((ptAt_fn pts) i1.val).1 : ℝ) < ((ptAt_fn pts) i2.val).1 by exact_mod_cast hc12])
    linarith only [hsec, hpos_L, hneg_R]
  -- Step 1: Total lower-line short edges are charged to long edges: ∑ (Low_fn s pts) ≤ ∑ (Long_fn s pts) u_i/(48*s)
  have hlow_bound : (∑ vl ∈ (smallDirs_fn s pts), ((Low_fn s pts) vl).card : ℝ) ≤
      ∑ i ∈ (Long_fn s pts), ((eu_fn pts) i : ℝ) / (48 * s) := by
    -- Build disjoint gap sets for every (vl, K) on left and right of (High_fn s pts) vl
    let longSum : Finset (Fin m) → ℝ := fun G => ∑ t ∈ G, ((eu_fn pts) t : ℝ)
    -- Per-direction bound: ((Low_fn s pts) vl).card ≤ ∑_{t ∈ (Long_fn s pts), min (Sdir_fn s pts) vl < t < max (Sdir_fn s pts) vl} u_t / (48 * s)
    have hspan_disj : ∀ vl1 ∈ (smallDirs_fn s pts), ∀ vl2 ∈ (smallDirs_fn s pts), vl1 ≠ vl2 →
        Disjoint ((spanLong_fn s pts) vl1) ((spanLong_fn s pts) vl2) := by
      intro vl1 h1 vl2 h2 hne
      rw [Finset.disjoint_left]; intro t ht1 ht2
      dsimp only [spanLong_fn] at ht1 ht2
      split_ifs at ht1 ht2 with hne1 hne2
      · obtain ⟨htL, hlo1, hhi1⟩ := Finset.mem_filter.mp ht1
        obtain ⟨_, hlo2, hhi2⟩ := Finset.mem_filter.mp ht2
        have hm1_min := Finset.min'_mem ((Sdir_fn s pts) vl1) hne1
        have hm1_max := Finset.max'_mem ((Sdir_fn s pts) vl1) hne1
        have hm2_min := Finset.min'_mem ((Sdir_fn s pts) vl2) hne2
        have hm2_max := Finset.max'_mem ((Sdir_fn s pts) vl2) hne2
        have hmin1_ne_min2 : ((Sdir_fn s pts) vl1).min' hne1 ≠ ((Sdir_fn s pts) vl2).min' hne2 := fun heq =>
          hne ((Finset.mem_filter.mp hm1_min).2.symm.trans (heq ▸ (Finset.mem_filter.mp hm2_min).2))
        rcases lt_or_gt_of_ne hmin1_ne_min2 with hlt | hgt
        · have heq := hdir_block vl1 _ _ _ hlt (lt_trans hlo2 hhi1)
            (Finset.mem_filter.mp hm1_min).2 (Finset.mem_filter.mp hm1_max).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm1_min).1).2.1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm2_min).1).2.1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm1_max).1).2.1
          exact hne (heq.symm.trans (Finset.mem_filter.mp hm2_min).2)
        · have heq := hdir_block vl2 _ _ _ hgt (lt_trans hlo1 hhi2)
            (Finset.mem_filter.mp hm2_min).2 (Finset.mem_filter.mp hm2_max).2
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm2_min).1).2.1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm1_min).1).2.1
            (Finset.mem_filter.mp (Finset.mem_filter.mp hm2_max).1).2.1
          exact hne ((Finset.mem_filter.mp hm1_min).2.symm.trans heq)
      · exact False.elim (Finset.notMem_empty _ ht2)
      · exact False.elim (Finset.notMem_empty _ ht1)
      · exact False.elim (Finset.notMem_empty _ ht1)
    have hlow_dir : ∀ vl ∈ smallDirs_fn s pts,
        ((Low_fn s pts vl).card : ℝ) ≤ ∑ t ∈ spanLong_fn s pts vl, (eu_fn pts t : ℝ) / (48 * s) := by
      intro vl hvl
      have hSne : (Sdir_fn s pts vl).Nonempty := by
        obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hvl
        exact ⟨i0, Finset.mem_filter.mpr ⟨hi0, rfl⟩⟩
      have hvl_spec := Finset.mem_image.mp hvl
      have hvp_nat : 1 ≤ vl.1 := by
        obtain ⟨i0, _, rfl⟩ := hvl_spec; have := hdir_prop i0; omega
      have hv_le : (vl.1 : ℝ) ≤ 24 * s := by
        obtain ⟨i0, hi0, rfl⟩ := hvl_spec; exact (Finset.mem_filter.mp hi0).2.2
      have hHne : (High_fn s pts vl).Nonempty := by
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (Finset.max'_mem ((Sdir_fn s pts vl).image (fun i => intI_fn vl (ptAt_fn pts i.val))) (hSne.image _))
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, by dsimp [Imax_fn']; rw [dif_pos hSne]; exact heq⟩⟩
      let i_hi := (High_fn s pts vl).min' hHne
      let j_hi := (High_fn s pts vl).max' hHne
      have hi_hi_S : i_hi ∈ Sdir_fn s pts vl := (Finset.mem_filter.mp (Finset.min'_mem (High_fn s pts vl) hHne)).1
      have hj_hi_S : j_hi ∈ Sdir_fn s pts vl := (Finset.mem_filter.mp (Finset.max'_mem (High_fn s pts vl) hHne)).1
      have hi_hi_I : intI_fn vl (ptAt_fn pts i_hi.val) = Imax_fn' s pts vl := (Finset.mem_filter.mp (Finset.min'_mem (High_fn s pts vl) hHne)).2
      have hj_hi_I : intI_fn vl (ptAt_fn pts j_hi.val) = Imax_fn' s pts vl := (Finset.mem_filter.mp (Finset.max'_mem (High_fn s pts vl) hHne)).2
      let LowL := (Low_fn s pts vl).filter (fun i => i < i_hi)
      let LowR := (Low_fn s pts vl).filter (fun i => j_hi < i)
      have hLow_sub : Low_fn s pts vl ⊆ LowL ∪ LowR := by
        intro i hi
        have ⟨hiS, hiLt⟩ := Finset.mem_filter.mp hi
        by_cases h1 : i < i_hi
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
        · by_cases h2 : j_hi < i
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h2⟩)
          · push Not at h1 h2
            exfalso
            by_cases heq1 : i = i_hi
            · subst heq1; omega
            by_cases heq2 : i = j_hi
            · subst heq2; omega
            have hnv := hno_valley vl hvl i_hi i j_hi hi_hi_S hiS hj_hi_S
              (lt_of_le_of_ne h1 (Ne.symm heq1)) (lt_of_le_of_ne h2 heq2)
            exact hnv ⟨by omega, by omega⟩
      let spanL := (spanLong_fn s pts vl).filter (fun t => t < i_hi)
      let spanR := (spanLong_fn s pts vl).filter (fun t => j_hi < t)
      have hLR_disj : Disjoint spanL spanR := by
        rw [Finset.disjoint_left]; intro t h1 h2
        have hle : i_hi ≤ j_hi := Finset.min'_le _ _ (Finset.max'_mem (High_fn s pts vl) hHne)
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hLeft := pair_low_left_bound hs_pos hC_pos hpts_ne hpt_c_lt
        (fun pt hpt => (hpt_bounds pt hpt).1) hdir_prop hintI_edge
        hψ_secant hψ_bounds hdir_block hno_valley vl hvl hSne hHne hvp_nat hv_le
      have hRight := pair_low_right_bound hs_pos hC_pos hpts_ne hpt_c_lt
        (fun pt hpt => (hpt_bounds pt hpt).1) hdir_prop hintI_edge
        hψ_secant hψ_bounds hdir_block hno_valley vl hvl hSne hHne hvp_nat hv_le
      calc ((Low_fn s pts vl).card : ℝ) ≤ (LowL.card : ℝ) + (LowR.card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hLow_sub).trans (Finset.card_union_le _ _)
        _ ≤ ∑ t ∈ spanL, (eu_fn pts t : ℝ) / (48 * s) + ∑ t ∈ spanR, (eu_fn pts t : ℝ) / (48 * s) :=
            add_le_add hLeft hRight
        _ = ∑ t ∈ spanL ∪ spanR, (eu_fn pts t : ℝ) / (48 * s) := (Finset.sum_union hLR_disj).symm
        _ ≤ ∑ t ∈ spanLong_fn s pts vl, (eu_fn pts t : ℝ) / (48 * s) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
              (fun _ _ _ => by positivity)
    calc (∑ vl ∈ smallDirs_fn s pts, (Low_fn s pts vl).card : ℝ)
        ≤ ∑ vl ∈ smallDirs_fn s pts, ∑ t ∈ spanLong_fn s pts vl, (eu_fn pts t : ℝ) / (48 * s) :=
          Finset.sum_le_sum hlow_dir
      _ = ∑ t ∈ (smallDirs_fn s pts).biUnion (spanLong_fn s pts), (eu_fn pts t : ℝ) / (48 * s) :=
          (Finset.sum_biUnion hspan_disj).symm
      _ ≤ ∑ t ∈ Long_fn s pts, (eu_fn pts t : ℝ) / (48 * s) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
          apply Finset.biUnion_subset.mpr; intro vl _ t ht
          dsimp only [spanLong_fn] at ht; split_ifs at ht with hne
          · exact (Finset.mem_filter.mp ht).1
          · exact False.elim (Finset.notMem_empty _ ht)
  have hcurv : ∀ vl ∈ smallDirs_fn s pts, 2 ≤ (High_fn s pts vl).card →
      ((vl.1 : ℝ) * vl.2) * (((High_fn s pts vl).card : ℝ) ^ 2) ≤ (85 : ℝ) / 1000 * s ^ 2 / T :=
    fun vl hvl hcard2 => pair_curv_bound hp he hs3 hs_ge a b hpts_ne hpts_mem hpts_d_anti
      hpt_c_lt hpt_bounds hdir_prop hintI_edge hT_49 vl hvl hcard2
  exact ⟨hT_49, hT_le1, hC_lt_E, pair_three_band_charge hp he hs3 hs_ge T C hT_49 hT_le1 hC_pos hC_lt_E
    hpts_ne hpt_c_lt hpt_bounds heu_pos hew_pos hdir_prop hlow_bound hcurv⟩

set_option maxHeartbeats 800000 in
/-- Complete `s ≥ 4` proof closing `H1`. -/
lemma hard_regime_lt {p e : ℕ} (hp : 21 ≤ p) (he : 16 ≤ e)
    (h_rho : (7 : ℝ) / 10 < (e : ℝ) / (p : ℝ))
    (hs_ge : 4 ≤ ((e : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 3)) :
    let E : ℝ := (e : ℝ)
    let s : ℝ := (E / p) ^ ((1 : ℝ) / 3)
    let Δ : ℝ := E ^ p / (400 * s ^ 4)
    let w : ℕ := ⌊Δ⌋₊
    ((Finset.range (w + 1)).filter (fun i => ∃ d < e, HasRep p (e ^ p + i) d)).card <
    ((Finset.range (w + 1)).filter (fun i => HasRep p (e ^ p + i) e)).card := by
  intro E s Δ w
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hp_r : (21 : ℝ) ≤ p := by exact_mod_cast hp
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  have hs3 : s ^ 3 = E / p := by
    dsimp [s]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; simp
  have hs_pos : 0 < s := by linarith
  have hE_eq : E = p * s ^ 3 := by rw [hs3]; field_simp
  set Norm : ℝ := E * (E + 1) * s ^ 2 * p / 42
  have hNorm_pos : 0 < Norm := by dsimp [Norm]; positivity
  have hrhs := candidate_card_ge hp he h_rho
  classical
  let LHS := (Finset.range (w + 1)).filter (fun i => ∃ d < e, HasRep p (e ^ p + i) d)
  let pairs := (Finset.range e).biUnion fun a => (Finset.Ico a e).image fun b => (a, b)
  have hwit : ∀ i ∈ LHS, ∃ a b c d : ℕ,
      a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d < e ∧ e ^ p + i = a ^ p + b ^ p + c ^ p + d ^ p := by
    intro i hi
    obtain ⟨_, d, hd, a, b, c, hab, hbc, hcd, heq⟩ := Finset.mem_filter.mp hi
    exact ⟨a, b, c, d, hab, hbc, hcd, hd, heq⟩
  let wit_ab : ℕ → ℕ × ℕ := fun i =>
    if hi : i ∈ LHS then ((hwit i hi).choose, (hwit i hi).choose_spec.choose) else (0, 0)
  let wit_cd : ℕ → ℕ × ℕ := fun i =>
    if hi : i ∈ LHS then
      ((hwit i hi).choose_spec.choose_spec.choose, (hwit i hi).choose_spec.choose_spec.choose_spec.choose)
    else (0, 0)
  let active := pairs.filter (fun ab => (LHS.filter (fun i => wit_ab i = ab)).Nonempty)
  let β₁ : ℝ := ((10 : ℝ) / 11) ^ 21
  let β₂ : ℝ := ((26 : ℝ) / 33) ^ 21
  let B : ℝ := 1 / (3 * (s ^ 3 + 1))
  have hβ1_lt1 : β₁ < 1 := by dsimp [β₁]; norm_num
  have hβ2_lt1 : β₂ < β₁ := by dsimp [β₁, β₂]; norm_num
  have hB_lt2 : B < β₂ := by
    dsimp [B, β₂]
    have hs3_ge : (64 : ℝ) ≤ s ^ 3 := by calc (64 : ℝ) = 4 ^ 3 := by norm_num
      _ ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hs_ge 3
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 195) (by linarith)).trans_lt (by norm_num)
  have hpair_le : ∀ ab ∈ active,
      ((LHS.filter (fun i => wit_ab i = ab)).card : ℝ) ≤
        (A_ub s + (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) +
          (575 : ℝ) / 1000 + (3 : ℝ) / 10 / s ^ 4 + 3 / s ^ 2 + (18 : ℝ) / 100) * (s ^ 2 * (p : ℝ) / 21) +
        (388 : ℝ) / 1000 * s ^ 2 * (1 - ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / E ^ p)⁻¹ ∧
      ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / E ^ p ≤ (1 : ℝ) / 2 + 1 / (800 * s ^ 4) := by
    intro ab hab_act
    obtain ⟨hab_p, hne⟩ := Finset.mem_filter.mp hab_act
    have hab_le : ab.1 ≤ ab.2 := by
      simp only [pairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Ico] at hab_p
      obtain ⟨_, _, _, ⟨h, _⟩, rfl, rfl⟩ := hab_p; exact h
    set Fib := LHS.filter (fun i => wit_ab i = ab)
    let S_ab := Fib.image wit_cd
    have hFib_card : Fib.card = S_ab.card := by
      apply Finset.card_bij (fun i _ => wit_cd i)
      · intro i hi; exact Finset.mem_image_of_mem _ hi
      · intro i1 hi1 i2 hi2 heq
        obtain ⟨hl1, hab1⟩ := Finset.mem_filter.mp hi1
        obtain ⟨hl2, hab2⟩ := Finset.mem_filter.mp hi2
        have hab12 : wit_ab i1 = wit_ab i2 := hab1.trans hab2.symm
        dsimp only [wit_ab] at hab12; rw [dif_pos hl1, dif_pos hl2] at hab12
        dsimp only [wit_cd] at heq; rw [dif_pos hl1, dif_pos hl2] at heq
        obtain ⟨ha, hb⟩ := Prod.mk.inj hab12
        obtain ⟨hc, hd⟩ := Prod.mk.inj heq
        set w1 := hwit i1 hl1; set w2 := hwit i2 hl2
        set a1 := w1.choose; set b1 := w1.choose_spec.choose
        set c1 := w1.choose_spec.choose_spec.choose
        set d1 := w1.choose_spec.choose_spec.choose_spec.choose
        set a2 := w2.choose; set b2 := w2.choose_spec.choose
        set c2 := w2.choose_spec.choose_spec.choose
        set d2 := w2.choose_spec.choose_spec.choose_spec.choose
        have s1 : a1 ≤ b1 ∧ b1 ≤ c1 ∧ c1 ≤ d1 ∧ d1 < e ∧
            e ^ p + i1 = a1 ^ p + b1 ^ p + c1 ^ p + d1 ^ p :=
          w1.choose_spec.choose_spec.choose_spec.choose_spec
        have s2 : a2 ≤ b2 ∧ b2 ≤ c2 ∧ c2 ≤ d2 ∧ d2 < e ∧
            e ^ p + i2 = a2 ^ p + b2 ^ p + c2 ^ p + d2 ^ p :=
          w2.choose_spec.choose_spec.choose_spec.choose_spec
        change a1 = a2 at ha; change b1 = b2 at hb; change c1 = c2 at hc; change d1 = d2 at hd
        have hsum_eq : e ^ p + i1 = e ^ p + i2 := by
          rw [s1.2.2.2.2, s2.2.2.2.2, ha, hb, hc, hd]
        omega
      · intro cd hcd; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hcd; exact ⟨i, hi, rfl⟩
    have hS_spec : ∀ cd ∈ S_ab, ab.1 ≤ ab.2 ∧ ab.2 ≤ cd.1 ∧ cd.1 ≤ cd.2 ∧ cd.2 < e ∧
        E ^ p ≤ (ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p + (cd.1 : ℝ) ^ p + (cd.2 : ℝ) ^ p ∧
        (ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p + (cd.1 : ℝ) ^ p + (cd.2 : ℝ) ^ p ≤
          E ^ p + E ^ p / (400 * s ^ 4) := by
      intro cd hcd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hcd
      obtain ⟨hl, habi⟩ := Finset.mem_filter.mp hi
      dsimp only [wit_ab] at habi; rw [dif_pos hl] at habi
      dsimp only [wit_cd]; rw [dif_pos hl]
      obtain ⟨ha, hb⟩ := Prod.mk.inj habi
      have si := (hwit i hl).choose_spec.choose_spec.choose_spec.choose_spec
      have hiw : i ≤ w := by have := (Finset.mem_filter.mp hl).1; rw [Finset.mem_range] at this; omega
      have hfl : (w : ℝ) ≤ Δ := Nat.floor_le (by dsimp [Δ]; positivity)
      rw [← ha, ← hb]
      refine ⟨si.1, si.2.1, si.2.2.1, si.2.2.2.1, ?_, ?_⟩
      · have hnat : e ^ p ≤
            (hwit i hl).choose ^ p + (hwit i hl).choose_spec.choose ^ p +
            (hwit i hl).choose_spec.choose_spec.choose ^ p +
            (hwit i hl).choose_spec.choose_spec.choose_spec.choose ^ p := by
          rw [← si.2.2.2.2]; exact Nat.le_add_right _ _
        dsimp [E]; exact_mod_cast hnat
      · have hsum_r : (e : ℝ) ^ p + (i : ℝ) =
            (hwit i hl).choose ^ p + (hwit i hl).choose_spec.choose ^ p +
            (hwit i hl).choose_spec.choose_spec.choose ^ p +
            (hwit i hl).choose_spec.choose_spec.choose_spec.choose ^ p := by
          exact_mod_cast si.2.2.2.2
        have hi_le : (i : ℝ) ≤ Δ := (by exact_mod_cast hiw : (i : ℝ) ≤ w).trans hfl
        dsimp [E, Δ] at hi_le ⊢
        linarith only [hsum_r, hi_le]
    let Dset := S_ab.image Prod.snd
    have hDne : Dset.Nonempty := (hne.image _).image _
    -- Pick one c per d and sort Dset in decreasing order
    let pickC : ℕ → ℕ := fun d =>
      if h : (S_ab.filter (fun cd => cd.2 = d)).Nonempty then (h.choose).1 else 0
    let Dsorted : List ℕ := (Dset.sort (· ≤ ·)).reverse
    let pts : List (ℕ × ℕ) := Dsorted.map (fun d => (pickC d, d))
    have hpts_len : pts.length = Dset.card := by
      simp [pts, Dsorted, Finset.length_sort]
    have hpts_ne : pts.length ≥ 1 := by rw [hpts_len]; exact hDne.card_pos
    have hpts_mem : ∀ pt ∈ pts, ab.2 ≤ pt.1 ∧ pt.1 ≤ pt.2 ∧ pt.2 < e ∧
        E ^ p ≤ (ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p + (pt.1 : ℝ) ^ p + (pt.2 : ℝ) ^ p ∧
        (ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p + (pt.1 : ℝ) ^ p + (pt.2 : ℝ) ^ p ≤
          E ^ p + E ^ p / (400 * s ^ 4) := by
      intro pt hpt
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hpt
      have hd_mem : d ∈ Dset := (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hd)
      have hfn : (S_ab.filter (fun cd => cd.2 = d)).Nonempty := by
        obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hd_mem
        exact ⟨cd, Finset.mem_filter.mpr ⟨hcd, rfl⟩⟩
      dsimp [pickC]; rw [dif_pos hfn]
      set cd0 := hfn.choose
      have ⟨hs_ch, hd_ch⟩ := Finset.mem_filter.mp hfn.choose_spec
      change cd0.2 = d at hd_ch
      have sp := hS_spec cd0 hs_ch
      rw [← hd_ch]; exact sp.2
    have hpts_d_anti : ∀ i j : Fin pts.length, i < j → (pts.get j).2 < (pts.get i).2 := by
      intro i j hij
      simp only [pts, List.get_eq_getElem, List.getElem_map, Dsorted, List.getElem_reverse]
      have hlen_s : (Dset.sort (· ≤ ·)).length = pts.length := by
        simp only [pts, List.length_map, Dsorted, List.length_reverse]
      have hi_lt : (Dset.sort (· ≤ ·)).length - 1 - i.val < (Dset.sort (· ≤ ·)).length := by
        have := i.isLt; omega
      have hj_lt : (Dset.sort (· ≤ ·)).length - 1 - j.val < (Dset.sort (· ≤ ·)).length := by
        have := j.isLt; omega
      have hidx : (Dset.sort (· ≤ ·)).length - 1 - j.val < (Dset.sort (· ≤ ·)).length - 1 - i.val := by
        have := i.isLt; have := j.isLt; omega
      have hle := List.pairwise_iff_getElem.mp (Dset.pairwise_sort (· ≤ ·)) _ _ hj_lt hi_lt hidx
      have hne_val := (List.nodup_iff_injective_getElem.mp (Dset.sort_nodup (· ≤ ·)))
      have hne' : (Dset.sort (· ≤ ·))[((Dset.sort (· ≤ ·)).length - 1 - j.val)] ≠
          (Dset.sort (· ≤ ·))[((Dset.sort (· ≤ ·)).length - 1 - i.val)] := fun heq => by
        have := @hne_val ⟨_, hj_lt⟩ ⟨_, hi_lt⟩ heq; simp at this; omega
      exact lt_of_le_of_ne hle hne'
    have hret := pair_retained_count_bound hp he hs3 hs_ge ab.1 ab.2 hab_le pts hpts_ne hpts_mem hpts_d_anti
    have hextra_c := extra_c_per_d_bound hp he hs3 hs_ge ab.1 ab.2 S_ab hS_spec
    dsimp only at hret hextra_c
    obtain ⟨hT49, hT1, hC_lt_E, hlen_bd⟩ := hret
    set T : ℝ := 1 - ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / E ^ p
    set C : ℝ := ((T * E ^ p + Δ) / 2) ^ ((1 : ℝ) / p)
    have hhoriz_bd :
        C * (1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
        C * (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
        C * (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s) ≤
        A_ub s * (s ^ 2 * (p : ℝ) / 21) := by
      have hle_E : C * (1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
          C * (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
          C * (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s) ≤
          E * ((1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
               (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
               (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s)) := by
        have ht1 : 0 ≤ 1 - β₁ ^ ((1 : ℝ) / p) := by
          linarith only [Real.rpow_le_one (by dsimp [β₁]; positivity) hβ1_lt1.le (by positivity : (0 : ℝ) ≤ 1 / p)]
        have ht2 : 0 ≤ β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p) := by
          linarith only [Real.rpow_le_rpow (by dsimp [β₂]; positivity) hβ2_lt1.le (by positivity : (0 : ℝ) ≤ 1 / p)]
        have ht3 : 0 ≤ β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p) := by
          linarith only [Real.rpow_le_rpow (by dsimp [B]; positivity) hB_lt2.le (by positivity : (0 : ℝ) ≤ 1 / p)]
        have hsum_nn : 0 ≤ (1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
            (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
            (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s) :=
          add_nonneg (add_nonneg (div_nonneg ht1 (by positivity)) (div_nonneg ht2 (by positivity)))
            (div_nonneg ht3 (by positivity))
        have hCE : C ≤ E := hC_lt_E.le
        have hmul := mul_le_mul_of_nonneg_right hCE hsum_nn
        have hfac : C * (1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
            C * (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
            C * (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s) =
            C * ((1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
              (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
              (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s)) := by ring
        linarith only [hmul, hfac]
      have htele : (1 - β₁ ^ ((1 : ℝ) / p)) / (3 * s) +
          (β₁ ^ ((1 : ℝ) / p) - β₂ ^ ((1 : ℝ) / p)) / (9 * s) +
          (β₂ ^ ((1 : ℝ) / p) - B ^ ((1 : ℝ) / p)) / (24 * s) =
          (1 / s) * ((1 : ℝ) / 3 - (2 / 9) * β₁ ^ ((1 : ℝ) / p) -
            (5 / 72) * β₂ ^ ((1 : ℝ) / p) - (1 / 24) * B ^ ((1 : ℝ) / p)) := by ring
      have hmono_p : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ ((1 : ℝ) / 21) ≤ x ^ ((1 : ℝ) / p) := fun x hx hx1 =>
        Real.rpow_le_rpow_of_exponent_ge hx hx1 (one_div_le_one_div_of_le (by norm_num) hp_r)
      have hb1_eq : β₁ ^ ((1 : ℝ) / 21) = 10 / 11 := by
        dsimp [β₁]; rw [← Real.rpow_natCast _ 21, ← Real.rpow_mul (by norm_num)]; norm_num
      have hb2_eq : β₂ ^ ((1 : ℝ) / 21) = 26 / 33 := by
        dsimp [β₂]; rw [← Real.rpow_natCast _ 21, ← Real.rpow_mul (by norm_num)]; norm_num
      have hm1 := hmono_p β₁ (by dsimp [β₁]; positivity) hβ1_lt1.le
      have hm2 := hmono_p β₂ (by dsimp [β₂]; positivity) (hβ2_lt1.le.trans hβ1_lt1.le)
      have hm3 := hmono_p B (by dsimp [B]; positivity) (hB_lt2.le.trans (hβ2_lt1.le.trans hβ1_lt1.le))
      rw [hb1_eq] at hm1; rw [hb2_eq] at hm2
      calc _ ≤ E * ((1 / s) * ((1 : ℝ) / 3 - (2 / 9) * β₁ ^ ((1 : ℝ) / p) -
              (5 / 72) * β₂ ^ ((1 : ℝ) / p) - (1 / 24) * B ^ ((1 : ℝ) / p))) := by
            rw [← htele]; exact hle_E
        _ = (21 * ((1 : ℝ) / 3 - (2 / 9) * β₁ ^ ((1 : ℝ) / p) -
              (5 / 72) * β₂ ^ ((1 : ℝ) / p) - (1 / 24) * B ^ ((1 : ℝ) / p))) * (s ^ 2 * (p : ℝ) / 21) := by
            rw [hE_eq]; field_simp
        _ ≤ A_ub s * (s ^ 2 * (p : ℝ) / 21) := by
            unfold A_ub; gcongr
    have hvert_bd :
        (C * ((2 - β₁) ^ ((1 : ℝ) / p) - 1) + 1 / (100 * s)) / (3 * s) +
        (C * ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) + 1 / (100 * s)) * 4 / s +
        (C * ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) + 1 / (100 * s)) * 25 / s ≤
        ((575 : ℝ) / 1000 + (3 : ℝ) / 10 / s ^ 4) * (s ^ 2 * (p : ℝ) / 21) := by
      have hvc := vertical_cost_const_le hp
      dsimp only at hvc
      have ht1 : 0 ≤ (2 - β₁) ^ ((1 : ℝ) / p) - 1 := by
        linarith only [Real.one_le_rpow (show 1 ≤ 2 - β₁ by linarith only [hβ1_lt1]) (by positivity : (0 : ℝ) ≤ 1 / p)]
      have ht2 : 0 ≤ (2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p) := by
        linarith only [Real.rpow_le_rpow (show 0 ≤ 2 - β₁ by linarith only [hβ1_lt1]) (show 2 - β₁ ≤ 2 - β₂ by linarith only [hβ2_lt1]) (by positivity : (0 : ℝ) ≤ 1 / p)]
      have ht3 : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p) := by
        linarith only [Real.rpow_le_rpow (show 0 ≤ 2 - β₂ by linarith only [hβ1_lt1, hβ2_lt1]) (show 2 - β₂ ≤ 2 by linarith only [show 0 < β₂ by dsimp [β₂]; positivity]) (by positivity : (0 : ℝ) ≤ 1 / p)]
      have hmain : (C / s) * (((2 - β₁) ^ ((1 : ℝ) / p) - 1) / 3 +
            ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) * 4 +
            ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) * 25) ≤
          (575 : ℝ) / 1000 * (s ^ 2 * (p : ℝ) / 21) := by
        calc _ ≤ (E / s) * (((2 - β₁) ^ ((1 : ℝ) / p) - 1) / 3 +
                ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) * 4 +
                ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) * 25) := by
              gcongr
          _ = (21 * (((2 - β₁) ^ ((1 : ℝ) / p) - 1) / 3 +
                ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) * 4 +
                ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) * 25)) * (s ^ 2 * (p : ℝ) / 21) := by
              rw [hE_eq]; field_simp
          _ ≤ (575 : ℝ) / 1000 * (s ^ 2 * (p : ℝ) / 21) := by gcongr
      have hdel : (1 / (100 * s)) / (3 * s) + (1 / (100 * s)) * 4 / s + (1 / (100 * s)) * 25 / s ≤
          (3 : ℝ) / 10 / s ^ 4 * (s ^ 2 * (p : ℝ) / 21) := by
        have hL : (1 / (100 * s)) / (3 * s) + (1 / (100 * s)) * 4 / s + (1 / (100 * s)) * 25 / s =
            (88 : ℝ) / 300 / s ^ 2 := by field_simp; ring
        rw [hL]
        have hR : (3 : ℝ) / 10 / s ^ 4 * (s ^ 2 * (p : ℝ) / 21) = ((p : ℝ) / 21) * ((3 : ℝ) / 10 / s ^ 2) := by
          field_simp
        rw [hR]
        have h1 : (88 : ℝ) / 300 / s ^ 2 ≤ (3 : ℝ) / 10 / s ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg s)
        have h2 : (1 : ℝ) ≤ (p : ℝ) / 21 := by rw [one_le_div (by norm_num)]; linarith only [hp_r]
        have h3 : (3 : ℝ) / 10 / s ^ 2 ≤ ((p : ℝ) / 21) * ((3 : ℝ) / 10 / s ^ 2) :=
          le_mul_of_one_le_left (by positivity) h2
        exact h1.trans h3
      have hrew : (C * ((2 - β₁) ^ ((1 : ℝ) / p) - 1) + 1 / (100 * s)) / (3 * s) +
          (C * ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) + 1 / (100 * s)) * 4 / s +
          (C * ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) + 1 / (100 * s)) * 25 / s =
          (C / s) * (((2 - β₁) ^ ((1 : ℝ) / p) - 1) / 3 +
            ((2 - β₂) ^ ((1 : ℝ) / p) - (2 - β₁) ^ ((1 : ℝ) / p)) * 4 +
            ((2 : ℝ) ^ ((1 : ℝ) / p) - (2 - β₂) ^ ((1 : ℝ) / p)) * 25) +
          ((1 / (100 * s)) / (3 * s) + (1 / (100 * s)) * 4 / s + (1 / (100 * s)) * 25 / s) := by ring
      linarith only [hrew, hmain, hdel]
    have hP_scale : (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) * s ^ 2 ≤
        (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) * (s ^ 2 * (p : ℝ) / 21) := by
      have hP_nn : ∀ h m : ℝ, 0 < h → 0 < m → 0 ≤ P_fn h m s := by
        intro h m hh hm; unfold P_fn
        apply mul_nonneg (by positivity)
        have h1 : 1 - 2 * (1 / h + 1 / m) / s ≤ 1 + (1 / h - 1 / m) / (2 * s) := by
          have hnn : 0 ≤ (1 / (2 * s)) * (5 / h + 3 / m) := by positivity
          have heq : (1 + (1 / h - 1 / m) / (2 * s)) - (1 - 2 * (1 / h + 1 / m) / s) =
              (1 / (2 * s)) * (5 / h + 3 / m) := by field_simp; ring
          linarith only [hnn, heq]
        have h2 := pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 h1) 3
        have h3 := pow_nonneg (le_max_left 0 (1 - 2 * (1 / h + 1 / m) / s)) 3
        linarith only [h2, h3]
      have hsum_nn := add_nonneg (add_nonneg (hP_nn 3 3 (by norm_num) (by norm_num))
        (hP_nn 9 (1 / 4) (by norm_num) (by norm_num))) (hP_nn 24 (1 / 25) (by norm_num) (by norm_num))
      have hp21 : (1 : ℝ) ≤ (p : ℝ) / 21 := by rw [one_le_div (by norm_num)]; linarith only [hp_r]
      have hfac : s ^ 2 ≤ s ^ 2 * (p : ℝ) / 21 := by
        have := le_mul_of_one_le_right (sq_nonneg s) hp21
        have heq : s ^ 2 * ((p : ℝ) / 21) = s ^ 2 * (p : ℝ) / 21 := by ring
        linarith only [this, heq]
      exact mul_le_mul_of_nonneg_left hfac hsum_nn
    have h3_scale : (3 : ℝ) ≤ 3 / s ^ 2 * (s ^ 2 * (p : ℝ) / 21) := by
      have : 3 / s ^ 2 * (s ^ 2 * (p : ℝ) / 21) = 3 * ((p : ℝ) / 21) := by field_simp
      rw [this]; linarith only [hp_r]
    have hab_bound : ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / E ^ p ≤ (1 : ℝ) / 2 + 1 / (800 * s ^ 4) := by
      obtain ⟨cd, hcd⟩ := hne.image wit_cd
      have sp := hS_spec cd hcd
      have h1 : (ab.1 : ℝ) ^ p ≤ (cd.1 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (hab_le.trans sp.2.1)) p
      have h2 : (ab.2 : ℝ) ^ p ≤ (cd.2 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (sp.2.1.trans sp.2.2.1)) p
      have hsum : 2 * ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) ≤ E ^ p + E ^ p / (400 * s ^ 4) := by linarith [sp.2.2.2.2.2]
      have hdiv := div_le_div_of_nonneg_right hsum (mul_pos (by norm_num : (0 : ℝ) < 2) (pow_pos he_pos p)).le
      have hL : 2 * ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / (2 * E ^ p) = ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / E ^ p := by field_simp
      have hR : (E ^ p + E ^ p / (400 * s ^ 4)) / (2 * E ^ p) = (1 : ℝ) / 2 + 1 / (800 * s ^ 4) := by
        have hEp_ne : E ^ p ≠ 0 := (pow_pos he_pos p).ne'
        rw [show E ^ p + E ^ p / (400 * s ^ 4) = E ^ p * (1 + 1 / (400 * s ^ 4)) by ring]
        field_simp [hEp_ne]; ring
      linarith only [hdiv, hL, hR]
    have hD_le_S : Dset.card ≤ S_ab.card := Finset.card_image_le
    have hcard_split : (Fib.card : ℝ) = (pts.length : ℝ) + ((S_ab.card - Dset.card : ℕ) : ℝ) := by
      rw [hFib_card, hpts_len, Nat.cast_sub hD_le_S]; ring
    refine ⟨?_, hab_bound⟩
    rw [hcard_split]
    have hmul_T : (388 : ℝ) / 1000 * (s ^ 2 / T) =
        (388 : ℝ) / 1000 * s ^ 2 * (1 - ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / E ^ p)⁻¹ := by
      dsimp [T]; ring
    linarith [hlen_bd, hextra_c, hhoriz_bd, hvert_bd, hP_scale, h3_scale, hmul_T]
  -- Sum over all active pairs and normalize
  have hsum_card : LHS.card = ∑ ab ∈ active, (LHS.filter (fun i => wit_ab i = ab)).card := by
    have : LHS = active.biUnion (fun ab => LHS.filter (fun i => wit_ab i = ab)) := by
      ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, active]
      constructor
      · intro hi
        refine ⟨wit_ab i, ⟨?_, ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩⟩, hi, rfl⟩
        dsimp only [wit_ab]; rw [dif_pos hi]
        have si := (hwit i hi).choose_spec.choose_spec.choose_spec.choose_spec
        simp only [pairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
        exact ⟨_, by omega, _, ⟨si.1, by omega⟩, rfl, rfl⟩
      · rintro ⟨_, _, hi, _⟩; exact hi
    conv_lhs => rw [this]
    rw [Finset.card_biUnion]
    intro a _ b _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpairs_card : (pairs.card : ℝ) = E * (E + 1) / 2 := by
    have htri : ∀ n : ℕ, 2 * ∑ a ∈ Finset.range n, (n - a) = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have h1 : ∀ a ∈ Finset.range m, m + 1 - (a + 1) = m - a := fun a _ => by omega
        rw [Finset.sum_congr rfl h1]
        have : m + 1 - 0 = m + 1 := by omega
        rw [this]; linarith
    have hc : 2 * pairs.card = e * (e + 1) := by
      dsimp [pairs]; rw [Finset.card_biUnion]
      · have : ∀ a ∈ Finset.range e, ((Finset.Ico a e).image fun b => (a, b)).card = e - a := fun a _ => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Nat.card_Ico]
        rw [Finset.sum_congr rfl this]
        exact htri e
      · intro a1 _ a2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        exact hne (h1.choose_spec.2.1.trans h2.choose_spec.2.1.symm)
    have : (2 : ℝ) * pairs.card = E * (E + 1) := by dsimp [E]; exact_mod_cast hc
    linarith
  have hinvT := sum_inv_T_le hp he hs3 hs_ge pairs active (Finset.filter_subset _ _) rfl
    (fun ab hab => (hpair_le ab hab).2)
  have htot_le : (LHS.card : ℝ) ≤
      (A_ub s + (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) +
        (575 : ℝ) / 1000 + (3 : ℝ) / 10 / s ^ 4 + 3 / s ^ 2 + (46 : ℝ) / 100 + (18 : ℝ) / 100) * Norm := by
    set K_const : ℝ := A_ub s + (P_fn 3 3 s + P_fn 9 (1 / 4) s + P_fn 24 (1 / 25) s) +
      (575 : ℝ) / 1000 + (3 : ℝ) / 10 / s ^ 4 + 3 / s ^ 2 + (18 : ℝ) / 100
    have hK_nn : 0 ≤ K_const := by
      have hA_nn : 0 ≤ A_ub s := by
        unfold A_ub
        have hB1 : (1 / (3 * (s ^ 3 + 1))) ^ ((1 : ℝ) / 21) ≤ 1 :=
          Real.rpow_le_one (by positivity) (by
            rw [div_le_one (by positivity)]
            have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs_pos.le 3
            linarith only [hs3_nn]) (by norm_num)
        linarith only [hB1]
      have hP_nn : ∀ h m : ℝ, 0 < h → 0 < m → 0 ≤ P_fn h m s := fun h m hh hm => by
        unfold P_fn; apply mul_nonneg (by positivity)
        have h1 : 1 - 2 * (1 / h + 1 / m) / s ≤ 1 + (1 / h - 1 / m) / (2 * s) := by
          have : (1 + (1 / h - 1 / m) / (2 * s)) - (1 - 2 * (1 / h + 1 / m) / s) =
              (1 / (2 * s)) * (5 / h + 3 / m) := by field_simp; ring
          linarith only [this, show 0 ≤ (1 / (2 * s)) * (5 / h + 3 / m) by positivity]
        have h2 := pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 h1) 3
        have h3 := pow_nonneg (le_max_left 0 (1 - 2 * (1 / h + 1 / m) / s)) 3
        linarith only [h2, h3]
      dsimp [K_const]
      linarith only [hA_nn, hP_nn 3 3 (by norm_num) (by norm_num), hP_nn 9 (1 / 4) (by norm_num) (by norm_num),
                hP_nn 24 (1 / 25) (by norm_num) (by norm_num), show 0 ≤ (3 : ℝ) / 10 / s ^ 4 by positivity,
                show 0 ≤ 3 / s ^ 2 by positivity]
    have hact_card : (active.card : ℝ) ≤ E * (E + 1) / 2 := by
      rw [← hpairs_card]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hNorm_eq : Norm = (E * (E + 1) / 2) * (s ^ 2 * (p : ℝ) / 21) := by dsimp [Norm]; ring
    have h46 : (388 : ℝ) / 1000 * (1 + (2001 : ℝ) / 1000 / 11) ≤ (46 : ℝ) / 100 := by norm_num
    calc (LHS.card : ℝ)
        = ∑ ab ∈ active, ((LHS.filter (fun i => wit_ab i = ab)).card : ℝ) := by
          rw [hsum_card]; push_cast; rfl
      _ ≤ ∑ ab ∈ active, (K_const * (s ^ 2 * (p : ℝ) / 21) +
            (388 : ℝ) / 1000 * s ^ 2 * (1 - ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / E ^ p)⁻¹) :=
          Finset.sum_le_sum fun ab hab => (hpair_le ab hab).1
      _ = (active.card : ℝ) * (K_const * (s ^ 2 * (p : ℝ) / 21)) +
          (388 : ℝ) / 1000 * s ^ 2 * ∑ ab ∈ active, (1 - ((ab.1 : ℝ) ^ p + (ab.2 : ℝ) ^ p) / E ^ p)⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (E * (E + 1) / 2) * (K_const * (s ^ 2 * (p : ℝ) / 21)) +
          (388 : ℝ) / 1000 * s ^ 2 * ((E * (E + 1) / 2) * (1 + (2001 : ℝ) / 1000 / 11)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hact_card (by positivity)
          · exact mul_le_mul_of_nonneg_left hinvT (by positivity)
      _ ≤ (E * (E + 1) / 2) * (K_const * (s ^ 2 * (p : ℝ) / 21)) +
          (46 : ℝ) / 100 * ((E * (E + 1) / 2) * (s ^ 2 * (p : ℝ) / 21)) := by
          refine add_le_add_right ?_ _
          have hp21 : (1 : ℝ) ≤ (p : ℝ) / 21 := by rw [one_le_div (by norm_num)]; linarith only [hp_r]
          have h1 := mul_le_mul_of_nonneg_right h46 (show 0 ≤ s ^ 2 * (E * (E + 1) / 2) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hp21 (show 0 ≤ (46 : ℝ) / 100 * s ^ 2 * (E * (E + 1) / 2) by positivity)
          linarith only [h1, h2]
      _ = (K_const + (46 : ℝ) / 100) * Norm := by rw [hNorm_eq]; ring
      _ = _ := by dsimp [K_const]; ring
  have hnorm_lt : (LHS.card : ℝ) / Norm <
      (((Finset.range (w + 1)).filter (fun i => HasRep p (e ^ p + i) e)).card : ℝ) / Norm := by
    have h1 := (div_le_iff₀ hNorm_pos).mpr htot_le
    have h2 := hard_ineq_all hs_ge
    exact h1.trans_lt (h2.trans_le hrhs)
  exact_mod_cast (div_lt_div_iff_of_pos_right hNorm_pos).mp hnorm_lt

end P0088H1

theorem OMA.solution :
    OMA.R_do_balance_gap_records_for_four_p_th_powers_always_increase_p_0088_R2.H1 := by
  intro p hp e he hsmall
  have ⟨h_rho, he16⟩ := P0088H1.e_ge_and_rho_gt hp he hsmall
  set s : ℝ := ((e : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 3)
  have hs3 : s ^ 3 = (e : ℝ) / (p : ℝ) := by
    dsimp [s]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; simp
  have hs_pos : 0 < s := by dsimp [s]; positivity
  set Δ : ℝ := (e : ℝ) ^ p / (400 * s ^ 4)
  refine ⟨⌊Δ⌋₊, P0088H1.shell_fits_in_gap hp he16 s hs3 hs_pos (by linarith), ?_⟩
  by_cases hs4 : s ≤ 4
  · exact P0088H1.easy_regime_lt hp he16 h_rho hs4
  · push Not at hs4
    exact P0088H1.hard_regime_lt hp he16 h_rho hs4.le

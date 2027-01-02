import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

open Finset
open OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R1_H2_R1_H1_R1

namespace MoserFirstCrossing

-- Each certificate names a prime and tests the four possible offsets.
private def obstruction (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
    ((p ∣ m - 1 ∧ ¬ p ∣ (m - 1) / p + 1) ∨
     (p ∣ m + 1 ∧ ¬ p ∣ (m + 1) / p + 2) ∨
     (p ∣ 2 * m - 1 ∧ ¬ p ∣ (2 * m - 1) / p + 2) ∨
     (p ∣ 2 * m + 1 ∧ ¬ p ∣ (2 * m + 1) / p + 4))

private theorem block0 (n : ℕ) (hu : n < 16) :
    obstruction (72 * n + 11) := by
  interval_cases n
  · exact ⟨5, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩

private theorem block16 (n : ℕ) (hl : 16 ≤ n) (hu : n < 32) :
    obstruction (72 * n + 11) := by
  interval_cases n
  · exact ⟨5, by decide⟩
  · exact ⟨103, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨157, by decide⟩
  · exact ⟨163, by norm_num, by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · exact ⟨13, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩

private theorem block32 (n : ℕ) (hl : 32 ≤ n) (hu : n < 48) :
    obstruction (72 * n + 11) := by
  interval_cases n
  · exact ⟨11, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨31, by decide⟩

private theorem block48 (n : ℕ) (hl : 48 ≤ n) (hu : n < 64) :
    obstruction (72 * n + 11) := by
  interval_cases n
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨5, by decide⟩

private theorem block64 (n : ℕ) (hl : 64 ≤ n) (hu : n < 80) :
    obstruction (72 * n + 11) := by
  interval_cases n
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨23, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩

private theorem block80 (n : ℕ) (hl : 80 ≤ n) (hu : n < 96) :
    obstruction (72 * n + 11) := by
  interval_cases n
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩

private theorem block96 (n : ℕ) (hl : 96 ≤ n) (hu : n < 112) :
    obstruction (72 * n + 11) := by
  interval_cases n
  · exact ⟨5, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨47, by decide⟩
  · exact ⟨47, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩

private theorem block112 (n : ℕ) (hl : 112 ≤ n) (hu : n < 128) :
    obstruction (72 * n + 11) := by
  interval_cases n
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨7, by decide⟩

private theorem block128 (n : ℕ) (hl : 128 ≤ n) (hu : n < 139) :
    obstruction (72 * n + 11) := by
  interval_cases n
  · exact ⟨7, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨11, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨29, by decide⟩
  · exact ⟨5, by decide⟩

private theorem table (n : ℕ) (hn : n < 139) : obstruction (72 * n + 11) := by
  by_cases h16 : n < 16
  · exact block0 n h16
  by_cases h32 : n < 32
  · exact block16 n (by omega) h32
  by_cases h48 : n < 48
  · exact block32 n (by omega) h48
  by_cases h64 : n < 64
  · exact block48 n (by omega) h64
  by_cases h80 : n < 80
  · exact block64 n (by omega) h80
  by_cases h96 : n < 96
  · exact block80 n (by omega) h96
  by_cases h112 : n < 112
  · exact block96 n (by omega) h112
  by_cases h128 : n < 128
  · exact block112 n (by omega) h128
  exact block128 n (by omega) hn

private theorem small (m : ℕ) (hm : m < 10000) (h8 : m % 8 = 3) (h9 : m % 9 = 2) :
    obstruction m := by
  have hq : m / 9 % 8 = 1 := by
    have h : (9 * (m / 9) + 2) % 8 = 3 := by
      rw [show 9 * (m / 9) + 2 = m by omega, h8]
    rw [Nat.add_mod, Nat.mul_mod, show 9 % 8 = 1 by decide, one_mul,
      Nat.mod_mod, show 2 % 8 = 2 by decide] at h
    omega
  have he : m = 72 * (m / 72) + 11 := by
    rw [show m / 72 = m / 9 / 8 by rw [Nat.div_div_eq_div_mul]]
    omega
  have hn : m / 72 < 139 := by omega
  rw [he]
  exact table _ hn

private theorem slope {x : ℝ} (hx : 10000 ≤ x) (k : ℕ)
    (hl : 2 * (x - 3) ^ k < (x - 2) ^ k) :
    691 / 1000 * x ≤ (k : ℝ) - 1 := by
  have h3 : 0 < x - 3 := by linarith
  have hp : 2 < ((x - 2) / (x - 3)) ^ k := by
    rwa [div_pow, lt_div_iff₀ (pow_pos h3 k)]
  have hh := Real.log_lt_log (by norm_num) hp
  rw [Real.log_pow] at hh
  have hu := Real.log_le_sub_one_of_pos
    (div_pos (show 0 < x - 2 by linarith) h3)
  rw [show (x - 2) / (x - 3) - 1 = 1 / (x - 3) by field_simp; ring] at hu
  have h := hh.trans_le (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k))
  rw [← mul_div_assoc, mul_one, lt_div_iff₀ h3] at h
  have hb : (693 / 1000 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [hx, (mul_lt_mul_of_pos_right hb h3).trans h]

private def R (n : ℕ) (y : ℝ) := y ^ n - 1 - (n : ℝ) * (y - 1)

private theorem rem_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ R n y := by
  have h := one_add_mul_le_pow (show -2 ≤ y - 1 by linarith) n
  rw [show 1 + (y - 1) = y by ring] at h
  unfold R
  linarith only [h]

private theorem rem_step (n : ℕ) (y : ℝ) :
    R (n + 1) y = R n y + (y - 1) * (y ^ n - 1) := by
  unfold R
  rw [pow_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem rem_left (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    R n b ≤ R n a := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [rem_step, rem_step n a]
    refine add_le_add ih ?_
    calc
      _ ≤ (a - 1) * (b ^ n - 1) :=
        mul_le_mul_of_nonpos_right (sub_le_sub hab le_rfl)
          (sub_nonpos.mpr (pow_le_one₀ (ha.trans hab) hb))
      _ ≤ _ := mul_le_mul_of_nonpos_left
        (sub_le_sub (pow_le_pow_left₀ ha hab n) le_rfl) (sub_nonpos.mpr (hab.trans hb))

private theorem rem_right (n : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    R n a ≤ R n b := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    rw [rem_step, rem_step n b]
    refine add_le_add ih (mul_le_mul (sub_le_sub hab le_rfl) ?_
      (sub_nonneg.mpr (one_le_pow₀ ha)) (sub_nonneg.mpr (ha.trans hab)))
    exact sub_le_sub (pow_le_pow_left₀ (zero_le_one.trans ha) hab n) le_rfl

private theorem cubic (n : ℕ) (h : ℝ) (hh : 0 ≤ 1 + h) :
    (n : ℝ) * ((n : ℝ) - 1) / 2 * h ^ 2 +
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 * h ^ 3 ≤ R n (1 + h) := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    have hc : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      by_cases hn : 2 ≤ n
      · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (by linarith)
      · have hlt : n < 2 := lt_of_not_ge hn
        interval_cases n <;> norm_num
    have step : R (n + 1) (1 + h) = (1 + h) * R n (1 + h) + n * h ^ 2 := by
      unfold R
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      ring
    rw [step, Nat.cast_succ]
    have he := mul_nonneg hc (show 0 ≤ h ^ 4 by positivity)
    linear_combination mul_le_mul_of_nonneg_left ih hh + he / 6

private noncomputable def B (x K : ℝ) := 995 / 1000 * K * (K - 1) / (2 * x ^ 4)

private theorem small_shift {x : ℝ} (hx : 10000 ≤ x) (k : ℕ)
    (hk : 2 ≤ (k : ℝ)) (hu : (k : ℝ) ≤ 7 / 10 * x) {d : ℝ} (hd : -170 ≤ d) :
    B x k * d ^ 2 ≤ R k (1 + d / x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have hxx : 10000 * x ≤ x ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hx hx0.le
  have hh : 0 ≤ 1 + d / x ^ 2 := by
    have : -1 ≤ d / x ^ 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have he : -(15 / 1000) ≤ ((k : ℝ) - 2) * (d / x ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [hx, hu, hxx, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hk)]
  have hp : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * (d / x ^ 2) ^ 2 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (by linarith)) (sq_nonneg _)
  refine le_trans ?_ (cubic k _ hh)
  calc
    _ = 995 / 1000 * ((k : ℝ) * ((k : ℝ) - 1) * (d / x ^ 2) ^ 2) / 2 := by
      rw [B, div_mul_eq_div_div, div_pow, ← pow_mul]
      ring
    _ ≤ _ := by linear_combination mul_le_mul_of_nonneg_left he hp / 6

-- Scale the deviation from one so that its successive increments are simple.
private noncomputable def Y (x T : ℝ) (j : ℕ) := (x - j) * T ^ j / x

private noncomputable def D (j : ℕ) := (j : ℝ) * ((j : ℝ) - 3) / 2

private noncomputable def gap (x T : ℝ) (j : ℕ) := x * (x - 2) * (1 - Y x T j)

private theorem gap_formula {x : ℝ} (hx : 0 < x) (T : ℝ) (j : ℕ) :
    gap x T j = (x - 2) * (x - (x - j) * T ^ j) := by
  unfold gap Y
  rw [mul_comm x (x - 2), mul_assoc, mul_sub x, mul_one, mul_div_cancel₀ _ hx.ne']

private theorem gap_one {x T : ℝ} (hx : 0 < x) (htx : T * (x - 2) = x - 1) :
    gap x T 1 = -1 := by
  rw [gap_formula hx, Nat.cast_one, pow_one]
  linear_combination -(x - 1) * htx

private theorem gap_step {x T : ℝ} (hx : 0 < x) (htx : T * (x - 2) = x - 1) (j : ℕ) :
    gap x T (j + 1) = gap x T j + ((j : ℝ) - 1) * T ^ j := by
  rw [gap_formula hx, gap_formula hx, Nat.cast_add, Nat.cast_one, pow_succ]
  linear_combination -(x - j - 1) * T ^ j * htx

private theorem gap_lower {x T : ℝ} (hx : 0 < x) (ht : 1 ≤ T)
    (htx : T * (x - 2) = x - 1) (j : ℕ) (hj : 1 ≤ j) :
    D j ≤ gap x T j := by
  induction j, hj using Nat.le_induction with
  | base => rw [gap_one hx htx]; norm_num [D]
  | succ j hj ih =>
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hpow : 1 ≤ T ^ j := one_le_pow₀ ht
    rw [gap_step hx htx]
    unfold D at ih ⊢
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination ih + mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hj')

private theorem rem_bound {x T : ℝ} (hx : 10000 ≤ x) (ht : 1 ≤ T)
    (htx : T * (x - 2) = x - 1) (k : ℕ) (hk : 2 ≤ (k : ℝ))
    (hu : (k : ℝ) ≤ 7 / 10 * x) (j : ℕ) (hj : 1 ≤ j) (hj20 : j ≤ 20) :
    B x k * D j ^ 2 ≤ R k (Y x T j) := by
  have hx0 : 0 < x := by linarith
  have hx2 : 0 < x - 2 := by linarith
  have hj' : (j : ℝ) ≤ 20 := by exact_mod_cast hj20
  have hy : 0 ≤ Y x T j :=
    div_nonneg (mul_nonneg (by linarith) (pow_nonneg (zero_le_one.trans ht) j)) hx0.le
  by_cases hz : D j = 0
  · rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact rem_nonneg k hy
  by_cases hsmall : j ≤ 2
  · have he : gap x T j = -1 ∧ D j = -1 := by
      interval_cases j
      · rw [gap_one hx0 htx]
        norm_num [D]
      · change gap x T (1 + 1) = -1 ∧ D 2 = -1
        rw [gap_step hx0 htx, gap_one hx0 htx]
        norm_num [D]
    have hshift : 1 + 1 / x ^ 2 ≤ Y x T j := by
      have hg := he.1
      unfold gap at hg
      have hpos : 0 ≤ Y x T j - 1 := by
        refine nonneg_of_mul_nonneg_right ?_ (mul_pos hx0 hx2)
        linarith only [hg]
      have h : 1 / x ^ 2 ≤ Y x T j - 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hg, mul_nonneg hx0.le hpos]
      linarith only [h]
    rw [he.2, neg_sq]
    exact (small_shift hx k hk hu (by norm_num : (-170 : ℝ) ≤ 1)).trans
      (rem_right k (le_add_of_nonneg_right (by positivity)) hshift)
  have hj3 : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
  have hd : 0 ≤ D j := div_nonneg
    (mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hj3)) (by norm_num)
  have hd' : -170 ≤ -D j := by
    unfold D
    linarith only [mul_le_mul hj' (show (j : ℝ) - 3 ≤ 17 by linarith)
      (sub_nonneg.mpr hj3) (by norm_num : (0 : ℝ) ≤ 20)]
  have hg := gap_lower hx0 ht htx j hj
  unfold gap at hg
  have hpos : 0 ≤ 1 - Y x T j :=
    nonneg_of_mul_nonneg_right (hd.trans hg) (mul_pos hx0 hx2)
  have hshift : Y x T j ≤ 1 + -D j / x ^ 2 := by
    have h : Y x T j - 1 ≤ -D j / x ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hg, mul_nonneg hx0.le hpos]
    linarith only [h]
  have h := small_shift hx k hk hu hd'
  rw [neg_sq] at h
  exact h.trans (rem_left k hy hshift
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sq_nonneg x))))

-- The affine contribution telescopes, leaving the weighted remainders.
private noncomputable def F (x K T C : ℝ) (j : ℕ) :=
  (1 - K + K * (T ^ j / x) * C * (x - j - C - 1)) / 2 ^ j

private theorem F_step (x K T C : ℝ) (htc : T * (C + 1) = 2 * C) (j : ℕ) :
    F x K T C j - F x K T C (j + 1) =
      (1 - K + K * Y x T (j + 1)) / 2 ^ (j + 1) := by
  simp only [F, Y, Nat.cast_add, Nat.cast_one, pow_succ, div_mul_eq_div_div]
  linear_combination -(K * (T ^ j / x) * (x - j - C - 1) / 2 ^ j / 2) * htc

private theorem term_bound {x T C : ℝ} (hx : 10000 ≤ x) (ht : 1 ≤ T)
    (htx : T * (x - 2) = x - 1) (htc : T * (C + 1) = 2 * C)
    (k : ℕ) (hk : 2 ≤ (k : ℝ)) (hu : (k : ℝ) ≤ 7 / 10 * x)
    (hp : T ^ k ≤ 2) (j : ℕ) (hj : j + 1 ≤ 20) :
    F x k T C j - F x k T C (j + 1) + B x k * D (j + 1) ^ 2 / 2 ^ (j + 1) ≤
      (x - ↑(j + 1)) ^ k / x ^ k := by
  have hrem := rem_bound hx ht htx k hk hu (j + 1) (by omega) hj
  have hj' : (↑(j + 1) : ℝ) ≤ 20 := by exact_mod_cast hj
  have hx0 : 0 < x := by linarith
  have hd : 0 ≤ x - ↑(j + 1) := by linarith
  have ht0 := zero_le_one.trans ht
  rw [F_step x k T C htc, ← add_div]
  calc
    _ ≤ Y x T (j + 1) ^ k / 2 ^ (j + 1) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      unfold R at hrem
      linarith only [hrem]
    _ = (x - ↑(j + 1)) ^ k / x ^ k * ((T ^ k) ^ (j + 1) / 2 ^ (j + 1)) := by
      unfold Y
      rw [div_pow, mul_pow, ← pow_mul, Nat.mul_comm (j + 1) k, pow_mul]
      ring
    _ ≤ _ := by
      apply mul_le_of_le_one_right (by positivity)
      rw [div_le_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ (pow_nonneg ht0 k) hp _

-- Closed form of the sum of D i squared divided by 2 ^ i for 1 ≤ i ≤ j.
private noncomputable def W (j : ℕ) : ℝ :=
  12 - ((j : ℝ) ^ 4 + 2 * (j : ℝ) ^ 3 + 9 * (j : ℝ) ^ 2 + 32 * (j : ℝ) + 48) / 4 / 2 ^ j

private theorem W_step (j : ℕ) :
    W (j + 1) = W j + D (j + 1) ^ 2 / 2 ^ (j + 1) := by
  simp only [W, D, Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) j, div_mul_eq_div_div]
  ring

private theorem last_terms (m k : ℕ) (hm : 10000 ≤ m) (T C : ℝ)
    (hterm : ∀ j : ℕ, j + 1 ≤ 20 →
      F m k T C j - F m k T C (j + 1) + B m k * D (j + 1) ^ 2 / 2 ^ (j + 1) ≤
        ((m : ℝ) - ↑(j + 1)) ^ k / (m : ℝ) ^ k)
    (j : ℕ) (hj : j ≤ 20) :
    F m k T C 0 + B m k * W j ≤
      (∑ i ∈ range m, (i : ℝ) ^ k) / (m : ℝ) ^ k -
      (∑ i ∈ range (m - j), (i : ℝ) ^ k) / (m : ℝ) ^ k + F m k T C j := by
  induction j with
  | zero =>
    have hw : W 0 = 0 := by norm_num [W]
    rw [hw, mul_zero, add_zero, Nat.sub_zero, sub_self, zero_add]
  | succ j ih =>
    have h := ih (by omega)
    rw [show m - j = m - (j + 1) + 1 by omega, sum_range_succ, add_div,
      Nat.cast_sub (show j + 1 ≤ m by omega)] at h
    rw [W_step]
    linear_combination h + hterm j hj

private theorem prefix_bound (m k : ℕ) (hk : 1 ≤ k) (T C : ℝ)
    (ht : 0 ≤ T) (hc : 0 ≤ C) (htc : T * (C + 1) = 2 * C)
    (hp : T ^ k ≤ 2) (hm : 0 < (m : ℝ)) (j : ℕ) (hj : j ≤ m) :
    F m k T C j ≤ (∑ i ∈ range (m - j), (i : ℝ) ^ k) / (m : ℝ) ^ k := by
  have hab : (m : ℝ) ^ k / 2 ^ j * (T ^ j / m) ^ k ≤ 1 := by
    rw [div_pow, ← pow_mul, Nat.mul_comm j k, pow_mul, ← mul_div_mul_comm,
      div_le_iff₀ (by positivity), one_mul, mul_comm ((2 : ℝ) ^ j)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg ht k) hp j) (by positivity)
  have h := geometric_lower k hk T C ht hc htc hp (m - j) ((m : ℝ) ^ k / 2 ^ j)
    (T ^ j / m) (by positivity) (by positivity) hab
  rw [Nat.cast_sub hj] at h
  rw [le_div_iff₀ (pow_pos hm k)]
  refine le_trans (le_of_eq ?_) h
  unfold F
  ring

private theorem surplus {x K : ℝ} (hx : 10000 ≤ x) (hk : 691 / 1000 * x ≤ K - 1)
    (T : ℝ) :
    1 < F x K T ((x - 1) / (x - 3)) 0 + B x K * W 20 := by
  have hx0 : 0 < x := by linarith
  have h3 : 0 < x - 3 := by linarith
  have hk0 : 0 < K := by linarith
  have hf : F x K T ((x - 1) / (x - 3)) 0 = 1 - 4 * K / (x * (x - 3) ^ 2) := by
    rw [F, pow_zero, Nat.cast_zero, pow_zero, div_one]
    field_simp
    ring
  have hw : W 20 = 783615 / 65536 := by norm_num [W]
  have hratio : 8 * x ^ 2 < 995 / 1000 * (691 / 1000) * (783615 / 65536) * (x - 3) ^ 2 := by
    linarith only [hx, mul_le_mul_of_nonneg_right hx hx0.le]
  have hgain : 8 * x ^ 3 < 995 / 1000 * (K - 1) * (783615 / 65536) * (x - 3) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hk
      (show 0 ≤ 995 / 1000 * (783615 / 65536) * (x - 3) ^ 2 by positivity)
    linarith only [mul_lt_mul_of_pos_left hratio hx0, h]
  have h : 4 * K / (x * (x - 3) ^ 2) < B x K * (783615 / 65536) := by
    rw [B, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_mul_of_pos_left hgain (mul_pos hk0 hx0)]
  rw [hf, hw]
  linarith only [h]

private theorem large (k m : ℕ) (hm : 10000 ≤ m) (hk : 2 ≤ k)
    (hu : 36 * k < 25 * m) (hl : 2 * (m - 3) ^ k < (m - 2) ^ k)
    (hr : (m - 1) ^ k < 2 * (m - 2) ^ k) :
    ErdosMoser.powerSum k m ≠ m ^ k := by
  have hx : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : (0 : ℝ) < m := by linarith
  have h2 : 0 < (m : ℝ) - 2 := by linarith
  have h3 : 0 < (m : ℝ) - 3 := by linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu' : (k : ℝ) ≤ 7 / 10 * (m : ℝ) := by
    have h : 36 * (k : ℝ) < 25 * (m : ℝ) := by exact_mod_cast hu
    linarith only [h, hx]
  have hl' : 2 * (↑(m - 3) : ℝ) ^ k < (↑(m - 2) : ℝ) ^ k := by exact_mod_cast hl
  have hr' : (↑(m - 1) : ℝ) ^ k < 2 * (↑(m - 2) : ℝ) ^ k := by exact_mod_cast hr
  rw [Nat.cast_sub (show 3 ≤ m by omega), Nat.cast_sub (show 2 ≤ m by omega)] at hl'
  rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub (show 2 ≤ m by omega)] at hr'
  norm_num at hl' hr'
  let T := ((m : ℝ) - 1) / ((m : ℝ) - 2)
  let C := ((m : ℝ) - 1) / ((m : ℝ) - 3)
  have ht : 1 ≤ T := (one_le_div₀ h2).mpr (by linarith)
  have hc : 0 ≤ C := div_nonneg (by linarith) h3.le
  have htx : T * ((m : ℝ) - 2) = (m : ℝ) - 1 := div_mul_cancel₀ _ h2.ne'
  have htc : T * (C + 1) = 2 * C := by
    unfold T C
    field_simp
    ring
  have hp : T ^ k ≤ 2 := by
    unfold T
    rw [div_pow, div_le_iff₀ (pow_pos h2 k)]
    exact hr'.le
  have hlast := last_terms m k hm T C (term_bound hx ht htx htc k hk' hu' hp) 20 le_rfl
  have hpre := prefix_bound m k (by omega) T C (zero_le_one.trans ht) hc htc hp hx0 20
    (by omega)
  have hstart : 1 < F m k T C 0 + B m k * W 20 := surplus hx (slope hx k hl') T
  intro heq
  rw [as_range k m (by omega)] at heq
  have hsum : (∑ i ∈ range m, (i : ℝ) ^ k) = (m : ℝ) ^ k := by
    simp only [← Nat.cast_pow, ← Nat.cast_sum]
    exact_mod_cast heq
  rw [hsum, div_self (pow_pos hx0 k).ne'] at hlast
  linarith only [hstart, hpre, hlast]

end MoserFirstCrossing

open MoserFirstCrossing

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro k m _ hk _ _ _ h8 h9 _ _ _ _ h₁ h₂ h₃ h₄ _ hu _ hl hr
  rcases lt_or_ge m 10000 with hm | hm
  · obtain ⟨p, hp, hne, h⟩ := small m hm h8 h9
    rcases h with ⟨hd, hn⟩ | ⟨hd, hn⟩ | ⟨hd, hn⟩ | ⟨hd, hn⟩
    · exact (hn (h₁ p hp hd).2).elim
    · exact (hn (h₂ p hp hne hd).2).elim
    · exact (hn (h₃ p hp hd).2).elim
    · exact (hn (h₄ p hp hd).2).elim
  · exact large k m hm hk hu hl hr

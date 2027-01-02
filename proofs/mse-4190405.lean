import OMAStatements.S_mse_4190405

-- Problem: Asymptotic behavior of recurrence x_{n+1} = Stdev(x_1, ..., x_n)
-- Upstream: statements/mse-4190405.lean (declaration main)
-- Credit: @bluesky314

open Filter Finset
open scoped BigOperators Topology
open OMA.S_mse_4190405

alias tendNat := tendsto_add_atTop_iff_nat
alias mulLE := mul_le_mul_of_nonneg_left
alias divLE := div_le_div_iff₀
alias mulNN := mul_nonneg
alias powNN := pow_nonneg
alias sqNN := sq_nonneg
open OMA.S_mse_4190405 renaming ratio → ρ, correction → δ, exponent → β
open Real renaming sqrt → σ, sqrt_pos → rtPos, sq_sqrt → sqRt, rpow_pos_of_pos → rpPos, log → ℓ, exp → ε
open Finset renaming sum_range_succ → sumS

section Mse4190405Proof

private noncomputable def w₀ : ℝ := (13 + 3 * σ 33) / 4
private noncomputable def z₀ : ℝ := w₀ ^ (1 / 3 : ℝ)
private noncomputable def r₀ : ℝ := (1 - β)⁻¹
noncomputable def f (t y : ℝ) : ℝ :=
  (y + t) / σ (1 + t * (1 + (y - 1) ^ 2))

lemma N :
    (5744 : ℝ) / 1000 < σ 33 ∧ σ 33 < 5745 / 1000 := by
  have hsq : σ 33 ^ 2 = 33 := sqRt (by norm_num)
  have hnn : 0 ≤ σ 33 := Real.sqrt_nonneg 33
  constructor <;> nlinarith

lemma o : 0 < z₀ ∧ z₀ ^ 3 = w₀ := by
  have hw : 0 < w₀ := by
    unfold w₀
    linarith [N.1]
  have hz : 0 < z₀ := rpPos hw (1 / 3 : ℝ)
  refine ⟨hz, ?_⟩
  unfold z₀
  rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]
  norm_num

lemma q7 : (1962 : ℝ) / 1000 < z₀ ∧ z₀ < 1963 / 1000 := by
  refine ⟨lt_of_pow_lt_pow_left₀ 3 o.1.le ?_, lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_⟩ <;>
    rw [o.2] <;> unfold w₀ <;> linarith [N.1,N.2]

lemma q8 : 2 * z₀ ^ 6 - 13 * z₀ ^ 3 - 16 = 0 := by
  rw [show z₀ ^ 6 = (z₀ ^ 3) ^ 2 by ring,o.2]
  unfold w₀
  have hsq : σ 33 ^ 2 = 33 := sqRt (by norm_num)
  linear_combination (9 / 8 : ℝ) * hsq

lemma E :
    β = (2 + 2 / z₀ - z₀) / 3 := rfl

lemma H :
    (3519 : ℝ) / 10000 < β ∧
      β < 3526 / 10000 := by
  have ⟨hl,hu⟩ := q7
  have ht : (0 : ℝ) < 2 := by norm_num
  have low := div_lt_div_of_pos_left ht o.1 hu
  have high := div_lt_div_of_pos_left ht (by norm_num) hl
  rw [E]
  constructor <;> linarith

lemma M :
    β ^ 2 =
      (1 - 2 * β) * (1 - β) ^ 2 := by
  have hz : z₀ ≠ 0 := o.1.ne'
  have h6 := q8
  rw [E]
  field_simp [hz]
  linear_combination -h6

lemma A :
    (1542 : ℝ) / 1000 < r₀ ∧ r₀ < 1545 / 1000 ∧
      1 - r₀⁻¹ = β ∧
      r₀ * (1 + (r₀ - 1) ^ 2) = 2 := by
  have ⟨he1,he2⟩ := H
  have q0 : 0 < 1 - β := by linarith
  unfold r₀
  refine ⟨?_,?_,?_,?_⟩
  · rw [lt_inv_comm₀ (by norm_num) q0]; linarith
  · rw [inv_lt_comm₀ q0 (by norm_num)]; linarith
  · rw [inv_inv]; ring
  · field_simp [q0.ne']
    linear_combination M

lemma l {a b d : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (hd : 0 < d)
    (hsq : a ^ 2 * d ≤ b ^ 2) : a ≤ b / σ d := by
  have hs := rtPos.2 hd
  rwa [le_div_iff₀ hs, ← sq_le_sq₀ (mulNN ha hs.le) _hb, mul_pow, sqRt hd.le]

lemma v {b c d : ℝ} (_hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 < d)
    (hsq : b ^ 2 ≤ c ^ 2 * d) : b / σ d ≤ c := by
  have hs := rtPos.2 hd
  rwa [div_le_iff₀ hs, ← sq_le_sq₀ _hb (mulNN hc hs.le), mul_pow, sqRt hd.le]

lemma q {t y1 y2 : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hy1 : 1 ≤ y1) (hy12 : y1 ≤ y2) (hy2 : y2 ≤ 2) :
    f t y1 ≤ f t y2 := by
  unfold f
  set d1 : ℝ := 1 + t * (1 + (y1 - 1) ^ 2)
  set d2 : ℝ := 1 + t * (1 + (y2 - 1) ^ 2)
  have hd1 : 0 < d1 := by positivity
  have hd2 : 0 < d2 := by positivity
  have hs1 : 0 < σ d1 := rtPos.2 hd1
  have hs2 : 0 < σ d2 := rtPos.2 hd2
  rw [divLE hs1 hs2]
  have q57 : σ d1 ^ 2 = d1 := sqRt hd1.le
  have q50 : σ d2 ^ 2 = d2 := sqRt hd2.le
  have q9 : 0 ≤ (y2 + t) ^ 2 * d1 - (y1 + t) ^ 2 * d2 := by
    have q63 :
        (y2 + t) ^ 2 * d1 - (y1 + t) ^ 2 * d2 =
          (t + 1) * (y2 - y1) *
            ((y1 + y2) + 2 * t - t * (2 * y1 * y2 - y1 - y2) - t ^ 2 * (y1 + y2 - 2)) := by
      dsimp [d1, d2]
      ring
    rw [q63]
    have hbr : 0 ≤ (y1 + y2) + 2 * t - t * (2 * y1 * y2 - y1 - y2) - t ^ 2 * (y1 + y2 - 2) := by
      nlinarith [mulNN (sub_nonneg.2 hy1) (sub_nonneg.2 (show 1 ≤ y2 by linarith)),
        mulNN ht0.le (sub_nonneg.2 ht1)]
    exact mulNN (mulNN (by linarith) (by linarith)) hbr
  have hsq_diff :
      ((y1 + t) * σ d2) ^ 2 ≤ ((y2 + t) * σ d1) ^ 2 := by
    rw [mul_pow, mul_pow, q57, q50]
    linarith
  have hp1 : 0 ≤ (y1 + t) * σ d2 := mulNN (by linarith) hs2.le
  have hp2 : 0 ≤ (y2 + t) * σ d1 := mulNN (by linarith) hs1.le
  nlinarith

lemma g (n : ℕ) :
    ρ (n + 1) =
      f (((n : ℝ) + 2)⁻¹) (ρ n) := rfl

lemma e (n : ℕ) :
    1 ≤ ρ n ∧ ρ n ≤ 2 := by
  induction n with
  | zero =>
    simp [ρ]
  | succ n ih =>
    rw [g]
    set t : ℝ := ((n : ℝ) + 2)⁻¹
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      dsimp [t]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlo : 1 ≤ f t 1 := by
      unfold f
      apply l (by norm_num) (by positivity) (by positivity)
      nlinarith
    have hhi : f t 2 ≤ 2 := by
      unfold f
      apply v (by positivity) (by norm_num) (by positivity)
      nlinarith
    exact ⟨hlo.trans (q ht0 ht1 le_rfl ih.1 ih.2),
      (q ht0 ht1 ih.1 ih.2 le_rfl).trans hhi⟩

lemma s :
    (6 : ℝ) / 5 ≤ ρ 1 ∧
      (13 : ℝ) / 10 ≤ ρ 2 ∧
      (23 : ℝ) / 20 ≤ ρ 3 := by
  have h1 : (6 : ℝ) / 5 ≤ ρ 1 := by
    have heq : ρ 1 = f (1 / 2) 1 := by
      rw [g 0]; simp [ρ]
    rw [heq]; unfold f
    apply l <;> norm_num
  have h2 : (13 : ℝ) / 10 ≤ ρ 2 := by
    have heq : ρ 2 = f (1 / 3) (ρ 1) := by
      rw [g 1]; norm_num
    rw [heq]
    have hg : (13 : ℝ) / 10 ≤ f (1 / 3) (6 / 5) := by
      unfold f
      apply l <;> norm_num
    exact hg.trans (q (by norm_num) (by norm_num) (by norm_num) h1 (e 1).2)
  have h3 : (23 : ℝ) / 20 ≤ ρ 3 := by
    have heq : ρ 3 = f (1 / 4) (ρ 2) := by
      rw [g 2]; norm_num
    rw [heq]
    have hg : (23 : ℝ) / 20 ≤ f (1 / 4) (13 / 10) := by
      unfold f
      apply l <;> norm_num
    exact hg.trans (q (by norm_num) (by norm_num) (by norm_num) h2 (e 2).2)
  exact ⟨h1, h2, h3⟩

lemma R :
    r₀ - 2 / 5 ≤ ρ 3 ∧
      ρ 3 ≤ r₀ + 2 / 5 := by
  have ⟨hr1, hr2, _, _⟩ := A
  have h3lo := s.2.2
  have h1 : f (1 / 4) 2 ≤ 194 / 100 := by
    unfold f
    apply v <;> norm_num
  have hmono := q (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    (e 2).1 (e 2).2 le_rfl
  have heq : ρ 3 = f (1 / 4) (ρ 2) := by
    rw [g 2]; norm_num
  exact ⟨by linarith, by linarith⟩

lemma I (r : ℝ) (hr1 : (1542 : ℝ) / 1000 < r)
    (hr2 : r < 1545 / 1000) (hrc : r ^ 3 - 2 * r ^ 2 + 2 * r - 2 = 0) (k : ℕ) :
    r - 2 / ((k : ℝ) + 6) ≤ f (((k : ℝ) + 5)⁻¹) (r - 2 / ((k : ℝ) + 5)) := by
  have q48 : (3 : ℝ) / 2 < r := by linarith
  have q49 : r < 8 / 5 := by linarith
  have q44 : (9 : ℝ) / 4 < r ^ 2 := by nlinarith
  have hsq_hi : r ^ 2 < 64 / 25 := by nlinarith
  set tk : ℝ := (k : ℝ)
  have htk : 0 ≤ tk := Nat.cast_nonneg k
  set m : ℝ := tk + 5
  have h : 0 < m := by linarith
  have w : 0 < m + 1 := by linarith
  set L : ℝ := r - 2 / m
  set Ln : ℝ := r - 2 / (m + 1)
  have hL_pos : 0 ≤ L := by
    dsimp [L]
    have : 2 / m ≤ 2 / 5 := by rw [divLE h (by norm_num)]; linarith
    linarith
  have q31 : 0 ≤ Ln := by
    dsimp [Ln]
    have : 2 / (m + 1) ≤ 2 / 6 := by rw [divLE w (by norm_num)]; linarith
    linarith
  unfold f
  have q37 : tk + 6 = m + 1 := by dsimp [m]; ring
  rw [q37]
  set d : ℝ := 1 + m⁻¹ * (1 + (L - 1) ^ 2)
  have hd : 0 < d := by positivity
  apply l q31 (by positivity) hd
  suffices q34 : 0 ≤ m ^ 3 * (m + 1) ^ 2 * ((L + m⁻¹) ^ 2 - Ln ^ 2 * d) by
    have q32 : 0 < m ^ 3 * (m + 1) ^ 2 := by positivity
    nlinarith
  have q9 :
      m ^ 3 * (m + 1) ^ 2 * ((L + m⁻¹) ^ 2 - Ln ^ 2 * d) =
        (r * (-tk ^ 4 - 22 * tk ^ 3 - 181 * tk ^ 2 - 660 * tk - 900) +
            8 * tk ^ 3 + 132 * tk ^ 2 + 724 * tk + 1320) *
            (r ^ 3 - 2 * r ^ 2 + 2 * r - 2) +
          ((4 * r ^ 2 - 12 * r + 13) * tk ^ 3 +
            (44 * r ^ 2 - 176 * r + 213) * tk ^ 2 +
            (120 * r ^ 2 - 820 * r + 1148) * tk +
            (-4 * r ^ 2 - 1184 * r + 2024)) := by
    dsimp [L, Ln, d, m]
    field_simp [h.ne', w.ne']
    ring
  rw [q9, hrc]
  have hc3 : 0 < 4 * r ^ 2 - 12 * r + 13 := by linarith [sqNN (2 * r - 3)]
  have hc2 : 0 < 44 * r ^ 2 - 176 * r + 213 := by linarith [sqNN (2 * r - 4)]
  have hc1 : 0 < 120 * r ^ 2 - 820 * r + 1148 := by linarith
  have hc0 : 0 < -4 * r ^ 2 - 1184 * r + 2024 := by linarith
  have hp3 : 0 ≤ (4 * r ^ 2 - 12 * r + 13) * tk ^ 3 := by positivity
  have hp2 : 0 ≤ (44 * r ^ 2 - 176 * r + 213) * tk ^ 2 := by positivity
  have hp1 : 0 ≤ (120 * r ^ 2 - 820 * r + 1148) * tk := by positivity
  linarith

lemma J (r : ℝ) (hr1 : (1542 : ℝ) / 1000 < r)
    (hr2 : r < 1545 / 1000) (hrc : r ^ 3 - 2 * r ^ 2 + 2 * r - 2 = 0) (k : ℕ) :
    f (((k : ℝ) + 5)⁻¹) (r + 2 / ((k : ℝ) + 5)) ≤ r + 2 / ((k : ℝ) + 6) := by
  have q48 : (3 : ℝ) / 2 < r := by linarith
  have q49 : r < 8 / 5 := by linarith
  have q44 : (9 : ℝ) / 4 < r ^ 2 := by nlinarith
  set tk : ℝ := (k : ℝ)
  have htk : 0 ≤ tk := Nat.cast_nonneg k
  set m : ℝ := tk + 5
  have h : 0 < m := by linarith
  have w : 0 < m + 1 := by linarith
  set U : ℝ := r + 2 / m
  set Un : ℝ := r + 2 / (m + 1)
  have q38 : 0 ≤ Un := by dsimp [Un]; positivity
  unfold f
  have q37 : tk + 6 = m + 1 := by dsimp [m]; ring
  rw [q37]
  set d : ℝ := 1 + m⁻¹ * (1 + (U - 1) ^ 2)
  have hd : 0 < d := by positivity
  apply v (by dsimp [U]; positivity) q38 hd
  suffices q34 : 0 ≤ m ^ 3 * (m + 1) ^ 2 * (Un ^ 2 * d - (U + m⁻¹) ^ 2) by
    have q32 : 0 < m ^ 3 * (m + 1) ^ 2 := by positivity
    nlinarith
  have q9 :
      m ^ 3 * (m + 1) ^ 2 * (Un ^ 2 * d - (U + m⁻¹) ^ 2) =
        (r * (tk ^ 4 + 22 * tk ^ 3 + 181 * tk ^ 2 + 660 * tk + 900) +
            8 * tk ^ 3 + 132 * tk ^ 2 + 724 * tk + 1320) *
            (r ^ 3 - 2 * r ^ 2 + 2 * r - 2) +
          ((4 * r ^ 2 - 12 * r + 11) * tk ^ 3 +
            (92 * r ^ 2 - 224 * r + 179) * tk ^ 2 +
            (648 * r ^ 2 - 1332 * r + 948) * tk +
            (1444 * r ^ 2 - 2544 * r + 1656)) := by
    dsimp [U, Un, d, m]
    field_simp [h.ne', w.ne']
    ring
  rw [q9, hrc]
  have hc3 : 0 < 4 * r ^ 2 - 12 * r + 11 := by linarith [sqNN (2 * r - 3)]
  have hc2 : 0 < 92 * r ^ 2 - 224 * r + 179 := by linarith [sqNN (2 * r - 2)]
  have hc1 : 0 < 648 * r ^ 2 - 1332 * r + 948 := by linarith
  have hc0 : 0 < 1444 * r ^ 2 - 2544 * r + 1656 := by linarith
  have hp3 : 0 ≤ (4 * r ^ 2 - 12 * r + 11) * tk ^ 3 := by positivity
  have hp2 : 0 ≤ (92 * r ^ 2 - 224 * r + 179) * tk ^ 2 := by positivity
  have hp1 : 0 ≤ (648 * r ^ 2 - 1332 * r + 948) * tk := by positivity
  linarith

lemma K (k : ℕ) :
    r₀ - 2 / ((k : ℝ) + 5) ≤ ρ (k + 3) ∧
      ρ (k + 3) ≤ r₀ + 2 / ((k : ℝ) + 5) := by
  have ⟨hr1, hr2, _, q4⟩ := A
  have hrc : r₀ ^ 3 - 2 * r₀ ^ 2 + 2 * r₀ - 2 = 0 := by linear_combination q4
  induction k with
  | zero =>
    simpa using R
  | succ k ih =>
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have heq : ρ (k + 1 + 3) =
        f (((k : ℝ) + 5)⁻¹) (ρ (k + 3)) := by
      have : k + 1 + 3 = (k + 3) + 1 := by omega
      rw [this, g]
      congr 1
      push_cast
      ring
    rw [heq]
    have ht0 : 0 < ((k : ℝ) + 5)⁻¹ := by positivity
    have ht1 : ((k : ℝ) + 5)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hL1 : 1 ≤ r₀ - 2 / ((k : ℝ) + 5) := by
      have : 2 / ((k : ℝ) + 5) ≤ 2 / 5 := by
        rw [divLE (by positivity) (by norm_num)]; linarith
      linarith
    have hU2 : r₀ + 2 / ((k : ℝ) + 5) ≤ 2 := by
      have : 2 / ((k : ℝ) + 5) ≤ 2 / 5 := by
        rw [divLE (by positivity) (by norm_num)]; linarith
      linarith
    have hlo := (I r₀ hr1 hr2 hrc k).trans
      (q ht0 ht1 hL1 ih.1 (ih.2.trans hU2))
    have hhi := (q ht0 ht1 (hL1.trans ih.1) ih.2 hU2).trans
      (J r₀ hr1 hr2 hrc k)
    have q18 : ((k + 1 : ℕ) : ℝ) + 5 = (k : ℝ) + 6 := by push_cast; ring
    rw [q18]
    exact ⟨hlo, hhi⟩

lemma F (n : ℕ) :
    |ρ n - r₀| ≤ 2 / ((n : ℝ) + 2) := by
  have ⟨hr1, hr2, _, _⟩ := A
  have ⟨h1lo, q65, _⟩ := s
  rcases lt_or_ge n 3 with hn | hn
  · interval_cases n
    · simp [ρ]
      rw [abs_le]; constructor <;> linarith
    · have hb := (e 1).2
      norm_num
      rw [abs_le]; constructor <;> linarith
    · have hb := (e 2).2
      norm_num
      rw [abs_le]; constructor <;> linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hk := K k
    have q18 : ((3 + k : ℕ) : ℝ) + 2 = (k : ℝ) + 5 := by push_cast; ring
    have q69 : 3 + k = k + 3 := by omega
    rw [q18, q69, abs_le]
    constructor <;> linarith

lemma q2 : Tendsto ρ atTop (𝓝 r₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (λ _ ↦ norm_nonneg _) (λ n ↦ F n) ?_
  have h1 : Tendsto (λ n : ℕ => (((n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendNat 2).mpr (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have q3 : (λ n : ℕ => 2 / ((n : ℝ) + 2)) = λ n : ℕ => (2 : ℝ) * (((n + 2 : ℕ) : ℝ))⁻¹ := by
    ext n; push_cast; ring
  rw [q3]
  simpa using h1.const_mul (2 : ℝ)

lemma B {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 ≤ ℓ (1 + u) ∧ ℓ (1 + u) ≤ u := by
  have h1u : 0 < 1 + u := by linarith
  have hhi : ℓ (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos h1u]
  have hlo : u - u ^ 2 ≤ ℓ (1 + u) := by
    have P := Real.log_le_sub_one_of_pos (inv_pos.2 h1u)
    rw [Real.log_inv] at P
    have q67 : (u - u ^ 2) * (1 + u) ≤ u := by nlinarith [powNN hu 3]
    have hfrac : u - u ^ 2 ≤ u / (1 + u) := (le_div_iff₀ h1u).mpr q67
    have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1u.ne']; ring
    linarith
  exact ⟨hlo, hhi⟩

lemma S (n : ℕ) :
    |δ r₀ n| ≤ 4 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  have ⟨hr1, hr2, _, _⟩ := A
  have Q : 0 < r₀ := by linarith
  have q66 := e n
  have p : 0 < ρ n := by linarith
  set t : ℝ := ((n : ℝ) + 2)⁻¹
  have W : 0 < t := by positivity
  have hb1 := B (div_nonneg W.le p.le)
  have hb2 := B W.le
  have q1 : 0 < r₀⁻¹ := inv_pos.2 Q
  have hr_inv_lt1 : r₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hdiff_le :
      |δ r₀ n| ≤
        |t / ρ n - r₀⁻¹ * t| +
          (t / ρ n) ^ 2 + r₀⁻¹ * t ^ 2 := by
    unfold δ
    dsimp only []
    change |ℓ (1 + t / ρ n) - r₀⁻¹ * ℓ (1 + t)| ≤ _
    have q65 : r₀⁻¹ * (t - t ^ 2) ≤ r₀⁻¹ * ℓ (1 + t) :=
      mulLE hb2.1 q1.le
    have h2hi : r₀⁻¹ * ℓ (1 + t) ≤ r₀⁻¹ * t :=
      mulLE hb2.2 q1.le
    rw [abs_le]
    constructor
    · linarith [le_abs_self (r₀⁻¹ * t - t / ρ n),
        abs_sub_comm (t / ρ n) (r₀⁻¹ * t)]
    · linarith [le_abs_self (t / ρ n - r₀⁻¹ * t)]
  have hlin : |t / ρ n - r₀⁻¹ * t| ≤ 2 * t ^ 2 := by
    have heq : t / ρ n - r₀⁻¹ * t =
        t * (r₀ - ρ n) / (ρ n * r₀) := by
      field_simp [p.ne', Q.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos W, abs_of_pos (mul_pos p Q),
      abs_sub_comm]
    have habs : |ρ n - r₀| ≤ 2 * t := by
      simpa [t, div_eq_mul_inv] using F n
    have hden : 1 ≤ ρ n * r₀ := by nlinarith
    rw [div_le_iff₀ (mul_pos p Q)]
    nlinarith
  have hsq1 : (t / ρ n) ^ 2 ≤ t ^ 2 := by
    have : t / ρ n ≤ t := div_le_self W.le q66.1
    nlinarith [div_nonneg W.le p.le]
  have hsq2 : r₀⁻¹ * t ^ 2 ≤ t ^ 2 := by nlinarith [sqNN t]
  have q60 : |δ r₀ n| ≤ 4 * t ^ 2 := by linarith
  have q45 : 4 * t ^ 2 ≤ 4 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
    dsimp [t]
    rw [inv_pow, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact q60.trans q45

lemma G :
    Summable (λ n ↦ |δ r₀ n|) := by
  have hp : Summable (λ n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hp4 : Summable (λ n : ℕ => 4 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    simpa [div_eq_mul_inv] using hp.mul_left (4 : ℝ)
  exact Summable.of_nonneg_of_le (λ _ ↦ abs_nonneg _) S hp4

lemma C {x : ℕ → ℝ} (hx0 : 0 < x 0) (hev : evolves x) :
    x 1 = 0 ∧ x 2 = x 0 / 2 ∧
      ∀ k : ℕ, 0 < x (k + 2) ∧
        (∑ j ∈ range (k + 2), x j) = ((k : ℝ) + 2) * ρ k * x (k + 2) := by
  have hx1 : x 1 = 0 := by
    simpa using hev 0
  have hx2 : x 2 = x 0 / 2 := by
    have h1 := hev 1
    simp [sumS, hx1] at h1
    norm_num at h1
    rw [h1]
    have q3 : x 0 ^ 2 / 2 - (x 0 / 2) ^ 2 = (x 0 / 2) ^ 2 := by ring
    rw [q3, Real.sqrt_sq (by positivity)]
  refine ⟨hx1, hx2, ?_⟩
  intro k
  induction k with
  | zero =>
    refine ⟨by linarith, ?_⟩
    simp [sumS, hx1, hx2, ρ]
    ring
  | succ k ih =>
    have ⟨hk_pos, hk_sum⟩ := ih
    set m : ℝ := (k : ℝ) + 2
    have h : 0 < m := by positivity
    have p : 0 < ρ k := by linarith [(e k).1]
    have q21 := hev (k + 1)
    have Z : x (k + 2) ^ 2 =
        (∑ j ∈ range (k + 2), x j ^ 2) / m - ((∑ j ∈ range (k + 2), x j) / m) ^ 2 := by
      have q54 : ((k + 1 : ℕ) : ℝ) + 1 = m := by dsimp [m]; push_cast; ring
      have q19 : x (k + 2) = σ
          ((∑ j ∈ range (k + 2), x j ^ 2) / m - ((∑ j ∈ range (k + 2), x j) / m) ^ 2) := by
        rw [← q54]
        exact q21
      have q40 : 0 ≤ (∑ j ∈ range (k + 2), x j ^ 2) / m - ((∑ j ∈ range (k + 2), x j) / m) ^ 2 := by
        by_contra q35
        have hneg' : (∑ j ∈ range (k + 2), x j ^ 2) / m - ((∑ j ∈ range (k + 2), x j) / m) ^ 2 < 0 :=
          lt_of_not_ge q35
        have hzero : x (k + 2) = 0 := by rw [q19]; exact Real.sqrt_eq_zero_of_nonpos hneg'.le
        linarith
      rw [q19, sqRt q40]
    have hQ : ∑ j ∈ range (k + 2), x j ^ 2 =
        m * x (k + 2) ^ 2 * (1 + ρ k ^ 2) := by
      rw [hk_sum] at Z
      field_simp [h.ne'] at Z ⊢
      linear_combination -Z
    have q26 := hev (k + 2)
    have q41 : ((k + 2 : ℕ) : ℝ) + 1 = m + 1 := by dsimp [m]; push_cast; ring
    have w : 0 < m + 1 := by positivity
    set t : ℝ := m⁻¹
    set D : ℝ := 1 + t * (1 + (ρ k - 1) ^ 2)
    have q20 : 0 < D := by dsimp [D, t]; positivity
    have q33 :
        (∑ j ∈ range (k + 3), x j ^ 2) / (m + 1) - ((∑ j ∈ range (k + 3), x j) / (m + 1)) ^ 2 =
          (m / (m + 1) * x (k + 2)) ^ 2 * D := by
      rw [sum_range_succ _ (k+2), sum_range_succ _ (k+2), hQ, hk_sum]
      dsimp [D, t]
      field_simp [h.ne', w.ne']
      ring
    have q14 : x (k + 3) = m / (m + 1) * x (k + 2) * σ D := by
      have q56 : x (k + 3) = σ
          ((∑ j ∈ range (k + 3), x j ^ 2) / (m + 1) - ((∑ j ∈ range (k + 3), x j) / (m + 1)) ^ 2) := by
        rw [← q41]
        exact q26
      rw [q56, q33, Real.sqrt_mul (sqNN _), Real.sqrt_sq (by positivity)]
    have q10 : 0 < x (k + 3) := by
      rw [q14]
      have hsD : 0 < σ D := rtPos.2 q20
      positivity
    refine ⟨q10, ?_⟩
    have q27 : ((k + 1 : ℕ) : ℝ) + 2 = m + 1 := by dsimp [m]; push_cast; ring
    rw [sum_range_succ _ (k+2), hk_sum, q27, g, q14]
    unfold f
    change m * ρ k * x (k + 2) + x (k + 2) =
      (m + 1) * ((ρ k + t) / σ D) *
        (m / (m + 1) * x (k + 2) * σ D)
    have q43 : σ D ≠ 0 := (rtPos.2 q20).ne'
    dsimp [t]
    field_simp [h.ne', w.ne', q43]

lemma T {x : ℕ → ℝ} (hx0 : 0 < x 0) (hev : evolves x)
    (k : ℕ) :
    ∑ j ∈ range k, δ r₀ j =
      ℓ ((∑ i ∈ range (k + 2), x i) / x 0) - r₀⁻¹ * ℓ (((k : ℝ) + 2) / 2) := by
  have ⟨hx1, _, P⟩ := C hx0 hev
  induction k with
  | zero =>
    simp [sumS, hx1, div_self hx0.ne']
  | succ k ih =>
    rw [sumS, ih]
    set m : ℝ := (k : ℝ) + 2
    have h : 0 < m := by positivity
    have p : 0 < ρ k := by linarith [(e k).1]
    have ⟨hk_pos, hk_sum⟩ := P k
    have Y : 0 < ∑ i ∈ range (k + 2), x i := by rw [hk_sum]; positivity
    have q16 : ∑ i ∈ range (k + 3), x i =
        (∑ i ∈ range (k + 2), x i) * (1 + m⁻¹ / ρ k) := by
      rw [sumS _ (k + 2), hk_sum]
      field_simp [h.ne', p.ne']
      ring
    have q25 : 0 < 1 + m⁻¹ / ρ k := by positivity
    have q3 : (((k + 1 : ℕ) : ℝ) + 2) / 2 = (m / 2) * (1 + m⁻¹) := by
        dsimp [m]; push_cast; field_simp [h.ne']; ring
    rw [q16, mul_div_right_comm, Real.log_mul (div_pos Y hx0).ne' q25.ne',
      q3, Real.log_mul (by positivity) (by positivity)]
    dsimp [δ, m]
    ring

lemma O {x : ℕ → ℝ} (hx0 : 0 < x 0) (hev : evolves x)
    (k : ℕ) :
    (((k + 2 : ℕ) : ℝ) + 1) ^ (1 - r₀⁻¹) * x (k + 2) / x 0 =
      ((((k : ℝ) + 3) / ((k : ℝ) + 2)) ^ (1 - r₀⁻¹)) *
        (ε (∑ j ∈ range k, δ r₀ j) /
          (ρ k * (2 : ℝ) ^ r₀⁻¹)) := by
  have ⟨_, _, P⟩ := C hx0 hev
  have ⟨hk_pos, hk_sum⟩ := P k
  set m : ℝ := (k : ℝ) + 2
  have h : 0 < m := by positivity
  have w : 0 < (k : ℝ) + 3 := by positivity
  have p : 0 < ρ k := by linarith [(e k).1]
  have Y : 0 < ∑ i ∈ range (k + 2), x i := by rw [hk_sum]; positivity
  have hcs := T hx0 hev k
  have q68 :
      ε (∑ j ∈ range k, δ r₀ j) =
        ((∑ i ∈ range (k + 2), x i) / x 0) / ((m / 2) ^ r₀⁻¹) := by
    rw [hcs, Real.exp_sub, Real.exp_log (div_pos Y hx0)]
    congr 1
    rw [mul_comm, Real.rpow_def_of_pos (by positivity : 0 < m / 2)]
  have q23 : (m / 2) ^ r₀⁻¹ = m ^ r₀⁻¹ / (2 : ℝ) ^ r₀⁻¹ :=
    Real.div_rpow h.le (by norm_num) _
  have q5 : m ^ (1 - r₀⁻¹) * m ^ r₀⁻¹ = m := by
    rw [← Real.rpow_add h]
    simp
  have q47 : ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 := by push_cast; ring
  have q17 : (((k : ℝ) + 3) / m) ^ (1 - r₀⁻¹) =
      ((k : ℝ) + 3) ^ (1 - r₀⁻¹) / m ^ (1 - r₀⁻¹) :=
    Real.div_rpow w.le h.le _
  have V : 0 < m ^ (1 - r₀⁻¹) := rpPos h _
  have X : 0 < m ^ r₀⁻¹ := rpPos h _
  have q12 : 0 < (2 : ℝ) ^ r₀⁻¹ := rpPos (by norm_num) _
  rw [q47, q68, q23, q17, hk_sum]
  dsimp [m] at q5 h V X ⊢
  field_simp [hx0.ne', h.ne', p.ne', V.ne', X.ne', q12.ne']
  simpa [one_div] using q5

end Mse4190405Proof

theorem OMA.solution : type_of% @OMA.S_mse_4190405.main := by
  have ⟨hr1, hr2, P, q4⟩ := A
  have ⟨he1, he2⟩ := H
  have Q : 0 < r₀ := by linarith
  refine ⟨r₀, ⟨by linarith, by linarith⟩, q4, ?_⟩
  dsimp only []
  refine ⟨?_, ?_, P, G, ?_, ?_⟩
  · rw [P]; constructor <;> linarith
  · rw [P]; exact M
  · unfold amplitude; positivity
  · intro x hx0 hev
    rw [← tendNat 2, funext (O hx0 hev)]
    have q13 : Tendsto (λ k : ℕ => ((k : ℝ) + 3) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have q3 : (λ k : ℕ => ((k : ℝ) + 3) / ((k : ℝ) + 2)) =
          λ k : ℕ => 1 + ((((k + 2 : ℕ) : ℝ))⁻¹) := by
        ext k
        have q32 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        push_cast
        field_simp [q32.ne']
        ring
      rw [q3]
      have h0 : Tendsto (λ k : ℕ => (((k + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        (tendNat 2).mpr (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have h := (Real.continuousAt_rpow_const 1 (1 - r₀⁻¹) (Or.inl one_ne_zero)).tendsto.comp q13
    rw [Real.one_rpow] at h
    have z : r₀ * (2 : ℝ) ^ r₀⁻¹ ≠ 0 := by positivity
    have a := (Real.continuous_exp.tendsto _).comp G.of_abs.hasSum.tendsto_sum_nat
    simpa [Function.comp_def, amplitude] using h.mul (a.div (q2.mul tendsto_const_nhds) z)

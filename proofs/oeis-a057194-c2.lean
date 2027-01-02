import OMAStatements.S_oeis_a057194_c2

open Filter hiding seq
open Topology
open OMA.S_oeis_a057194_c2

noncomputable section
namespace Growth057194

/- 时刻 n 的状态为前 n + 2 项的积与和。 -/
def P (t n : ℕ) : ℝ := ↑(∏ k : Fin (n + 2), seq t (k + 1))
def S (t n : ℕ) : ℝ := ↑(∑ k : Fin (n + 2), seq t (k + 1))

variable (t n : ℕ)

lemma P_zero : P t 0 = t := by
  simp [P, Fin.prod_univ_two, seq]

lemma S_zero : S t 0 = 1 + t := by
  simp [S, Fin.sum_univ_two, seq]

lemma term : (seq t (n + 3) : ℝ) = P t n * S t n := by
  rw [seq, Nat.cast_mul]
  rfl

lemma P_step : P t (n + 1) = P t n * (P t n * S t n) := by
  rw [← term]
  unfold P
  rw [Fin.prod_univ_castSucc, Nat.cast_mul]
  rfl

lemma S_step : S t (n + 1) = S t n + P t n * S t n := by
  rw [← term]
  unfold S
  rw [Fin.sum_univ_castSucc, Nat.cast_add]
  rfl

variable {t} (ht : 1 ≤ t)
include ht

lemma bounds : 1 ≤ P t n ∧ 2 ≤ S t n ∧ 2 ^ n ≤ P t n := by
  induction n with
  | zero =>
    rw [P_zero, S_zero, pow_zero]
    have h : (1 : ℝ) ≤ t := by exact_mod_cast ht
    exact ⟨h, by linarith, h⟩
  | succ n ih =>
    obtain ⟨hp, hs, he⟩ := ih
    have h2 : 2 ≤ P t n * S t n := by nlinarith
    rw [P_step, S_step, pow_succ]
    exact ⟨by nlinarith, by linarith,
      mul_le_mul he h2 (by norm_num) (by linarith)⟩

lemma pos : 0 < P t n ∧ 0 < S t n := by
  obtain ⟨hp, hs, _⟩ := bounds n ht
  constructor <;> linarith

omit ht in
lemma compare (m : ℕ) (hm : 1 < m) : a m < b m := by
  have h (k : ℕ) : P 1 k < P 2 k ∧ S 1 k < S 2 k := by
    induction k with
    | zero => norm_num [P_zero, S_zero]
    | succ k ih =>
      obtain ⟨hp, hs⟩ := pos k (le_refl 1)
      have hp' := (pos k (show 1 ≤ 2 by decide)).1
      have hprod := mul_lt_mul_of_pos_left ih.2 hp
      have hlt := hprod.trans (mul_lt_mul_of_pos_right ih.1 (hs.trans ih.2))
      rw [P_step, P_step, S_step, S_step]
      exact ⟨(mul_lt_mul_of_pos_right ih.1 (mul_pos hp hs)).trans
        (mul_lt_mul_of_pos_left hlt hp'), add_lt_add ih.2 hlt⟩
  match m with
  | 0 | 1 => omega
  | 2 => simp [a, b, seq]
  | k + 3 =>
    unfold a b
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [term, term]
    obtain ⟨hp, hs⟩ := pos k (le_refl 1)
    exact (mul_lt_mul_of_pos_left (h k).2 hp).trans
      (mul_lt_mul_of_pos_right (h k).1 (hs.trans (h k).2))

/- 对数递推矩阵 ((2,1),(1,1)) 的两个特征方向分别对应 W 和 D。 -/
def r : ℝ := (Real.sqrt 5 - 1) / 2

omit ht in
lemma r_bounds : 1 / 2 ≤ r ∧ r < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  unfold r
  constructor <;> nlinarith

omit ht in
lemma r_sq : r ^ 2 = 1 - r := by
  unfold r
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

omit ht in
lemma rho_eq : ρ = 2 + r := by unfold ρ r; ring

omit ht in
lemma rho_pos : 0 < ρ := by linarith [rho_eq, r_bounds.1]

def E (t n : ℕ) := Real.log (1 + 1 / P t n)
def W (t n : ℕ) := Real.log (P t n) + r * Real.log (S t n)
def D (t n : ℕ) := Real.log (S t n) - r * Real.log (P t n)

lemma E_bound : 0 ≤ E t n ∧ E t n ≤ (1 / 2 : ℝ) ^ n := by
  have hp := (pos n ht).1
  unfold E
  constructor
  · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  · calc
      _ ≤ (1 + 1 / P t n) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / P t n := by ring
      _ ≤ 1 / 2 ^ n := one_div_le_one_div_of_le (by positivity) (bounds n ht).2.2
      _ = _ := by rw [one_div_pow]

lemma logs :
    Real.log (P t (n+1)) = 2 * Real.log (P t n) + Real.log (S t n) ∧
    Real.log (S t (n+1)) = Real.log (P t n) + Real.log (S t n) + E t n := by
  obtain ⟨hp, hs⟩ := pos n ht
  constructor
  · rw [P_step, Real.log_mul hp.ne' (mul_pos hp hs).ne', Real.log_mul hp.ne' hs.ne']
    ring
  · have h : S t (n+1) = (P t n * S t n) * (1 + 1 / P t n) := by
      rw [S_step]
      field_simp
      ring
    rw [h, Real.log_mul (mul_pos hp hs).ne' (by positivity), Real.log_mul hp.ne' hs.ne']
    rfl

lemma W_step : W t (n+1) = ρ * W t n + r * E t n := by
  unfold W
  rw [(logs n ht).1, (logs n ht).2, rho_eq]
  linear_combination -Real.log (S t n) * r_sq

lemma D_step : D t (n+1) = (1 - r) * D t n + E t n := by
  unfold D
  rw [(logs n ht).1, (logs n ht).2]
  linear_combination -Real.log (P t n) * r_sq

/- 计入每一步的误差后，D 仍按几何级数衰减。 -/
lemma D_small : |D t n| ≤ (4 + |D t 0|) * (3 / 4 : ℝ) ^ n := by
  induction n with
  | zero => rw [pow_zero, mul_one]; linarith
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := r_bounds
    obtain ⟨he, he'⟩ := E_bound n ht
    have hpow : (1 / 2 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    rw [D_step n ht, pow_succ]
    calc
      _ ≤ |(1 - r) * D t n| + |E t n| := abs_add_le _ _
      _ = (1 - r) * |D t n| + E t n := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₂.le), abs_of_nonneg he]
      _ ≤ (1 / 2) * ((4 + |D t 0|) * (3 / 4) ^ n) + (3 / 4) ^ n :=
        add_le_add (mul_le_mul (by linarith) ih (abs_nonneg _) (by norm_num)) (he'.trans hpow)
      _ ≤ _ := by
        linarith [mul_nonneg (abs_nonneg (D t 0)) (show 0 ≤ (3/4 : ℝ)^n by positivity)]

lemma D_lim : Tendsto (D t) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)).const_mul (4 + |D t 0|)
  rw [mul_zero] at h
  have hn := h.neg
  rw [neg_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn h
    (fun k => (abs_le.mp (D_small k ht)).1) (fun k => (abs_le.mp (D_small k ht)).2)

/- 用单调的下界与上界夹住主项系数。区间宽度乘以 ρ^n 后仍趋于零，
   因而能控制对数的绝对误差。 -/
def lower (t n : ℕ) := W t n / ρ ^ n
def upper (t n : ℕ) := (W t n + (1/2 : ℝ)^n / 2) / ρ ^ n
def L (t : ℕ) := ⨆ k, lower t k

lemma lower_mono : Monotone (lower t) := by
  apply monotone_nat_of_le_succ
  intro k
  have hr := rho_pos
  unfold lower
  rw [pow_succ, W_step k ht]
  field_simp
  linarith [mul_nonneg (show 0 ≤ r by linarith [r_bounds.1]) (E_bound k ht).1]

lemma upper_anti : Antitone (upper t) := by
  apply antitone_nat_of_succ_le
  intro k
  have hr := rho_pos
  unfold upper
  rw [pow_succ, pow_succ, W_step k ht]
  field_simp
  have h := mul_le_mul_of_nonneg_left (E_bound k ht).2
    (show 0 ≤ r by linarith [r_bounds.1])
  have h' := mul_le_mul_of_nonneg_right (show r + 1/4 ≤ ρ / 2 by
    linarith [rho_eq, r_bounds.2]) (show 0 ≤ (1/2 : ℝ)^k by positivity)
  linarith

lemma sandwich : W t n ≤ L t * ρ ^ n ∧ L t * ρ ^ n ≤ W t n + (1/2 : ℝ)^n / 2 := by
  have hr := rho_pos
  have h (i j : ℕ) : lower t i ≤ upper t j := by
    calc
      _ ≤ lower t (max i j) := lower_mono ht (le_max_left _ _)
      _ ≤ upper t (max i j) := by
        unfold lower upper
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ ≤ _ := upper_anti ht (le_max_right _ _)
  have hb : BddAbove (Set.range (lower t)) := by
    refine ⟨upper t 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact h i 0
  exact ⟨(div_le_iff₀ (pow_pos hr n)).mp (le_ciSup hb n),
    (le_div_iff₀ (pow_pos hr n)).mp (ciSup_le (fun i => h i n))⟩

lemma W_lim : Tendsto (fun k => W t k - L t * ρ ^ k) atTop (𝓝 0) := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).div_const 2).neg
  rw [zero_div, neg_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · intro k
    change -((1/2 : ℝ)^k / 2) ≤ W t k - L t * ρ ^ k
    linarith [(sandwich k ht).2]
  · intro k
    exact sub_nonpos.mpr (sandwich k ht).1

/- 逆变换还原第 n + 3 项的对数。 -/
def c := (4 + 3 * r) / 5
def d := (2 - r) / 5
def coeff (t : ℕ) := c * L t / ρ ^ 3

lemma recover : c * W t n + d * D t n = Real.log (seq t (n + 3)) := by
  obtain ⟨hp, hs⟩ := pos n ht
  rw [term, Real.log_mul hp.ne' hs.ne']
  unfold c W d D
  linear_combination (Real.log (P t n) + 3 * Real.log (S t n)) / 5 * r_sq

lemma asymptotic :
    Tendsto (fun k : ℕ => Real.log (seq t k) - coeff t * ρ ^ k) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 3).mp
  have h := ((W_lim ht).const_mul c).add ((D_lim ht).const_mul d)
  rw [mul_zero, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards with k
  rw [← recover k ht, pow_add]
  unfold coeff
  have hr := rho_pos
  field_simp
  ring

omit ht in
lemma separation : 0 < coeff 1 ∧ coeff 1 < coeff 2 := by
  have ha : r * Real.log 2 ≤ L 1 ∧ L 1 ≤ r * Real.log 2 + 1 / 2 := by
    have h := sandwich 0 (le_refl 1)
    norm_num [W, P_zero, S_zero] at h
    exact h
  have hb : Real.log 2 + r * Real.log 3 ≤ L 2 := by
    have h := (sandwich 0 (show 1 ≤ 2 by decide)).1
    norm_num [W, P_zero, S_zero] at h
    exact h
  have hr : 0 < r := by linarith [r_bounds.1]
  have hc : 0 < c := by unfold c; positivity
  have hp := rho_pos
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hlt : L 1 < L 2 := by
    have h := mul_lt_mul_of_pos_left
      (Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)) hr
    linarith [ha.2]
  have hpos : 0 < L 1 :=
    lt_of_lt_of_le (mul_pos hr (Real.log_pos (by norm_num))) ha.1
  unfold coeff
  exact ⟨by positivity, div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hc) (by positivity)⟩

end Growth057194

open Growth057194

theorem OMA.solution : type_of% @OMA.S_oeis_a057194_c2.main := by
  exact ⟨Growth057194.compare, coeff 1, coeff 2, separation.1, separation.2,
    asymptotic (le_refl 1), asymptotic (by decide : 1 ≤ 2)⟩

end

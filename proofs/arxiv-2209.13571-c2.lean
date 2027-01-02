import OMAStatements.S_arxiv_2209_13571_c2
import Mathlib

/-!
Proof of arxiv-2209.13571-c2. Model, question and star-network mechanism: the paper
https://arxiv.org/abs/2209.13571 (its example gives an error of order sqrt(log N)/N). The construction
below, which gives the full log(N)/N, is not in the paper.

Idea. Leaves x_j -> q x_j, started uniform and independent, push the hub additively by
(1/N) sum_j eps (sin(2 pi x_j) - q^-1 sin(2 pi q x_j)); the mean-field push is zero. The hub map is
x -> q (x + g(x)) where the third derivative of g is -alpha G(q^(4l+1) x) and G is the imaginary part of the
Riesz product prod_(n<l) (1 + i l^(-1/2) cos(2 pi q^n x)), which is bounded by 2. To first order in g the
hub density at time T = 4l+1 is 1 + sum_(r<T) b_r(y - shift_r) with the second derivative of b_r equal to
alpha q^(-2r-2) G(q^(4l-r) y) and shift_r a centred sum over the leaves with variance of order q^(2r)/N. Averaging
over the leaves therefore changes the density by about (const/N) sum_(r<T) G(q^(4l-r) y). All these T functions
have correlation at least 1/2 with one bounded test function, the imaginary part of the Riesz product of
length 5l, so the changes add up to order T/N, and T is of order log N because N is taken between q^(14 l) and
q^(14 (l+1)). Second-order terms in g and third-order Taylor terms are smaller by a factor q^(-l).
-/


open MeasureTheory

namespace C2

lemma per_nat {K : ℝ → ℝ} (hK : Function.Periodic K 1) (x : ℝ) (n : ℕ) : K (x + n) = K x := by
  simpa using hK.nat_mul n x

lemma per_scale {K : ℝ → ℝ} (hK : Function.Periodic K 1) (q : ℕ) :
    Function.Periodic (fun y => K (q * y)) 1 := by
  intro y
  show K (q * (y + 1)) = K (q * y)
  rw [mul_add, mul_one]; exact per_nat hK _ _

lemma sum_cos_zero (q : ℕ) (θ x : ℝ) (k : ℕ) (hs : Real.sin (θ / 2) ≠ 0)
    (hq : q * θ = k * (2 * Real.pi)) :
    ∑ j ∈ Finset.range q, Real.cos (x + j * θ) = 0 := by
  have h1 : ∀ j : ℕ, 2 * Real.sin (θ / 2) * Real.cos (x + j * θ)
      = Real.sin (x - θ / 2 + ((j + 1 : ℕ) : ℝ) * θ) - Real.sin (x - θ / 2 + (j : ℝ) * θ) := by
    intro j
    rw [show x - θ / 2 + ((j + 1 : ℕ) : ℝ) * θ = (x + j * θ) + θ / 2 by push_cast; ring,
      show x - θ / 2 + (j : ℝ) * θ = (x + j * θ) - θ / 2 by ring, Real.sin_add, Real.sin_sub]
    ring
  have h2 : 2 * Real.sin (θ / 2) * ∑ j ∈ Finset.range q, Real.cos (x + j * θ) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => h1 j),
      Finset.sum_range_sub (fun j : ℕ => Real.sin (x - θ / 2 + (j : ℝ) * θ)), hq,
      Real.sin_add_nat_mul_two_pi]
    simp
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (by simpa using hs)
  · exact h

/-- averaging operator -/
noncomputable def PP (q : ℕ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1 / (q : ℝ)) * ∑ j ∈ Finset.range q, w ((y + j) / q)

lemma int_P (q : ℕ) (hq : 1 ≤ q) {K w : ℝ → ℝ} (hK : Function.Periodic K 1) (hKc : Continuous K)
    (hw : Continuous w) :
    ∫ y in (0:ℝ)..1, K (q * y) * w y = ∫ y in (0:ℝ)..1, K y * PP q w y := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  set g : ℝ → ℝ := fun s => K s * w (s / q) with hg
  have hgc : Continuous g := by fun_prop
  have e1 : ∫ y in (0:ℝ)..1, K (q * y) * w y = ∫ y in (0:ℝ)..1, g (q * y) := by
    congr 1; ext y; simp only [hg]; congr 2; field_simp
  have e2 : ∫ s in (0:ℝ)..(q:ℝ), g s = ∑ j ∈ Finset.range q, ∫ s in (0:ℝ)..1, K s * w ((s + j) / q) := by
    have := intervalIntegral.sum_integral_adjacent_intervals (f := g) (a := fun j : ℕ => (j : ℝ))
      (n := q) (μ := volume) (fun k _ => hgc.intervalIntegrable _ _)
    simp only [Nat.cast_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h3 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) g (j : ℝ)
    rw [show (j : ℝ) = 0 + j by ring, show ((j + 1 : ℕ) : ℝ) = 1 + j by push_cast; ring, ← h3]
    congr 1; ext s; simp only [hg, per_nat hK, zero_add]
  rw [e1, intervalIntegral.integral_comp_mul_left _ hq0, mul_zero, mul_one, e2]
  rw [smul_eq_mul, Finset.mul_sum]
  simp_rw [PP, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s; ring
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

lemma PP_one (q : ℕ) (hq : 1 ≤ q) (y : ℝ) : PP q (fun _ => 1) y = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  simp [PP, hq0]

lemma sin_pi_div_ne (q : ℕ) (hq : 2 ≤ q) : Real.sin (Real.pi / q) ≠ 0 := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq
  have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / q) (by positivity)
    (div_lt_self Real.pi_pos hq1)
  exact this.ne'

lemma PP_cos (q : ℕ) (hq : 3 ≤ q) (y : ℝ) : PP q (fun y => Real.cos (2 * Real.pi * y)) y = 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have h := sum_cos_zero q (2 * Real.pi / q) (2 * Real.pi * y / q) 1
    (by rw [show 2 * Real.pi / q / 2 = Real.pi / q by ring]; exact sin_pi_div_ne q (by omega))
    (by field_simp; simp)
  rw [PP]
  rw [show ∑ j ∈ Finset.range q, Real.cos (2 * Real.pi * ((y + j) / q)) = 0 by
    rw [← h]; refine Finset.sum_congr rfl (fun j _ => ?_); congr 1; ring]
  simp

lemma PP_cos_sq (q : ℕ) (hq : 3 ≤ q) (y : ℝ) :
    PP q (fun y => Real.cos (2 * Real.pi * y) ^ 2) y = 1 / 2 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  have h := sum_cos_zero q (4 * Real.pi / q) (4 * Real.pi * y / q) 2
    (by
      rw [show 4 * Real.pi / q / 2 = 2 * Real.pi / q by ring]
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos])
    (by field_simp; push_cast; ring)
  rw [PP]
  rw [show ∑ j ∈ Finset.range q, Real.cos (2 * Real.pi * ((y + j) / q)) ^ 2
      = ∑ j ∈ Finset.range q, (1 / 2 + 1 / 2 * Real.cos (4 * Real.pi * y / q + j * (4 * Real.pi / q))) by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Real.cos_sq]; ring_nf]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h]
  simp; field_simp

lemma int_one (q : ℕ) (hq : 3 ≤ q) {K : ℝ → ℝ} (hK : Function.Periodic K 1) (hKc : Continuous K) :
    ∫ y in (0:ℝ)..1, K (q * y) = ∫ y in (0:ℝ)..1, K y := by
  have := int_P q (by omega) hK hKc (w := fun _ => 1) continuous_const
  simpa [PP_one q (by omega)] using this

lemma int_cos (q : ℕ) (hq : 3 ≤ q) {K : ℝ → ℝ} (hK : Function.Periodic K 1) (hKc : Continuous K) :
    ∫ y in (0:ℝ)..1, K (q * y) * Real.cos (2 * Real.pi * y) = 0 := by
  have := int_P q (by omega) hK hKc (w := fun y => Real.cos (2 * Real.pi * y)) (by fun_prop)
  rw [this]; simp [PP_cos q hq]

lemma int_cos_sq (q : ℕ) (hq : 3 ≤ q) {K : ℝ → ℝ} (hK : Function.Periodic K 1) (hKc : Continuous K) :
    ∫ y in (0:ℝ)..1, K (q * y) * Real.cos (2 * Real.pi * y) ^ 2 = 1 / 2 * ∫ y in (0:ℝ)..1, K y := by
  have := int_P q (by omega) hK hKc (w := fun y => Real.cos (2 * Real.pi * y) ^ 2) (by fun_prop)
  rw [this]; simp_rw [PP_cos_sq q hq]
  rw [intervalIntegral.integral_mul_const]; ring

/-- real and imaginary part of the Riesz product `∏_{n<m} (1 + i a cos (2 π q^n y))` -/
noncomputable def RR (q : ℕ) (a : ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0 => fun _ => (1, 0)
  | n + 1 => fun y =>
    ((RR q a n (q * y)).1 - a * Real.cos (2 * Real.pi * y) * (RR q a n (q * y)).2,
     (RR q a n (q * y)).2 + a * Real.cos (2 * Real.pi * y) * (RR q a n (q * y)).1)

noncomputable def ru (q : ℕ) (a : ℝ) (n : ℕ) (y : ℝ) : ℝ := (RR q a n y).1
noncomputable def rv (q : ℕ) (a : ℝ) (n : ℕ) (y : ℝ) : ℝ := (RR q a n y).2

variable (q : ℕ) (a : ℝ)

lemma ru_zero (y : ℝ) : ru q a 0 y = 1 := rfl
lemma rv_zero (y : ℝ) : rv q a 0 y = 0 := rfl
lemma ru_succ (n : ℕ) (y : ℝ) : ru q a (n+1) y
    = ru q a n (q * y) - a * Real.cos (2 * Real.pi * y) * rv q a n (q * y) := rfl
lemma rv_succ (n : ℕ) (y : ℝ) : rv q a (n+1) y
    = rv q a n (q * y) + a * Real.cos (2 * Real.pi * y) * ru q a n (q * y) := rfl

lemma ruv_cont (n : ℕ) : Continuous (ru q a n) ∧ Continuous (rv q a n) := by
  induction n with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · have : ru q a (n+1) = fun y => ru q a n (q * y) - a * Real.cos (2 * Real.pi * y) * rv q a n (q * y) := rfl
      rw [this]; fun_prop
    · have : rv q a (n+1) = fun y => rv q a n (q * y) + a * Real.cos (2 * Real.pi * y) * ru q a n (q * y) := rfl
      rw [this]; fun_prop

lemma cos_per (y : ℝ) : Real.cos (2 * Real.pi * (y + 1)) = Real.cos (2 * Real.pi * y) := by
  rw [mul_add, mul_one, Real.cos_add_two_pi]

lemma ruv_per (n : ℕ) : Function.Periodic (ru q a n) 1 ∧ Function.Periodic (rv q a n) 1 := by
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h1' := per_scale h1 q
    have h2' := per_scale h2 q
    constructor
    · intro y; rw [ru_succ, ru_succ, cos_per]; have i1 := h1' y; have i2 := h2' y; simp only at i1 i2; rw [i1, i2]
    · intro y; rw [rv_succ, rv_succ, cos_per]; have i1 := h1' y; have i2 := h2' y; simp only at i1 i2; rw [i1, i2]

lemma ruv_sq (n : ℕ) (y : ℝ) : ru q a n y ^ 2 + rv q a n y ^ 2 ≤ (1 + a ^ 2) ^ n := by
  induction n generalizing y with
  | zero => simp [ru_zero, rv_zero]
  | succ n ih =>
    rw [ru_succ, rv_succ, pow_succ (1 + a ^ 2)]
    have h := ih (q * y)
    set u := ru q a n (q * y)
    set v := rv q a n (q * y)
    set c := Real.cos (2 * Real.pi * y)
    have hc : c ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have e : (u - a * c * v) ^ 2 + (v + a * c * u) ^ 2 = (1 + a ^ 2 * c ^ 2) * (u ^ 2 + v ^ 2) := by ring
    rw [e, mul_comm]
    have h1 : 1 + a ^ 2 * c ^ 2 ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg a]
    have h2 : 0 ≤ u ^ 2 + v ^ 2 := by positivity
    have h3 : 0 ≤ 1 + a ^ 2 * c ^ 2 := by positivity
    exact mul_le_mul h h1 h3 (h2.trans h)

lemma ruv_crude (ha : |a| ≤ 1) (n : ℕ) (y : ℝ) : |ru q a n y| ≤ 2 ^ n ∧ |rv q a n y| ≤ 2 ^ n := by
  have h := ruv_sq q a n y
  have h1 : (1 + a ^ 2) ^ n ≤ (2 ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  constructor
  · apply abs_le_of_sq_le_sq _ (by positivity); nlinarith [sq_nonneg (rv q a n y)]
  · apply abs_le_of_sq_le_sq _ (by positivity); nlinarith [sq_nonneg (ru q a n y)]

lemma cos_lip (x y : ℝ) : |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| ≤ 7 * |x - y| := by
  have h := Real.abs_cos_sub_cos_le (2 * Real.pi * x) (2 * Real.pi * y)
  rw [show 2 * Real.pi * x - 2 * Real.pi * y = 2 * Real.pi * (x - y) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  nlinarith [Real.pi_lt_d2, abs_nonneg (x - y)]

lemma prod_lip {c c' u u' A B C : ℝ} (h1 : |c| ≤ 1) (h2 : |u'| ≤ B) (h3 : |c - c'| ≤ A)
    (h4 : |u - u'| ≤ C) : |c * u - c' * u'| ≤ C + A * B := by
  rw [show c * u - c' * u' = c * (u - u') + (c - c') * u' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := abs_nonneg (c - c')
  have := abs_nonneg (u - u')
  have := abs_nonneg u'
  refine add_le_add (by nlinarith) (mul_le_mul h3 h2 (abs_nonneg _) (by linarith))

lemma ruv_lip (hq : 5 ≤ q) (ha : |a| ≤ 1) (n : ℕ) (x y : ℝ) :
    |ru q a n x - ru q a n y| ≤ q ^ (2 * n) * |x - y| ∧
    |rv q a n x - rv q a n y| ≤ q ^ (2 * n) * |x - y| := by
  have hq5 : (5:ℝ) ≤ q := by exact_mod_cast hq
  induction n generalizing x y with
  | zero => simp [ru_zero, rv_zero, abs_nonneg]
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (q * x) (q * y)
    have hd : |(q:ℝ) * x - q * y| = q * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    rw [hd] at i1 i2
    obtain ⟨b1, b2⟩ := ruv_crude q a ha n (q * y)
    have hpow : (2:ℝ) ^ n ≤ q ^ (2 * n) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) n
    have hcl : |a * Real.cos (2 * Real.pi * x) - a * Real.cos (2 * Real.pi * y)| ≤ 7 * |x - y| := by
      rw [← mul_sub, abs_mul]
      have := cos_lip x y
      have := abs_nonneg (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y))
      nlinarith
    have hc1 : |a * Real.cos (2 * Real.pi * x)| ≤ 1 := by
      rw [abs_mul]; have := Real.abs_cos_le_one (2 * Real.pi * x)
      have := abs_nonneg (Real.cos (2 * Real.pi * x)); nlinarith [abs_nonneg a]
    have p1 := prod_lip hc1 b1 hcl i1
    have p2 := prod_lip hc1 b2 hcl i2
    set D := |x - y|
    have hD : 0 ≤ D := abs_nonneg _
    set P := (q:ℝ) ^ (2 * n)
    have hP : 0 < P := by positivity
    have key : P * (q * D) + (P * (q * D) + 7 * D * 2 ^ n) ≤ q ^ (2 * (n + 1)) * D := by
      have e : (q:ℝ) ^ (2 * (n + 1)) = P * q ^ 2 := by rw [show 2 * (n+1) = 2 * n + 2 by ring, pow_add]
      rw [e]
      have h1 : 7 * D * 2 ^ n ≤ 7 * D * P := by gcongr
      have h2 : 0 ≤ P * D := by positivity
      nlinarith [mul_nonneg h2 (by nlinarith : (0:ℝ) ≤ q ^ 2 - 2 * q - 7)]
    constructor
    · rw [ru_succ, ru_succ]
      refine le_trans ?_ key
      rw [show ∀ A B C D : ℝ, (A - B) - (C - D) = (A - C) - (B - D) by intros; ring]
      exact (abs_sub _ _).trans (add_le_add i1 p2)
    · rw [rv_succ, rv_succ]
      refine le_trans ?_ key
      rw [show ∀ A B C D : ℝ, (A + B) - (C + D) = (A - C) + (B - D) by intros; ring]
      exact (abs_add_le _ _).trans (add_le_add i2 p1)

lemma II {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable _ _

lemma ruv_mean (hq : 3 ≤ q) (n : ℕ) :
    ∫ y in (0:ℝ)..1, ru q a n y = 1 ∧ ∫ y in (0:ℝ)..1, rv q a n y = 0 := by
  induction n with
  | zero => simp [ru_zero, rv_zero]
  | succ n ih =>
    obtain ⟨cu, cv⟩ := ruv_cont q a n
    obtain ⟨pu, pv⟩ := ruv_per q a n
    constructor
    · have : ∀ y, ru q a (n+1) y = ru q a n (q * y) - a * (rv q a n (q * y) * Real.cos (2 * Real.pi * y)) := by
        intro y; rw [ru_succ]; ring
      simp_rw [this]
      rw [intervalIntegral.integral_sub (II (by fun_prop)) (II (by fun_prop)), int_one q hq pu cu,
        intervalIntegral.integral_const_mul, int_cos q hq pv cv, ih.1]; ring
    · have : ∀ y, rv q a (n+1) y = rv q a n (q * y) + a * (ru q a n (q * y) * Real.cos (2 * Real.pi * y)) := by
        intro y; rw [rv_succ]; ring
      simp_rw [this]
      rw [intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)), int_one q hq pv cv,
        intervalIntegral.integral_const_mul, int_cos q hq pu cu, ih.2]; ring

lemma four (hq : 3 ≤ q) {A B C D : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hD : Continuous D) (pA : Function.Periodic A 1) (pB : Function.Periodic B 1)
    (pC : Function.Periodic C 1) (pD : Function.Periodic D 1) (s : ℝ) :
    ∫ y in (0:ℝ)..1, (A (q * y) + s * Real.cos (2 * Real.pi * y) * B (q * y)) *
      (C (q * y) + s * Real.cos (2 * Real.pi * y) * D (q * y))
      = (∫ y in (0:ℝ)..1, A y * C y) + s ^ 2 / 2 * ∫ y in (0:ℝ)..1, B y * D y := by
  have e : ∀ y, (A (q * y) + s * Real.cos (2 * Real.pi * y) * B (q * y)) *
      (C (q * y) + s * Real.cos (2 * Real.pi * y) * D (q * y))
      = (A * C) (q * y) + (s * ((A * D + B * C) (q * y) * Real.cos (2 * Real.pi * y))
        + s ^ 2 * ((B * D) (q * y) * Real.cos (2 * Real.pi * y) ^ 2)) := by
    intro y; simp only [Pi.mul_apply, Pi.add_apply]; ring
  simp_rw [e]
  have c1 : Continuous (A * C) := hA.mul hC
  have c2 : Continuous (A * D + B * C) := (hA.mul hD).add (hB.mul hC)
  have c3 : Continuous (B * D) := hB.mul hD
  have p1 : Function.Periodic (A * C) 1 := pA.mul pC
  have p2 : Function.Periodic (A * D + B * C) 1 := (pA.mul pD).add (pB.mul pC)
  have p3 : Function.Periodic (B * D) 1 := pB.mul pD
  rw [intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_one q hq p1 c1, int_cos q hq p2 c2, int_cos_sq q hq p3 c3]
  simp only [Pi.mul_apply]; ring

lemma corr0 (hq : 3 ≤ q) (m l : ℕ) :
    l * (a ^ 2 / 2) ≤ ∫ y in (0:ℝ)..1, rv q a l y * rv q a (l + m) y ∧
    1 ≤ ∫ y in (0:ℝ)..1, ru q a l y * ru q a (l + m) y := by
  induction l with
  | zero => simp [ru_zero, rv_zero, (ruv_mean q a hq m).1]
  | succ l ih =>
    obtain ⟨cu, cv⟩ := ruv_cont q a l
    obtain ⟨pu, pv⟩ := ruv_per q a l
    obtain ⟨cu', cv'⟩ := ruv_cont q a (l + m)
    obtain ⟨pu', pv'⟩ := ruv_per q a (l + m)
    have h1 := four q hq cv cu cv' cu' pv pu pv' pu' a
    have h2 := four q hq cu cv cu' cv' pu pv pu' pv' (-a)
    rw [show l + 1 + m = (l + m) + 1 by ring]
    simp_rw [rv_succ, ru_succ]
    have e2 : ∀ y, (ru q a l (q * y) - a * Real.cos (2 * Real.pi * y) * rv q a l (q * y)) *
      (ru q a (l+m) (q * y) - a * Real.cos (2 * Real.pi * y) * rv q a (l+m) (q * y)) =
      (ru q a l (q * y) + -a * Real.cos (2 * Real.pi * y) * rv q a l (q * y)) *
      (ru q a (l+m) (q * y) + -a * Real.cos (2 * Real.pi * y) * rv q a (l+m) (q * y)) := by
      intro y; ring
    simp_rw [e2]
    rw [h1, h2]
    obtain ⟨i1, i2⟩ := ih
    have ha : 0 ≤ a ^ 2 / 2 := by positivity
    have hl : 0 ≤ (l:ℝ) * (a ^ 2 / 2) := by positivity
    constructor
    · push_cast; nlinarith
    · rw [neg_sq]; nlinarith

lemma corr (hq : 3 ≤ q) (m l p : ℕ) :
    l * (a ^ 2 / 2) ≤ ∫ y in (0:ℝ)..1, rv q a l ((q:ℝ) ^ p * y) * rv q a (l + m + p) y := by
  induction p with
  | zero => simpa using (corr0 q a hq m l).1
  | succ p ih =>
    obtain ⟨cu, cv⟩ := ruv_cont q a l
    obtain ⟨pu, pv⟩ := ruv_per q a l
    obtain ⟨cu', cv'⟩ := ruv_cont q a (l + m + p)
    obtain ⟨pu', pv'⟩ := ruv_per q a (l + m + p)
    have pz : Function.Periodic (fun _ : ℝ => (0:ℝ)) 1 := fun _ => rfl
    have pA : Function.Periodic (fun y => rv q a l ((q:ℝ) ^ p * y)) 1 := by
      have := per_scale pv (q ^ p); simpa using this
    have h1 := four q hq (A := fun y => rv q a l ((q:ℝ) ^ p * y)) (B := fun _ => 0)
      (by fun_prop) continuous_const cv' cu' pA pz pv' pu' a
    simp only [mul_zero, add_zero, zero_mul, intervalIntegral.integral_zero] at h1
    rw [show l + m + (p + 1) = (l + m + p) + 1 by ring]
    simp_rw [rv_succ q a (l + m + p)]
    have e : ∀ y : ℝ, (q:ℝ) ^ (p + 1) * y = (q:ℝ) ^ p * (q * y) := by intro y; ring
    simp_rw [e]
    rw [h1]; exact ih

lemma exists_anti {G : ℝ → ℝ} {C : ℝ} (hG : Continuous G) (pG : Function.Periodic G 1)
    (mG : ∫ y in (0:ℝ)..1, G y = 0) (bG : ∀ y, |G y| ≤ C) :
    ∃ H : ℝ → ℝ, (∀ y, HasDerivAt H (G y) y) ∧ Function.Periodic H 1 ∧ ∫ y in (0:ℝ)..1, H y = 0 ∧
      ∀ y, |H y| ≤ 2 * C := by
  set H0 : ℝ → ℝ := fun y => ∫ x in (0:ℝ)..y, G x with hH0
  have d0 : ∀ y, HasDerivAt H0 (G y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have c0 : Continuous H0 := continuous_iff_continuousAt.2 fun y => (d0 y).continuousAt
  have p0 : Function.Periodic H0 1 := by
    intro y
    have h1 : ∫ x in (0:ℝ)..(y+1), G x = (∫ x in (0:ℝ)..y, G x) + ∫ x in y..(y+1), G x :=
      (intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _)
        (hG.intervalIntegrable _ _)).symm
    have h2 := pG.intervalIntegral_add_eq y 0
    rw [zero_add, mG] at h2
    simp only [hH0]; rw [h1, h2, add_zero]
  have hC : 0 ≤ C := (abs_nonneg _).trans (bG 0)
  have b0 : ∀ y, |H0 y| ≤ C := by
    intro y
    obtain ⟨z, hz, hz'⟩ := p0.exists_mem_Ico₀ one_pos y
    rw [hz']
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := z) (f := G) (C := C)
      (fun x _ => bG x)
    simp only [Real.norm_eq_abs, sub_zero] at this
    refine this.trans ?_
    rw [abs_of_nonneg hz.1]; nlinarith [hz.2]
  set c := ∫ y in (0:ℝ)..1, H0 y with hc
  have bc : |c| ≤ C := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := H0) (C := C)
      (fun x _ => b0 x)
    simpa using this
  refine ⟨fun y => H0 y - c, fun y => (d0 y).sub_const c, fun y => by simp only [p0 y], ?_, ?_⟩
  · rw [intervalIntegral.integral_sub (II c0) (II continuous_const)]; simp [hc]
  · intro y
    have := abs_sub (H0 y) c
    linarith [b0 y]

lemma lip_of_deriv {F F' : ℝ → ℝ} {C : ℝ} (h : ∀ y, HasDerivAt F (F' y) y) (b : ∀ y, |F' y| ≤ C)
    (x y : ℝ) : |F x - F y| ≤ C * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F') (s := Set.univ)
    (C := C) (fun x _ => (h x).hasDerivWithinAt) (fun x _ => b x) convex_univ (Set.mem_univ y)
    (Set.mem_univ x)
  simpa using this

lemma growth {g g' : ℝ → ℝ} {B s : ℝ} (h0 : g 0 = 0) (h : ∀ y, HasDerivAt g (g' y) y)
    (b : ∀ y, |y| ≤ |s| → |g' y| ≤ B) : |g s| ≤ B * |s| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := Set.Icc (-|s|) |s|) (C := B) (x := 0) (y := s) (fun x _ => (h x).hasDerivWithinAt)
    (fun x hx => b x (abs_le.2 hx)) (convex_Icc _ _) (by simp)
    ⟨neg_abs_le s, le_abs_self s⟩
  simpa [h0] using this

lemma taylor {F F1 F2 : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (h1 : ∀ y, HasDerivAt F (F1 y) y)
    (h2 : ∀ y, HasDerivAt F1 (F2 y) y) (hl : ∀ x y, |F2 x - F2 y| ≤ L * |x - y|) (y s : ℝ) :
    |F (y + s) - F y - F1 y * s - F2 y * s ^ 2 / 2| ≤ L * |s| ^ 3 := by
  have sh : ∀ (A A' : ℝ → ℝ), (∀ y, HasDerivAt A (A' y) y) → ∀ r, HasDerivAt (fun r => A (y + r)) (A' (y + r)) r :=
    fun A A' hA r => by simpa using (hA (y + r)).comp_const_add y r
  have g1 : ∀ r, |r| ≤ |s| → |F1 (y + r) - F1 y - F2 y * r| ≤ L * |s| * |s| := by
    intro r hr
    have := growth (g := fun r => F1 (y + r) - F1 y - F2 y * r) (g' := fun r => F2 (y + r) - F2 y)
      (B := L * |s|) (s := r) (by simp)
      (fun r => by
        have h := ((sh F1 F2 h2 r).sub_const (F1 y)).sub ((hasDerivAt_id r).const_mul (F2 y))
        rw [mul_one] at h; exact h)
      (fun z hz => by
        have := hl (y + z) y
        rw [add_sub_cancel_left] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hz.trans hr) hL))
    exact this.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have := growth (g := fun r => F (y + r) - F y - F1 y * r - F2 y * r ^ 2 / 2)
    (g' := fun r => F1 (y + r) - F1 y - F2 y * r) (B := L * |s| * |s|) (s := s) (by simp)
    (fun r => by
      have h := (((sh F F1 h1 r).sub_const (F y)).sub ((hasDerivAt_id r).const_mul (F1 y))).sub
        (((hasDerivAt_pow 2 r).const_mul (F2 y)).div_const 2)
      have e : F1 (y + r) - F1 y * 1 - F2 y * (((2:ℕ):ℝ) * r ^ (2 - 1)) / 2
          = F1 (y + r) - F1 y - F2 y * r := by push_cast; ring
      rw [← e]; exact h)
    g1
  refine this.trans (le_of_eq (by ring))


/-! ### dynamics of the hub -/

lemma step (q : ℕ) (hq : 1 ≤ q) {φ γ γ' W v : ℝ → ℝ} {Φ δ ξ : ℝ} (cφ : Continuous φ)
    (pφ : Function.Periodic φ 1) (bφ : ∀ y, |φ y| ≤ Φ) (dγ : ∀ x, HasDerivAt γ (γ' x) x)
    (cγ' : Continuous γ') (pγ : Function.Periodic γ 1) (cW : Continuous W)
    (pW : Function.Periodic W 1) (cv : Continuous v)
    (hbr : ∀ x, |v x - (1 + γ' x) * W (x + γ x)| ≤ δ) :
    |(∫ x in (0:ℝ)..1, φ (q * (x + γ x) + ξ) * v x) - ∫ y in (0:ℝ)..1, φ y * PP q W (y - ξ)|
      ≤ Φ * δ := by
  have cγ : Continuous γ := continuous_iff_continuousAt.2 fun y => (dγ y).continuousAt
  have pψ : Function.Periodic (fun x => φ (x + ξ)) 1 := by
    intro x; simp only [show x + 1 + ξ = x + ξ + 1 by ring]; exact pφ _
  have pψq : Function.Periodic (fun x => φ (q * x + ξ)) 1 := by
    have := per_scale pψ q; simpa using this
  have e1 : ∫ x in (0:ℝ)..1, φ (q * (x + γ x) + ξ) * ((1 + γ' x) * W (x + γ x))
      = ∫ y in (0:ℝ)..1, φ y * PP q W (y - ξ) := by
    have h1 := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (f := fun x => x + γ x) (f' := fun x => 1 + γ' x) (g := fun s => φ (q * s + ξ) * W s)
      (fun x _ => (hasDerivAt_id x).add (dγ x)) (by fun_prop) (by fun_prop)
    have h2 : ∫ x in (0:ℝ)..1, φ (q * (x + γ x) + ξ) * ((1 + γ' x) * W (x + γ x))
        = ∫ x in (0:ℝ)..1, ((fun s => φ (q * s + ξ) * W s) ∘ fun x => x + γ x) x * (1 + γ' x) := by
      congr 1; ext x; simp only [Function.comp]; ring
    rw [h2, h1]
    have h3 : γ 1 = γ 0 := by have := pγ 0; rwa [zero_add] at this
    have pp : Function.Periodic (fun s => φ (q * s + ξ) * W s) 1 := pψq.mul pW
    rw [show (1:ℝ) + γ 1 = (0 + γ 0) + 1 by rw [h3]; ring, pp.intervalIntegral_add_eq (0 + γ 0) 0,
      zero_add]
    have h4 := int_P q hq pψ (by fun_prop) cW
    rw [h4]
    have pPP : Function.Periodic (fun y => φ y * PP q W (y - ξ)) 1 := by
      intro y
      simp only [pφ y]
      congr 1
      have hsum : ∀ z, PP q W (z + 1) = PP q W z := by
        intro z
        have hq0 : (q:ℝ) ≠ 0 := by positivity
        have t1 := Finset.sum_range_succ (fun j : ℕ => W ((z + j) / q)) q
        have t2 := Finset.sum_range_succ' (fun j : ℕ => W ((z + j) / q)) q
        have t3 : W ((z + q) / q) = W ((z + (0:ℕ)) / q) := by
          rw [show (z + q) / q = (z + (0:ℕ)) / q + 1 by field_simp; simp]; exact pW _
        simp only [PP]; congr 1
        rw [t3] at t1
        have t4 := t1.symm.trans t2
        have t5 := add_right_cancel t4
        rw [t5]; refine Finset.sum_congr rfl (fun j _ => ?_)
        congr 2; push_cast; ring
      rw [show y + 1 - ξ = (y - ξ) + 1 by ring, hsum]
    have h5 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
      (fun y => φ y * PP q W (y - ξ)) ξ
    simp only [add_sub_cancel_right] at h5
    rw [h5, show (1:ℝ) + ξ = (0 + ξ) + 1 by ring, pPP.intervalIntegral_add_eq (0 + ξ) 0, zero_add]
  rw [← e1, ← intervalIntegral.integral_sub (II (by fun_prop)) (II (by fun_prop))]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun x => φ (q * (x + γ x) + ξ) * v x - φ (q * (x + γ x) + ξ) * ((1 + γ' x) * W (x + γ x)))
    (C := Φ * δ) (fun x _ => by
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (bφ _) (hbr x) (abs_nonneg _) ((abs_nonneg _).trans (bφ 0)))
  simpa using this

/-- hub trajectory -/
noncomputable def YY (q : ℕ) (γ : ℝ → ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun y => y
  | t + 1 => fun y => q * (YY q γ ξ t y + γ (YY q γ ξ t y)) + ξ t

noncomputable def Xi (q : ℕ) (η : ℕ → ℝ) (t r : ℕ) : ℝ := (q:ℝ) ^ r * η (t - 1 - r) - (q:ℝ)⁻¹ * η t

noncomputable def zz (q k : ℕ) (B : ℝ) (J : ℝ → ℝ) (η : ℕ → ℝ) (t : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ Finset.range t, B * J ((q:ℝ) ^ (k - r) * (y - Xi q η t r))

lemma YY_cont (q : ℕ) {γ : ℝ → ℝ} (cγ : Continuous γ) (ξ : ℕ → ℝ) (t : ℕ) :
    Continuous (YY q γ ξ t) := by
  induction t with
  | zero => exact continuous_id
  | succ t ih => unfold YY; fun_prop

lemma PPJ (q : ℕ) (hq : 1 ≤ q) {J : ℝ → ℝ} (pJ : Function.Periodic J 1) (m : ℕ) (c y : ℝ) :
    PP q (fun x => J ((q:ℝ) ^ (m+1) * (x - c))) y = J ((q:ℝ) ^ m * (y - q * c)) := by
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have h : ∀ j : ℕ, J ((q:ℝ) ^ (m+1) * ((y + j) / q - c)) = J ((q:ℝ) ^ m * (y - q * c)) := by
    intro j
    rw [show (q:ℝ) ^ (m+1) * ((y + j) / q - c) = (q:ℝ) ^ m * (y - q * c) + ((q ^ m * j : ℕ) : ℝ) by
      push_cast; field_simp; ring]
    exact per_nat pJ _ _
  simp only [PP, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

lemma zz_per (q k : ℕ) (B : ℝ) {J : ℝ → ℝ} (pJ : Function.Periodic J 1) (η : ℕ → ℝ) (t : ℕ) :
    Function.Periodic (zz q k B J η t) 1 := by
  intro y
  refine Finset.sum_congr rfl (fun r _ => ?_)
  congr 1
  rw [show (q:ℝ) ^ (k - r) * (y + 1 - Xi q η t r) = (q:ℝ) ^ (k - r) * (y - Xi q η t r)
    + ((q ^ (k - r) : ℕ) : ℝ) by push_cast; ring]
  exact per_nat pJ _ _

lemma zz_cont (q k : ℕ) (B : ℝ) {J : ℝ → ℝ} (cJ : Continuous J) (η : ℕ → ℝ) (t : ℕ) :
    Continuous (zz q k B J η t) := by unfold zz; fun_prop

lemma zz_bd (q k : ℕ) {B C : ℝ} (hB : 0 ≤ B) {J : ℝ → ℝ} (bJ : ∀ y, |J y| ≤ C) (η : ℕ → ℝ)
    (t : ℕ) (y : ℝ) : |zz q k B J η t y| ≤ t * (B * C) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B * C) (fun r _ => ?_)).trans (by simp)
  rw [abs_mul, abs_of_nonneg hB]; exact mul_le_mul_of_nonneg_left (bJ _) hB

lemma zz_lip (q k : ℕ) (hq : 1 ≤ q) {B C : ℝ} (hB : 0 ≤ B) {J : ℝ → ℝ} (hC : 0 ≤ C)
    (lJ : ∀ x y, |J x - J y| ≤ C * |x - y|) (η : ℕ → ℝ)
    (t : ℕ) (x y : ℝ) : |zz q k B J η t x - zz q k B J η t y| ≤ t * (B * C * (q ^ k * |x - y|)) := by
  unfold zz
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => B * C * (q ^ k * |x - y|)) (fun r _ => ?_)).trans (by simp)
  rw [← mul_sub, abs_mul, abs_of_nonneg hB, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((lJ _ _).trans ?_) hB
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  rw [show x - Xi q η t r - (y - Xi q η t r) = x - y by ring]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact pow_le_pow_right₀ (by exact_mod_cast hq) (Nat.sub_le _ _)

lemma traj (q k : ℕ) (hq : 1 ≤ q) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {J γ : ℝ → ℝ}
    (cJ : Continuous J) (pJ : Function.Periodic J 1)
    (bJ : ∀ y, |J y| ≤ C) (lJ : ∀ x y, |J x - J y| ≤ C * |x - y|)
    (dγ : ∀ x, HasDerivAt γ (-(B * J ((q:ℝ) ^ (k+1) * x))) x) (pγ : Function.Periodic γ 1)
    (bγ : ∀ x, q ^ (k+1) * |γ x| ≤ B * C) (η : ℕ → ℝ) (t : ℕ) (ht : t ≤ k + 1) :
    ∀ (φ : ℝ → ℝ) (Φ : ℝ), Continuous φ → Function.Periodic φ 1 → (∀ y, |φ y| ≤ Φ) →
    |(∫ y in (0:ℝ)..1, φ (YY q γ (fun t => η t - (q:ℝ)⁻¹ * η (t+1)) t y))
      - ∫ y in (0:ℝ)..1, φ y * (1 + zz q k B J η t y)| ≤ Φ * (t * (2 * (k + 1) * (B * C) ^ 2)) := by
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  induction t with
  | zero => intro φ Φ _ _ _; simp [YY, zz]
  | succ t ih =>
    intro φ Φ cφ pφ bφ
    have cγ : Continuous γ := continuous_iff_continuousAt.2 fun y => (dγ y).continuousAt
    set ξ : ℕ → ℝ := fun t => η t - (q:ℝ)⁻¹ * η (t+1) with hξ
    set ψ : ℝ → ℝ := fun x => φ (q * (x + γ x) + ξ t) with hψ
    have h1 := ih (by omega) ψ Φ (by fun_prop) (by
      intro x
      simp only [hψ, pγ x]
      rw [show (q:ℝ) * (x + 1 + γ x) + ξ t = (q * (x + γ x) + ξ t) + (q:ℕ) by ring]
      exact per_nat pφ _ _) (fun y => bφ _)
    set W : ℝ → ℝ := fun x => 1 + zz q k B J η t x + B * J ((q:ℝ) ^ (k+1) * (x - 0)) with hW
    have cz := zz_cont q k B cJ η t
    have pz := zz_per q k B pJ η t
    have h2 := step q hq (φ := φ) (γ := γ) (γ' := fun x => -(B * J ((q:ℝ) ^ (k+1) * x))) (W := W)
      (v := fun x => 1 + zz q k B J η t x) (Φ := Φ) (δ := 2 * (k + 1) * (B * C) ^ 2) (ξ := ξ t)
      cφ pφ bφ dγ (by fun_prop) pγ (by fun_prop) (by
        intro x
        simp only [hW, pz x]
        rw [show (q:ℝ) ^ (k+1) * (x + 1 - 0) = (q:ℝ) ^ (k+1) * (x - 0) + ((q ^ (k+1) : ℕ) : ℝ) by
          push_cast; ring, per_nat pJ]) (by fun_prop) (by
        intro x
        simp only [hW, sub_zero]
        have b1 := zz_bd q k hB bJ η t (x + γ x)
        have b2 := zz_lip q k hq hB hC lJ η t x (x + γ x)
        have b3 := bJ ((q:ℝ) ^ (k+1) * x)
        have b4 := bJ ((q:ℝ) ^ (k+1) * (x + γ x))
        have b5 := lJ ((q:ℝ) ^ (k+1) * x) ((q:ℝ) ^ (k+1) * (x + γ x))
        have b6 := bγ x
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q ^ (k+1)),
          show x - (x + γ x) = - γ x by ring, abs_neg] at b5
        rw [show x - (x + γ x) = - γ x by ring, abs_neg] at b2
        have hkk : (q:ℝ) ^ k * |γ x| ≤ q ^ (k+1) * |γ x| :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 (Nat.le_succ _)) (abs_nonneg _)
        set z1 := zz q k B J η t x
        set z2 := zz q k B J η t (x + γ x)
        set j1 := J ((q:ℝ) ^ (k+1) * x)
        set j2 := J ((q:ℝ) ^ (k+1) * (x + γ x))
        have hBC : 0 ≤ B * C := by positivity
        have c1 : |z1 - z2| ≤ t * (B * C) ^ 2 := by
          refine b2.trans ?_
          rw [sq]
          have := hkk.trans b6
          gcongr
        have c2 : |B * (j1 - j2)| ≤ (B * C) ^ 2 := by
          rw [abs_mul, abs_of_nonneg hB, sq, mul_assoc]
          refine mul_le_mul_of_nonneg_left (b5.trans ?_) hB
          gcongr
        have c3 : |B * j1| ≤ B * C := by
          rw [abs_mul, abs_of_nonneg hB]; gcongr
        have c4 : |z2 + B * j2| ≤ (t + 1) * (B * C) := by
          refine (abs_add_le _ _).trans ?_
          have : |B * j2| ≤ B * C := by rw [abs_mul, abs_of_nonneg hB]; gcongr
          linarith
        have c5 : |(B * j1) * (z2 + B * j2)| ≤ (t + 1) * (B * C) ^ 2 := by
          rw [abs_mul]
          calc _ ≤ (B * C) * ((t + 1) * (B * C)) := mul_le_mul c3 c4 (abs_nonneg _) hBC
            _ = _ := by ring
        rw [show 1 + z1 - (1 + -(B * j1)) * (1 + z2 + B * j2)
          = (z1 - z2) + B * (j1 - j2) + (B * j1) * (z2 + B * j2) by ring]
        refine (abs_add_three _ _ _).trans ?_
        have htk : (t:ℝ) + 1 ≤ k + 1 := by exact_mod_cast ht
        have hs : 0 ≤ (B * C) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right htk hs])
    have h3 : ∀ y, PP q W (y - ξ t) = 1 + zz q k B J η (t+1) y := by
      intro y
      have e1 : PP q W (y - ξ t) = PP q (fun _ => 1) (y - ξ t)
          + (∑ r ∈ Finset.range t, B * PP q (fun x => J ((q:ℝ) ^ ((k - (r+1)) + 1) * (x - Xi q η t r))) (y - ξ t))
          + B * PP q (fun x => J ((q:ℝ) ^ (k+1) * (x - 0))) (y - ξ t) := by
        simp only [PP, hW, zz, Finset.sum_add_distrib]
        rw [mul_add, mul_add]
        congr 1
        · congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have hr' := Finset.mem_range.1 hr
          rw [show k - (r+1) + 1 = k - r by omega, ← Finset.mul_sum]; ring
        · rw [← Finset.mul_sum]; ring
      rw [e1, PP_one q hq, PPJ q hq pJ, zz, Finset.sum_range_succ', add_assoc]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl (fun r hr => ?_)
        have hr' := Finset.mem_range.1 hr
        rw [PPJ q hq pJ]
        congr 3
        simp only [Xi, hξ]
        rw [show t + 1 - 1 - (r + 1) = t - 1 - r by omega]
        field_simp; ring
      · congr 3
        simp only [Xi, hξ, mul_zero, sub_zero, Nat.sub_zero, pow_zero, Nat.add_sub_cancel]; ring
    simp_rw [h3] at h2
    have e : ∀ y, φ (YY q γ ξ (t+1) y) = ψ (YY q γ ξ t y) := fun y => rfl
    simp_rw [e]
    refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast; ring


/-! ### Taylor expansion against the Riesz test function -/

lemma C1 (q : ℕ) (hq : 5 ≤ q) {a Φ : ℝ} (ha1 : |a| ≤ 1) (l k m : ℕ) (hl : (l:ℝ) * a ^ 2 = 1) (hm : m ≤ k)
    {J J1 : ℝ → ℝ} (dJ : ∀ y, HasDerivAt J (J1 y) y) (dJ1 : ∀ y, HasDerivAt J1 (rv q a l y) y)
    (bφ : ∀ y, |rv q a (l + k) y| ≤ Φ) :
    ∃ X : ℝ, ∀ s : ℝ, -s * X + 1 / 4 * ((q:ℝ) ^ m * s) ^ 2 - Φ * (q ^ (2 * l) * |(q:ℝ) ^ m * s| ^ 3) ≤
      (∫ y in (0:ℝ)..1, rv q a (l + k) y * J ((q:ℝ) ^ m * (y - s)))
        - ∫ y in (0:ℝ)..1, rv q a (l + k) y * J ((q:ℝ) ^ m * (y - 0)) := by
  have cJ : Continuous J := continuous_iff_continuousAt.2 fun y => (dJ y).continuousAt
  have cJ1 : Continuous J1 := continuous_iff_continuousAt.2 fun y => (dJ1 y).continuousAt
  have cφ := (ruv_cont q a (l + k)).2
  have cG := (ruv_cont q a l).2
  set φ := rv q a (l + k) with hφ
  set G := rv q a l with hG
  have hc := corr q a (by omega) (k - m) l m
  rw [show l + (k - m) + m = l + k by omega] at hc
  refine ⟨(q:ℝ) ^ m * ∫ y in (0:ℝ)..1, φ y * J1 ((q:ℝ) ^ m * y), fun s => ?_⟩
  have ht : ∀ y, |J ((q:ℝ) ^ m * (y - s)) - J ((q:ℝ) ^ m * y) - J1 ((q:ℝ) ^ m * y) * (-(q ^ m * s))
      - G ((q:ℝ) ^ m * y) * (-(q ^ m * s)) ^ 2 / 2| ≤ q ^ (2 * l) * |(q:ℝ) ^ m * s| ^ 3 := by
    intro y
    have := taylor (L := (q:ℝ) ^ (2 * l)) (by positivity) dJ dJ1
      (fun x y => (ruv_lip q a hq ha1 l x y).2) ((q:ℝ) ^ m * y) (-(q ^ m * s))
    rw [abs_neg, show (q:ℝ) ^ m * y + -(q ^ m * s) = (q:ℝ) ^ m * (y - s) by ring] at this
    exact this
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun y => φ y * (J ((q:ℝ) ^ m * (y - s)) - J ((q:ℝ) ^ m * y) - J1 ((q:ℝ) ^ m * y) * (-(q ^ m * s))
      - G ((q:ℝ) ^ m * y) * (-(q ^ m * s)) ^ 2 / 2))
    (C := Φ * (q ^ (2 * l) * |(q:ℝ) ^ m * s| ^ 3)) (fun y _ => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (bφ y) (ht y) (abs_nonneg _) ((abs_nonneg _).trans (bφ 0)))
  simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at hI
  have e : ∀ y, φ y * (J ((q:ℝ) ^ m * (y - s)) - J ((q:ℝ) ^ m * y) - J1 ((q:ℝ) ^ m * y) * (-(q ^ m * s))
      - G ((q:ℝ) ^ m * y) * (-(q ^ m * s)) ^ 2 / 2)
      = ((φ y * J ((q:ℝ) ^ m * (y - s)) - φ y * J ((q:ℝ) ^ m * y)) + (q ^ m * s) * (φ y * J1 ((q:ℝ) ^ m * y)))
        - ((q:ℝ) ^ m * s) ^ 2 / 2 * (G ((q:ℝ) ^ m * y) * φ y) := by intro y; ring
  simp_rw [e] at hI
  rw [intervalIntegral.integral_sub (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_sub (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  have h1 := (abs_le.1 hI).1
  simp only [sub_zero]
  have h2 : ((q:ℝ) ^ m * s) ^ 2 / 2 * (1 / 2) ≤ ((q:ℝ) ^ m * s) ^ 2 / 2 * ∫ y in (0:ℝ)..1, G ((q:ℝ) ^ m * y) * φ y := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (le_of_eq ?_) hc
    linarith
  nlinarith

lemma C2' (q : ℕ) (hq : 5 ≤ q) {a Φ B : ℝ} (hB : 0 ≤ B) (ha1 : |a| ≤ 1) (l k : ℕ) (hl : (l:ℝ) * a ^ 2 = 1)
    {J J1 : ℝ → ℝ} (dJ : ∀ y, HasDerivAt J (J1 y) y) (dJ1 : ∀ y, HasDerivAt J1 (rv q a l y) y)
    (bφ : ∀ y, |rv q a (l + k) y| ≤ Φ) :
    ∃ X : ℕ → ℝ, ∀ η : ℕ → ℝ,
      ∑ r ∈ Finset.range (k+1), B * (-(Xi q η (k+1) r) * X r + 1 / 4 * ((q:ℝ) ^ (k - r) * Xi q η (k+1) r) ^ 2
        - Φ * (q ^ (2 * l) * |(q:ℝ) ^ (k - r) * Xi q η (k+1) r| ^ 3)) ≤
      (∫ y in (0:ℝ)..1, rv q a (l + k) y * (1 + zz q k B J η (k+1) y))
        - ∫ y in (0:ℝ)..1, rv q a (l + k) y * (1 + zz q k B J (fun _ => 0) (k+1) y) := by
  have cJ : Continuous J := continuous_iff_continuousAt.2 fun y => (dJ y).continuousAt
  have cφ := (ruv_cont q a (l + k)).2
  choose X hX using fun r : ℕ => C1 q hq ha1 l k (k - r) hl (Nat.sub_le _ _) dJ dJ1 bφ
  refine ⟨X, fun η => ?_⟩
  have e : ∀ η : ℕ → ℝ, ∫ y in (0:ℝ)..1, rv q a (l + k) y * (1 + zz q k B J η (k+1) y)
      = (∫ y in (0:ℝ)..1, rv q a (l + k) y) + ∑ r ∈ Finset.range (k+1),
        B * ∫ y in (0:ℝ)..1, rv q a (l + k) y * J ((q:ℝ) ^ (k - r) * (y - Xi q η (k+1) r)) := by
    intro η
    have e1 : ∀ y, rv q a (l + k) y * (1 + zz q k B J η (k+1) y) = rv q a (l + k) y +
        ∑ r ∈ Finset.range (k+1), B * (rv q a (l + k) y * J ((q:ℝ) ^ (k - r) * (y - Xi q η (k+1) r))) := by
      intro y; rw [zz, mul_add, mul_one, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl (fun r _ => by ring)
    simp_rw [e1]
    rw [intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
      intervalIntegral.integral_finsetSum (fun r _ => II (by fun_prop))]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [e, e, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun r _ => ?_)
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have := hX r (Xi q η (k+1) r)
  have e0 : Xi q (fun _ => 0) (k+1) r = 0 := by simp [Xi]
  rw [e0]; exact this

/-! ### moments of sums over independent leaves -/

noncomputable def m1 : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure m1 := ⟨by simp [m1]⟩

lemma int_m1 (f : ℝ → ℝ) : ∫ x, f x ∂m1 = ∫ x in (0:ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, m1]

lemma intb {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) (C : ℝ) (h : ∀ x, |f x| ≤ C) :
    Integrable f (Measure.pi fun _ : Fin n => m1) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)

lemma cube_le (x : ℝ) : |x| ^ 3 ≤ 6 * (Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 3
  have h2 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases abs_choice x with h | h <;> rw [h] <;> [have := Real.exp_pos (-x); have := Real.exp_pos x] <;> linarith
  have h3 : ((3:ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h
  linarith

lemma expm {n : ℕ} {d : ℝ → ℝ} {Δ c : ℝ} (cd : Continuous d) (bd : ∀ y, |d y| ≤ Δ)
    (hd : ∫ y in (0:ℝ)..1, d y = 0) (hc : |c| * Δ ≤ 1) (hn : n * (|c| * Δ) ^ 2 ≤ 1) :
    ∫ U, Real.exp (c * ∑ j, d (U j)) ∂(Measure.pi fun _ : Fin n => m1) ≤ 3 := by
  have e : ∀ U : Fin n → ℝ, Real.exp (c * ∑ j, d (U j)) = ∏ j, Real.exp (c * d (U j)) := by
    intro U; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [e]
  rw [integral_fintype_prod_eq_pow (fun u => Real.exp (c * d u)), int_m1, Fintype.card_fin]
  have hb : ∀ u, |c * d u| ≤ |c| * Δ := fun u => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bd u) (abs_nonneg _)
  have h1 : ∫ u in (0:ℝ)..1, Real.exp (c * d u) ≤ ∫ u in (0:ℝ)..1, (1 + c * d u + (|c| * Δ) ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one (II (by fun_prop)) (II (by fun_prop)) (fun u _ => ?_)
    have h2 := Real.abs_exp_sub_one_sub_id_le ((hb u).trans hc)
    have h3 : (c * d u) ^ 2 ≤ (|c| * Δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb u) 2
    linarith [(abs_le.1 h2).2]
  have h2 : ∫ u in (0:ℝ)..1, (1 + c * d u + (|c| * Δ) ^ 2) = 1 + (|c| * Δ) ^ 2 := by
    rw [intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
      intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
      intervalIntegral.integral_const_mul, hd]; simp
  rw [h2] at h1
  have h0 : 0 ≤ ∫ u in (0:ℝ)..1, Real.exp (c * d u) :=
    intervalIntegral.integral_nonneg zero_le_one (fun u _ => (Real.exp_pos _).le)
  calc _ ≤ (1 + (|c| * Δ) ^ 2) ^ n := pow_le_pow_left₀ h0 h1 n
    _ ≤ (Real.exp ((|c| * Δ) ^ 2)) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        have := Real.add_one_le_exp ((|c| * Δ) ^ 2); linarith
    _ = Real.exp (n * (|c| * Δ) ^ 2) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hn
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

lemma sumb {n : ℕ} {d : ℝ → ℝ} {Δ : ℝ} (bd : ∀ y, |d y| ≤ Δ) (U : Fin n → ℝ) :
    |∑ j, d (U j)| ≤ n * Δ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun j _ => bd (U j))).trans (by simp)

lemma mom {n : ℕ} {d : ℝ → ℝ} {Δ v c : ℝ} (cd : Continuous d) (bd : ∀ y, |d y| ≤ Δ)
    (hd : ∫ y in (0:ℝ)..1, d y = 0) (hv : v ≤ ∫ y in (0:ℝ)..1, d y ^ 2) (hc0 : 0 < c)
    (hc : c * Δ ≤ 1) (hn : n * (c * Δ) ^ 2 ≤ 1) :
    ∫ U, (∑ j, d (U j)) ∂(Measure.pi fun _ : Fin n => m1) = 0 ∧
    n * v ≤ ∫ U, (∑ j, d (U j)) ^ 2 ∂(Measure.pi fun _ : Fin n => m1) ∧
    ∫ U, |∑ j, d (U j)| ^ 3 ∂(Measure.pi fun _ : Fin n => m1) ≤ 36 / c ^ 3 := by
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans (bd 0)
  have hm : ∫ U, (∑ j, d (U j)) ∂(Measure.pi fun _ : Fin n => m1) = 0 := by
    rw [integral_finsetSum _ (fun j _ => intb (by fun_prop) Δ (fun U => bd _))]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [integral_comp_eval (μ := fun _ : Fin n => m1) (f := d) cd.aestronglyMeasurable, int_m1, hd]
  refine ⟨hm, ?_, ?_⟩
  · have hL : MemLp d 2 m1 := MemLp.of_bound cd.aestronglyMeasurable Δ (ae_of_all _ bd)
    have h1 := ProbabilityTheory.variance_sum_pi (ι := Fin n) (μ := fun _ => m1) (X := fun _ => d) (fun _ => hL)
    have h2 : ProbabilityTheory.variance d m1 = ∫ y in (0:ℝ)..1, d y ^ 2 := by
      rw [ProbabilityTheory.variance_of_integral_eq_zero cd.aemeasurable (by rw [int_m1, hd]), int_m1]
    have h3 : (∑ i : Fin n, fun ω : Fin n → ℝ => d (ω i)) = fun U => ∑ j, d (U j) := by
      ext U; simp
    rw [h3, ProbabilityTheory.variance_of_integral_eq_zero (Continuous.aemeasurable (by fun_prop)) hm] at h1
    rw [h1]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  · have h1 := expm (n := n) (c := c) cd bd hd (by rwa [abs_of_pos hc0]) (by rwa [abs_of_pos hc0])
    have h2 := expm (n := n) (c := -c) cd bd hd (by rwa [abs_neg, abs_of_pos hc0])
      (by rwa [abs_neg, abs_of_pos hc0])
    have bb : ∀ s : ℝ, ∀ U : Fin n → ℝ, |Real.exp (s * ∑ j, d (U j))| ≤ Real.exp (|s| * (n * Δ)) := by
      intro s U
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (sumb bd U) (abs_nonneg _)
    have i1 := intb (n := n) (f := fun U => Real.exp (c * ∑ j, d (U j))) (by fun_prop) _ (bb c)
    have i2 := intb (n := n) (f := fun U => Real.exp (-c * ∑ j, d (U j))) (by fun_prop) _ (bb (-c))
    have i3 := intb (n := n) (f := fun U => |∑ j, d (U j)| ^ 3) (by fun_prop) ((n * Δ) ^ 3) (fun U => by
      rw [abs_pow, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (sumb bd U) 3)
    have h3 : ∫ U, c ^ 3 * |∑ j, d (U j)| ^ 3 ∂(Measure.pi fun _ : Fin n => m1) ≤
        ∫ U, 6 * (Real.exp (c * ∑ j, d (U j)) + Real.exp (-c * ∑ j, d (U j))) ∂(Measure.pi fun _ : Fin n => m1) := by
      refine integral_mono (i3.const_mul _) ((i1.add i2).const_mul _) (fun U => ?_)
      have := cube_le (c * ∑ j, d (U j))
      simp only
      rw [abs_mul, abs_of_pos hc0, mul_pow, ← neg_mul] at this
      exact this
    rw [integral_const_mul, integral_const_mul, integral_add i1 i2] at h3
    rw [le_div_iff₀ (by positivity)]
    linarith

/-! ### trigonometric integrals -/

lemma int_cosK (K : ℕ) (hK : K ≠ 0) : ∫ u in (0:ℝ)..1, Real.cos (2 * Real.pi * (K * u)) = 0 := by
  have h0 : (2 * Real.pi * K : ℝ) ≠ 0 := by positivity
  have e : ∀ u : ℝ, 2 * Real.pi * (K * u) = (2 * Real.pi * K) * u := fun u => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) h0, integral_cos]
  have : Real.sin (2 * Real.pi * K * 1) = 0 := by
    rw [mul_one, mul_comm]; have := Real.sin_nat_mul_pi (K * 2); push_cast at this; rw [← mul_assoc]; exact this
  rw [this]; simp

lemma int_sinK (K : ℕ) : ∫ u in (0:ℝ)..1, Real.sin (2 * Real.pi * (K * u)) = 0 := by
  by_cases hK : K = 0
  · simp [hK]
  have h0 : (2 * Real.pi * K : ℝ) ≠ 0 := by positivity
  have e : ∀ u : ℝ, 2 * Real.pi * (K * u) = (2 * Real.pi * K) * u := fun u => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) h0, integral_sin]
  have : Real.cos (2 * Real.pi * K * 1) = 1 := by
    rw [mul_one, mul_comm]; exact Real.cos_nat_mul_two_pi K
  rw [this]; simp

lemma int_d_sq (K L : ℕ) (hK : K ≠ 0) (hKL : K < L) (x y : ℝ) :
    x ^ 2 / 2 ≤ ∫ u in (0:ℝ)..1, (x * Real.sin (2 * Real.pi * (K * u)) - y * Real.sin (2 * Real.pi * (L * u))) ^ 2 := by
  have e : ∀ u : ℝ, (x * Real.sin (2 * Real.pi * (K * u)) - y * Real.sin (2 * Real.pi * (L * u))) ^ 2
      = (x ^ 2 / 2 + y ^ 2 / 2) + ((- (x ^ 2 / 2)) * Real.cos (2 * Real.pi * ((2 * K : ℕ) * u))
        + ((- (y ^ 2 / 2)) * Real.cos (2 * Real.pi * ((2 * L : ℕ) * u))
        + ((- (x * y)) * Real.cos (2 * Real.pi * ((L - K : ℕ) * u))
        + (x * y) * Real.cos (2 * Real.pi * ((L + K : ℕ) * u))))) := by
    intro u
    push_cast [Nat.cast_sub hKL.le]
    rw [show 2 * Real.pi * (2 * K * u) = 2 * (2 * Real.pi * (K * u)) by ring,
      show 2 * Real.pi * (2 * L * u) = 2 * (2 * Real.pi * (L * u)) by ring,
      show 2 * Real.pi * ((L - K) * u) = 2 * Real.pi * (L * u) - 2 * Real.pi * (K * u) by ring,
      show 2 * Real.pi * ((L + K) * u) = 2 * Real.pi * (L * u) + 2 * Real.pi * (K * u) by ring,
      Real.cos_sub, Real.cos_add, Real.cos_two_mul, Real.cos_two_mul]
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * (K * u))
    have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * (L * u))
    linear_combination x ^ 2 * h1 + y ^ 2 * h2
  simp_rw [e]
  rw [intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_add (II (by fun_prop)) (II (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_cosK _ (by omega), int_cosK _ (by omega), int_cosK _ (by omega), int_cosK _ (by omega)]
  simp; positivity


/-! ### the system and the transfer to the torus -/

open OMA.S_arxiv_2209_13571_c2

lemma rep_coe (r : ℝ) : rep (r : UnitAddCircle) = r - ⌊r⌋ := by
  have := AddCircle.coe_equivIco_mk_apply (p := (1:ℝ)) r
  rw [div_one, mul_one] at this
  exact this

lemma rep_meas : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable

lemma coe_sub_int (r : ℝ) (m : ℤ) : ((r - m : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
  have h : ((m : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨m, by simp⟩
  rw [AddCircle.coe_sub, h, sub_zero]

lemma per_int {K : ℝ → ℝ} (hK : Function.Periodic K 1) (x : ℝ) (n : ℤ) : K (x - n) = K x := by
  simpa using hK.sub_int_mul_eq n (x := x)

lemma per_rep {K : ℝ → ℝ} (hK : Function.Periodic K 1) (r : ℝ) : K (rep (r : UnitAddCircle)) = K r := by
  rw [rep_coe, per_int hK]

/-- leaf observable -/
noncomputable def leaf (q : ℕ) (ε y : ℝ) : ℝ :=
  ε * (Real.sin (2 * Real.pi * y) - (q:ℝ)⁻¹ * Real.sin (2 * Real.pi * (q * y)))

lemma sin_per (q : ℕ) (y : ℝ) : Real.sin (2 * Real.pi * (q * (y + 1))) = Real.sin (2 * Real.pi * (q * y)) := by
  rw [show 2 * Real.pi * (q * (y + 1)) = 2 * Real.pi * (q * y) + q * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]

lemma leaf_per (q : ℕ) (ε : ℝ) : Function.Periodic (leaf q ε) 1 := by
  intro y
  have h1 := sin_per 1 y
  simp only [Nat.cast_one, one_mul] at h1
  simp only [leaf, sin_per, h1]

noncomputable def sys (q n : ℕ) (γ : ℝ → ℝ) (pγ : Function.Periodic γ 1) (ε : ℝ) :
    CoupledSystem (n + 1) where
  f i := if i = 0 then fun x => q * (x + γ x) else fun x => q * x
  h i j := if i = 0 ∧ j ≠ 0 then fun _ y => leaf q ε y else fun _ _ => 0
  f_lift i := ⟨q, fun x => by
    split_ifs
    · simp only [pγ x]; push_cast; ring
    · simp only; push_cast; ring⟩
  h_periodic_left i j x y := by split_ifs <;> rfl
  h_periodic_right i j x y := by split_ifs <;> [exact leaf_per q ε y; rfl]
  h_diag i x y := by
    split_ifs with h
    · exact absurd h.1 h.2
    · rfl

lemma sys_h (q n : ℕ) (γ : ℝ → ℝ) (pγ : Function.Periodic γ 1) (ε : ℝ) (i j : Fin (n+1)) (x y : ℝ) :
    (sys q n γ pγ ε).h i j x y = if i = 0 ∧ j ≠ 0 then leaf q ε y else 0 := by
  simp only [sys]; split_ifs <;> rfl

noncomputable def pr {N : ℕ} (z : Fin N → ℝ) : Fin N → UnitAddCircle := fun i => (z i : UnitAddCircle)

lemma pr_mp (N : ℕ) : MeasurePreserving (pr (N := N)) (Measure.pi fun _ => m1) volume := by
  have h : MeasurePreserving ((↑) : ℝ → UnitAddCircle) m1 volume := by
    have := UnitAddCircle.measurePreserving_mk 0
    rw [zero_add] at this; exact this
  exact measurePreserving_pi _ _ (fun _ => h)

noncomputable def Fl (q n : ℕ) (γ : ℝ → ℝ) (ε : ℝ) (z : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  fun i => if i = 0 then q * (z 0 + γ (z 0)) + (1 / ((n + 1 : ℕ) : ℝ)) * ∑ j : Fin n, leaf q ε (z j.succ)
    else q * z i

lemma sys_map (q n : ℕ) (γ : ℝ → ℝ) (pγ : Function.Periodic γ 1) (ε : ℝ) (z : Fin (n+1) → ℝ) :
    (sys q n γ pγ ε).map (pr z) = pr (Fl q n γ ε z) := by
  ext i
  simp only [CoupledSystem.map, pr, sys, Fl]
  by_cases hi : i = 0
  · subst hi
    simp only [if_true, true_and]
    rw [Fin.sum_univ_succ]
    simp only [ne_eq, not_true_eq_false, if_false, Fin.succ_ne_zero, not_false_eq_true, if_true, zero_add]
    simp_rw [per_rep (leaf_per q ε), per_rep pγ, rep_coe]
    refine (congrArg _ ?_).trans (coe_sub_int _ (q * ⌊z 0⌋))
    push_cast; ring
  · simp only [hi, if_false, false_and]
    refine (congrArg _ ?_).trans (coe_sub_int _ (q * ⌊z i⌋))
    rw [rep_coe, Finset.sum_const_zero]; push_cast; ring

noncomputable def et (q n : ℕ) (ε : ℝ) (U : Fin n → ℝ) (t : ℕ) : ℝ :=
  (ε / ((n + 1 : ℕ) : ℝ)) * ∑ j, Real.sin (2 * Real.pi * ((q:ℝ) ^ t * U j))

noncomputable def orb (q n : ℕ) (γ : ℝ → ℝ) (ε : ℝ) (t : ℕ) (z : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  fun i => if i = 0 then
    YY q γ (fun t => et q n ε (fun j => z j.succ) t - (q:ℝ)⁻¹ * et q n ε (fun j => z j.succ) (t+1)) t (z 0)
    else q ^ t * z i

lemma Fl_iter (q n : ℕ) (γ : ℝ → ℝ) (ε : ℝ) (z : Fin (n+1) → ℝ) (t : ℕ) :
    Fl q n γ ε (orb q n γ ε t z) = orb q n γ ε (t+1) z := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp only [Fl, orb, if_true, Fin.succ_ne_zero, if_false, YY]
    congr 1
    simp only [et, leaf]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have : ∀ j : Fin n, 2 * Real.pi * ((q:ℝ) ^ (t+1) * z j.succ) = 2 * Real.pi * (q * ((q:ℝ) ^ t * z j.succ)) := by
      intro j; ring
    simp_rw [this]; ring
  · simp only [Fl, orb, hi, if_false]; ring

lemma sys_iter (q n : ℕ) (γ : ℝ → ℝ) (pγ : Function.Periodic γ 1) (ε : ℝ) (z : Fin (n+1) → ℝ) (t : ℕ) :
    (sys q n γ pγ ε).map^[t] (pr z) = pr (orb q n γ ε t z) := by
  induction t with
  | zero =>
    ext i
    simp only [Function.iterate_zero, id, pr, orb, YY]
    split_ifs with h
    · rw [h]
    · simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, sys_map, Fl_iter]

lemma leaf_cont (q : ℕ) (ε : ℝ) : Continuous (leaf q ε) := by unfold leaf; fun_prop

lemma sys_meas (q n : ℕ) {γ : ℝ → ℝ} (cγ : Continuous γ) (pγ : Function.Periodic γ 1) (ε : ℝ) :
    Measurable (sys q n γ pγ ε).map := by
  have hr := rep_meas
  have hl := (leaf_cont q ε).measurable
  have hγ := cγ.measurable
  have hc : Measurable ((↑) : ℝ → UnitAddCircle) := AddCircle.measurable_mk'
  refine measurable_pi_iff.2 (fun i => ?_)
  simp only [CoupledSystem.map]
  refine hc.comp ?_
  refine Measurable.add ?_ (Measurable.const_mul (Finset.measurable_sum _ (fun j _ => ?_)) _)
  · simp only [sys]; split_ifs <;> fun_prop
  · simp only [sys]; split_ifs <;> fun_prop

lemma leaf_zero (q : ℕ) (y : ℝ) : leaf q 0 y = 0 := by simp [leaf]

lemma leaf_mean (q : ℕ) (hq : 3 ≤ q) (ε : ℝ) (t : ℕ) :
    ∫ u in (0:ℝ)..1, leaf q ε ((q:ℝ) ^ t * u) = 0 := by
  have h1 : ∫ u in (0:ℝ)..1, leaf q ε u = 0 := by
    have a1 := int_sinK 1
    have a2 := int_sinK q
    simp only [Nat.cast_one, one_mul] at a1
    simp only [leaf]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (II (by fun_prop)) (II (by fun_prop)),
      intervalIntegral.integral_const_mul, a1, a2]; simp
  induction t with
  | zero => simpa using h1
  | succ t ih =>
    have pz : Function.Periodic (fun u => leaf q ε ((q:ℝ) ^ t * u)) 1 := by
      have := per_scale (leaf_per q ε) (q ^ t); simpa using this
    have cl := leaf_cont q ε
    have := int_one q hq pz (by fun_prop)
    rw [ih] at this
    rw [← this]; congr 1; ext u; congr 1; ring

lemma sc_step (q n : ℕ) (hq : 3 ≤ q) {γ : ℝ → ℝ} (cγ : Continuous γ) (pγ : Function.Periodic γ 1) (ε : ℝ) (t : ℕ) :
    (sys q n γ pγ ε).meanFieldMap ((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ 0).map^[t]))
      = (sys q n γ pγ 0).map := by
  have hG := (sys_meas q n cγ pγ 0).iterate t
  ext x i
  simp only [CoupledSystem.meanFieldMap, CoupledSystem.map]
  congr 1
  congr 1
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [sys_h]
  by_cases h : i = 0 ∧ j ≠ 0
  · simp only [if_pos h, leaf_zero]
    have hl := (leaf_cont q ε).measurable.comp rep_meas
    have hev : Measurable (fun z : Fin (n+1) → UnitAddCircle => z j) := measurable_pi_apply j
    have h1 := integral_map (μ := (volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ 0).map^[t]))
      hev.aemeasurable (f := fun y => leaf q ε (rep y)) hl.aestronglyMeasurable
    rw [h1]
    have h2 := integral_map (μ := (volume : Measure (Fin (n+1) → UnitAddCircle))) hG.aemeasurable
      (f := fun z => leaf q ε (rep (z j))) (hl.comp hev).aestronglyMeasurable
    rw [h2]
    have h3 := integral_map (μ := Measure.pi fun _ => m1) (pr_mp (n+1)).measurable.aemeasurable
      (f := fun z => leaf q ε (rep ((sys q n γ pγ 0).map^[t] z j)))
      (((hl.comp hev).comp hG).aestronglyMeasurable)
    rw [(pr_mp (n+1)).map_eq] at h3
    simp only [sys_iter] at h3
    rw [h3]
    have h4 : ∀ z : Fin (n+1) → ℝ, leaf q ε (rep (pr (orb q n γ 0 t z) j)) = leaf q ε ((q:ℝ) ^ t * z j) := by
      intro z
      simp only [pr]
      rw [per_rep (leaf_per q ε)]
      simp only [orb, h.2, if_false]
    simp_rw [h4]
    have cl := leaf_cont q ε
    rw [integral_comp_eval (μ := fun _ : Fin (n+1) => m1) (f := fun u => leaf q ε ((q:ℝ) ^ t * u))
      (Continuous.aestronglyMeasurable (by fun_prop)), int_m1, leaf_mean q hq]
  · simp only [if_neg h, integral_zero]

lemma sc_iter (q n : ℕ) (hq : 3 ≤ q) {γ : ℝ → ℝ} (cγ : Continuous γ) (pγ : Function.Periodic γ 1) (ε : ℝ) (t : ℕ) :
    (sys q n γ pγ ε).selfConsistent^[t] volume
      = (volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ 0).map^[t]) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, CoupledSystem.selfConsistent, sc_step q n hq cγ pγ,
      Measure.map_map (sys_meas q n cγ pγ 0) ((sys_meas q n cγ pγ 0).iterate t),
      Function.iterate_succ']

lemma tv_ge {μ ν : Measure UnitAddCircle} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ψ : UnitAddCircle → ℝ} (hψ : Measurable ψ) (b : ∀ x, |ψ x| ≤ 1) :
    |∫ x, ψ x ∂μ - ∫ x, ψ x ∂ν| ≤ tvNorm μ ν := by
  have hb : ∀ (ρ : Measure UnitAddCircle) [IsProbabilityMeasure ρ] (φ : UnitAddCircle → ℝ),
      (∀ x, |φ x| ≤ 1) → |∫ x, φ x ∂ρ| ≤ 1 := by
    intro ρ _ φ h
    have := norm_integral_le_of_norm_le_const (μ := ρ) (f := φ) (C := 1) (ae_of_all _ h)
    simpa using this
  refine le_ciSup (f := fun φ : {φ : UnitAddCircle → ℝ // Measurable φ ∧ ∀ x, |φ x| ≤ 1} =>
    |∫ x, φ.1 x ∂μ - ∫ x, φ.1 x ∂ν|) ⟨2, ?_⟩ ⟨ψ, hψ, b⟩
  rintro _ ⟨φ, rfl⟩
  refine (abs_sub _ _).trans ?_
  have := hb μ φ.1 φ.2.2
  have := hb ν φ.1 φ.2.2
  linarith

lemma sys_int (q n : ℕ) {γ : ℝ → ℝ} (cγ : Continuous γ) (pγ : Function.Periodic γ 1) (ε : ℝ) (t : ℕ)
    {φ : ℝ → ℝ} (cφ : Continuous φ) (pφ : Function.Periodic φ 1) :
    ∫ x, φ (rep x) ∂(((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ ε).map^[t])).map (fun x => x 0))
      = ∫ z : Fin (n+1) → ℝ, φ (orb q n γ ε t z 0) ∂(Measure.pi fun _ => m1) := by
  have hl := cφ.measurable.comp rep_meas
  have hG := (sys_meas q n cγ pγ ε).iterate t
  have hev : Measurable (fun z : Fin (n+1) → UnitAddCircle => z 0) := measurable_pi_apply 0
  rw [integral_map hev.aemeasurable (f := fun y => φ (rep y)) hl.aestronglyMeasurable,
    integral_map hG.aemeasurable (f := fun z => φ (rep (z 0))) (hl.comp hev).aestronglyMeasurable]
  have h3 := integral_map (μ := Measure.pi fun _ => m1) (pr_mp (n+1)).measurable.aemeasurable
      (f := fun z => φ (rep ((sys q n γ pγ ε).map^[t] z 0)))
      (((hl.comp hev).comp hG).aestronglyMeasurable)
  rw [(pr_mp (n+1)).map_eq] at h3
  rw [h3]
  simp_rw [sys_iter, pr, per_rep pφ]


/-! ### the Assumption -/

lemma itd {F0 F1 F2 F3 : ℝ → ℝ} (h1 : ∀ y, HasDerivAt F0 (F1 y) y) (h2 : ∀ y, HasDerivAt F1 (F2 y) y)
    (h3 : ∀ y, HasDerivAt F2 (F3 y) y) :
    deriv F0 = F1 ∧ iteratedDeriv 1 F0 = F1 ∧ iteratedDeriv 2 F0 = F2 ∧ iteratedDeriv 3 F0 = F3 := by
  have e1 : deriv F0 = F1 := funext fun y => (h1 y).deriv
  have e2 : deriv F1 = F2 := funext fun y => (h2 y).deriv
  have e3 : deriv F2 = F3 := funext fun y => (h3 y).deriv
  have i1 : iteratedDeriv 1 F0 = F1 := by rw [iteratedDeriv_one, e1]
  have i2 : iteratedDeriv 2 F0 = F2 := by rw [iteratedDeriv_succ, i1, e2]
  exact ⟨e1, i1, i2, by rw [iteratedDeriv_succ, i2, e3]⟩

lemma cd3 {F0 F1 F2 F3 : ℝ → ℝ} (h1 : ∀ y, HasDerivAt F0 (F1 y) y) (h2 : ∀ y, HasDerivAt F1 (F2 y) y)
    (h3 : ∀ y, HasDerivAt F2 (F3 y) y) (c : Continuous F3) : ContDiff ℝ 3 F0 := by
  have e1 : deriv F0 = F1 := funext fun y => (h1 y).deriv
  have e2 : deriv F1 = F2 := funext fun y => (h2 y).deriv
  have e3 : deriv F2 = F3 := funext fun y => (h3 y).deriv
  have c1 : ContDiff ℝ 1 F2 :=
    contDiff_one_iff_deriv.2 ⟨fun y => (h3 y).differentiableAt, by rw [e3]; exact c⟩
  have c2 : ContDiff ℝ (1 + 1) F1 :=
    contDiff_succ_iff_deriv.2 ⟨fun y => (h2 y).differentiableAt, by simp, by rw [e2]; exact c1⟩
  have c3 : ContDiff ℝ ((1 + 1) + 1) F0 :=
    contDiff_succ_iff_deriv.2 ⟨fun y => (h1 y).differentiableAt, by simp, by rw [e1]; exact c2⟩
  have : ((1 + 1) + 1 : WithTop ℕ∞) = 3 := by norm_num
  rw [← this]; exact c3

lemma leaf_bd (q : ℕ) (hq : 1 ≤ q) {ε E : ℝ} (hε : 0 ≤ ε) (hE : 343 * ε * (1 + (q:ℝ) ^ 2) ≤ E) (b : ℕ)
    (hb : b ≤ 3) (y : ℝ) : |iteratedDeriv b (leaf q ε) y| ≤ E := by
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have s1 : ∀ c y : ℝ, HasDerivAt (fun y => Real.sin (2 * Real.pi * (c * y))) (2 * Real.pi * c * Real.cos (2 * Real.pi * (c * y))) y := by
    intro c y
    have h := (((hasDerivAt_id y).const_mul c).const_mul (2 * Real.pi)).sin
    refine h.congr_deriv ?_
    simp only [id]; ring
  have s2 : ∀ c y : ℝ, HasDerivAt (fun y => Real.cos (2 * Real.pi * (c * y))) (-(2 * Real.pi * c * Real.sin (2 * Real.pi * (c * y)))) y := by
    intro c y
    have h := (((hasDerivAt_id y).const_mul c).const_mul (2 * Real.pi)).cos
    refine h.congr_deriv ?_
    simp only [id]; ring
  have e0 : leaf q ε = fun y => ε * (Real.sin (2 * Real.pi * (1 * y)) - (q:ℝ)⁻¹ * Real.sin (2 * Real.pi * (q * y))) := by
    ext y; simp [leaf]
  set p := 2 * Real.pi with hp
  have hp0 : 0 < p := by positivity
  have hp7 : p ≤ 7 := by have := Real.pi_lt_d2; rw [hp]; linarith
  have hp1 : 1 ≤ p := by have := Real.pi_gt_three; rw [hp]; linarith
  obtain ⟨_, i1, i2, i3⟩ := itd (F0 := leaf q ε)
    (F1 := fun y => ε * (p * Real.cos (p * (1 * y)) - p * Real.cos (p * (q * y))))
    (F2 := fun y => ε * (-(p ^ 2 * Real.sin (p * (1 * y))) + p ^ 2 * q * Real.sin (p * (q * y))))
    (F3 := fun y => ε * (-(p ^ 3 * Real.cos (p * (1 * y))) + p ^ 3 * q ^ 2 * Real.cos (p * (q * y))))
    (fun y => by
      rw [e0]
      refine (((s1 1 y).sub ((s1 q y).const_mul (q:ℝ)⁻¹)).const_mul ε).congr_deriv ?_
      field_simp)
    (fun y => by
      refine ((((s2 1 y).const_mul p).sub ((s2 q y).const_mul p)).const_mul ε).congr_deriv ?_
      ring)
    (fun y => by
      refine ((((s1 1 y).const_mul (p^2)).neg.add ((s1 q y).const_mul (p ^ 2 * q))).const_mul ε).congr_deriv ?_
      ring)
  have key : ∀ A D s c : ℝ, |s| ≤ 1 → |c| ≤ 1 → |A| ≤ 343 → |D| ≤ 343 * (q:ℝ) ^ 2 → |ε * (A * s + D * c)| ≤ E := by
    intro A D s c hs hc hA hD
    rw [abs_mul, abs_of_nonneg hε]
    have h1 : |A * s + D * c| ≤ 343 * 1 + 343 * (q:ℝ) ^ 2 * 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hA hs (abs_nonneg _) (by norm_num)) (mul_le_mul hD hc (abs_nonneg _) (by positivity))
    calc _ ≤ ε * (343 * 1 + 343 * (q:ℝ) ^ 2 * 1) := mul_le_mul_of_nonneg_left h1 hε
      _ = 343 * ε * (1 + (q:ℝ) ^ 2) := by ring
      _ ≤ E := hE
  have hq2 : (1:ℝ) ≤ q ^ 2 := one_le_pow₀ hq1
  have hqq : (q:ℝ) ≤ q ^ 2 := by nlinarith
  have hp2 : p ^ 2 ≤ 343 := by nlinarith
  have hp3 : p ^ 3 ≤ 343 := by
    calc p ^ 3 ≤ 7 ^ 3 := pow_le_pow_left₀ hp0.le hp7 3
      _ = 343 := by norm_num
  have as : ∀ x, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
  have ac : ∀ x, |Real.cos x| ≤ 1 := Real.abs_cos_le_one
  interval_cases b
  · rw [iteratedDeriv_zero, e0]
    have := key 1 (-(q:ℝ)⁻¹) _ _ (as (p * (1 * y))) (as (p * (q * y))) (by norm_num) (by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have : (q:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
      linarith)
    convert this using 2; ring
  · rw [i1]
    have := key p (-p) _ _ (ac (p * (1 * y))) (ac (p * (q * y))) (by rw [abs_of_pos hp0]; linarith) (by
      rw [abs_neg, abs_of_pos hp0]; linarith)
    convert this using 2; ring
  · rw [i2]
    have := key (-p^2) (p^2*q) _ _ (as (p * (1 * y))) (as (p * (q * y))) (by
      rw [abs_neg, abs_of_pos (by positivity)]; exact hp2) (by
      rw [abs_of_nonneg (by positivity)]; exact mul_le_mul hp2 hqq (by positivity) (by norm_num))
    convert this using 2; ring
  · rw [i3]
    have := key (-p^3) (p^3*q^2) _ _ (ac (p * (1 * y))) (ac (p * (q * y))) (by
      rw [abs_neg, abs_of_pos (by positivity)]; exact hp3) (by
      rw [abs_of_nonneg (by positivity)]; exact mul_le_mul hp3 le_rfl (by positivity) (by norm_num))
    convert this using 2; ring

lemma assum (q n : ℕ) (hq : 5 ≤ q) {κ K E ε : ℝ} (hκ : 2 * κ < q) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hE : 343 * ε * (1 + (q:ℝ) ^ 2) ≤ E) {γ g1 g2 g3 : ℝ → ℝ} (pγ : Function.Periodic γ 1)
    (h1 : ∀ y, HasDerivAt γ (g1 y) y) (h2 : ∀ y, HasDerivAt g1 (g2 y) y)
    (h3 : ∀ y, HasDerivAt g2 (g3 y) y) (c : Continuous g3) (b1 : ∀ y, |g1 y| ≤ 1 / 2)
    (b2 : ∀ y, q * |g2 y| ≤ K) (b3 : ∀ y, q * |g3 y| ≤ K) :
    (sys q n γ pγ ε).Assumption κ K E := by
  have hq5 : (5:ℝ) ≤ q := by exact_mod_cast hq
  have hE0 : 0 ≤ E := le_trans (by positivity) hE
  have f1 : ∀ y, HasDerivAt (fun x => (q:ℝ) * (x + γ x)) (q * (1 + g1 y)) y := fun y =>
    ((hasDerivAt_id y).add (h1 y)).const_mul _
  have f2 : ∀ y, HasDerivAt (fun x => (q:ℝ) * (1 + g1 x)) (q * g2 y) y := fun y =>
    ((h2 y).const_add 1).const_mul _
  have f3 : ∀ y, HasDerivAt (fun x => (q:ℝ) * g2 x) (q * g3 y) y := fun y => (h3 y).const_mul _
  have l1 : ∀ y, HasDerivAt (fun x => (q:ℝ) * x) ((fun _ => (q:ℝ)) y) y := fun y => by
    simpa using (hasDerivAt_id y).const_mul (q:ℝ)
  have l2 : ∀ y, HasDerivAt (fun _ : ℝ => (q:ℝ)) ((fun _ => (0:ℝ)) y) y := fun y => hasDerivAt_const _ _
  have l3 : ∀ y, HasDerivAt (fun _ : ℝ => (0:ℝ)) ((fun _ => (0:ℝ)) y) y := fun y => hasDerivAt_const _ _
  obtain ⟨d1, _, d2, d3⟩ := itd f1 f2 f3
  obtain ⟨e1, _, e2, e3⟩ := itd l1 l2 l3
  refine ⟨fun i => ?_, fun i j => ?_, fun i j a b hab x y => ?_, fun i x => ?_, fun i => ?_⟩
  · simp only [sys]; split_ifs
    · exact cd3 f1 f2 f3 (by fun_prop)
    · exact cd3 l1 l2 l3 (by fun_prop)
  · simp only [sys]; split_ifs
    · have h : ContDiff ℝ 3 (leaf q ε) := by unfold leaf; fun_prop
      exact h.comp contDiff_snd
    · exact contDiff_const
  · have hh : ∀ x', iteratedDeriv b ((sys q n γ pγ ε).h i j x') y
        = if i = 0 ∧ j ≠ 0 then iteratedDeriv b (leaf q ε) y else 0 := by
      intro x'
      simp only [sys]; split_ifs
      · rfl
      · simp
    simp only [hh]
    rw [iteratedDeriv_const]
    split_ifs
    · exact leaf_bd q (by omega) hε hE b (by omega) y
    · simpa using hE0
    · simpa using hE0
  · simp only [sys]; split_ifs
    · rw [d2, d3, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q)]
      exact ⟨b2 x, b3 x⟩
    · rw [e2, e3]; simp [hK]
  · simp only [sys]; split_ifs
    · rw [d1]
      refine lt_of_lt_of_le (by linarith : κ < q / 2) (le_ciInf fun x => ?_)
      have := (abs_le.1 (b1 x)).1
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [e1]
      refine lt_of_lt_of_le (by linarith : κ < q / 2) (le_ciInf fun x => ?_)
      rw [abs_of_nonneg (by positivity)]; linarith

/-! ### expectation over the leaves -/

lemma Xi_eq (q n k r : ℕ) (ε : ℝ) (U : Fin n → ℝ) :
    Xi q (et q n ε U) (k+1) r = (ε / ((n + 1 : ℕ) : ℝ)) * ∑ j, ((q:ℝ) ^ r * Real.sin (2 * Real.pi * (((q ^ (k - r) : ℕ) : ℝ) * U j))
      - (q:ℝ)⁻¹ * Real.sin (2 * Real.pi * (((q ^ (k + 1) : ℕ) : ℝ) * U j))) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Xi, et, Nat.add_sub_cancel]
  push_cast; ring

lemma one_r (q n k l r : ℕ) (hq : 5 ≤ q) (hr : r ≤ k) {ε Φ : ℝ} (hε : 0 ≤ ε) (hΦ : 0 ≤ Φ) (X sN : ℝ) (hs : 0 < sN)
    (hN : sN ^ 2 = ((n + 1 : ℕ) : ℝ)) :
    Integrable (fun U => -(Xi q (et q n ε U) (k+1) r) * X + 1 / 4 * ((q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r) ^ 2
        - Φ * (q ^ (2 * l) * |(q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r| ^ 3)) (Measure.pi fun _ : Fin n => m1) ∧
    1 / 4 * q ^ (2 * k) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 2 * (n / 2)
      - Φ * (q ^ (2 * l) * (q ^ (3 * k) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 3 * (288 * sN ^ 3))) ≤
    ∫ U, (-(Xi q (et q n ε U) (k+1) r) * X + 1 / 4 * ((q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r) ^ 2
        - Φ * (q ^ (2 * l) * |(q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r| ^ 3)) ∂(Measure.pi fun _ : Fin n => m1) := by
  have hq5 : (5:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  set d : ℝ → ℝ := fun u => (q:ℝ) ^ r * Real.sin (2 * Real.pi * (((q ^ (k - r) : ℕ) : ℝ) * u))
      - (q:ℝ)⁻¹ * Real.sin (2 * Real.pi * (((q ^ (k + 1) : ℕ) : ℝ) * u)) with hd
  have cd : Continuous d := by fun_prop
  have hqr : (1:ℝ) ≤ q ^ r := one_le_pow₀ (by linarith)
  have bd : ∀ y, |d y| ≤ 2 * q ^ r := by
    intro y
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q ^ r), abs_of_nonneg (by positivity : (0:ℝ) ≤ (q:ℝ)⁻¹)]
    have h1 := Real.abs_sin_le_one (2 * Real.pi * (((q ^ (k - r) : ℕ) : ℝ) * y))
    have h2 := Real.abs_sin_le_one (2 * Real.pi * (((q ^ (k + 1) : ℕ) : ℝ) * y))
    have h3 : (q:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ q ^ r)
    have h5 : (q:ℝ)⁻¹ * |Real.sin (2 * Real.pi * (((q ^ (k + 1) : ℕ) : ℝ) * y))| ≤ 1 * 1 :=
      mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
    linarith
  have md : ∫ y in (0:ℝ)..1, d y = 0 := by
    simp only [hd]
    rw [intervalIntegral.integral_sub (II (by fun_prop)) (II (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_sinK, int_sinK]; simp
  have vd := int_d_sq (q ^ (k - r)) (q ^ (k+1)) (by positivity) (Nat.pow_lt_pow_right (by omega) (by omega)) ((q:ℝ) ^ r) (q:ℝ)⁻¹
  have hc : 1 / (2 * (q:ℝ) ^ r * sN) * (2 * q ^ r) = 1 / sN := by field_simp
  have hsN1 : 1 ≤ sN := by
    have : (1:ℝ) ≤ sN ^ 2 := by rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  obtain ⟨m1', m2', m3'⟩ := mom (n := n) (c := 1 / (2 * (q:ℝ) ^ r * sN)) cd bd md vd (by positivity)
    (by rw [hc]; rw [div_le_one hs]; exact hsN1)
    (by
      rw [hc, div_pow, hN, one_pow, mul_one_div, div_le_one (by positivity)]
      push_cast; linarith)
  set t := ε / ((n + 1 : ℕ) : ℝ) with ht
  have ht0 : 0 ≤ t := by positivity
  have hpk : (q:ℝ) ^ (k - r) * q ^ r = q ^ k := by rw [← pow_add]; congr 1; omega
  have e : ∀ U : Fin n → ℝ, -(Xi q (et q n ε U) (k+1) r) * X + 1 / 4 * ((q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r) ^ 2
        - Φ * (q ^ (2 * l) * |(q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r| ^ 3)
      = (-(t * X)) * (∑ j, d (U j)) + (1 / 4 * ((q:ℝ) ^ (k - r) * t) ^ 2) * (∑ j, d (U j)) ^ 2
        - (Φ * (q ^ (2 * l) * ((q:ℝ) ^ (k - r) * t) ^ 3)) * |∑ j, d (U j)| ^ 3 := by
    intro U
    rw [Xi_eq q n k r, ← mul_assoc ((q:ℝ) ^ (k - r)), abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q:ℝ) ^ (k - r) * t)]
    ring
  simp_rw [e]
  have i1 := intb (n := n) (f := fun U => ∑ j, d (U j)) (by fun_prop) _ (sumb bd)
  have i2 := intb (n := n) (f := fun U => (∑ j, d (U j)) ^ 2) (by fun_prop) ((n * (2 * q ^ r)) ^ 2) (fun U => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (sumb bd U) 2)
  have i3 := intb (n := n) (f := fun U => |∑ j, d (U j)| ^ 3) (by fun_prop) ((n * (2 * q ^ r)) ^ 3) (fun U => by
    rw [abs_pow, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (sumb bd U) 3)
  have i12 : Integrable (fun U : Fin n → ℝ => (-(t * X)) * (∑ j, d (U j))
      + (1 / 4 * ((q:ℝ) ^ (k - r) * t) ^ 2) * (∑ j, d (U j)) ^ 2) (Measure.pi fun _ : Fin n => m1) :=
    (i1.const_mul _).add (i2.const_mul _)
  refine ⟨i12.sub (i3.const_mul _), ?_⟩
  rw [integral_sub i12 (i3.const_mul _),
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, m1']
  have k1 : 1 / 4 * (q:ℝ) ^ (2 * k) * t ^ 2 * (n / 2) ≤ (1 / 4 * ((q:ℝ) ^ (k - r) * t) ^ 2) * ∫ U, (∑ j, d (U j)) ^ 2 ∂(Measure.pi fun _ : Fin n => m1) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left m2' (by positivity))
    rw [show 2 * k = k * 2 by ring, pow_mul, ← hpk]; ring
  have k2 : (Φ * (q ^ (2 * l) * ((q:ℝ) ^ (k - r) * t) ^ 3)) * ∫ U, |∑ j, d (U j)| ^ 3 ∂(Measure.pi fun _ : Fin n => m1)
      ≤ Φ * (q ^ (2 * l) * (q ^ (3 * k) * t ^ 3 * (288 * sN ^ 3))) := by
    refine le_trans (mul_le_mul_of_nonneg_left m3' (by positivity)) (le_of_eq ?_)
    rw [show 3 * k = k * 3 by ring, pow_mul (q:ℝ) k 3, ← hpk]; field_simp; ring
  linarith


/-! ### assembling -/

lemma YY_cont2 (q n : ℕ) {γ : ℝ → ℝ} (cγ : Continuous γ) (ε : ℝ) (t : ℕ) :
    Continuous (fun p : ℝ × (Fin n → ℝ) =>
      YY q γ (fun t => et q n ε p.2 t - (q:ℝ)⁻¹ * et q n ε p.2 (t+1)) t p.1) := by
  induction t with
  | zero => exact continuous_fst
  | succ t ih =>
    have h1 : ∀ s, Continuous (fun p : ℝ × (Fin n → ℝ) => et q n ε p.2 s) := by
      intro s; unfold et; fun_prop
    have h2 := h1 t
    have h3 := h1 (t+1)
    simp only [YY]
    fun_prop

lemma fub (q n : ℕ) {γ : ℝ → ℝ} (cγ : Continuous γ) (ε : ℝ) (t : ℕ) {φ : ℝ → ℝ} {Φ : ℝ}
    (cφ : Continuous φ) (bφ : ∀ y, |φ y| ≤ Φ) :
    Integrable (fun U : Fin n → ℝ => ∫ y in (0:ℝ)..1,
      φ (YY q γ (fun t => et q n ε U t - (q:ℝ)⁻¹ * et q n ε U (t+1)) t y)) (Measure.pi fun _ : Fin n => m1) ∧
    ∫ z : Fin (n+1) → ℝ, φ (orb q n γ ε t z 0) ∂(Measure.pi fun _ => m1)
      = ∫ U : Fin n → ℝ, (∫ y in (0:ℝ)..1,
      φ (YY q γ (fun t => et q n ε U t - (q:ℝ)⁻¹ * et q n ε U (t+1)) t y)) ∂(Measure.pi fun _ : Fin n => m1) := by
  have hY := YY_cont2 q n cγ ε t
  have hI : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      φ (YY q γ (fun t => et q n ε p.2 t - (q:ℝ)⁻¹ * et q n ε p.2 (t+1)) t p.1))
      (m1.prod (Measure.pi fun _ : Fin n => m1)) :=
    Integrable.of_bound (cφ.comp hY).aestronglyMeasurable Φ (ae_of_all _ fun p => bφ _)
  have h1 := hI.integral_prod_right
  simp only [int_m1] at h1
  refine ⟨h1, ?_⟩
  have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => m1) 0).integral_comp'
    (fun p : ℝ × (Fin n → ℝ) =>
      φ (YY q γ (fun t => et q n ε p.2 t - (q:ℝ)⁻¹ * et q n ε p.2 (t+1)) t p.1))
  rw [integral_prod_symm _ hI] at h2
  simp only [int_m1] at h2
  rw [← h2]
  rfl

set_option maxHeartbeats 1000000 in
lemma core (q n l : ℕ) (hq : 5 ≤ q) (hl : 1 ≤ l) {α : ℝ} (hα : 0 < α) (sN : ℝ) (hs : 0 < sN)
    (hN : sN ^ 2 = ((n + 1 : ℕ) : ℝ)) :
    ∃ (γ g1 g2 g3 : ℝ → ℝ) (pγ : Function.Periodic γ 1),
      (∀ y, HasDerivAt γ (g1 y) y) ∧ (∀ y, HasDerivAt g1 (g2 y) y) ∧ (∀ y, HasDerivAt g2 (g3 y) y) ∧
      Continuous g3 ∧ (∀ y, |g1 y| ≤ 16 * α) ∧ (∀ y, |g2 y| ≤ 16 * α) ∧ (∀ y, |g3 y| ≤ 16 * α) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        (4 * l + 1) * (α / (q ^ (4 * l + 1)) ^ 2) * (1 / 4 * q ^ (8 * l) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 2 * (n / 2)
          - 16 * (q ^ (2 * l) * (q ^ (12 * l) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 3 * (288 * sN ^ 3))))
          - 2 * (16 * ((4 * l + 1) * (2 * (4 * l + 1) * (α / (q ^ (4 * l + 1)) ^ 2 * 16) ^ 2)))
        ≤ 16 * tvNorm (((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ ε).map^[4 * l + 1])).map (fun x => x 0))
            (((sys q n γ pγ ε).selfConsistent^[4 * l + 1] volume).map (fun x => x 0)) := by
  have hq5 : (5:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : 1 ≤ q := by omega
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  set a : ℝ := Real.sqrt (1 / l) with ha
  have ha2 : a ^ 2 = 1 / l := Real.sq_sqrt (by positivity)
  have hla : (l:ℝ) * a ^ 2 = 1 := by rw [ha2]; field_simp
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : |a| ≤ 1 := by
    rw [abs_of_nonneg ha0]
    have : a ^ 2 ≤ 1 := by rw [ha2, div_le_one hl0]; exact hl1
    nlinarith
  have hexp : (1 + a ^ 2) ^ l ≤ 3 := by
    calc (1 + a ^ 2) ^ l ≤ (Real.exp (a ^ 2)) ^ l := by
          refine pow_le_pow_left₀ (by positivity) ?_ l
          have := Real.add_one_le_exp (a ^ 2); linarith
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, hla]
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  set k := 4 * l with hk
  have bG : ∀ y, |rv q a l y| ≤ 2 := by
    intro y
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have := ruv_sq q a l y
    nlinarith [sq_nonneg (ru q a l y)]
  have bφ : ∀ y, |rv q a (l + k) y| ≤ 16 := by
    intro y
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have h1 := ruv_sq q a (l + k) y
    have h2 : (1 + a ^ 2) ^ (l + k) ≤ 243 := by
      rw [show l + k = l * 5 by omega, pow_mul]
      calc _ ≤ (3:ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hexp 5
        _ = 243 := by norm_num
    nlinarith [sq_nonneg (ru q a (l + k) y)]
  have cG := (ruv_cont q a l).2
  have cφ := (ruv_cont q a (l + k)).2
  have pG := (ruv_per q a l).2
  have pφ := (ruv_per q a (l + k)).2
  obtain ⟨J1, dJ1, pJ1, mJ1, bJ1⟩ := exists_anti cG pG (ruv_mean q a (by omega) l).2 bG
  have cJ1 : Continuous J1 := continuous_iff_continuousAt.2 fun y => (dJ1 y).continuousAt
  obtain ⟨J, dJ, pJ, mJ, bJ⟩ := exists_anti cJ1 pJ1 mJ1 bJ1
  have cJ : Continuous J := continuous_iff_continuousAt.2 fun y => (dJ y).continuousAt
  obtain ⟨J0, dJ0, pJ0, mJ0, bJ0⟩ := exists_anti cJ pJ mJ bJ
  set M : ℝ := (q:ℝ) ^ (k + 1) with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith)
  have hM0 : 0 < M := by linarith
  set B : ℝ := α / M ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hBM : B * M ^ 2 = α := by rw [hB]; field_simp
  have hBα : B ≤ α := by rw [← hBM]; nlinarith [one_le_pow₀ hM1 (n := 2)]
  have hBMα : B * M ≤ α := by rw [← hBM]; nlinarith
  have sc : ∀ (F F' : ℝ → ℝ), (∀ y, HasDerivAt F (F' y) y) → ∀ c y : ℝ,
      HasDerivAt (fun y => c * F (M * y)) (c * M * F' (M * y)) y := by
    intro F F' hF c y
    have h := ((hF (M * y)).comp y ((hasDerivAt_id y).const_mul M)).const_mul c
    exact h.congr_deriv (by ring)
  set γ : ℝ → ℝ := fun y => (-(B / M)) * J0 (M * y) with hγ
  have pγ : Function.Periodic γ 1 := by
    have := per_scale pJ0 (q ^ (k+1))
    intro y
    have h : J0 (M * (y + 1)) = J0 (M * y) := by simpa [hM] using this y
    show -(B / M) * J0 (M * (y + 1)) = -(B / M) * J0 (M * y)
    rw [h]
  have dγ : ∀ y, HasDerivAt γ (-(B * J (M * y))) y := fun y =>
    (sc J0 J dJ0 (-(B / M)) y).congr_deriv (by field_simp)
  have d2 : ∀ y, HasDerivAt (fun y => -(B * J (M * y))) (-(B * M * J1 (M * y))) y := fun y => by
    have := sc J J1 dJ (-B) y
    have e : (fun y => -(B * J (M * y))) = fun y => -B * J (M * y) := by ext; ring
    rw [e]; exact this.congr_deriv (by ring)
  have d3 : ∀ y, HasDerivAt (fun y => -(B * M * J1 (M * y))) (-(α * rv q a l (M * y))) y := fun y => by
    have := sc J1 _ dJ1 (-(B * M)) y
    have e : (fun y => -(B * M * J1 (M * y))) = fun y => -(B * M) * J1 (M * y) := by ext; ring
    rw [e]; exact this.congr_deriv (by rw [← hBM]; ring)
  have cγ : Continuous γ := continuous_iff_continuousAt.2 fun y => (dγ y).continuousAt
  have bJ' : ∀ y, |J y| ≤ 16 := fun y => (bJ y).trans (by norm_num)
  refine ⟨γ, _, _, _, pγ, dγ, d2, d3, by fun_prop, fun y => ?_, fun y => ?_, fun y => ?_, fun ε hε => ?_⟩
  · rw [abs_neg, abs_mul, abs_of_pos hB0]
    have := bJ' (M * y); nlinarith [abs_nonneg (J (M * y))]
  · rw [abs_neg, abs_mul, abs_of_pos (by positivity)]
    have := bJ1 (M * y); nlinarith [abs_nonneg (J1 (M * y))]
  · rw [abs_neg, abs_mul, abs_of_pos hα]
    have := bG (M * y); nlinarith [abs_nonneg (rv q a l (M * y))]
  -- main estimate
  have hT := traj q k hq1 (B := B) (C := 16) hB0.le (by norm_num) cJ pJ bJ'
    (fun x y => (lip_of_deriv dJ bJ1 x y).trans (by nlinarith [abs_nonneg (x - y)])) dγ pγ
    (fun x => by
      simp only [hγ]
      rw [abs_mul, abs_neg, abs_of_pos (by positivity), ← hM,
        show M * (B / M * |J0 (M * x)|) = B * |J0 (M * x)| by field_simp]
      exact mul_le_mul_of_nonneg_left ((bJ0 _).trans (by norm_num)) hB0.le)
  obtain ⟨X, hX⟩ := C2' q hq (B := B) hB0.le ha1 l k hla dJ dJ1 bφ
  set δ : ℝ := 16 * (((k + 1 : ℕ) : ℝ) * (2 * (k + 1) * (B * 16) ^ 2)) with hδ
  set g : ℝ → (Fin n → ℝ) → ℝ := fun ε U => ∫ y in (0:ℝ)..1,
      rv q a (l + k) (YY q γ (fun t => et q n ε U t - (q:ℝ)⁻¹ * et q n ε U (t+1)) (k+1) y) with hg
  have hT' : ∀ ε U, |g ε U - ∫ y in (0:ℝ)..1, rv q a (l + k) y * (1 + zz q k B J (et q n ε U) (k+1) y)| ≤ δ :=
    fun ε U => hT (et q n ε U) (k+1) le_rfl _ 16 cφ pφ bφ
  have et0 : ∀ U, et q n 0 U = fun _ => 0 := by intro U; ext t; simp [et]
  have g0 : ∀ U, g 0 U = g 0 (fun _ => 0) := by intro U; simp only [hg, et0]
  have hlow : ∀ U, (∑ r ∈ Finset.range (k+1), B * (-(Xi q (et q n ε U) (k+1) r) * X r
        + 1 / 4 * ((q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r) ^ 2
        - 16 * (q ^ (2 * l) * |(q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r| ^ 3))) - 2 * δ
      ≤ g ε U - g 0 (fun _ => 0) := by
    intro U
    have h1 := (abs_le.1 (hT' ε U)).1
    have h2 := (abs_le.1 (hT' 0 (fun _ => 0))).2
    rw [et0] at h2
    have h3 := hX (et q n ε U)
    linarith
  obtain ⟨iε, fε⟩ := fub q n cγ ε (k+1) cφ bφ
  obtain ⟨i0, f0⟩ := fub q n cγ 0 (k+1) cφ bφ
  have hone := fun r (hr : r ∈ Finset.range (k+1)) => one_r q n k l r hq
    (by have := Finset.mem_range.1 hr; omega) hε (by norm_num : (0:ℝ) ≤ 16) (X r) sN hs hN
  have iS : Integrable (fun U => ∑ r ∈ Finset.range (k+1), B * (-(Xi q (et q n ε U) (k+1) r) * X r
        + 1 / 4 * ((q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r) ^ 2
        - 16 * (q ^ (2 * l) * |(q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r| ^ 3))) (Measure.pi fun _ : Fin n => m1) :=
    integrable_finsetSum _ (fun r hr => (hone r hr).1.const_mul B)
  have hint := integral_mono (iS.sub (integrable_const (2 * δ))) (iε.sub (integrable_const (g 0 (fun _ => 0)))) hlow
  have e1 : ∫ U, (g ε U - g 0 (fun _ => 0)) ∂(Measure.pi fun _ : Fin n => m1)
      = (∫ U, g ε U ∂(Measure.pi fun _ : Fin n => m1)) - ∫ U, g 0 U ∂(Measure.pi fun _ : Fin n => m1) := by
    rw [integral_sub iε (integrable_const _)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun U => (g0 U).symm)
  have e2 : ((k + 1 : ℕ) : ℝ) * (B * (1 / 4 * q ^ (2 * k) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 2 * (n / 2)
      - 16 * (q ^ (2 * l) * (q ^ (3 * k) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 3 * (288 * sN ^ 3))))) - 2 * δ
      ≤ ∫ U, ((∑ r ∈ Finset.range (k+1), B * (-(Xi q (et q n ε U) (k+1) r) * X r
        + 1 / 4 * ((q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r) ^ 2
        - 16 * (q ^ (2 * l) * |(q:ℝ) ^ (k - r) * Xi q (et q n ε U) (k+1) r| ^ 3))) - 2 * δ) ∂(Measure.pi fun _ : Fin n => m1) := by
    rw [integral_sub iS (integrable_const _), integral_finsetSum _ (fun r hr => (hone r hr).1.const_mul B)]
    simp only [integral_const, probReal_univ, one_smul]
    refine sub_le_sub_right ?_ _
    rw [show ((k + 1 : ℕ) : ℝ) * (B * (1 / 4 * q ^ (2 * k) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 2 * (n / 2)
      - 16 * (q ^ (2 * l) * (q ^ (3 * k) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 3 * (288 * sN ^ 3)))))
      = ∑ _r ∈ Finset.range (k+1), (B * (1 / 4 * q ^ (2 * k) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 2 * (n / 2)
      - 16 * (q ^ (2 * l) * (q ^ (3 * k) * (ε / ((n + 1 : ℕ) : ℝ)) ^ 3 * (288 * sN ^ 3))))) by simp]
    refine Finset.sum_le_sum (fun r hr => ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hone r hr).2 hB0.le
  have hmain := e2.trans (hint.trans (le_of_eq e1))
  have hmε := (sys_meas q n cγ pγ ε).iterate (k+1)
  have hm0 := (sys_meas q n cγ pγ 0).iterate (k+1)
  have hev : Measurable (fun z : Fin (n+1) → UnitAddCircle => z 0) := measurable_pi_apply 0
  have p0 : IsProbabilityMeasure (volume : Measure (Fin (n+1) → UnitAddCircle)) := by
    rw [← (pr_mp (n+1)).map_eq]
    exact Measure.isProbabilityMeasure_map (pr_mp (n+1)).measurable.aemeasurable
  have p1 : IsProbabilityMeasure ((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ ε).map^[k+1])) :=
    Measure.isProbabilityMeasure_map hmε.aemeasurable
  have p2 : IsProbabilityMeasure ((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ 0).map^[k+1])) :=
    Measure.isProbabilityMeasure_map hm0.aemeasurable
  have p3 := Measure.isProbabilityMeasure_map (μ := ((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ ε).map^[k+1]))) hev.aemeasurable
  have p4 := Measure.isProbabilityMeasure_map (μ := ((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ 0).map^[k+1]))) hev.aemeasurable
  rw [sc_iter q n (by omega) cγ pγ ε (k+1)]
  have htv := tv_ge (μ := ((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ ε).map^[k+1])).map (fun x => x 0))
    (ν := ((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ 0).map^[k+1])).map (fun x => x 0))
    (ψ := fun x => rv q a (l + k) (rep x) / 16) ((cφ.measurable.comp rep_meas).div_const 16)
    (fun x => by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16), div_le_one (by norm_num)]; exact bφ _)
  rw [integral_div, integral_div, sys_int q n cγ pγ ε (k+1) cφ pφ, sys_int q n cγ pγ 0 (k+1) cφ pφ, fε, f0] at htv
  have h5 := le_trans (le_abs_self _) htv
  have h6 : (∫ U, g ε U ∂(Measure.pi fun _ : Fin n => m1)) - ∫ U, g 0 U ∂(Measure.pi fun _ : Fin n => m1)
      ≤ 16 * tvNorm (((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ ε).map^[k+1])).map (fun x => x 0))
        (((volume : Measure (Fin (n+1) → UnitAddCircle)).map ((sys q n γ pγ 0).map^[k+1])).map (fun x => x 0)) := by
    simp only [hg]; linarith
  refine le_trans (le_of_eq ?_) (hmain.trans h6)
  have hk' : (k:ℝ) = 4 * l := by rw [hk]; push_cast; ring
  rw [hδ, show 8 * l = 2 * k by omega, show 12 * l = 3 * k by omega]
  push_cast
  rw [hk']
  ring

end C2

set_option maxHeartbeats 2000000 in
open MeasureTheory C2 OMA.S_arxiv_2209_13571_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571_c2.main := by
  intro κ K E hK hE hκE
  obtain ⟨q0, hq0⟩ := exists_nat_gt (2 * κ)
  set q : ℕ := max q0 5 with hqd
  have hq : 5 ≤ q := le_max_right _ _
  have hqκ : 2 * κ < q := lt_of_lt_of_le hq0 (by exact_mod_cast le_max_left _ _)
  have hq5 : (5:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith
  set α : ℝ := min (1 / 32) (K / (16 * q)) with hα
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have hα1 : 16 * α ≤ 1 / 2 := by have := min_le_left (1 / 32 : ℝ) (K / (16 * q)); rw [← hα] at this; linarith
  have hα2 : q * (16 * α) ≤ K := by
    have := min_le_right (1 / 32 : ℝ) (K / (16 * q)); rw [← hα, le_div_iff₀ (by positivity)] at this; linarith
  set ε : ℝ := E / (343 * (1 + (q:ℝ) ^ 2)) with hε
  have hε0 : 0 < ε := by positivity
  have hεE : 343 * ε * (1 + (q:ℝ) ^ 2) ≤ E := by rw [hε]; exact le_of_eq (by field_simp)
  have hlog : 0 < Real.log q := Real.log_pos (by linarith)
  set D : ℝ := 4608 * ε ^ 3 + 65536 * α * q ^ 16 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨l0, hl0⟩ := exists_nat_gt (32 * D / ε ^ 2)
  refine ⟨α * ε ^ 2 / (16 * 32 * 14 * q ^ 2 * Real.log q), by positivity, (q ^ 14) ^ (l0 + 1), fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hb : 1 < q ^ 14 := Nat.one_lt_pow (by norm_num) (by omega)
  set l := Nat.log (q ^ 14) (n + 1) with hl
  have hl1 : l0 + 1 ≤ l := Nat.le_log_of_pow_le hb hN
  have hlow : (q ^ 14) ^ l ≤ n + 1 := Nat.pow_log_le_self _ (by omega)
  have hup : n + 1 < (q ^ 14) ^ (l + 1) := Nat.lt_pow_succ_log_self hb _
  have hup' : ((n + 1 : ℕ) : ℝ) ≤ ((q:ℝ) ^ l) ^ 14 * q ^ 14 := by
    have : ((n + 1 : ℕ) : ℝ) ≤ (((q ^ 14) ^ (l + 1) : ℕ) : ℝ) := by exact_mod_cast hup.le
    refine this.trans (le_of_eq ?_); push_cast; ring
  have hlow' : ((q:ℝ) ^ l) ^ 14 ≤ ((n + 1 : ℕ) : ℝ) := by
    have : (((q ^ 14) ^ l : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hlow
    refine le_trans (le_of_eq ?_) this; push_cast; ring
  set R : ℝ := ((n + 1 : ℕ) : ℝ) with hR
  have hR0 : 0 < R := by positivity
  set sN := Real.sqrt R with hsN
  have hs0 : 0 < sN := Real.sqrt_pos.2 hR0
  have hs2 : sN ^ 2 = R := Real.sq_sqrt hR0.le
  obtain ⟨γ, g1, g2, g3, pγ, h1, h2, h3, c3, b1, b2, b3, hmain⟩ := core q n l hq (by omega) hα0 sN hs0 hs2
  refine ⟨sys q n γ pγ ε, assum q n hq hqκ hK.le hε0.le hεE pγ h1 h2 h3 c3
    (fun y => (b1 y).trans hα1) (fun y => (mul_le_mul_of_nonneg_left (b2 y) hqp.le).trans hα2)
    (fun y => (mul_le_mul_of_nonneg_left (b3 y) hqp.le).trans hα2), 0, 4 * l + 1, ?_⟩
  have hm := hmain ε hε0.le
  refine le_of_mul_le_mul_left (le_trans ?_ hm) (by norm_num : (0:ℝ) < 16)
  clear hm hmain
  set P : ℝ := (q:ℝ) ^ l with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
  have hP0 : 0 < P := by linarith
  have hlP : (l:ℝ) + 1 ≤ P := by
    have h : l + 1 ≤ q ^ l := Nat.lt_pow_self (by omega)
    rw [hP]; exact_mod_cast h
  have hDP : D ≤ ε ^ 2 / 32 * P := by
    have h4 : (l0:ℝ) ≤ P := by
      have : ((l0 + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast hl1
      push_cast at this; linarith
    have h5 := hl0.le.trans h4
    rw [div_le_iff₀ (by positivity)] at h5
    linarith
  have e1 : (q:ℝ) ^ (4 * l + 1) = P ^ 4 * q := by rw [hP]; ring
  have e2 : (q:ℝ) ^ (8 * l) = P ^ 8 := by rw [hP]; ring
  have e3 : (q:ℝ) ^ (2 * l) = P ^ 2 := by rw [hP]; ring
  have e4 : (q:ℝ) ^ (12 * l) = P ^ 12 := by rw [hP]; ring
  rw [e1, e2, e3, e4]
  have hsP : P ^ 7 ≤ sN := by
    apply le_of_sq_le_sq _ hs0.le
    rw [hs2]; refine le_trans (le_of_eq (by ring)) hlow'
  set T : ℝ := 4 * (l:ℝ) + 1 with hT
  have hT0 : 0 < T := by positivity
  have hTP : T ≤ 4 * P := by rw [hT]; linarith
  -- log bound
  have hlogN : Real.log R ≤ 14 * Real.log q * T := by
    have h6 := Real.log_le_log hR0 hup'
    rw [show P ^ 14 * (q:ℝ) ^ 14 = (q:ℝ) ^ (14 * (l + 1)) by rw [hP]; ring, Real.log_pow] at h6
    refine h6.trans ?_
    push_cast
    rw [hT]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hLHS : 16 * (α * ε ^ 2 / (16 * 32 * 14 * q ^ 2 * Real.log q) * Real.log R / R)
      ≤ T * α / (q ^ 2 * R) * (ε ^ 2 / 32) := by
    have : 16 * (α * ε ^ 2 / (16 * 32 * 14 * q ^ 2 * Real.log q) * Real.log R / R)
      = (α * ε ^ 2 / (32 * 14 * q ^ 2 * Real.log q * R)) * Real.log R := by field_simp
    rw [this]
    refine (mul_le_mul_of_nonneg_left hlogN (by positivity)).trans (le_of_eq ?_)
    field_simp
  refine hLHS.trans ?_
  -- first term
  have hn : R / 2 ≤ n := by
    have h7 : (1:ℝ) ≤ n := by
      have : 2 ≤ n + 1 := by
        refine le_trans ?_ hlow
        have h8 : q ^ 14 ≤ (q ^ 14) ^ l := Nat.le_self_pow (by omega) _
        omega
      exact_mod_cast (by omega : 1 ≤ n)
    rw [hR]; push_cast; linarith
  have t1 : P ^ 8 * (ε / R) ^ 2 * (R / 2) / 8 ≤ 1 / 4 * P ^ 8 * (ε / R) ^ 2 * (n / 2) := by
    have h10 : 0 ≤ P ^ 8 * (ε / R) ^ 2 := by positivity
    have h11 := mul_le_mul_of_nonneg_left hn h10
    linarith only [h11]
  have t2 : P ^ 2 * (P ^ 12 * (ε / R) ^ 3 * (288 * sN ^ 3)) ≤ P ^ 8 / R * (288 * ε ^ 3 / P) := by
    have h9 : (ε / R) ^ 3 * (288 * sN ^ 3) = 288 * ε ^ 3 / (R * sN) := by
      rw [← hs2]; field_simp
    calc _ = P ^ 14 * ((ε / R) ^ 3 * (288 * sN ^ 3)) := by ring
      _ = P ^ 14 * (288 * ε ^ 3) / (R * sN) := by rw [h9]; ring
      _ ≤ P ^ 14 * (288 * ε ^ 3) / (R * P ^ 7) := by gcongr
      _ = P ^ 8 / R * (288 * ε ^ 3 / P) := by field_simp
  have t3 : (α / (P ^ 4 * q) ^ 2 * 16) ^ 2 ≤ 256 * α ^ 2 * q ^ 10 / (P ^ 2 * R) := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ (α / (P ^ 4 * q) ^ 2 * 16) ^ 2 * (P ^ 2 * (P ^ 14 * q ^ 14)) := by gcongr
      _ = 256 * α ^ 2 * q ^ 10 := by field_simp; norm_num
  have hc0 : 0 ≤ T * (α / (P ^ 4 * q) ^ 2) := by positivity
  have s1 : T * (α / (P ^ 4 * q) ^ 2) * (P ^ 8 * (ε / R) ^ 2 * (R / 2) / 8 - 16 * (P ^ 8 / R * (288 * ε ^ 3 / P)))
      ≤ T * (α / (P ^ 4 * q) ^ 2) * (1 / 4 * P ^ 8 * (ε / R) ^ 2 * (n / 2)
        - 16 * (P ^ 2 * (P ^ 12 * (ε / R) ^ 3 * (288 * sN ^ 3)))) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  have s2 : T * (α / (P ^ 4 * q) ^ 2) * (P ^ 8 * (ε / R) ^ 2 * (R / 2) / 8 - 16 * (P ^ 8 / R * (288 * ε ^ 3 / P)))
      = T * α / (q ^ 2 * R) * (ε ^ 2 / 16 - 4608 * ε ^ 3 / P) := by field_simp; ring
  have s3 : 2 * (16 * (T * (2 * T * (α / (P ^ 4 * q) ^ 2 * 16) ^ 2)))
      ≤ T * α / (q ^ 2 * R) * (65536 * α * q ^ 16 / P) := by
    calc _ = 64 * T * T * (α / (P ^ 4 * q) ^ 2 * 16) ^ 2 := by ring
      _ ≤ 64 * T * (4 * P) * (256 * α ^ 2 * q ^ 10 / (P ^ 2 * R)) := by gcongr
      _ = T * α / (q ^ 2 * R) * (65536 * α * q ^ 12 / P) := by field_simp; ring
      _ ≤ _ := by
        have : (q:ℝ) ^ 12 ≤ q ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
        gcongr
  have s4 : D / P ≤ ε ^ 2 / 32 := by rw [div_le_iff₀ hP0]; exact hDP
  have s5 : ε ^ 2 / 32 ≤ (ε ^ 2 / 16 - 4608 * ε ^ 3 / P) - 65536 * α * q ^ 16 / P := by
    have : D / P = 4608 * ε ^ 3 / P + 65536 * α * q ^ 16 / P := by rw [hD]; ring
    linarith
  have s6 := mul_le_mul_of_nonneg_left s5 (by positivity : 0 ≤ T * α / (q ^ 2 * R))
  rw [mul_sub] at s6
  linarith


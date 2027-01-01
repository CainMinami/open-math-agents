import OMAStatements.S_mo_281083_c2
import Mathlib

/-!
The strategy: integrate by parts in `y` on `(a, b)` for each `x`, exchange the integrals there, and study the
boundary terms as `a` tends to `0` and `b` to `1`.
-/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate Real ENNReal

namespace W281083

section Part1

noncomputable def E (y : ℝ) : ℂ := Complex.exp ((2 * π * y : ℝ) * Complex.I)

noncomputable def trm (g : ℝ → ℂ) (x y : ℝ) (n : ℕ) : ℂ :=
  g ((n + 1) * x) * Complex.exp ((2 * π * (n + 1) * y : ℝ) * Complex.I)

noncomputable def S (g : ℝ → ℂ) (x y : ℝ) : ℂ := ∑' n, trm g x y n

noncomputable def F (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), g t * Complex.exp ((2 * π * t * u : ℝ) * Complex.I)

structure Good (C : ℝ) (g g1 g2 : ℝ → ℂ) : Prop where
  d1 : ∀ t > 0, HasDerivAt g (g1 t) t
  d2 : ∀ t > 0, HasDerivAt g1 (g2 t) t
  b0 : ∀ t > 0, ‖g t‖ ≤ C / (1 + t) ^ 2
  b1 : ∀ t > 0, ‖g1 t‖ ≤ C / (1 + t) ^ 2
  b2 : ∀ t > 0, ‖g2 t‖ ≤ C / (1 + t) ^ 2
  bl : ∀ t > 0, ‖g t‖ ≤ C * t

lemma norm_E (y : ℝ) : ‖E y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma exp_eq_pow (n : ℕ) (y : ℝ) :
    Complex.exp ((2 * π * (n + 1) * y : ℝ) * Complex.I) = E y ^ (n + 1) := by
  rw [E, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma norm_trm (g : ℝ → ℂ) (x y : ℝ) (n : ℕ) : ‖trm g x y n‖ = ‖g ((n + 1) * x)‖ := by
  rw [trm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma E_gap (y : ℝ) (hy : |y| ≤ 1 / 2) : 4 * |y| ≤ ‖1 - E y‖ := by
  have h1 : ‖1 - E y‖ = ‖2 * Real.sin (π * y)‖ := by
    rw [norm_sub_rev, E, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one]
    congr 3; ring
  rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have h2 : 2 / π * (π * |y|) ≤ Real.sin (π * |y|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have h3 : |Real.sin (π * y)| = Real.sin (π * |y|) := by
    have h4 : 0 ≤ Real.sin (π * |y|) := le_trans (by positivity) h2
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at h4 ⊢; exact abs_of_nonneg h4
    · rw [h] at h4 ⊢; rw [mul_neg, Real.sin_neg] at h4 ⊢
      exact abs_of_nonpos (by linarith)
  have h5 : 2 / π * (π * |y|) = 2 * |y| := by field_simp
  rw [h3]; linarith

lemma E_add_one (y : ℝ) : E (y + 1) = E y := by
  have : ((2 * π * (y + 1) : ℝ) : ℂ) * Complex.I
      = (2 * π * y : ℝ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
  rw [E, this, Complex.exp_periodic]; rfl

lemma S_add_one (g : ℝ → ℂ) (x y : ℝ) : S g x (y + 1) = S g x y := by
  unfold S trm; simp only [exp_eq_pow, E_add_one]

/-- Telescoping bound. -/
lemma tele_term (x : ℝ) (hx : 0 < x) (n : ℕ) :
    x / (1 + (n + 1) * x) ^ 2 ≤ 1 / (1 + n * x) - 1 / (1 + ((n + 1 : ℕ) : ℝ) * x) := by
  have h1 : 0 < 1 + n * x := by positivity
  have h2 : 0 < 1 + ((n : ℝ) + 1) * x := by positivity
  push_cast
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hx h2, mul_pos (mul_pos hx hx) h2]

lemma tele_sum (x : ℝ) (hx : 0 < x) (N : ℕ) :
    ∑ n ∈ Finset.range N, x / (1 + (n + 1) * x) ^ 2 ≤ 1 := by
  refine (Finset.sum_le_sum fun n _ => tele_term x hx n).trans ?_
  rw [Finset.sum_range_sub' (fun n : ℕ => 1 / (1 + (n : ℝ) * x))]
  have : 0 ≤ 1 / (1 + (N : ℝ) * x) := by positivity
  simp only [Nat.cast_zero, zero_mul, add_zero, div_one]; linarith

lemma tele_sum0 (x : ℝ) (hx : 0 < x) (N : ℕ) :
    ∑ n ∈ Finset.range N, x / (1 + n * x) ^ 2 ≤ 1 + x := by
  cases N with
  | zero => simp; linarith
  | succ N =>
    rw [Finset.sum_range_succ']
    have := tele_sum x hx N
    push_cast; simp only [zero_mul, add_zero, one_pow, div_one]; linarith

lemma tele_summable (x : ℝ) (hx : 0 < x) :
    Summable (fun n : ℕ => x / (1 + (n + 1) * x) ^ 2) :=
  summable_of_sum_range_le (fun n => by positivity) (tele_sum x hx)

noncomputable def Z : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

lemma Z_summable : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
  simpa using this

lemma Z_nonneg : 0 ≤ Z := tsum_nonneg fun n => by positivity

variable {C : ℝ} {g g1 g2 : ℝ → ℂ}

lemma Good.C_nonneg (h : Good C g g1 g2) : 0 ≤ C := by
  have := (norm_nonneg _).trans (h.bl 1 one_pos); linarith

lemma decay_term (h : ∀ t > 0, ‖g t‖ ≤ C / (1 + t) ^ 2) (hC : 0 ≤ C) {x : ℝ} (hx : 0 < x)
    (n : ℕ) : ‖g ((n + 1) * x)‖ ≤ C / x ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
  refine (h _ (by positivity)).trans ?_
  rw [div_mul_div_comm, mul_one]
  apply div_le_div_of_nonneg_left hC (by positivity)
  have : 0 < ((n : ℝ) + 1) * x := by positivity
  rw [← mul_pow, mul_comm x]
  exact pow_le_pow_left₀ this.le (by linarith) 2

lemma trm_summable_norm (h : ∀ t > 0, ‖g t‖ ≤ C / (1 + t) ^ 2) (hC : 0 ≤ C) {x : ℝ}
    (hx : 0 < x) (y : ℝ) : Summable (fun n => ‖trm g x y n‖) := by
  simp only [norm_trm]
  exact (Z_summable.mul_left (C / x ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (decay_term h hC hx)

lemma S_decay (h : ∀ t > 0, ‖g t‖ ≤ C / (1 + t) ^ 2) (hC : 0 ≤ C) {x : ℝ}
    (hx : 0 < x) (y : ℝ) : ‖S g x y‖ ≤ C * Z / x ^ 2 := by
  have h1 := trm_summable_norm h hC hx y
  refine (norm_tsum_le_tsum_norm h1).trans ?_
  refine (h1.tsum_le_tsum (fun n => (norm_trm g x y n).le.trans (decay_term h hC hx n))
    (Z_summable.mul_left _)).trans ?_
  rw [tsum_mul_left]; apply le_of_eq; unfold Z; ring

/-- Second difference bound. -/
lemma second_diff (h : Good C g g1 g2) {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    ‖g (a + x + x) - 2 * g (a + x) + g a‖ ≤ C / (1 + a) ^ 2 * x * x := by
  have hC := h.C_nonneg
  have key : ∀ s ∈ Icc a (a + x), ‖g1 (s + x) - g1 s‖ ≤ C / (1 + a) ^ 2 * x := by
    intro s hs
    have := (convex_Icc s (s + x)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g1)
      (f' := g2) (C := C / (1 + a) ^ 2)
      (fun t ht => (h.d2 t (by linarith [ht.1, hs.1])).hasDerivWithinAt)
      (fun t ht => (h.b2 t (by linarith [ht.1, hs.1])).trans
        (div_le_div_of_nonneg_left hC (by positivity)
          (pow_le_pow_left₀ (by linarith) (by linarith [ht.1, hs.1]) 2)))
      (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
    simpa [abs_of_pos hx] using this
  have := (convex_Icc a (a + x)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => g (s + x) - g s) (f' := fun s => g1 (s + x) - g1 s)
    (C := C / (1 + a) ^ 2 * x)
    (fun s hs => (((h.d1 (s + x) (by linarith [hs.1])).comp_add_const s x).sub
      (h.d1 s (by linarith [hs.1]))).hasDerivWithinAt) key
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  simp only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hx] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

lemma S_gap (h : Good C g g1 g2) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖1 - E y‖ ^ 2 * ‖S g x y‖ ≤ 6 * C * x := by
  have hC := h.C_nonneg
  have hs : Summable (trm g x y) := (trm_summable_norm h.b0 hC hx y).of_norm
  set w := E y with hw
  have hwn : ‖w‖ = 1 := norm_E y
  have ht : ∀ n, trm g x y n = g ((n + 1) * x) * w ^ (n + 1) := fun n => by
    rw [trm, exp_eq_pow]
  set a : ℕ → ℂ := trm g x y with ha
  have hs1 : Summable (fun n => a (n + 1)) := (summable_nat_add_iff 1).2 hs
  have hs2 : Summable (fun n => a (n + 2)) := (summable_nat_add_iff 2).2 hs
  have e1 : S g x y = a 0 + ∑' n, a (n + 1) := hs.tsum_eq_zero_add
  have e2 : S g x y = a 0 + a 1 + ∑' n, a (n + 2) := by
    rw [e1, hs1.tsum_eq_zero_add]; ring
  have e3 : (1 - w) ^ 2 * S g x y = a 0 + a 1 - 2 * w * a 0
      + ∑' n, (a (n + 2) - 2 * w * a (n + 1) + w ^ 2 * a n) := by
    rw [Summable.tsum_add (hs2.sub (hs1.mul_left _)) (hs.mul_left _),
      Summable.tsum_sub hs2 (hs1.mul_left _), tsum_mul_left, tsum_mul_left]
    have e4 : ∑' n, a n = S g x y := rfl
    have e5 : ∑' n, a (n + 1) = S g x y - a 0 := by rw [e1]; ring
    have e6 : ∑' n, a (n + 2) = S g x y - a 0 - a 1 := by rw [e2]; ring
    rw [e4, e5, e6]; ring
  have bd : ∀ n : ℕ, ‖a (n + 2) - 2 * w * a (n + 1) + w ^ 2 * a n‖
      ≤ C * x * (x / (1 + (n + 1) * x) ^ 2) := by
    intro n
    have := second_diff h hx (a := (n + 1) * x) (by positivity)
    have e : a (n + 2) - 2 * w * a (n + 1) + w ^ 2 * a n
        = (g ((n + 1) * x + x + x) - 2 * g ((n + 1) * x + x) + g ((n + 1) * x))
          * w ^ (n + 3) := by
      simp only [ht]; push_cast
      rw [show ((n : ℝ) + 2 + 1) * x = (n + 1) * x + x + x by ring,
        show ((n : ℝ) + 1 + 1) * x = (n + 1) * x + x by ring]
      ring
    rw [e, norm_mul, norm_pow, hwn, one_pow, mul_one]
    refine this.trans (le_of_eq ?_); ring
  have hsb := (tele_summable x hx).mul_left (C * x)
  have b3 : ‖∑' n, (a (n + 2) - 2 * w * a (n + 1) + w ^ 2 * a n)‖ ≤ C * x := by
    refine (tsum_of_norm_bounded hsb.hasSum bd).trans ?_
    rw [tsum_mul_left]
    have : ∑' n : ℕ, x / (1 + (n + 1) * x) ^ 2 ≤ 1 :=
      Real.tsum_le_of_sum_range_le (fun n => by positivity) (tele_sum x hx)
    nlinarith [mul_nonneg hC hx.le]
  have b0 : ‖a 0‖ ≤ C * x := by
    rw [ha, norm_trm]; simpa using h.bl x hx
  have b1 : ‖a 1‖ ≤ 2 * (C * x) := by
    rw [ha, norm_trm]
    refine (h.bl _ (by positivity)).trans (le_of_eq ?_); push_cast; ring
  rw [← norm_pow, ← norm_mul, e3]
  have b4 : ‖2 * w * a 0‖ ≤ 2 * (C * x) := by
    rw [norm_mul, norm_mul, hwn]; simp; exact b0
  calc _ ≤ ‖a 0‖ + ‖a 1‖ + ‖2 * w * a 0‖ + _ :=
        (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ _ := by linarith

end Part1

end W281083

namespace W281083

section Part2
variable {C : ℝ} {g g1 g2 : ℝ → ℂ}

lemma integrable_decay : IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2) (Ioi 0) := by
  have h : Integrable (fun t : ℝ => 2 * (1 + t ^ 2)⁻¹) (volume.restrict (Ioi 0)) :=
    (integrable_inv_one_add_sq.const_mul 2).restrict
  refine h.mono' ((ContinuousOn.div continuousOn_const (by fun_prop) (fun t ht => ?_)
    ).aestronglyMeasurable measurableSet_Ioi) ?_
  · have : (0 : ℝ) < t := ht
    positivity
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have h0 : (0 : ℝ) < t := ht
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma Good.cont (h : Good C g g1 g2) : ContinuousOn g (Ioi 0) := fun t ht =>
  (h.d1 t ht).continuousAt.continuousWithinAt

lemma Good.integrable (h : Good C g g1 g2) : IntegrableOn g (Ioi 0) := by
  refine (integrable_decay.const_mul C).mono' (h.cont.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  rw [mul_one_div]; exact h.b0 t ht

/-- Multiplication by the variable. -/
noncomputable def mt (g : ℝ → ℂ) (t : ℝ) : ℂ := (t : ℂ) * g t

noncomputable def ph (u t : ℝ) : ℂ := Complex.exp ((2 * π * t * u : ℝ) * Complex.I)

lemma norm_ph (u t : ℝ) : ‖ph u t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ph_deriv (u t : ℝ) : HasDerivAt (ph u) (ph u t * ((2 * π * u : ℝ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t * u) (2 * π * u) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * π)).mul_const u
  exact (h1.ofReal_comp.mul_const Complex.I).cexp

lemma ph_cont (u : ℝ) : Continuous (ph u) := by unfold ph; fun_prop

lemma F_integrand_integrable (h : IntegrableOn g (Ioi 0)) (u : ℝ) :
    IntegrableOn (fun t => g t * ph u t) (Ioi 0) := by
  refine h.norm.mono' (h.aestronglyMeasurable.mul (ph_cont u).aestronglyMeasurable) ?_
  exact ae_of_all _ fun t => by rw [norm_mul, norm_ph, mul_one]

/-- The Riemann sum with step `x` is within `O(x)` of the integral. -/
lemma riemann (h : Good C g g1 g2) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖x * S g x y - F g (y / x)‖ ≤ C * (1 + 2 * π * |y / x|) * x * (1 + x) := by
  have hC := h.C_nonneg
  set u := y / x with hu
  set M := C * (1 + 2 * π * |u|) with hM
  have hM0 : 0 ≤ M := by positivity
  set H : ℝ → ℂ := fun t => g t * ph u t with hH
  have hd : ∀ t > 0, HasDerivAt H (g1 t * ph u t + g t * (ph u t * ((2 * π * u : ℝ) * Complex.I))) t :=
    fun t ht => (h.d1 t ht).mul (ph_deriv u t)
  have hb : ∀ t > 0, ‖g1 t * ph u t + g t * (ph u t * ((2 * π * u : ℝ) * Complex.I))‖
      ≤ M / (1 + t) ^ 2 := by
    intro t ht
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_ph, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have e : M / (1 + t) ^ 2 = C / (1 + t) ^ 2 + C / (1 + t) ^ 2 * (2 * π * |u|) := by
      rw [hM]; ring
    rw [e]
    have := h.b1 t ht
    have := mul_le_mul_of_nonneg_right (h.b0 t ht) (by positivity : 0 ≤ 2 * π * |u|)
    linarith
  have hHi : IntegrableOn H (Ioi 0) := F_integrand_integrable h.integrable u
  have hii : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable H volume a b := fun a b ha hb =>
    ⟨hHi.mono_set (fun t ht => lt_of_le_of_lt ha ht.1),
      hHi.mono_set (fun t ht => lt_of_le_of_lt hb ht.1)⟩
  have htr : ∀ n : ℕ, trm g x y n = H ((n + 1) * x) := by
    intro n
    rw [trm, hH]; simp only [ph]; congr 4
    rw [hu]; field_simp
  have step : ∀ n : ℕ, ‖x * trm g x y n - ∫ t in (n * x : ℝ)..((n + 1 : ℕ) * x : ℝ), H t‖
      ≤ M * x * (x / (1 + n * x) ^ 2) := by
    intro n
    have hn : (0 : ℝ) ≤ n * x := by positivity
    have hlt : (n * x : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * x := by push_cast; nlinarith
    have e : x * trm g x y n - ∫ t in (n * x : ℝ)..((n + 1 : ℕ) * x : ℝ), H t
        = ∫ t in (n * x : ℝ)..((n + 1 : ℕ) * x : ℝ), (H ((n + 1) * x) - H t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hii _ _ hn (hn.trans hlt)), intervalIntegral.integral_const, htr]
      congr 1; push_cast
      rw [show ((n : ℝ) + 1) * x - n * x = x by ring]; simp
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n * x : ℝ))
      (b := ((n + 1 : ℕ) * x : ℝ)) (f := fun t => H ((n + 1) * x) - H t)
      (C := M / (1 + n * x) ^ 2 * x) (fun t ht => by
        rw [uIoc_of_le hlt] at ht
        have ht0 : 0 < t := lt_of_le_of_lt hn ht.1
        have ht2 : t ≤ (n + 1) * x := by simpa using ht.2
        have := (convex_Icc t ((n + 1) * x)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := H) (C := M / (1 + n * x) ^ 2)
          (fun s hs => (hd s (lt_of_lt_of_le ht0 hs.1)).hasDerivWithinAt)
          (fun s hs => (hb s (lt_of_lt_of_le ht0 hs.1)).trans
            (div_le_div_of_nonneg_left hM0 (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith [ht.1, hs.1]) 2)))
          (left_mem_Icc.2 ht2) (right_mem_Icc.2 ht2)
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Real.norm_of_nonneg (by linarith)]; linarith [ht.1])
    refine this.trans (le_of_eq ?_)
    rw [abs_of_nonneg (by linarith)]; push_cast; ring
  have fin : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, x * trm g x y n - ∫ t in (0 : ℝ)..(N * x : ℝ), H t‖
      ≤ M * x * (1 + x) := by
    intro N
    have e := intervalIntegral.sum_integral_adjacent_intervals (f := H) (μ := volume)
      (a := fun n : ℕ => (n * x : ℝ)) (n := N)
      (fun k _ => hii _ _ (by positivity) (by positivity))
    simp only [Nat.cast_zero, zero_mul] at e
    rw [← e, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => step n).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (tele_sum0 x hx N) (by positivity)
  have hs : Summable (trm g x y) := (trm_summable_norm h.b0 hC hx y).of_norm
  have l1 : Tendsto (fun N => ∑ n ∈ Finset.range N, x * trm g x y n) atTop
      (𝓝 (x * S g x y)) := (hs.hasSum.mul_left _).tendsto_sum_nat
  have l2 : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..(N * x : ℝ), H t) atTop (𝓝 (F g u)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hHi
      (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
  exact le_of_tendsto (l1.sub l2).norm (Eventually.of_forall fin)

lemma S_scaling (h : Good C g g1 g2) (u : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ) * S g x (u * x)) (𝓝[>] 0) (𝓝 (F g u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l : Tendsto (fun x : ℝ => C * (1 + 2 * π * |u|) * x * (1 + x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun x : ℝ => C * (1 + 2 * π * |u|) * x * (1 + x)) := by fun_prop
    have := this.tendsto 0
    simp only [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 0 < x := hx
  have := riemann h hx (u * x)
  rwa [mul_div_cancel_right₀ _ hx.ne'] at this

lemma F_gap (h : Good C g g1 g2) {u : ℝ} (hu : u ≠ 0) : ‖F g u‖ ≤ C / u ^ 2 := by
  have hC := h.C_nonneg
  have hu' : 0 < |u| := abs_pos.2 hu
  refine le_of_tendsto (S_scaling h u).norm ?_
  have : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 / (2 * |u|) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [this, self_mem_nhdsWithin] with x hx hx0
  have hx0 : 0 < x := hx0
  have h1 : |u * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hx0]
    rw [lt_div_iff₀ (by positivity)] at hx; linarith
  have h2 := E_gap _ h1
  have h3 := S_gap h hx0 (u * x)
  rw [abs_mul, abs_of_pos hx0] at h2
  have h4 : (4 * (|u| * x)) ^ 2 * ‖S g x (u * x)‖ ≤ 6 * C * x :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) (norm_nonneg _)).trans h3
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, le_div_iff₀ (by positivity),
    ← sq_abs u]
  have h5 : 16 * x * (x * ‖S g x (u * x)‖ * |u| ^ 2) ≤ 16 * x * C := by nlinarith
  exact le_of_mul_le_mul_left h5 (by positivity)

lemma F_bdd (u : ℝ) : ‖F g u‖ ≤ ∫ t in Ioi (0:ℝ), ‖g t‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show ‖g t * ph u t‖ = _
  rw [norm_mul, norm_ph, mul_one]

/-- The derivative of the half-line transform. -/
lemma F_deriv (h : IntegrableOn g (Ioi 0)) (h' : IntegrableOn (mt g) (Ioi 0))
    (u : ℝ) : HasDerivAt (F g) (2 * π * Complex.I * F (mt g) u) u := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun u t => g t * ph u t) (F' := fun u t => 2 * π * Complex.I * (mt g t * ph u t))
    (x₀ := u) (s := univ) (bound := fun t => 2 * π * ‖mt g t‖) univ_mem
    (Eventually.of_forall fun v => (F_integrand_integrable h v).aestronglyMeasurable)
    (F_integrand_integrable h u)
    ((F_integrand_integrable h' u).aestronglyMeasurable.const_mul _)
    (ae_of_all _ fun t v _ => by
      rw [norm_mul, norm_mul (mt g t), norm_ph, mul_one]
      simp [abs_of_pos Real.pi_pos])
    (h'.norm.const_mul _)
    (ae_of_all _ fun t v _ => by
      have h1 : HasDerivAt (fun v : ℝ => 2 * π * t * v) (2 * π * t) v := by
        simpa using (hasDerivAt_id v).const_mul (2 * π * t)
      have h2 := ((h1.ofReal_comp.mul_const Complex.I).cexp).const_mul (g t)
      refine h2.congr_deriv ?_
      simp only [ph, mt]; push_cast; ring)
  refine key.2.congr_deriv ?_
  rw [integral_const_mul]; rfl

lemma F_cont (h : IntegrableOn g (Ioi 0)) : Continuous (F g) := by
  refine continuous_of_dominated (F := fun u t => g t * ph u t) (bound := fun t => ‖g t‖)
    (fun v => (F_integrand_integrable h v).aestronglyMeasurable)
    (fun v => ae_of_all _ fun t => by rw [norm_mul, norm_ph, mul_one]) h.norm
    (ae_of_all _ fun t => ?_)
  unfold ph; fun_prop

lemma F_linear (h : IntegrableOn g (Ioi 0)) (h' : IntegrableOn (mt g) (Ioi 0))
    (h0 : F g 0 = 0) (u : ℝ) :
    ‖F g u‖ ≤ (2 * π * ∫ t in Ioi (0:ℝ), ‖mt g t‖) * |u| := by
  have := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F g)
    (C := 2 * π * ∫ t in Ioi (0:ℝ), ‖mt g t‖)
    (fun s _ => (F_deriv h h' s).hasDerivWithinAt)
    (fun s _ => by
      rw [norm_mul]
      have e : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
      rw [e]; exact mul_le_mul_of_nonneg_left (F_bdd s) (by positivity))
    (mem_univ 0) (mem_univ u)
  simpa [h0] using this

/-- Differentiation of the series in `y`. -/
lemma S_deriv (h : ∀ t > 0, ‖g t‖ ≤ C / (1 + t) ^ 2)
    (h' : ∀ t > 0, ‖mt g t‖ ≤ C / (1 + t) ^ 2) (hC : 0 ≤ C) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (S g x) (2 * π * Complex.I / x * S (mt g) x y) y := by
  have hs := trm_summable_norm h' hC hx
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have key := hasDerivAt_tsum (𝕜 := ℝ) (g := fun n y => trm g x y n)
    (g' := fun n y => 2 * π * Complex.I / x * trm (mt g) x y n)
    (u := fun n => 2 * π / x * ‖trm (mt g) x 0 n‖)
    ((hs 0).mul_left _)
    (fun n v => by
      have h1 : HasDerivAt (fun v : ℝ => 2 * π * ((n:ℝ) + 1) * v) (2 * π * ((n:ℝ) + 1)) v := by
        simpa using (hasDerivAt_id v).const_mul (2 * π * ((n:ℝ) + 1))
      refine (((h1.ofReal_comp.mul_const Complex.I).cexp).const_mul (g ((n + 1) * x))).congr_deriv ?_
      simp only [trm, mt]; push_cast; field_simp)
    (fun n v => by
      rw [norm_mul, norm_trm, norm_trm]
      apply le_of_eq; congr 1
      simp [abs_of_pos Real.pi_pos, abs_of_pos hx])
    (y₀ := 0) (trm_summable_norm h hC hx 0).of_norm y
  refine key.congr_deriv ?_
  rw [tsum_mul_left]; rfl

lemma S_meas (hc : ContinuousOn g (Ioi 0)) (h : ∀ t > 0, ‖g t‖ ≤ C / (1 + t) ^ 2) (hC : 0 ≤ C)
    (μ : Measure ℝ) [SFinite μ] :
    AEStronglyMeasurable (fun p : ℝ × ℝ => S g p.1 p.2) ((volume.restrict (Ioi 0)).prod μ) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => S g p.1 p.2)
      (((volume.restrict (Ioi 0)).prod μ).restrict (Ioi 0 ×ˢ univ)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N (p : ℝ × ℝ) => ∑ n ∈ Finset.range N, trm g p.1 p.2 n) (fun N => ?_) ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod MeasurableSet.univ)
      refine continuousOn_finsetSum _ fun n _ => ?_
      refine ContinuousOn.mul (hc.comp (by fun_prop) fun p hp => ?_) (by fun_prop)
      have : 0 < p.1 := hp.1
      exact mem_Ioi.2 (by positivity)
    · refine (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)).mono fun p hp => ?_
      exact ((trm_summable_norm h hC hp.1 p.2).of_norm).hasSum.tendsto_sum_nat
  have e : ((volume.restrict (Ioi (0:ℝ))).prod μ).restrict (Ioi 0 ×ˢ univ)
      = (volume.restrict (Ioi 0)).prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioi, inter_self,
      Measure.restrict_univ]
  rwa [e] at hm

lemma S_meas1 (hc : ContinuousOn g (Ioi 0)) (h : ∀ t > 0, ‖g t‖ ≤ C / (1 + t) ^ 2) (hC : 0 ≤ C)
    (y : ℝ) : AEStronglyMeasurable (fun x : ℝ => S g x y) (volume.restrict (Ioi 0)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N (x : ℝ) => ∑ n ∈ Finset.range N, trm g x y n) (fun N => ?_) ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_finsetSum _ fun n _ => ?_
    refine ContinuousOn.mul (hc.comp (by fun_prop) fun p hp => ?_) (by fun_prop)
    have : 0 < p := hp
    exact mem_Ioi.2 (by positivity)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun p hp => ?_
    exact ((trm_summable_norm h hC hp y).of_norm).hasSum.tendsto_sum_nat

end Part2

end W281083

namespace W281083

section Part3
variable {C : ℝ} {g g1 g2 f a1 a2 b1 b2 c1 c2 : ℝ → ℂ}

lemma S_two_bounds (h : Good C g g1 g2) {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 < x) {y : ℝ}
    (hy : δ ≤ ‖1 - E y‖) :
    ‖S g x y‖ ≤ (6 * C / δ ^ 2 + C * Z) * x ∧ ‖S g x y‖ ≤ (6 * C / δ ^ 2 + C * Z) / x ^ 2 := by
  have hC := h.C_nonneg
  have hZ := Z_nonneg
  constructor
  · have h1 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hy 2)
      (norm_nonneg (S g x y))).trans (S_gap h hx y)
    have h2 : ‖S g x y‖ ≤ 6 * C * x / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    refine h2.trans ?_
    have : 0 ≤ C * Z * x := by positivity
    have e : 6 * C * x / δ ^ 2 = 6 * C / δ ^ 2 * x := by ring
    rw [e]; linarith
  · refine (S_decay h.b0 hC hx y).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have : 0 ≤ 6 * C / δ ^ 2 := by positivity
    linarith

lemma maj {D x p q : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (p1 : p ≤ D * x) (p2 : p ≤ D / x ^ 2) (q1 : q ≤ D * x) (q2 : q ≤ D / x ^ 2) :
    p * q ≤ 2 * D ^ 2 * (1 + x ^ 2)⁻¹ ∧ x * (p * q) ≤ 2 * D ^ 2 * (1 + x ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  rcases le_total x 1 with h | h
  · have h1 : p * q ≤ D ^ 2 * x ^ 2 := by
      have := mul_le_mul p1 q1 hq (by positivity); nlinarith
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le h
    have h2 : p * q ≤ D ^ 2 := h1.trans (by nlinarith [sq_nonneg D])
    have h3 : 0 ≤ p * q := by positivity
    have h4 : x * (p * q) ≤ p * q := by nlinarith
    constructor <;> nlinarith [mul_nonneg hx.le h3]
  · have h1 : p * q ≤ D ^ 2 / x ^ 4 := by
      refine (mul_le_mul p2 q2 hq (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h3 : 0 ≤ p * q := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 1 ≤ x ^ 2 := one_le_pow₀ h
    have h4 : p * q ≤ x * (p * q) := by nlinarith
    have h5 : x * (p * q) * (1 + x ^ 2) ≤ 2 * D ^ 2 := by
      have e1 : x * (1 + x ^ 2) ≤ 2 * x ^ 4 := by
        have : x ≤ x ^ 4 := le_self_pow₀ h (by norm_num)
        have : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ h (by norm_num)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left e1 h3]
    exact ⟨(mul_le_mul_of_nonneg_right h4 (by positivity)).trans h5, h5⟩

lemma maj_integrable (K : ℝ) (s : Set ℝ) : IntegrableOn (fun x : ℝ => K * (1 + x ^ 2)⁻¹) s :=
  (integrable_inv_one_add_sq.const_mul K).restrict

/-- The boundary integrand. -/
noncomputable def phi (f : ℝ → ℂ) (y x : ℝ) : ℂ := x * (S (mt f) x y * conj (S f x y))

noncomputable def Phi (f : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x in Ioi (0 : ℝ), phi f y x

lemma Phi_add_one (f : ℝ → ℂ) (y : ℝ) : Phi f (y + 1) = Phi f y := by
  unfold Phi phi; simp only [S_add_one]

lemma phi_meas (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (y : ℝ) :
    AEStronglyMeasurable (phi f y) (volume.restrict (Ioi 0)) :=
  Complex.continuous_ofReal.aestronglyMeasurable.mul
    ((S_meas1 h1.cont h1.b0 h1.C_nonneg y).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (S_meas1 h0.cont h0.b0 h0.C_nonneg y)))

lemma phi_integrable (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) {y : ℝ}
    (hy : 0 < ‖1 - E y‖) : IntegrableOn (phi f y) (Ioi 0) := by
  have hC := h0.C_nonneg
  have hZ := Z_nonneg
  refine (maj_integrable (2 * (6 * C / ‖1 - E y‖ ^ 2 + C * Z) ^ 2) _).mono' (phi_meas h0 h1 y) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
  have hx : 0 < x := hx
  have k1 := S_two_bounds h1 hy hx le_rfl
  have k0 := S_two_bounds h0 hy hx le_rfl
  rw [phi, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hx.le]
  exact (maj hx (norm_nonneg _) (norm_nonneg _) (by positivity) k1.1 k1.2 k0.1 k0.2).2

/-- The scaling limit of the boundary integrand. -/
noncomputable def P (f : ℝ → ℂ) (σ v : ℝ) : ℂ :=
  (1 / v : ℝ) * (F (mt f) (σ / v) * conj (F f (σ / v)))

lemma P_bound (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (hF : F f 0 = 0) :
    ∃ K, 0 ≤ K ∧ ∀ σ : ℝ, |σ| = 1 → ∀ v > 0, ‖P f σ v‖ ≤ K * (1 + v ^ 2)⁻¹ := by
  have hC := h0.C_nonneg
  set B := ∫ t in Ioi (0:ℝ), ‖mt f t‖
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  refine ⟨2 * (C ^ 2 + B * (2 * π * B)), by positivity, fun σ hσ v hv => ?_⟩
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  have hn : ‖P f σ v‖ = 1 / v * (‖F (mt f) (σ / v)‖ * ‖F f (σ / v)‖) := by
    rw [P, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hq : |σ / v| = 1 / v := by rw [abs_div, hσ, abs_of_pos hv]
  have hq2 : (σ / v) ^ 2 = 1 / v ^ 2 := by rw [← sq_abs, hq]; ring
  rw [hn, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hne : σ / v ≠ 0 := div_ne_zero hσ0 hv.ne'
  rcases le_total v 1 with h | h
  · have e0 := F_gap h0 hne
    have e1 := F_gap h1 hne
    rw [hq2, div_div_eq_mul_div, div_one] at e0 e1
    have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ hv.le h
    have e2 := mul_le_mul e1 e0 (norm_nonneg _) (by positivity)
    have e3 : 1 / v * (‖F (mt f) (σ / v)‖ * ‖F f (σ / v)‖) ≤ C ^ 2 := by
      rw [one_div, inv_mul_le_iff₀ hv]
      refine e2.trans ?_
      have : v ^ 4 ≤ v := pow_le_of_le_one hv.le h (by norm_num)
      nlinarith [sq_nonneg C]
    have : 0 ≤ B * (2 * π * B) := by positivity
    have h4 : 0 ≤ 1 / v * (‖F (mt f) (σ / v)‖ * ‖F f (σ / v)‖) := by positivity
    nlinarith
  · have e1 : ‖F (mt f) (σ / v)‖ ≤ B := F_bdd (g := mt f) (σ / v)
    have e0 : ‖F f (σ / v)‖ ≤ 2 * π * B * |σ / v| :=
      F_linear h0.integrable h1.integrable hF (σ / v)
    rw [hq] at e0
    have e2 := mul_le_mul e1 e0 (norm_nonneg _) hB
    have e3 : 1 / v * (‖F (mt f) (σ / v)‖ * ‖F f (σ / v)‖) ≤ B * (2 * π * B) / v ^ 2 := by
      refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h2 : 1 ≤ v ^ 2 := one_le_pow₀ h
    rw [le_div_iff₀ (by positivity)] at e3
    have h4 : 0 ≤ 1 / v * (‖F (mt f) (σ / v)‖ * ‖F f (σ / v)‖) := by positivity
    nlinarith [sq_nonneg C]

lemma P_cont (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (σ : ℝ) :
    ContinuousOn (P f σ) (Ioi 0) := by
  have hd : ContinuousOn (fun v : ℝ => σ / v) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun v hv => (ne_of_gt hv)
  have hd1 : ContinuousOn (fun v : ℝ => 1 / v) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun v hv => (ne_of_gt hv)
  exact (Complex.continuous_ofReal.comp_continuousOn hd1).mul
    (((F_cont h1.integrable).comp_continuousOn hd).mul
      (Complex.continuous_conj.comp_continuousOn ((F_cont h0.integrable).comp_continuousOn hd)))

lemma P_integrable (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (hF : F f 0 = 0) {σ : ℝ}
    (hσ : |σ| = 1) : IntegrableOn (P f σ) (Ioi 0) := by
  obtain ⟨K, _, hK⟩ := P_bound h0 h1 hF
  refine (maj_integrable K _).mono' ((P_cont h0 h1 σ).aestronglyMeasurable measurableSet_Ioi) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun v hv => hK σ hσ v hv

/-- The part of the boundary integral with `x ≤ η`. -/
lemma part_one (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) {σ : ℝ}
    (hσ : |σ| = 1) : Tendsto (fun η : ℝ => ∫ x in (0:ℝ)..η, phi f (σ * η) x) (𝓝[>] 0)
      (𝓝 (∫ v in (0:ℝ)..1, P f σ v)) := by
  have hC := h0.C_nonneg
  have e : ∀ η : ℝ, ∫ x in (0:ℝ)..η, phi f (σ * η) x
      = ∫ v in (0:ℝ)..1, (η : ℂ) * phi f (σ * η) (η * v) := by
    intro η
    rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (phi f (σ * η)) η
    rw [mul_zero, mul_one] at this
    rw [← this, Complex.real_smul]
  simp only [e]
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C ^ 2)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    rw [uIoc_of_le zero_le_one]
    refine AEStronglyMeasurable.const_mul ?_ _
    have hq : Measure.QuasiMeasurePreserving (fun v : ℝ => η * v) (volume.restrict (Ioc 0 1))
        (volume.restrict (Ioi 0)) := by
      refine ⟨by fun_prop, ?_⟩
      refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
      rw [Measure.map_apply (by fun_prop) hs,
        Measure.restrict_apply (hs.preimage (by fun_prop))]
      rw [Measure.restrict_apply hs] at h
      refine measure_mono_null (t := (fun v : ℝ => η * v) ⁻¹' (s ∩ Ioi 0)) ?_ ?_
      · intro v hv; exact ⟨hv.1, mul_pos hη hv.2.1⟩
      · rw [Real.volume_preimage_mul_left hη.ne', h, mul_zero]
    exact (phi_meas h0 h1 (σ * η)).comp_quasiMeasurePreserving hq
  · filter_upwards [self_mem_nhdsWithin, hsmall] with η hη hη2
    have hη : 0 < η := hη
    refine ae_of_all _ fun v hv => ?_
    rw [uIoc_of_le zero_le_one] at hv
    have hv0 : 0 < v := hv.1
    have hab : |σ * η| = η := by rw [abs_mul, hσ, one_mul, abs_of_pos hη]
    have hg := E_gap (σ * η) (by rw [hab]; exact hη2.le)
    rw [hab] at hg
    have bd : ∀ {g g1 g2 : ℝ → ℂ}, Good C g g1 g2 → η * ‖S g (η * v) (σ * η)‖ ≤ C * v := by
      intro g g1 g2 h
      have h3 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg 2)
        (norm_nonneg (S g (η * v) (σ * η)))).trans (S_gap h (by positivity) _)
      have h5 : 16 * η * (η * ‖S g (η * v) (σ * η)‖) ≤ 16 * η * (C * v) := by
        have : 0 ≤ C * (η * v) := by positivity
        nlinarith
      exact le_of_mul_le_mul_left h5 (by positivity)
    rw [phi, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hη.le, Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul (bd h1) (bd h0) (by positivity) (by positivity)
    calc _ = v * (η * ‖S (mt f) (η * v) (σ * η)‖ * (η * ‖S f (η * v) (σ * η)‖)) := by ring
      _ ≤ 1 * (C * v * (C * v)) := mul_le_mul hv.2 this (by positivity) zero_le_one
      _ ≤ C ^ 2 := by
        have : v ^ 2 ≤ 1 := pow_le_one₀ hv0.le hv.2
        nlinarith [sq_nonneg C]
  · refine ae_of_all _ fun v hv => ?_
    rw [uIoc_of_le zero_le_one] at hv
    have hv0 : 0 < v := hv.1
    have hl : Tendsto (fun η : ℝ => η * v) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun η : ℝ => η * v) (𝓝 0) (𝓝 (0 * v)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with η hη using mul_pos hη hv0
    have k1 := (S_scaling h1 (σ / v)).comp hl
    have k0 := (S_scaling h0 (σ / v)).comp hl
    have k := (k1.mul ((Complex.continuous_conj.tendsto _).comp k0)).const_mul ((1 / v : ℝ) : ℂ)
    refine k.congr fun η => ?_
    have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
    have e2 : σ / v * (η * v) = σ * η := by field_simp
    simp only [Function.comp, e2, phi, map_mul, Complex.conj_ofReal]
    push_cast; field_simp

/-- The model integral. -/
lemma part_model (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (hF : F f 0 = 0) {σ : ℝ}
    (hσ : |σ| = 1) :
    Tendsto (fun η : ℝ => ∫ x in η..1, ((1 / x : ℝ) : ℂ) *
        (F (mt f) (σ * η / x) * conj (F f (σ * η / x)))) (𝓝[>] 0)
      (𝓝 (∫ v in Ioi (1:ℝ), P f σ v)) := by
  have hl := intervalIntegral_tendsto_integral_Ioi 1
    ((P_integrable h0 h1 hF hσ).mono_set (Ioi_subset_Ioi zero_le_one)) (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη : 0 < η := hη
  have := intervalIntegral.smul_integral_comp_mul_left (a := 1) (b := η⁻¹)
    (fun x : ℝ => ((1 / x : ℝ) : ℂ) * (F (mt f) (σ * η / x) * conj (F f (σ * η / x)))) η
  rw [mul_one, mul_inv_cancel₀ hη.ne'] at this
  rw [← this, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  have e : σ * η / (η * v) = σ / v := by
    rw [mul_comm σ, mul_div_mul_left _ _ hη.ne']
  simp only [P, e, Complex.real_smul]
  have hc : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have e3 : ((1 / v : ℝ) : ℂ) = η * ((1 / (η * v) : ℝ) : ℂ) := by push_cast; field_simp
  rw [e3, mul_assoc]

lemma prod_diff {p q p' q' : ℂ} {d B : ℝ} (hd : 0 ≤ d) (h1 : ‖p - p'‖ ≤ d) (h2 : ‖q - q'‖ ≤ d)
    (hp : ‖p'‖ ≤ B) (hq : ‖q'‖ ≤ B) : ‖p * conj q - p' * conj q'‖ ≤ d * (2 * B + d) := by
  have hq2 : ‖q‖ ≤ B + d := by
    calc ‖q‖ = ‖q' + (q - q')‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hq h2)
  have e : p * conj q - p' * conj q' = (p - p') * conj q + p' * conj (q - q') := by
    rw [map_sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have a := mul_le_mul h1 hq2 (norm_nonneg _) hd
  have b := mul_le_mul hp h2 (norm_nonneg _) ((norm_nonneg _).trans hp)
  linarith

/-- The part with `x > η`, after subtracting the model. -/
lemma part_two (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (h2 : Good C (mt (mt f)) c1 c2) (hF : F f 0 = 0) {σ : ℝ}
    (hσ : |σ| = 1) :
    Tendsto (fun η : ℝ => ∫ x in Ioi (0:ℝ), ((Ioi η).indicator (phi f (σ * η)) x -
        (Ioc η 1).indicator (fun x => ((1 / x : ℝ) : ℂ) *
        (F (mt f) (σ * η / x) * conj (F f (σ * η / x)))) x)) (𝓝[>] 0)
      (𝓝 (Phi f 0)) := by
  have hC := h0.C_nonneg
  have hZ := Z_nonneg
  set B := (∫ t in Ioi (0:ℝ), ‖mt f t‖) + ∫ t in Ioi (0:ℝ), ‖f t‖ with hB
  have i1 : 0 ≤ ∫ t in Ioi (0:ℝ), ‖mt f t‖ := integral_nonneg fun _ => norm_nonneg _
  have i0 : 0 ≤ ∫ t in Ioi (0:ℝ), ‖f t‖ := integral_nonneg fun _ => norm_nonneg _
  have hB0 : 0 ≤ B := by positivity
  set D := C * (1 + 2 * π) * 2 with hD
  have hD0 : 0 ≤ D := by positivity
  set K := D * (2 * B + D) + (C * Z) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine tendsto_integral_filter_of_dominated_convergence (fun x => 2 * K * (1 + x ^ 2)⁻¹)
    ?_ ?_ (maj_integrable _ _) ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    refine ((phi_meas h0 h1 _).indicator measurableSet_Ioi).sub ?_
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hd : ContinuousOn (fun v : ℝ => σ * η / v) (Ioi 0) :=
      continuousOn_const.div continuousOn_id fun v hv => (ne_of_gt hv)
    have hd1 : ContinuousOn (fun v : ℝ => 1 / v) (Ioi 0) :=
      continuousOn_const.div continuousOn_id fun v hv => (ne_of_gt hv)
    exact (Complex.continuous_ofReal.comp_continuousOn hd1).mul
      (((F_cont h1.integrable).comp_continuousOn hd).mul
        (Complex.continuous_conj.comp_continuousOn ((F_cont h0.integrable).comp_continuousOn hd)))
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη : 0 < η := hη
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    have hx : 0 < x := hx
    by_cases hxη : η < x
    swap
    · rw [indicator_of_notMem (by simpa using hxη), indicator_of_notMem (by
        intro h; exact hxη h.1), sub_zero, norm_zero]
      positivity
    rw [indicator_of_mem (mem_Ioi.2 hxη), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [indicator_of_mem (mem_Ioc.2 ⟨hxη, hx1⟩)]
      have hr : |σ * η / x| ≤ 1 := by
        rw [abs_div, abs_mul, hσ, abs_of_pos hη, abs_of_pos hx, one_mul, div_le_one hx]
        exact hxη.le
      have bd : ∀ {g g1 g2 : ℝ → ℂ}, Good C g g1 g2 →
          ‖x * S g x (σ * η) - F g (σ * η / x)‖ ≤ D * x := by
        intro g g1 g2 h
        refine (riemann h hx (σ * η)).trans ?_
        have e1 : C * (1 + 2 * π * |σ * η / x|) ≤ C * (1 + 2 * π) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          nlinarith [Real.pi_pos]
        calc _ ≤ C * (1 + 2 * π) * x * 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right e1 hx.le) (by linarith)
                (by linarith) (by positivity)
          _ = D * x := by rw [hD]; ring
      have := prod_diff (by positivity) (bd h1) (bd h0)
        ((F_bdd _).trans (by linarith)) ((F_bdd _).trans (by linarith : _ ≤ B))
      have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have e : phi f (σ * η) x - ((1 / x : ℝ) : ℂ) *
          (F (mt f) (σ * η / x) * conj (F f (σ * η / x))) = ((1 / x : ℝ) : ℂ) *
          (x * S (mt f) x (σ * η) * conj (x * S f x (σ * η)) -
            F (mt f) (σ * η / x) * conj (F f (σ * η / x))) := by
        rw [phi, map_mul, Complex.conj_ofReal]; push_cast; field_simp
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h3 : 1 / x * ‖x * S (mt f) x (σ * η) * conj (x * S f x (σ * η)) -
            F (mt f) (σ * η / x) * conj (F f (σ * η / x))‖ ≤ K := by
        rw [one_div, inv_mul_le_iff₀ hx]
        refine this.trans ?_
        have a : D * x * (2 * B + D * x) ≤ D * x * (2 * B + D) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
        have b : 0 ≤ x * (C * Z) ^ 2 := by positivity
        rw [hK]; linarith
      have h4 : 1 + x ^ 2 ≤ 2 := by nlinarith
      calc _ ≤ K * 2 := mul_le_mul h3 h4 (by positivity) hK0
        _ = _ := by ring
    · rw [indicator_of_notMem (by intro h; exact absurd h.2 (not_le.2 hx1)), sub_zero, phi,
        norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hx.le]
      have k1 := S_decay h1.b0 hC hx (σ * η)
      have k0 := S_decay h0.b0 hC hx (σ * η)
      have k := mul_le_mul k1 k0 (norm_nonneg _) (by positivity)
      have k2 : ‖S (mt f) x (σ * η)‖ * ‖S f x (σ * η)‖ * x ^ 4 ≤ (C * Z) ^ 2 := by
        rw [← le_div_iff₀ (by positivity)]
        refine k.trans (le_of_eq ?_); field_simp
      have e1 : x * (1 + x ^ 2) ≤ 2 * x ^ 4 := by
        have : x ≤ x ^ 4 := le_self_pow₀ hx1.le (by norm_num)
        have : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1.le (by norm_num)
        nlinarith
      have h3 : 0 ≤ ‖S (mt f) x (σ * η)‖ * ‖S f x (σ * η)‖ := by positivity
      have : 0 ≤ D * (2 * B + D) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left e1 h3]
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    have hx : 0 < x := hx
    have hy : Tendsto (fun η : ℝ => σ * η) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun η : ℝ => σ * η) (𝓝 0) (𝓝 (σ * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have hS : ∀ {g g1 g2 : ℝ → ℂ}, Good C g g1 g2 → ∀ {q1 q2 : ℝ → ℂ}, Good C (mt g) q1 q2 →
        Tendsto (fun η : ℝ => S g x (σ * η)) (𝓝[>] 0) (𝓝 (S g x 0)) := by
      intro g g1 g2 h q1 q2 h'
      exact (S_deriv h.b0 h'.b0 hC hx 0).continuousAt.tendsto.comp hy
    have hr : Tendsto (fun η : ℝ => σ * η / x) (𝓝[>] 0) (𝓝 0) := by
      have := hy.div_const x
      rwa [zero_div] at this
    have l1 : Tendsto (fun η : ℝ => phi f (σ * η) x) (𝓝[>] 0) (𝓝 (phi f 0 x)) :=
      ((hS h1 h2).mul ((Complex.continuous_conj.tendsto _).comp (hS h0 h1))).const_mul _
    have l2 : Tendsto (fun η : ℝ => ((1 / x : ℝ) : ℂ) *
        (F (mt f) (σ * η / x) * conj (F f (σ * η / x)))) (𝓝[>] 0) (𝓝 0) := by
      have := ((((F_cont h1.integrable).tendsto 0).comp hr).mul
        ((Complex.continuous_conj.tendsto _).comp (((F_cont h0.integrable).tendsto 0).comp hr))
        ).const_mul ((1 / x : ℝ) : ℂ)
      rw [hF, map_zero, mul_zero, mul_zero] at this
      exact this
    have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, η < x := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)
    rcases le_or_gt x 1 with hx1 | hx1
    · have l3 := l1.sub l2
      rw [sub_zero] at l3
      refine l3.congr' ?_
      filter_upwards [hev] with η hη
      rw [indicator_of_mem (mem_Ioi.2 hη), indicator_of_mem (mem_Ioc.2 ⟨hη, hx1⟩)]
    · refine l1.congr' ?_
      filter_upwards [hev] with η hη
      rw [indicator_of_mem (mem_Ioi.2 hη), indicator_of_notMem (by
        intro h; exact absurd h.2 (not_le.2 hx1)), sub_zero]

lemma gap_pos {y : ℝ} (hy : 0 < |y|) (hy2 : |y| ≤ 1 / 2) : 0 < ‖1 - E y‖ :=
  lt_of_lt_of_le (by linarith) (E_gap y hy2)

lemma split_Ioi {q : ℝ → ℂ} (hq : IntegrableOn q (Ioi 0)) {a : ℝ} (ha : 0 ≤ a) :
    ∫ v in Ioi (0:ℝ), q v = (∫ v in Ioc (0:ℝ) a, q v) + ∫ v in Ioi a, q v := by
  have hd : Disjoint (Ioc (0:ℝ) a) (Ioi a) :=
    Set.disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx'
  rw [← setIntegral_union hd measurableSet_Ioi
    (hq.mono_set Ioc_subset_Ioi_self) (hq.mono_set (Ioi_subset_Ioi ha)), Ioc_union_Ioi_eq_Ioi ha]

/-- The boundary integral has one-sided limits at `0`. -/
lemma Phi_limit (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (h2 : Good C (mt (mt f)) c1 c2)
    (hF : F f 0 = 0) {σ : ℝ} (hσ : |σ| = 1) :
    Tendsto (fun η : ℝ => Phi f (σ * η)) (𝓝[>] 0)
      (𝓝 (Phi f 0 + ∫ v in Ioi (0:ℝ), P f σ v)) := by
  have hP := P_integrable h0 h1 hF hσ
  have e : ∫ v in Ioi (0:ℝ), P f σ v = (∫ v in (0:ℝ)..1, P f σ v) + ∫ v in Ioi (1:ℝ), P f σ v := by
    rw [intervalIntegral.integral_of_le zero_le_one, split_Ioi hP zero_le_one]
  have hl := (part_two h0 h1 h2 hF hσ).add ((part_one h0 h1 hσ).add (part_model h0 h1 hF hσ))
  rw [← e] at hl
  refine hl.congr' ?_
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall] with η hη hη2
  have hη : 0 < η := hη
  have hab : |σ * η| = η := by rw [abs_mul, hσ, one_mul, abs_of_pos hη]
  have hphi := phi_integrable h0 h1 (gap_pos (y := σ * η) (by rw [hab]; exact hη)
    (by rw [hab]; exact hη2.le))
  set m : ℝ → ℂ := fun x => ((1 / x : ℝ) : ℂ) *
        (F (mt f) (σ * η / x) * conj (F f (σ * η / x))) with hm
  have hmi : IntegrableOn m (Ioc η 1) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    have hne : ∀ v ∈ Icc η 1, v ≠ 0 := fun v hv => (lt_of_lt_of_le hη hv.1).ne'
    have hd : ContinuousOn (fun v : ℝ => σ * η / v) (Icc η 1) :=
      continuousOn_const.div continuousOn_id hne
    have hd1 : ContinuousOn (fun v : ℝ => 1 / v) (Icc η 1) :=
      continuousOn_const.div continuousOn_id hne
    exact (Complex.continuous_ofReal.comp_continuousOn hd1).mul
      (((F_cont h1.integrable).comp_continuousOn hd).mul
        (Complex.continuous_conj.comp_continuousOn ((F_cont h0.integrable).comp_continuousOn hd)))
  have s1 : Ioi (0:ℝ) ∩ Ioi η = Ioi η := inter_eq_right.2 (Ioi_subset_Ioi hη.le)
  have s2 : Ioi (0:ℝ) ∩ Ioc η 1 = Ioc η 1 :=
    inter_eq_right.2 fun x hx => lt_trans hη hx.1
  have i1 : IntegrableOn ((Ioi η).indicator (phi f (σ * η))) (Ioi 0) :=
    hphi.indicator measurableSet_Ioi
  have i2 : IntegrableOn ((Ioc η 1).indicator m) (Ioi 0) :=
    (hmi.integrable_indicator measurableSet_Ioc).integrableOn
  rw [integral_sub i1 i2, setIntegral_indicator measurableSet_Ioi, s1,
    setIntegral_indicator measurableSet_Ioc, s2, intervalIntegral.integral_of_le hη.le,
    intervalIntegral.integral_of_le (by linarith : η ≤ 1)]
  have s3 : Phi f (σ * η) = (∫ x in Ioc 0 η, phi f (σ * η) x) + ∫ x in Ioi η, phi f (σ * η) x :=
    split_Ioi hphi hη.le
  rw [s3]; ring

end Part3

end W281083

namespace W281083

section Part4
variable {C : ℝ} {g g1 g2 h h1' h2' f a1 a2 b1 b2 c1 c2 : ℝ → ℂ}

lemma gap_Icc {a b y : ℝ} (hy : y ∈ Icc a b) (ha : 0 < a) (hb : b < 1) :
    4 * min a (1 - b) ≤ ‖1 - E y‖ := by
  rcases le_total y (1 / 2) with h | h
  · have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have := E_gap y (by rw [abs_of_pos hy0]; exact h)
    rw [abs_of_pos hy0] at this
    linarith [min_le_left a (1 - b), hy.1]
  · have e : E y = E (y - 1) := by rw [← E_add_one (y - 1), sub_add_cancel]
    have h1 : |y - 1| = 1 - y := by rw [abs_of_neg (by linarith [hy.2])]; ring
    have := E_gap (y - 1) (by rw [h1]; linarith)
    rw [h1, ← e] at this
    linarith [min_le_right a (1 - b), hy.2]

/-- The product of two series, one conjugated. -/
noncomputable def pr (g h : ℝ → ℂ) (x y : ℝ) : ℂ := S g x y * conj (S h x y)

lemma pr_bound (hg : Good C g g1 g2) (hh : Good C h h1' h2') {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ K, ∀ y ∈ Icc a b, ∀ x > 0, ‖pr g h x y‖ ≤ K * (1 + x ^ 2)⁻¹ := by
  have hδ : 0 < 4 * min a (1 - b) := by
    have : 0 < min a (1 - b) := lt_min ha (by linarith)
    positivity
  have hC := hg.C_nonneg
  have hZ := Z_nonneg
  refine ⟨2 * (6 * C / (4 * min a (1 - b)) ^ 2 + C * Z) ^ 2, fun y hy x hx => ?_⟩
  have k1 := S_two_bounds hg hδ hx (gap_Icc hy ha hb)
  have k0 := S_two_bounds hh hδ hx (gap_Icc hy ha hb)
  rw [pr, norm_mul, RCLike.norm_conj]
  exact (maj hx (norm_nonneg _) (norm_nonneg _) (by positivity) k1.1 k1.2 k0.1 k0.2).1

lemma pr_integrable (hg : Good C g g1 g2) (hh : Good C h h1' h2') {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun x => pr g h x y) (Ioi 0) := by
  obtain ⟨K, hK⟩ := pr_bound hg hh hy.1 hy.2
  refine (maj_integrable K _).mono' ((S_meas1 hg.cont hg.b0 hg.C_nonneg y).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable (S_meas1 hh.cont hh.b0 hh.C_nonneg y))) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx => hK y ⟨le_rfl, le_rfl⟩ x hx

lemma pr_integrable2 (hg : Good C g g1 g2) (hh : Good C h h1' h2') {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) : Integrable (fun p : ℝ × ℝ => pr g h p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc a b))) := by
  obtain ⟨K, hK⟩ := pr_bound hg hh ha hb
  have hi : Integrable (fun p : ℝ × ℝ => K * (1 + p.1 ^ 2)⁻¹)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc a b))) :=
    Integrable.comp_fst (f := fun x : ℝ => K * (1 + x ^ 2)⁻¹) (maj_integrable K _) _
  refine hi.mono' ((S_meas hg.cont hg.b0 hg.C_nonneg _).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable (S_meas hh.cont hh.b0 hh.C_nonneg _))) ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)).mono fun p hp => ?_
  exact hK p.2 (Ioc_subset_Icc_self hp.2) p.1 hp.1

lemma S_cont (hb : ∀ t > 0, ‖g t‖ ≤ C / (1 + t) ^ 2) (hC : 0 ≤ C) {x : ℝ} (hx : 0 < x) :
    Continuous (S g x) := by
  refine continuous_tsum (u := fun n => ‖trm g x 0 n‖) (fun n => ?_)
    (trm_summable_norm hb hC hx 0) (fun n y => by rw [norm_trm, norm_trm])
  unfold trm; fun_prop

/-- Integration by parts in `y` at fixed `x`. -/
lemma parts (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (h2 : Good C (mt (mt f)) c1 c2)
    {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    ∫ y in a..b, pr (mt (mt f)) f x y = (∫ y in a..b, pr (mt f) (mt f) x y)
      + 1 / (2 * π * Complex.I) * (phi f b x - phi f a x) := by
  have hC := h0.C_nonneg
  have k0 := S_cont h0.b0 hC hx
  have k1 := S_cont h1.b0 hC hx
  have k2 := S_cont h2.b0 hC hx
  have hd : ∀ y, HasDerivAt (fun y => phi f y x)
      (2 * π * Complex.I * (pr (mt (mt f)) f x y - pr (mt f) (mt f) x y)) y := by
    intro y
    have d0 := S_deriv h0.b0 h1.b0 hC hx y
    have d1 := S_deriv h1.b0 h2.b0 hC hx y
    have := (d1.mul d0.star).const_mul (x : ℂ)
    refine this.congr_deriv ?_
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    show (x : ℂ) * (_ * conj (S f x y) + S (mt f) x y * conj (_ * S (mt f) x y)) = _
    simp only [pr, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    field_simp; ring
  have c1 : Continuous (fun y => pr (mt (mt f)) f x y) := k2.mul (Complex.continuous_conj.comp k0)
  have c2 : Continuous (fun y => pr (mt f) (mt f) x y) := k1.mul (Complex.continuous_conj.comp k1)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun y _ => hd y)
    ((continuous_const.mul (c1.sub c2)).intervalIntegrable _ _)
  rw [← this, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  field_simp; ring

/-- The inner integral of the question. -/
noncomputable def JJ (f : ℝ → ℂ) (y : ℝ) : ℂ := ∫ x in Ioi (0:ℝ), pr (mt (mt f)) f x y

/-- The square part. -/
noncomputable def Q (f : ℝ → ℂ) (y : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), ‖S (mt f) x y‖ ^ 2

lemma pr_self (g : ℝ → ℂ) (x y : ℝ) : pr g g x y = ((‖S g x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [pr, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma JJ_integrable (h0 : Good C f a1 a2) (h2 : Good C (mt (mt f)) c1 c2) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) : IntervalIntegrable (JJ f) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (pr_integrable2 h2 h0 ha hb).integral_prod_right

lemma JJ_eq (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (h2 : Good C (mt (mt f)) c1 c2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ y in a..b, JJ f y = ((∫ y in a..b, Q f y : ℝ) : ℂ)
      + 1 / (2 * π * Complex.I) * (Phi f b - Phi f a) := by
  have sw : ∀ {g g1 g2 h h1' h2' : ℝ → ℂ}, Good C g g1 g2 → Good C h h1' h2' →
      ∫ y in a..b, ∫ x in Ioi (0:ℝ), pr g h x y = ∫ x in Ioi (0:ℝ), ∫ y in a..b, pr g h x y := by
    intro g g1 g2 h h1' h2' hg hh
    simp only [intervalIntegral.integral_of_le hab]
    exact (integral_integral_swap (f := fun x y => pr g h x y) (pr_integrable2 hg hh ha hb)).symm
  have hQ : ((∫ y in a..b, Q f y : ℝ) : ℂ) = ∫ y in a..b, ∫ x in Ioi (0:ℝ), pr (mt f) (mt f) x y := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [pr_self, Q]; exact integral_ofReal.symm
  have hya : a ∈ Ioo (0:ℝ) 1 := ⟨ha, by linarith⟩
  have hyb : b ∈ Ioo (0:ℝ) 1 := ⟨by linarith, hb⟩
  have gp : ∀ y ∈ Ioo (0:ℝ) 1, 0 < ‖1 - E y‖ := fun y hy => by
    refine lt_of_lt_of_le ?_ (gap_Icc (a := y) (b := y) ⟨le_rfl, le_rfl⟩ hy.1 hy.2)
    have : 0 < min y (1 - y) := lt_min hy.1 (by linarith [hy.2])
    positivity
  have pa := phi_integrable h0 h1 (gp a hya)
  have pb := phi_integrable h0 h1 (gp b hyb)
  have i1 : IntegrableOn (fun x => ∫ y in a..b, pr (mt f) (mt f) x y) (Ioi 0) := by
    simp only [intervalIntegral.integral_of_le hab]
    exact (pr_integrable2 h1 h1 ha hb).integral_prod_left
  rw [hQ, sw h1 h1]
  unfold JJ
  rw [sw h2 h0, setIntegral_congr_fun measurableSet_Ioi (fun x hx => parts h0 h1 h2 hx a b)]
  have i2 : IntegrableOn (fun x => 1 / (2 * π * Complex.I) * (phi f b x - phi f a x)) (Ioi 0) :=
    (pb.sub pa).const_mul _
  rw [integral_add i1 i2, integral_const_mul, integral_sub pb pa]
  rfl

end Part4

end W281083

namespace W281083

section Part5
variable {C : ℝ} {g g1 g2 h h1' h2' f a1 a2 b1 b2 c1 c2 : ℝ → ℂ}

lemma int_exp (k : ℤ) (hk : k ≠ 0) :
    ∫ y in (0:ℝ)..1, Complex.exp ((2 * π * k * Complex.I) * (y : ℂ)) = 0 := by
  have hc : (2 * π * k * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, hk]
  rw [integral_exp_mul_complex hc]
  have : Complex.exp (2 * π * k * Complex.I * ((1:ℝ):ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
  rw [this]; simp

lemma trm_orth (g : ℝ → ℂ) (x : ℝ) (n m : ℕ) :
    ∫ y in (0:ℝ)..1, trm g x y n * conj (trm g x y m)
      = if m = n then ((‖g ((n + 1) * x)‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have e : ∀ y : ℝ, trm g x y n * conj (trm g x y m) = g ((n + 1) * x) * conj (g ((m + 1) * x))
      * Complex.exp ((2 * π * ((n : ℤ) - (m : ℤ) : ℤ) * Complex.I) * (y : ℂ)) := by
    intro y
    simp only [trm, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hmn
  · subst hmn; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · rw [int_exp _ (by omega), mul_zero]

/-- Parseval. -/
lemma parseval (hb : ∀ t > 0, ‖g t‖ ≤ C / (1 + t) ^ 2) (hC : 0 ≤ C) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => ‖g ((n + 1) * x)‖ ^ 2) (∫ y in (0:ℝ)..1, ‖S g x y‖ ^ 2) := by
  have hs := trm_summable_norm hb hC hx
  have hcS := S_cont hb hC hx
  have tc : ∀ n, Continuous (fun y => trm g x y n) := fun n => by unfold trm; fun_prop
  set K := C * Z / x ^ 2
  have hK : ∀ y, ‖S g x y‖ ≤ K := S_decay hb hC hx
  have inner : ∀ n, ∫ y in (0:ℝ)..1, trm g x y n * conj (S g x y)
      = ((‖g ((n + 1) * x)‖ ^ 2 : ℝ) : ℂ) := by
    intro n
    have := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := 0) (b := 1)
      (F := fun m y => trm g x y n * conj (trm g x y m))
      (f := fun y => trm g x y n * conj (S g x y))
      (fun m _ => ‖trm g x 0 n‖ * ‖trm g x 0 m‖)
      (fun m => ((tc n).mul (Complex.continuous_conj.comp (tc m))).aestronglyMeasurable)
      (fun m => ae_of_all _ fun y _ => by
        rw [norm_mul, RCLike.norm_conj]; simp only [norm_trm]; exact le_rfl)
      (ae_of_all _ fun y _ => (hs 0).mul_left _) intervalIntegrable_const
      (ae_of_all _ fun y _ => by
        have h1 : HasSum (trm g x y) (S g x y) := (hs y).of_norm.hasSum
        exact ((Complex.hasSum_conj'.2 (by simpa using h1))).mul_left _)
    simp only [trm_orth] at this
    exact this.unique (hasSum_ite_eq n _)
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := 0) (b := 1)
      (F := fun n y => trm g x y n * conj (S g x y))
      (f := fun y => S g x y * conj (S g x y))
      (fun n _ => ‖trm g x 0 n‖ * K)
      (fun m => ((tc m).mul (Complex.continuous_conj.comp hcS)).aestronglyMeasurable)
      (fun m => ae_of_all _ fun y _ => by
        rw [norm_mul, RCLike.norm_conj, norm_trm, norm_trm]
        exact mul_le_mul_of_nonneg_left (hK y) (norm_nonneg _))
      (ae_of_all _ fun y _ => (hs 0).mul_right _) intervalIntegrable_const
      (ae_of_all _ fun y _ => ((hs y).of_norm.hasSum).mul_right _)
  simp only [inner] at key
  have e : ∫ y in (0:ℝ)..1, S g x y * conj (S g x y)
      = ((∫ y in (0:ℝ)..1, ‖S g x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun y _ => pr_self g x y
  rw [e] at key
  exact_mod_cast key

lemma norm_sq_integrable (h : Good C g g1 g2) : IntegrableOn (fun t => ‖g t‖ ^ 2) (Ioi 0) := by
  have hC := h.C_nonneg
  refine (h.integrable.norm.const_mul C).mono'
    ((h.cont.norm.pow 2).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  have ht : 0 < t := ht
  have : ‖g t‖ ≤ C := (h.b0 t ht).trans (div_le_self hC (one_le_pow₀ (by linarith)))
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

/-- The energy of the series over the whole strip is infinite (harmonic series). -/
lemma energy_top (h : Good C g g1 g2) (hne : ∃ t > 0, g t ≠ 0) :
    ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal (‖S g x y‖ ^ 2) = ⊤ := by
  have hC := h.C_nonneg
  have hi := norm_sq_integrable h
  set R := ∫ t in Ioi (0:ℝ), ‖g t‖ ^ 2 with hR
  have hRpos : 0 < R := by
    obtain ⟨t0, ht0, hg0⟩ := hne
    rw [hR, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => by positivity) hi]
    have hU : IsOpen (Function.support (fun t => ‖g t‖ ^ 2) ∩ Ioi 0) := by
      have := (h.cont.norm.pow 2).isOpen_inter_preimage isOpen_Ioi (isOpen_compl_singleton (x := (0:ℝ)))
      rw [inter_comm]; exact this
    exact hU.measure_pos _ ⟨t0, by simpa using hg0, ht0⟩
  have e1 : ∀ x ∈ Ioi (0:ℝ), ∫⁻ y in Ioc (0:ℝ) 1, ENNReal.ofReal (‖S g x y‖ ^ 2)
      = ∑' n : ℕ, ENNReal.ofReal (‖g ((n + 1) * x)‖ ^ 2) := by
    intro x hx
    have hp := parseval h.b0 hC hx
    have hc : Continuous (fun y => ‖S g x y‖ ^ 2) := (S_cont h.b0 hC hx).norm.pow 2
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc)
      (ae_of_all _ fun _ => by positivity), ← intervalIntegral.integral_of_le zero_le_one,
      ← hp.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hp.summable]
  rw [setLIntegral_congr_fun measurableSet_Ioi e1]
  have hscale : ∀ n : ℕ, ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal (‖g ((n + 1) * x)‖ ^ 2)
      = ENNReal.ofReal (1 / ((n : ℝ) + 1) * R) := by
    intro n
    have hn : (0:ℝ) < n + 1 := by positivity
    have i := (integrableOn_Ioi_comp_mul_left_iff (fun t => ‖g t‖ ^ 2) 0 hn).2 (by simpa using hi)
    rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun _ => by positivity)]
    have := integral_comp_mul_left_Ioi (fun t => ‖g t‖ ^ 2) 0 hn
    rw [this, mul_zero, smul_eq_mul, one_div]
  rw [lintegral_tsum]
  · simp only [hscale]
    by_contra hcon
    have hs := ENNReal.summable_toReal hcon
    have hs2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
      have := hs.mul_right R⁻¹
      refine this.congr fun n => ?_
      rw [ENNReal.toReal_ofReal (by positivity)]; field_simp
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    simpa using hs2
  · intro n
    refine AEMeasurable.ennreal_ofReal ?_
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).aemeasurable
    refine ((h.cont.comp (by fun_prop) fun x hx => ?_).norm).pow 2
    have : (0:ℝ) < x := hx
    exact mem_Ioi.2 (by positivity)

/-- The two endpoints approach `0` and `1` separately. -/
def cut : Filter (ℝ × ℝ) := 𝓝[>] (0:ℝ) ×ˢ 𝓝[<] (1:ℝ)

lemma cut_ev : ∀ᶠ p : ℝ × ℝ in cut, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 1 := by
  have h1 : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a < 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))] with a h1 h2 using ⟨h1, h2⟩
  have h2 : ∀ᶠ b : ℝ in 𝓝[<] 1, b < 1 ∧ 1 / 2 < b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by norm_num : (1:ℝ) / 2 < 1))] with a h1 h2 using ⟨h1, h2⟩
  filter_upwards [h1.prod_mk h2] with p hp
  exact ⟨hp.1.1, by linarith [hp.1.2, hp.2.2], hp.2.1⟩

lemma Q_tendsto (h1 : Good C (mt f) b1 b2) (hne : ∃ t > 0, mt f t ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => ∫ y in p.1..p.2, Q f y) cut atTop := by
  have hC := h1.C_nonneg
  rw [← ENNReal.tendsto_ofReal_nhds_top]
  have hm : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (‖S (mt f) p.1 p.2‖ ^ 2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 1))) :=
    ((S_meas h1.cont h1.b0 hC _).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have top := energy_top h1 hne
  rw [lintegral_lintegral_swap hm] at top
  have hc1 : Tendsto (fun p : ℝ × ℝ => p.1) cut (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hc2 : Tendsto (fun p : ℝ × ℝ => p.2) cut (𝓝 1) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hcov : AECover (volume.restrict (Ioc (0:ℝ) 1)) cut (fun p => Ioc p.1 p.2) :=
    aecover_Ioc_of_Ioc hc1 hc2
  have : cut.IsCountablyGenerated := by unfold cut; infer_instance
  have lim := hcov.lintegral_tendsto_of_countably_generated hm.lintegral_prod_left'
  rw [top] at lim
  refine lim.congr' ?_
  filter_upwards [cut_ev] with p ⟨hp0, hpp, hp1⟩
  rw [Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc hp0.le hp1.le), intervalIntegral.integral_of_le hpp]
  have hi2 : Integrable (fun q : ℝ × ℝ => ‖S (mt f) q.1 q.2‖ ^ 2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc p.1 p.2))) := by
    have := (pr_integrable2 h1 h1 hp0 hp1).norm
    refine this.congr (ae_of_all _ fun q => ?_)
    simp only [pr_self, Complex.norm_real]
    exact Real.norm_of_nonneg (by positivity)
  have hi3 : Integrable (Q f) (volume.restrict (Ioc p.1 p.2)) := hi2.integral_prod_right
  rw [ofReal_integral_eq_lintegral_ofReal hi3
    (ae_of_all _ fun y => integral_nonneg fun _ => by positivity)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨lt_trans hp0 hy.1, lt_of_le_of_lt hy.2 hp1⟩
  have i3 : IntegrableOn (fun x => ‖S (mt f) x y‖ ^ 2) (Ioi 0) := by
    refine (pr_integrable h1 h1 hy').norm.congr (ae_of_all _ fun q => ?_)
    simp only [pr_self, Complex.norm_real]
    exact Real.norm_of_nonneg (by positivity)
  exact (ofReal_integral_eq_lintegral_ofReal i3 (ae_of_all _ fun _ => by positivity)).symm

lemma Phi_left (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (h2 : Good C (mt (mt f)) c1 c2)
    (hF : F f 0 = 0) : Tendsto (fun p : ℝ × ℝ => Phi f p.1) cut
      (𝓝 (Phi f 0 + ∫ v in Ioi (0:ℝ), P f 1 v)) := by
  have := (Phi_limit h0 h1 h2 hF (σ := 1) (by simp)).comp
    (tendsto_fst : Tendsto Prod.fst cut (𝓝[>] (0:ℝ)))
  exact this.congr fun p => by simp

lemma Phi_right (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (h2 : Good C (mt (mt f)) c1 c2)
    (hF : F f 0 = 0) : Tendsto (fun p : ℝ × ℝ => Phi f p.2) cut
      (𝓝 (Phi f 0 + ∫ v in Ioi (0:ℝ), P f (-1) v)) := by
  have hl : Tendsto (fun b : ℝ => 1 - b) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun b : ℝ => 1 - b) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have : b < 1 := hb
      exact mem_Ioi.2 (by linarith)
  have := ((Phi_limit h0 h1 h2 hF (σ := -1) (by simp)).comp hl).comp
    (tendsto_snd : Tendsto Prod.snd cut (𝓝[<] (1:ℝ)))
  refine this.congr fun p => ?_
  simp only [Function.comp]
  rw [← Phi_add_one]; congr 1; ring

/-- Real part tends to infinity, imaginary part converges. -/
lemma main_limits (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2)
    (h2 : Good C (mt (mt f)) c1 c2) (hF : F f 0 = 0) (hne : ∃ t > 0, mt f t ≠ 0) :
    Tendsto (fun p : ℝ × ℝ => (∫ y in p.1..p.2, JJ f y).re) cut atTop ∧
    Tendsto (fun p : ℝ × ℝ => (∫ y in p.1..p.2, JJ f y).im) cut
      (𝓝 (1 / (2 * π * Complex.I) * ((∫ v in Ioi (0:ℝ), P f (-1) v)
        - ∫ v in Ioi (0:ℝ), P f 1 v)).im) := by
  have hl := ((Phi_right h0 h1 h2 hF).sub (Phi_left h0 h1 h2 hF)).const_mul
    (1 / (2 * π * Complex.I))
  rw [add_sub_add_left_eq_sub] at hl
  constructor
  · have := (Q_tendsto h1 hne).atTop_add ((Complex.continuous_re.tendsto _).comp hl)
    refine this.congr' ?_
    filter_upwards [cut_ev] with p ⟨hp0, hpp, hp1⟩
    rw [JJ_eq h0 h1 h2 hp0 hpp hp1, Complex.add_re, Complex.ofReal_re]; rfl
  · refine ((Complex.continuous_im.tendsto _).comp hl).congr' ?_
    filter_upwards [cut_ev] with p ⟨hp0, hpp, hp1⟩
    rw [JJ_eq h0 h1 h2 hp0 hpp hp1, Complex.add_im, Complex.ofReal_im, zero_add]; rfl

end Part5

end W281083

namespace W281083

section Part6
open OMA.S_mo_281083_c2

variable {C : ℝ} {f a1 a2 b1 b2 c1 c2 : ℝ → ℂ}

lemma Good.of_le {C C' : ℝ} {g g1 g2 : ℝ → ℂ} (h : Good C g g1 g2) (hc : C ≤ C') :
    Good C' g g1 g2 where
  d1 := h.d1
  d2 := h.d2
  b0 t ht := (h.b0 t ht).trans (div_le_div_of_nonneg_right hc (by positivity))
  b1 t ht := (h.b1 t ht).trans (div_le_div_of_nonneg_right hc (by positivity))
  b2 t ht := (h.b2 t ht).trans (div_le_div_of_nonneg_right hc (by positivity))
  bl t ht := (h.bl t ht).trans (mul_le_mul_of_nonneg_right hc (le_of_lt ht))

lemma mt_deriv {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (mt g) (g t + t * g') t := by
  have := (Complex.ofRealCLM.hasDerivAt (x := t)).mul h
  refine this.congr_deriv ?_
  simp

lemma iter_eq (f : ℝ → ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDerivWithin j f (Ioi 0) x = iteratedDeriv j f x :=
  iteratedDerivWithin_of_isOpen isOpen_Ioi hx

/-- The analytic hypotheses give the working bounds. -/
lemma good_of_admissible (hf : Admissible f) :
    ∃ C, Good C f (deriv f) (deriv (deriv f)) ∧
      Good C (mt f) (fun t => f t + t * deriv f t)
        (fun t => 2 * deriv f t + t * deriv (deriv f) t) ∧
      Good C (mt (mt f)) (fun t => mt f t + t * (f t + t * deriv f t))
        (fun t => 2 * (f t + t * deriv f t) + t * (2 * deriv f t + t * deriv (deriv f) t)) := by
  obtain ⟨hcd, ⟨C, hC⟩, hlim, -, -⟩ := hf
  have e0 : ∀ t > 0, ‖f t‖ ≤ C / (1 + t) ^ 4 := fun t ht => by
    have := hC 0 (by norm_num) t ht
    rw [iteratedDerivWithin_zero] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  have e1 : ∀ t > 0, ‖deriv f t‖ ≤ C / (1 + t) ^ 4 := fun t ht => by
    have := hC 1 (by norm_num) t ht
    rw [iter_eq f 1 ht, iteratedDeriv_one] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  have e2 : ∀ t > 0, ‖deriv (deriv f) t‖ ≤ C / (1 + t) ^ 4 := fun t ht => by
    have := hC 2 le_rfl t ht
    rw [iter_eq f 2 ht, iteratedDeriv_succ, iteratedDeriv_one] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (e0 1 one_pos)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have d1 : ∀ t > 0, HasDerivAt f (deriv f t) t := fun t ht =>
    ((hcd.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have d2 : ∀ t > 0, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t ht => by
    have := ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1 hcd).2.2
    exact ((this.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have bl : ∀ t > 0, ‖f t‖ ≤ C * t := by
    intro t ht
    have l0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have l1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have := Complex.continuous_ofReal.tendsto 0
        rw [Complex.ofReal_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      have := hlim.mul l1
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
      field_simp
    have l2 : Tendsto (fun s => ‖f t - f s‖) (𝓝[>] 0) (𝓝 ‖f t - 0‖) :=
      (tendsto_const_nhds.sub l0).norm
    rw [sub_zero] at l2
    refine le_of_tendsto l2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs hst
    have hs : 0 < s := hs
    have hst : s < t := hst
    have := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := C)
      (fun r hr => (d1 r (lt_of_lt_of_le hs hr.1)).hasDerivWithinAt)
      (fun r hr => (e1 r (lt_of_lt_of_le hs hr.1)).trans
        (div_le_self hC0 (one_le_pow₀ (by linarith [hr.1]))))
      (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le)
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [Real.norm_of_nonneg (by linarith)]; linarith
  -- a generic comparison
  have cmp : ∀ (t : ℝ), 0 < t → ∀ (z : ℂ) (k0 k1 k2 : ℝ), 0 ≤ k0 → 0 ≤ k1 → 0 ≤ k2 →
      k0 ≤ 6 → k1 ≤ 6 → k2 ≤ 6 →
      ‖z‖ ≤ (k0 + k1 * t + k2 * t ^ 2) * (C / (1 + t) ^ 4) → ‖z‖ ≤ 6 * C / (1 + t) ^ 2 := by
    intro t ht z k0 k1 k2 _ _ _ h0 h1 h2 hz
    refine hz.trans ?_
    have : (k0 + k1 * t + k2 * t ^ 2) ≤ 6 * (1 + t) ^ 2 := by nlinarith [sq_nonneg t]
    calc _ ≤ 6 * (1 + t) ^ 2 * (C / (1 + t) ^ 4) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  have nt : ∀ t : ℝ, 0 < t → ‖(t : ℂ)‖ = t := fun t ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  refine ⟨6 * C, ⟨d1, d2, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩,
    ⟨fun t ht => mt_deriv (d1 t ht), fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_⟩, ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_⟩⟩
  · exact cmp t ht _ 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by simpa using e0 t ht)
  · exact cmp t ht _ 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by simpa using e1 t ht)
  · exact cmp t ht _ 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by simpa using e2 t ht)
  · refine (bl t ht).trans ?_
    have : 0 ≤ C * t := mul_nonneg hC0 (le_of_lt ht)
    linarith
  · have := (d1 t ht).add (mt_deriv (d2 t ht))
    exact this.congr_deriv (by ring)
  · refine cmp t ht _ 0 1 0 le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) ?_
    rw [mt, norm_mul, nt t ht]
    have := mul_le_mul_of_nonneg_left (e0 t ht) (le_of_lt ht)
    linarith
  · refine cmp t ht _ 1 1 0 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, nt t ht]
    have := mul_le_mul_of_nonneg_left (e1 t ht) (le_of_lt ht)
    linarith [e0 t ht]
  · refine cmp t ht _ 2 1 0 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) ?_
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, nt t ht, n2]
    have := mul_le_mul_of_nonneg_left (e2 t ht) (le_of_lt ht)
    linarith [e1 t ht]
  · rw [mt, norm_mul, nt t ht]
    have h1 : ‖f t‖ ≤ C := (e0 t ht).trans (div_le_self hC0 (one_le_pow₀ (by linarith)))
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt ht)
    have : 0 ≤ C * t := mul_nonneg hC0 (le_of_lt ht)
    linarith
  · exact mt_deriv (mt_deriv (d1 t ht))
  · have h1 := mt_deriv (d1 t ht)
    have h2 := (d1 t ht).add (mt_deriv (d2 t ht))
    have := h1.add (mt_deriv h2)
    refine this.congr_deriv ?_
    simp only [Pi.add_apply, mt]; ring
  · refine cmp t ht _ 0 0 1 le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [mt, mt, norm_mul, norm_mul, nt t ht]
    have := mul_le_mul_of_nonneg_left (e0 t ht) (sq_nonneg t)
    linarith
  · refine cmp t ht _ 0 2 1 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have e : mt f t + t * (f t + t * deriv f t) = 2 * (t * f t) + t * (t * deriv f t) := by
      rw [mt]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, nt t ht, n2]
    have h1 := mul_le_mul_of_nonneg_left (e0 t ht) (le_of_lt ht)
    have h2 := mul_le_mul_of_nonneg_left (e1 t ht) (sq_nonneg t)
    linarith
  · refine cmp t ht _ 2 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have e : 2 * (f t + t * deriv f t) + t * (2 * deriv f t + t * deriv (deriv f) t)
        = 2 * f t + 2 * (2 * (t * deriv f t)) + t * (t * deriv (deriv f) t) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    simp only [norm_mul, nt t ht, n2]
    have h0 := e0 t ht
    have h1 := mul_le_mul_of_nonneg_left (e1 t ht) (le_of_lt ht)
    have h2 := mul_le_mul_of_nonneg_left (e2 t ht) (sq_nonneg t)
    linarith
  · rw [mt, mt, norm_mul, norm_mul, nt t ht]
    have h1 : t * ‖f t‖ ≤ C := by
      have h2 := mul_le_mul_of_nonneg_left (e0 t ht) (le_of_lt ht)
      refine h2.trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have h3 : t ≤ (1 + t) ^ 4 := by
        have h4 : 1 + t ≤ (1 + t) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
        linarith
      nlinarith
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt ht)
    have : 0 ≤ C * t := mul_nonneg hC0 (le_of_lt ht)
    linarith

/-! ### Translation to the definitions of the statement -/

lemma four_eq (f : ℝ → ℂ) (x y : ℝ) (n : ℕ) : fourierTerm f x y n = trm f x y n := rfl

lemma weight_eq (f : ℝ → ℂ) (x y : ℝ) (n : ℕ) :
    weightedTerm f x y n = trm (mt (mt f)) x y n := by
  simp only [weightedTerm, fourierTerm, trm, mt]; push_cast; ring

lemma integrand_eq (f : ℝ → ℂ) (x y : ℝ) : integrand f x y = pr (mt (mt f)) f x y := by
  simp only [integrand, weight_eq, four_eq, pr, S, Complex.conj_tsum]

lemma innerIntegral_eq (f : ℝ → ℂ) : innerIntegral f = JJ f := by
  funext y; simp only [innerIntegral, JJ, integrand_eq]

lemma half_eq (f : ℝ → ℂ) : halfTransform f = F f := rfl

/-- `F₁ conj F`. -/
noncomputable def w (f : ℝ → ℂ) (u : ℝ) : ℂ := F (mt f) u * conj (F f u)

lemma P_sub (f : ℝ → ℂ) (σ : ℝ) {v : ℝ} (hv : 0 < v) :
    (|(-1 : ℝ)| * v ^ ((-1 : ℝ) - 1)) • (((1 / (v ^ (-1 : ℝ)) : ℝ) : ℂ) * w f (σ * v ^ (-1 : ℝ)))
      = P f σ v := by
  have e1 : v ^ (-1 : ℝ) = v⁻¹ := Real.rpow_neg_one v
  have e2 : v ^ ((-1 : ℝ) - 1) = (v ^ 2)⁻¹ := by
    rw [show ((-1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_natCast]
  rw [e1, e2, P, w, Complex.real_smul, ← div_eq_mul_inv, ← mul_assoc]
  congr 1
  have : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [abs_neg, abs_one, one_div, inv_inv]; push_cast; field_simp

lemma P_int_eq (f : ℝ → ℂ) (σ : ℝ) :
    ∫ v in Ioi (0:ℝ), P f σ v = ∫ u in Ioi (0:ℝ), ((1 / u : ℝ) : ℂ) * w f (σ * u) := by
  rw [← integral_comp_rpow_Ioi (fun u : ℝ => ((1 / u : ℝ) : ℂ) * w f (σ * u))
    (by norm_num : (-1:ℝ) ≠ 0)]
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv => (P_sub f σ hv).symm

lemma P_int_iff (f : ℝ → ℂ) (σ : ℝ) (h : IntegrableOn (P f σ) (Ioi 0)) :
    IntegrableOn (fun u : ℝ => ((1 / u : ℝ) : ℂ) * w f (σ * u)) (Ioi 0) := by
  rw [← integrableOn_Ioi_comp_rpow_iff _ (by norm_num : (-1:ℝ) ≠ 0)]
  exact h.congr_fun (fun v hv => (P_sub f σ hv).symm) measurableSet_Ioi

lemma density_eq (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (u : ℝ) :
    imagDensity f u = 2 * π * ((((1 / u : ℝ) : ℂ) * w f (1 * u)).re
      - (((1 / u : ℝ) : ℂ) * w f (-1 * u)).re) := by
  have key : ∀ u, (deriv (F f) u * conj (F f u)).im = 2 * π * (w f u).re := by
    intro u
    rw [(F_deriv h0.integrable h1.integrable u).deriv]
    have : 2 * π * Complex.I * F (mt f) u * conj (F f u) = ((2 * π : ℝ) : ℂ) * (Complex.I * w f u) := by
      rw [w]; push_cast; ring
    rw [this, Complex.im_ofReal_mul, Complex.I_mul_im]
  rw [imagDensity, half_eq, key, key, Complex.re_ofReal_mul, Complex.re_ofReal_mul, one_mul,
    neg_one_mul]
  ring

lemma density_integrable (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (hF : F f 0 = 0) :
    IntegrableOn (imagDensity f) (Ioi 0) := by
  have i1 := P_int_iff f 1 (P_integrable h0 h1 hF (by simp))
  have i2 := P_int_iff f (-1) (P_integrable h0 h1 hF (by simp))
  have := (i1.re.sub i2.re).const_mul (2 * π)
  exact this.congr (ae_of_all _ fun u => (density_eq h0 h1 u).symm)

lemma value_eq (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (hF : F f 0 = 0) :
    (1 / (2 * π * Complex.I) * ((∫ v in Ioi (0:ℝ), P f (-1) v)
        - ∫ v in Ioi (0:ℝ), P f 1 v)).im = imagValue f := by
  have i1 := P_int_iff f 1 (P_integrable h0 h1 hF (by simp))
  have i2 := P_int_iff f (-1) (P_integrable h0 h1 hF (by simp))
  have e : ∫ u in Ioi (0:ℝ), imagDensity f u = 2 * π * ((∫ v in Ioi (0:ℝ), P f 1 v).re
      - (∫ v in Ioi (0:ℝ), P f (-1) v).re) := by
    have := integral_sub i1.re i2.re
    simp only [RCLike.re_to_complex] at this
    rw [integral_congr_ae (ae_of_all _ fun u => density_eq h0 h1 u), integral_const_mul,
      this, P_int_eq, P_int_eq]
    congr 2
    · exact integral_re i1
    · exact integral_re i2
  rw [imagValue, e]
  have e2 : ∀ z : ℂ, (1 / (2 * π * Complex.I) * z).im = -(1 / (2 * π)) * z.re := by
    intro z
    have : 1 / (2 * π * Complex.I) * z = ((-(1 / (2 * π)) : ℝ) : ℂ) * (Complex.I * z) := by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp
      rw [Complex.I_sq]; ring
    rw [this, Complex.im_ofReal_mul, Complex.I_mul_im]
  rw [e2, Complex.sub_re]
  have := Real.pi_ne_zero
  field_simp; ring

lemma F_zero (hf : Admissible f) : F f 0 = 0 := by
  obtain ⟨-, -, -, this, -⟩ := hf
  simpa [F] using this

lemma mt_ne (hf : Admissible f) : ∃ t > 0, mt f t ≠ 0 := by
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, f x / (x : ℂ) ≠ 0 := hf.2.2.1.eventually_ne one_ne_zero
  obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  refine ⟨t, ht0, mul_ne_zero (by exact_mod_cast ht0.ne') fun h => ht (by rw [h, zero_div])⟩

/-! ### Real functions -/

lemma real_reflect {g : ℝ → ℂ} (hg : ∀ x > 0, (g x).im = 0) (u : ℝ) : F g (-u) = conj (F g u) := by
  rw [F, F, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  rw [Complex.conj_eq_iff_im.2 (hg t ht)]
  congr 2; push_cast; ring

lemma mt_real {g : ℝ → ℂ} (hg : ∀ x > 0, (g x).im = 0) : ∀ x > 0, (mt g x).im = 0 := fun x hx => by
  rw [mt, Complex.im_ofReal_mul, hg x hx, mul_zero]

lemma S_reflect {g : ℝ → ℂ} (hg : ∀ x > 0, (g x).im = 0) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    S g x (1 - y) = conj (S g x y) := by
  have e : S g x (1 - y) = S g x (-y) := by rw [← S_add_one g x (-y)]; congr 1; ring
  rw [e, S, S, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  simp only [trm, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  rw [Complex.conj_eq_iff_im.2 (hg _ (by positivity))]
  congr 2; push_cast; ring

lemma JJ_reflect (hg : ∀ x > 0, (f x).im = 0) (y : ℝ) : JJ f (1 - y) = conj (JJ f y) := by
  rw [JJ, JJ, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [pr, map_mul]
  rw [S_reflect hg hx, S_reflect (mt_real (mt_real hg)) hx]

lemma value_real (h0 : Good C f a1 a2) (h1 : Good C (mt f) b1 b2) (hg : ∀ x > 0, (f x).im = 0) :
    imagValue f = 0 := by
  have : ∀ u, imagDensity f u = 0 := by
    intro u
    have e : w f (-u) = conj (w f u) := by
      simp only [w, real_reflect hg, real_reflect (mt_real hg), map_mul]
    rw [density_eq h0 h1, one_mul, neg_one_mul, e, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.conj_re, sub_self, mul_zero]
  simp [imagValue, this]

end Part6

end W281083

namespace W281083

section Part7
open OMA.S_mo_281083_c2

/-! ### The example -/

noncomputable def gp (p : Polynomial ℂ) (t : ℝ) : ℂ := p.eval (t : ℂ) * Complex.exp (-(t : ℂ))

lemma gp_deriv (p : Polynomial ℂ) (t : ℝ) :
    HasDerivAt (gp p) (gp (p.derivative - p) t) t := by
  have h1 : HasDerivAt (fun t : ℝ => p.eval (t : ℂ)) (p.derivative.eval (t : ℂ)) t :=
    (p.hasDerivAt (t : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
    have := ((hasDerivAt_id (t : ℂ)).neg.cexp).comp_ofReal
    simpa using this
  refine (h1.mul h2).congr_deriv ?_
  simp only [gp, Polynomial.eval_sub]; ring

lemma gp_deriv_eq (p : Polynomial ℂ) : deriv (gp p) = gp (p.derivative - p) :=
  funext fun t => (gp_deriv p t).deriv

lemma gp_contDiff (p : Polynomial ℂ) : ContDiff ℝ (⊤ : ℕ∞) (gp p) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing p with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (gp_deriv p t).continuousAt)
  | succ n ih =>
    have := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := n) (f := gp p)).2
      ⟨fun t => (gp_deriv p t).differentiableAt, by simp, by rw [gp_deriv_eq]; exact ih _⟩
    exact_mod_cast this

lemma gp_bound (p : Polynomial ℂ) : ∃ C : ℝ, ∀ x > 0, (1 + x) ^ 4 * ‖gp p x‖ ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := hq
    refine ⟨A + B, fun x hx => ?_⟩
    have e : gp (p + q) x = gp p x + gp q x := by simp only [gp, Polynomial.eval_add]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (norm_add_le (gp p x) (gp q x))
      (by positivity : 0 ≤ (1 + x) ^ 4)
    linarith [hA x hx, hB x hx]
  | monomial n a =>
    refine ⟨‖a‖ * (Real.exp 1 * (n + 4).factorial), fun x hx => ?_⟩
    have h1 := Real.pow_div_factorial_le_exp (1 + x) (by linarith) (n + 4)
    rw [div_le_iff₀ (by positivity), Real.exp_add] at h1
    have e : ‖gp (Polynomial.monomial n a) x‖ = ‖a‖ * x ^ n * Real.exp (-x) := by
      rw [gp, Polynomial.eval_monomial, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx.le, Complex.norm_exp]
      simp
    rw [e]
    have h2 : x ^ n ≤ (1 + x) ^ n := pow_le_pow_left₀ hx.le (by linarith) n
    have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    calc (1 + x) ^ 4 * (‖a‖ * x ^ n * Real.exp (-x))
        ≤ (1 + x) ^ 4 * (‖a‖ * (1 + x) ^ n * Real.exp (-x)) := by gcongr
      _ = ‖a‖ * ((1 + x) ^ (n + 4) * Real.exp (-x)) := by ring
      _ ≤ ‖a‖ * (Real.exp 1 * Real.exp x * (n + 4).factorial * Real.exp (-x)) := by gcongr
      _ = ‖a‖ * (Real.exp 1 * (n + 4).factorial * (Real.exp x * Real.exp (-x))) := by ring
      _ = _ := by rw [h3, mul_one]

noncomputable def f0 (t : ℝ) : ℂ :=
  (t + (-7 + 15 * Complex.I) / 8 * t ^ 2 + (1 - 9 * Complex.I) / 8 * t ^ 3
    + Complex.I / 8 * t ^ 4) * Complex.exp (-(t : ℂ))

noncomputable def p0 : Polynomial ℂ := Polynomial.X
  + Polynomial.C ((-7 + 15 * Complex.I) / 8) * Polynomial.X ^ 2
  + Polynomial.C ((1 - 9 * Complex.I) / 8) * Polynomial.X ^ 3
  + Polynomial.C (Complex.I / 8) * Polynomial.X ^ 4

lemma f0_eq : f0 = gp p0 := by
  funext t; simp [f0, gp, p0]

noncomputable def rr (u : ℝ) : ℂ := 1 - 2 * π * u * Complex.I

lemma rr_re (u : ℝ) : (rr u).re = 1 := by simp [rr]

lemma rr_ne (u : ℝ) : rr u ≠ 0 := fun h => by
  have := rr_re u; rw [h] at this; simp at this

noncomputable def ek (u t : ℝ) : ℂ := Complex.exp (-(t : ℂ)) * ph u t

lemma ek_deriv (u t : ℝ) : HasDerivAt (ek u) (-(rr u) * ek u t) t := by
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
    have := ((hasDerivAt_id (t : ℂ)).neg.cexp).comp_ofReal
    simpa using this
  refine (h2.mul (ph_deriv u t)).congr_deriv ?_
  rw [ek, rr]; push_cast; ring

lemma norm_ek (u t : ℝ) : ‖ek u t‖ = Real.exp (-t) := by
  rw [ek, norm_mul, norm_ph, mul_one, Complex.norm_exp]; simp

lemma ek_integrable (k : ℕ) (u : ℝ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * ek u t) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := k + 1) (by positivity)
  refine h.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · have : Continuous (ek u) := continuous_iff_continuousAt.2 fun t => (ek_deriv u t).continuousAt
    fun_prop
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht : 0 < t := ht
    rw [norm_mul, norm_ek, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
      add_sub_cancel_right, Real.rpow_natCast, mul_comm]

lemma ek_int (k : ℕ) (u : ℝ) :
    ∫ t in Ioi (0:ℝ), (t : ℂ) ^ k * ek u t = k.factorial * (rr u)⁻¹ ^ (k + 1) := by
  have hr := rr_ne u
  have lim : ∀ k : ℕ, Tendsto (fun t : ℝ => (t : ℂ) ^ k * ek u t) atTop (𝓝 0) := by
    intro k
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [norm_mul, norm_ek, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  induction k with
  | zero =>
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (f := ek u)
      (f' := fun t => -(rr u) * ek u t) (fun t _ => ek_deriv u t)
      (Integrable.const_mul (by simpa [IntegrableOn] using ek_integrable 0 u) _)
      (by simpa using lim 0)
    rw [integral_const_mul] at h1
    have h2 : ek u 0 = 1 := by simp [ek, ph]
    rw [h2] at h1
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    field_simp
    linear_combination -h1
  | succ k ih =>
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1) * ek u t)
        (((k : ℂ) + 1) * ((t : ℂ) ^ k * ek u t) - rr u * ((t : ℂ) ^ (k + 1) * ek u t)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1)) (((k : ℂ) + 1) * (t : ℂ) ^ k) t := by
        have := (hasDerivAt_pow (k + 1) (t : ℂ)).comp_ofReal
        simpa using this
      refine (h1.mul (ek_deriv u t)).congr_deriv ?_
      ring
    have i1 := (ek_integrable k u).const_mul ((k : ℂ) + 1)
    have i2 := (ek_integrable (k + 1) u).const_mul (rr u)
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hd t)
      (i1.sub i2) (lim (k + 1))
    rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, ih] at h1
    simp only [Complex.ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, sub_zero] at h1
    have h3 := (sub_eq_zero.1 h1).symm
    refine mul_left_cancel₀ hr (h3.trans ?_)
    rw [Nat.factorial_succ, pow_succ (rr u)⁻¹ (k + 1)]; push_cast; field_simp

lemma mono_int (k : ℕ) (u : ℝ) :
    ∫ t in Ioi (0:ℝ), (t : ℂ) ^ k * Complex.exp (-(t : ℂ)) * ph u t
      = k.factorial * (rr u)⁻¹ ^ (k + 1) := by
  rw [← ek_int]; simp only [ek, mul_assoc]

lemma mono_integrable (k : ℕ) (u : ℝ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-(t : ℂ)) * ph u t) (Ioi 0) := by
  have := ek_integrable k u
  simpa only [ek, mul_assoc] using this

/-- Integrals of a polynomial of degree at most `6` against the exponential. -/
lemma four_int (k : ℕ) (a b c d : ℂ) (u : ℝ) :
    ∫ t in Ioi (0:ℝ), (a * (t : ℂ) ^ k + b * (t : ℂ) ^ (k + 1) + c * (t : ℂ) ^ (k + 2)
        + d * (t : ℂ) ^ (k + 3)) * Complex.exp (-(t : ℂ)) * ph u t
      = a * (k.factorial * (rr u)⁻¹ ^ (k + 1)) + b * ((k + 1).factorial * (rr u)⁻¹ ^ (k + 2))
        + c * ((k + 2).factorial * (rr u)⁻¹ ^ (k + 3))
        + d * ((k + 3).factorial * (rr u)⁻¹ ^ (k + 4)) := by
  have i0 := (mono_integrable k u).const_mul a
  have i1 := (mono_integrable (k + 1) u).const_mul b
  have i2 := (mono_integrable (k + 2) u).const_mul c
  have i3 := (mono_integrable (k + 3) u).const_mul d
  rw [← mono_int, ← mono_int (k + 1), ← mono_int (k + 2), ← mono_int (k + 3),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have e1 := integral_add i0 i1
  have e2 := integral_add (i0.add i1) i2
  have e3 := integral_add ((i0.add i1).add i2) i3
  simp only [Pi.add_apply] at e1 e2 e3
  rw [← e1, ← e2, ← e3]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only; ring

lemma ph_zero (t : ℝ) : ph 0 t = 1 := by simp [ph]

lemma rr_zero : rr 0 = 1 := by simp [rr]

lemma f0_admissible : Admissible f0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [f0_eq]; exact (contDiff_infty.1 (gp_contDiff p0) 2).contDiffOn
  · obtain ⟨A, hA⟩ := gp_bound p0
    obtain ⟨B, hB⟩ := gp_bound (p0.derivative - p0)
    obtain ⟨D, hD⟩ := gp_bound ((p0.derivative - p0).derivative - (p0.derivative - p0))
    refine ⟨max A (max B D), fun j hj x hx => ?_⟩
    rw [iter_eq _ _ hx, f0_eq]
    interval_cases j
    · rw [iteratedDeriv_zero]; exact (hA x hx).trans (le_max_left _ _)
    · rw [iteratedDeriv_one, gp_deriv_eq]
      exact (hB x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [iteratedDeriv_succ, iteratedDeriv_one, gp_deriv_eq, gp_deriv_eq]
      exact (hD x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hc : Continuous (fun t : ℝ => (1 + (-7 + 15 * Complex.I) / 8 * t
        + (1 - 9 * Complex.I) / 8 * t ^ 2 + Complex.I / 8 * t ^ 3) * Complex.exp (-(t : ℂ))) := by
      fun_prop
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, neg_zero, Complex.exp_zero, mul_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
    rw [f0]; field_simp
  · have := four_int 1 1 ((-7 + 15 * Complex.I) / 8) ((1 - 9 * Complex.I) / 8) (Complex.I / 8) 0
    simp only [ph_zero, rr_zero, mul_one, inv_one, one_pow, one_mul] at this
    refine Eq.trans ?_ (this.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [f0, pow_one, Nat.reduceAdd]
    · simp [Nat.factorial]; ring
  · have := four_int 3 1 ((-7 + 15 * Complex.I) / 8) ((1 - 9 * Complex.I) / 8) (Complex.I / 8) 0
    simp only [ph_zero, rr_zero, mul_one, inv_one, one_pow, one_mul] at this
    refine Eq.trans ?_ (this.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [f0, Nat.reduceAdd]; ring
    · simp [Nat.factorial]; ring

lemma F_f0 (u : ℝ) : F f0 u = (rr u)⁻¹ ^ 2 + (-7 + 15 * Complex.I) / 4 * (rr u)⁻¹ ^ 3
    + 3 * (1 - 9 * Complex.I) / 4 * (rr u)⁻¹ ^ 4 + 3 * Complex.I * (rr u)⁻¹ ^ 5 := by
  have := four_int 1 1 ((-7 + 15 * Complex.I) / 8) ((1 - 9 * Complex.I) / 8) (Complex.I / 8) u
  refine Eq.trans ?_ (this.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [f0, ph, pow_one, Nat.reduceAdd, one_mul]
  · simp [Nat.factorial]; ring

lemma F_mt_f0 (u : ℝ) : F (mt f0) u = 2 * (rr u)⁻¹ ^ 3
    + 3 * (-7 + 15 * Complex.I) / 4 * (rr u)⁻¹ ^ 4
    + 3 * (1 - 9 * Complex.I) * (rr u)⁻¹ ^ 5 + 15 * Complex.I * (rr u)⁻¹ ^ 6 := by
  have := four_int 2 1 ((-7 + 15 * Complex.I) / 8) ((1 - 9 * Complex.I) / 8) (Complex.I / 8) u
  refine Eq.trans ?_ (this.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [f0, mt, ph, Nat.reduceAdd, one_mul]; ring
  · simp [Nat.factorial]; ring

lemma rr_inv (u : ℝ) : (rr u)⁻¹ = ⟨1 / (1 + (2 * π * u) ^ 2), 2 * π * u / (1 + (2 * π * u) ^ 2)⟩ := by
  have h : (0:ℝ) < 1 + (2 * π * u) ^ 2 := by positivity
  rw [inv_eq_iff_eq_inv, eq_comm]
  refine inv_eq_of_mul_eq_one_left ?_
  apply Complex.ext
  · simp [rr]; field_simp
  · simp [rr]; field_simp; ring

/-- The real part of `F₁ conj F` for the example, in real coordinates. -/
lemma w_f0 (u x y : ℝ) (h : (rr u)⁻¹ = ⟨x, y⟩) : (w f0 u).re =
    ((⟨x, y⟩ ^ 3 * (2 + 3 * (-7 + 15 * Complex.I) / 4 * ⟨x, y⟩
      + 3 * (1 - 9 * Complex.I) * ⟨x, y⟩ ^ 2 + 15 * Complex.I * ⟨x, y⟩ ^ 3)) *
     conj (⟨x, y⟩ ^ 2 * (1 + (-7 + 15 * Complex.I) / 4 * ⟨x, y⟩
      + 3 * (1 - 9 * Complex.I) / 4 * ⟨x, y⟩ ^ 2 + 3 * Complex.I * ⟨x, y⟩ ^ 3)) : ℂ).re := by
  rw [w, F_f0, F_mt_f0, h]; congr 2
  · ring
  · congr 1; ring

lemma density_f0 (u : ℝ) (hu : 0 < u) : imagDensity f0 u =
    4 * π ^ 2 * (-3 * (2 * π * u) ^ 2 * (24 * (2 * π * u) ^ 2 - 1) / (1 + (2 * π * u) ^ 2) ^ 6) := by
  obtain ⟨C, h0, h1, -⟩ := good_of_admissible f0_admissible
  have e1 := w_f0 u _ _ (rr_inv u)
  have e2 := w_f0 (-u) _ _ (rr_inv (-u))
  rw [density_eq h0 h1, Complex.re_ofReal_mul, Complex.re_ofReal_mul, one_mul, neg_one_mul, e1, e2]
  set v := 2 * π * u with hv
  have hv' : 2 * π * -u = -v := by rw [hv]; ring
  rw [hv', neg_sq, neg_div]
  have hv0 : 0 < v := by positivity
  have h3 : 1 / u = 2 * π / v := by rw [hv]; field_simp
  rw [h3]
  have hN : 0 < 1 + v ^ 2 := by positivity
  set x := 1 / (1 + v ^ 2) with hx
  have hy : v / (1 + v ^ 2) = v * x := by rw [hx]; ring
  rw [hy]
  have hx1 : x * (1 + v ^ 2) = 1 := by rw [hx]; field_simp
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_re, Complex.div_ofNat_im]
  rw [hx]; field_simp; ring

/-- The antiderivative. -/
noncomputable def anti (v : ℝ) : ℝ := -(195 / 256) * Real.arctan v
  - v * (195 * v ^ 8 + 910 * v ^ 6 + 1664 * v ^ 4 - 1166 * v ^ 2 - 195) / (256 * (1 + v ^ 2) ^ 5)

lemma anti_deriv (v : ℝ) :
    HasDerivAt anti (-3 * v ^ 2 * (24 * v ^ 2 - 1) / (1 + v ^ 2) ^ 6) v := by
  have hN : (1 + v ^ 2) ≠ 0 := by positivity
  have p : ∀ n : ℕ, HasDerivAt (fun v : ℝ => v ^ n) (n * v ^ (n - 1)) v := fun n =>
    hasDerivAt_pow n v
  have h1 := (hasDerivAt_id v).mul (((((p 8).const_mul 195).add ((p 6).const_mul 910)).add
    ((p 4).const_mul 1664)).sub ((p 2).const_mul 1166) |>.sub_const 195)
  have h2 := (((p 2).const_add 1).pow 5).const_mul 256
  have h3 := ((Real.hasDerivAt_arctan v).const_mul (-(195 / 256))).sub
    (h1.div h2 (by
      simp only [Pi.pow_apply]; positivity))
  refine h3.congr_deriv ?_
  simp only [id, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  push_cast
  field_simp
  ring

lemma anti_lim : Tendsto anti atTop (𝓝 (-(195 / 256) * (π / 2))) := by
  have h1 : Tendsto Real.arctan atTop (𝓝 (π / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h2 : Tendsto (fun v : ℝ => v * (195 * v ^ 8 + 910 * v ^ 6 + 1664 * v ^ 4 - 1166 * v ^ 2 - 195)
      / (256 * (1 + v ^ 2) ^ 5)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun v : ℝ => 4130 * v⁻¹) ?_ (by
      simpa using tendsto_inv_atTop_zero.const_mul (4130 : ℝ))
    filter_upwards [eventually_gt_atTop 0] with v hv
    set N := 1 + v ^ 2 with hN
    have hN1 : 1 ≤ N := by rw [hN]; nlinarith [sq_nonneg v]
    have hvN : v ^ 2 ≤ N := by rw [hN]; linarith
    have q : ∀ k ≤ 4, v ^ (2 * k) ≤ N ^ 4 := fun k hk => by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (sq_nonneg v) hvN k).trans (pow_le_pow_right₀ hN1 hk)
    have q0 := q 0 (by norm_num)
    have q1 := q 1 (by norm_num)
    have q2 := q 2 (by norm_num)
    have q3 := q 3 (by norm_num)
    have q4 := q 4 (by norm_num)
    norm_num at q0 q1 q2 q3 q4
    have hp : |195 * v ^ 8 + 910 * v ^ 6 + 1664 * v ^ 4 - 1166 * v ^ 2 - 195| ≤ 4130 * N ^ 4 := by
      have : 0 ≤ v ^ 8 := by positivity
      have : 0 ≤ v ^ 6 := by positivity
      have : 0 ≤ v ^ 4 := by positivity
      have : 0 ≤ v ^ 2 := by positivity
      rw [abs_le]; constructor <;> linarith
    rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv,
      Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hv]
    have hN4 : 0 ≤ N ^ 4 := by positivity
    calc _ = v ^ 2 * |195 * v ^ 8 + 910 * v ^ 6 + 1664 * v ^ 4 - 1166 * v ^ 2 - 195| := by ring
      _ ≤ N * (4130 * N ^ 4) := mul_le_mul hvN hp (abs_nonneg _) (by positivity)
      _ ≤ 4130 * (256 * N ^ 5) := by
        have : 0 ≤ N ^ 5 := by positivity
        nlinarith
  have := (h1.const_mul (-(195 / 256))).sub h2
  rw [sub_zero] at this
  exact this

lemma value_f0 : imagValue f0 = -195 / 1024 := by
  obtain ⟨C, h0, h1, -⟩ := good_of_admissible f0_admissible
  have hi := density_integrable h0 h1 (F_zero f0_admissible)
  have hd : ∀ u : ℝ, HasDerivAt (fun u => 2 * π * anti (2 * π * u))
      (4 * π ^ 2 * (-3 * (2 * π * u) ^ 2 * (24 * (2 * π * u) ^ 2 - 1)
        / (1 + (2 * π * u) ^ 2) ^ 6)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * π)
    refine (((anti_deriv (2 * π * u)).comp u h1).const_mul (2 * π)).congr_deriv ?_
    ring
  have hl : Tendsto (fun u => 2 * π * anti (2 * π * u)) atTop
      (𝓝 (2 * π * (-(195 / 256) * (π / 2)))) :=
    (anti_lim.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π))).const_mul _
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun u _ => hd u)
    (hi.congr_fun (fun u hu => density_f0 u hu) measurableSet_Ioi) hl
  rw [imagValue, setIntegral_congr_fun measurableSet_Ioi (fun u hu => density_f0 u hu), key]
  have := Real.pi_ne_zero
  simp only [anti, mul_zero, Real.arctan_zero, zero_mul, zero_div, sub_zero]
  field_simp; norm_num

end Part7

end W281083

theorem OMA.solution : type_of% @OMA.S_mo_281083_c2.main := by
  refine ⟨fun f hf => ?_, fun f hf hr => ?_, W281083.f0, W281083.f0_admissible, ?_,
    W281083.value_f0⟩
  · obtain ⟨C, h0, h1, h2⟩ := W281083.good_of_admissible hf
    have hF := W281083.F_zero hf
    obtain ⟨lre, lim⟩ := W281083.main_limits h0 h1 h2 hF (W281083.mt_ne hf)
    rw [W281083.value_eq h0 h1 hF] at lim
    have hC := h0.C_nonneg
    rw [W281083.innerIntegral_eq]
    have hcut : OMA.S_mo_281083_c2.cutoffs = W281083.cut := rfl
    rw [hcut]
    have noI : ¬ ∃ I : ℂ, Tendsto (fun p : ℝ × ℝ => ∫ y in p.1..p.2, W281083.JJ f y)
        W281083.cut (𝓝 I) := by
      rintro ⟨I, hI⟩
      have : W281083.cut.NeBot := by unfold W281083.cut; infer_instance
      exact not_tendsto_nhds_of_tendsto_atTop lre I.re ((Complex.continuous_re.tendsto _).comp hI)
    refine ⟨fun y hy => ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩,
      fun a b ha hab hb => W281083.JJ_integrable h0 h2 ha hab hb, lre, fun hi => noI ?_, noI,
      W281083.density_integrable h0 h1 hF, lim⟩
    · simp only [W281083.weight_eq]
      exact W281083.trm_summable_norm h2.b0 hC hx y
    · exact W281083.trm_summable_norm h0.b0 hC hx y
    · simp only [W281083.integrand_eq]
      exact W281083.pr_integrable h2 h0 hy
    · have hc1 : Tendsto (fun p : ℝ × ℝ => p.1) W281083.cut (𝓝 0) :=
        tendsto_fst.mono_right nhdsWithin_le_nhds
      have hc2 : Tendsto (fun p : ℝ × ℝ => p.2) W281083.cut (𝓝 1) :=
        tendsto_snd.mono_right nhdsWithin_le_nhds
      have hcov : AECover (volume.restrict (Ioo (0:ℝ) 1)) W281083.cut (fun p => Ioc p.1 p.2) :=
        aecover_Ioo_of_Ioc hc1 hc2
      have : W281083.cut.IsCountablyGenerated := by unfold W281083.cut; infer_instance
      refine ⟨_, (hcov.integral_tendsto_of_countably_generated hi).congr' ?_⟩
      filter_upwards [W281083.cut_ev] with p hp
      have hs : Ioc p.1 p.2 ⊆ Ioo 0 1 := fun y hy =>
        ⟨lt_trans hp.1 hy.1, lt_of_le_of_lt hy.2 hp.2.2⟩
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hs,
        intervalIntegral.integral_of_le hp.2.1]
  · obtain ⟨C, h0, h1, -⟩ := W281083.good_of_admissible hf
    refine ⟨fun y => ?_, W281083.value_real h0 h1 hr⟩
    rw [W281083.innerIntegral_eq]
    exact W281083.JJ_reflect hr y
  · rw [W281083.f0_eq]; exact W281083.gp_contDiff _

import OMAStatements.S_arxiv_2006_11762_c2
import Mathlib

/-!
Proof of arxiv-2006.11762-c2: uniform L^p - L^q bounds for the Hermite spectral projections on R^2.

Source of the statement: E. Jeong, S. Lee, J. Ryu, Hermite spectral projection operator,
https://arxiv.org/abs/2006.11762, the case d = 2 of Theorem 1.2. As in the paper, the estimate is
deduced by duality from the uniform bound of the diagonal kernel (the L^1 - L^infinity bound, which
the paper quotes from Thangavelu). The proof of that kernel bound below is self-contained:
the kernel is e^(-s) times an alternating sum of Laguerre polynomials in s = |x|^2 (obtained from a
formal generating function), and it is bounded with two monotone quantities for its differential
equation, together with an exponential moment bound for the mass near the sphere |x|^2 = lambda.
-/

open Filter Topology
section
open Set

/-- antitone on a half line with limit 0 at infinity is nonnegative -/
lemma aux_nonneg_of_deriv {F F' : ℝ → ℝ} {a : ℝ} (hd : ∀ t, HasDerivAt F (F' t) t)
    (hn : ∀ t, a ≤ t → F' t ≤ 0) (hl : Tendsto F atTop (𝓝 0)) : ∀ t, a ≤ t → 0 ≤ F t := by
  intro t ht
  have hanti : AntitoneOn F (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]; exact hn x (le_of_lt hx)
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  exact hanti (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs

lemma aux_anti {F F' : ℝ → ℝ} {a b : ℝ} (hd : ∀ t, HasDerivAt F (F' t) t)
    (hn : ∀ t, a ≤ t → t ≤ b → F' t ≤ 0) : ∀ s t, a ≤ s → s ≤ t → t ≤ b → F t ≤ F s := by
  intro s t hs hst ht
  have hanti : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv]; exact hn x hx.1.le hx.2.le
  exact hanti ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst

set_option maxHeartbeats 2000000 in
/-- The analytic core. `lam = 2 n`, `y` the radial profile, `v = y'`, `W = (t v)'`. -/
lemma aux_core (n : ℝ) (hn : 2 ≤ n) (y v v1 W M : ℝ → ℝ) 
    (hM : ∀ t, M t = W t + (2 * n - t) * y t)
    (hy : ∀ t, HasDerivAt y (v t) t) (hv : ∀ t, HasDerivAt v (v1 t) t)
    (hW : ∀ t, W t = v t + t * v1 t)
    (hW' : ∀ t, HasDerivAt W (-(2 * n - t) * v t) t)
    (hpos : ∀ t, 0 ≤ t → 0 ≤ y t) (hW0 : W 0 ^ 2 = n ^ 2) (hM0 : M 0 = n)
    (lM : Tendsto M atTop (𝓝 0)) (ltv : Tendsto (fun t => t * v t) atTop (𝓝 0))
    (lL : Tendsto (fun t => (t * v t) ^ 2 + (2 * n - t) * t * y t ^ 2 - 2 * t * M t * y t - M t ^ 2)
      atTop (𝓝 0))
    (hch : ∀ b : ℝ, 0 < b → b ≤ 2 / 3 → ∀ t, 0 ≤ t →
      Real.exp (b * t) * M t ≤ Real.exp (2 * n * (b + 2 * b ^ 3)) / (2 * b)) :
    ∀ t, 0 ≤ t → y t ≤ 34 * Real.exp 23 := by
  have hM' : ∀ t, HasDerivAt M (-y t) t := by
    intro t
    have h1 : HasDerivAt (fun t => W t + (2 * n - t) * y t)
        (-(2 * n - t) * v t + ((0 - 1) * y t + (2 * n - t) * v t)) t :=
      (hW' t).add ((((hasDerivAt_const t (2 * n)).sub (hasDerivAt_id t))).mul (hy t))
    have h2 : M = fun t => W t + (2 * n - t) * y t := funext hM
    rw [h2]; convert h1 using 1; ring
  have hMnn : ∀ t, 0 ≤ t → 0 ≤ M t :=
    aux_nonneg_of_deriv hM' (fun t ht => by have := hpos t ht; linarith) lM
  have hManti : ∀ s t, 0 ≤ s → s ≤ t → M t ≤ M s := fun s t hs hst =>
    aux_anti (a := 0) (b := t) hM' (fun x hx _ => by have := hpos x hx; linarith) s t hs hst le_rfl
  have htv : ∀ t, HasDerivAt (fun t => t * v t) (W t) t := by
    intro t
    have h : HasDerivAt (fun t => t * v t) (1 * v t + t * v1 t) t := (hasDerivAt_id' t).mul (hv t)
    rw [hW t]; exact h.congr_deriv (by ring)
  -- energy
  have hE : ∀ t, 0 ≤ t → t ≤ 2 * n → W t ^ 2 ≤ n ^ 2 := by
    intro t ht ht2
    have hd : ∀ t, HasDerivAt (fun t => W t ^ 2 + (2 * n - t) * ((t * v t) * v t))
        (-(2 * n) * v t ^ 2) t := by
      intro t
      have h0 : HasDerivAt (fun t => 2 * n - t) (0 - 1) t :=
        (hasDerivAt_const t (2 * n)).sub (hasDerivAt_id' t)
      have h1 : HasDerivAt (fun t => W t ^ 2 + (2 * n - t) * ((t * v t) * v t))
        (((2 : ℕ) : ℝ) * W t ^ (2 - 1) * (-(2 * n - t) * v t) + ((0 - 1) * ((t * v t) * v t)
          + (2 * n - t) * (W t * v t + (t * v t) * v1 t))) t :=
        ((hW' t).pow 2).add (h0.mul ((htv t).mul (hv t)))
      have h2 := hW t
      refine h1.congr_deriv ?_
      have h3 : t * v1 t = W t - v t := by linarith
      have h4 : t * v t * v1 t = v t * (W t - v t) := by rw [← h3]; ring
      rw [h4]; push_cast; ring
    have h := aux_anti (a := 0) (b := t) hd (fun x _ _ => by nlinarith [sq_nonneg (v x)]) 0 t le_rfl ht le_rfl
    simp only [zero_mul, mul_zero, add_zero] at h
    have : 0 ≤ (2 * n - t) * (t * v t * v t) := by
      have : t * v t * v t = t * v t ^ 2 := by ring
      rw [this]; have := sq_nonneg (v t); have h3 : 0 ≤ 2 * n - t := by linarith
      positivity
    linarith
  have hsmall : ∀ t, 0 ≤ t → t ≤ n → y t ≤ 2 := by
    intro t ht htn
    have h1 := hE t ht (by linarith)
    have h2 : -n ≤ W t := (abs_le_of_sq_le_sq' h1 (by linarith)).1
    have h3 := hManti 0 t le_rfl ht
    rw [hM0] at h3
    have h4 := hM t
    have h5 := hpos t ht
    nlinarith
  -- the second monotone quantity
  have hL : ∀ t, 0 ≤ t →
      (t * v t) ^ 2 + (2 * n - t) * t * y t ^ 2 ≤ 2 * t * M t * y t + M t ^ 2 := by
    intro t ht
    have hd : ∀ t, HasDerivAt (fun t => -((t * v t) ^ 2 + (2 * n - t) * t * y t ^ 2
        - 2 * t * M t * y t - M t ^ 2)) (-(2 * n * y t ^ 2)) t := by
      intro t
      have h0 : HasDerivAt (fun t => 2 * n - t) (0 - 1) t :=
        (hasDerivAt_const t (2 * n)).sub (hasDerivAt_id' t)
      have h1 : HasDerivAt (fun t => -((t * v t) ^ 2 + (2 * n - t) * t * y t ^ 2
        - 2 * t * M t * y t - M t ^ 2))
        (-(((2 : ℕ) : ℝ) * (t * v t) ^ (2 - 1) * W t + (((0 - 1) * t + (2 * n - t) * 1) * y t ^ 2
          + (2 * n - t) * t * (((2 : ℕ) : ℝ) * y t ^ (2 - 1) * v t))
          - (((2 * 1) * M t + (2 * t) * (-y t)) * y t + (2 * t * M t) * v t)
          - ((2 : ℕ) : ℝ) * M t ^ (2 - 1) * (-y t))) t :=
        ((((htv t).pow 2).add ((h0.mul (hasDerivAt_id' t)).mul ((hy t).pow 2))).sub
          ((((hasDerivAt_id' t).const_mul 2).mul (hM' t)).mul (hy t))).sub ((hM' t).pow 2) |>.neg
      refine h1.congr_deriv ?_
      have h2 := hM t
      have h3 : W t = M t - (2 * n - t) * y t := by linarith
      rw [h3]; push_cast; ring
    have h := aux_nonneg_of_deriv (a := 0) hd (fun x _ => by nlinarith [sq_nonneg (y x)])
      (by simpa using lL.neg) t ht
    linarith
  -- mass bound
  have hmass : ∀ R : ℝ, 3 / 2 ≤ R → 2 * n ≤ R ^ 3 → R ≤ 2 * n → M (2 * n - R) ≤ 11 * R := by
    intro R hR hR3 hRn
    have hR0 : 0 < R := by linarith
    have h1 := hch R⁻¹ (by positivity) (by rw [inv_le_comm₀ hR0 (by norm_num)]; linarith) (2 * n - R) (by linarith)
    have h2 : R⁻¹ * (2 * n - R) = 2 * n * R⁻¹ - 1 := by field_simp
    have h3 : 2 * n * (R⁻¹ + 2 * R⁻¹ ^ 3) = 2 * n * R⁻¹ - 1 + (1 + 4 * n * R⁻¹ ^ 3) := by ring
    have h4 : 4 * n * R⁻¹ ^ 3 ≤ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
    rw [h2, h3, Real.exp_add, mul_div_assoc] at h1
    have h5 := le_of_mul_le_mul_left h1 (Real.exp_pos _)
    have h6 : Real.exp (1 + 4 * n * R⁻¹ ^ 3) ≤ 22 := by
      calc Real.exp (1 + 4 * n * R⁻¹ ^ 3) ≤ Real.exp 3 := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.72 ^ 3 := by gcongr; linarith [Real.exp_one_lt_d9]
        _ ≤ 22 := by norm_num
    have h7 : Real.exp (1 + 4 * n * R⁻¹ ^ 3) / (2 * R⁻¹) ≤ 11 * R := by
      rw [div_le_iff₀ (by positivity)]
      have : 11 * R * (2 * R⁻¹) = 22 := by field_simp; norm_num
      linarith
    linarith
  -- the scale
  obtain ⟨R0, hR0p, hR0⟩ : ∃ R : ℝ, 0 < R ∧ R ^ 3 = 2 * n := by
    refine ⟨(2 * n) ^ ((1 : ℝ) / 3), by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hR1 : 3 / 2 ≤ R0 := by
    by_contra h; push Not at h
    have : R0 ^ 3 < (3 / 2) ^ 3 := by gcongr
    norm_num at this; linarith
  have hR2 : R0 ≤ n := by nlinarith [sq_nonneg (R0 - 3/2), mul_pos hR0p hR0p]
  have hmid : ∀ t, n ≤ t → t ≤ 2 * n - R0 → y t ≤ 33 := by
    intro t ht1 ht2
    have ht0 : 0 < t := by linarith
    have hRR : R0 ≤ 2 * n - t := by linarith
    have h1 := hmass (2 * n - t) (by linarith) (hR0.symm.le.trans (by gcongr)) (by linarith)
    rw [show 2 * n - (2 * n - t) = t by ring] at h1
    have h2 := hL t ht0.le
    have h3 := hMnn t ht0.le
    have h4 := hpos t ht0.le
    set R := 2 * n - t with hRdef
    have hRp : 0 < R := by linarith
    have h5 : R * t * y t ^ 2 ≤ 2 * t * (11 * R) * y t + (11 * R) ^ 2 := by
      have : 2 * t * M t * y t ≤ 2 * t * (11 * R) * y t := by gcongr
      have : M t ^ 2 ≤ (11 * R) ^ 2 := by gcongr
      nlinarith [sq_nonneg (t * v t)]
    have h6 : (11 * R) ^ 2 ≤ 121 * (R * t) := by nlinarith
    have h7 : (R * t) * y t ^ 2 ≤ (R * t) * (22 * y t + 121) := by nlinarith
    have h8 := le_of_mul_le_mul_left h7 (by positivity)
    nlinarith
  have hedge : ∀ t, 2 * n - R0 ≤ t → t ≤ 2 * n → y t + 1 ≤ 34 * Real.exp 23 := by
    intro t ht1 ht2
    have hvb : ∀ s, 2 * n - R0 ≤ s → s ≤ 2 * n → v s ≤ 23 / R0 * (y s + 1) := by
      intro s hs1 hs2
      have hs0 : 0 < s := by linarith
      have hsn : n ≤ s := by linarith
      have h2 := hL s hs0.le
      have h3 := hMnn s hs0.le
      have h4 := hpos s hs0.le
      have h5 : M s ≤ 11 * R0 := (hManti (2 * n - R0) s (by linarith) hs1).trans
        (hmass R0 hR1 hR0.ge (by linarith))
      have h6 : R0 * M s ≤ 22 / R0 * s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR0p]
        calc R0 * M s * R0 ≤ R0 * (11 * R0) * R0 := by gcongr
          _ = 11 * R0 ^ 3 := by ring
          _ ≤ 22 * s := by rw [hR0]; linarith
      have h7 : M s ≤ 22 / R0 ^ 2 * s := by
        have : 22 / R0 ^ 2 * s = (22 / R0 * s) / R0 := by field_simp
        rw [this, le_div_iff₀ hR0p]; linarith
      set c := 22 / R0 ^ 2 with hc
      have hcpos : 0 < c := by positivity
      have hc10 : c ≤ 22 := by
        rw [hc]; apply div_le_self (by norm_num); nlinarith
      have h8 : (s * v s) ^ 2 ≤ 2 * s * (c * s) * y s + (c * s) ^ 2 := by
        have a1 : 2 * s * M s * y s ≤ 2 * s * (c * s) * y s := by gcongr
        have a2 : M s ^ 2 ≤ (c * s) ^ 2 := by gcongr
        have a3 : 0 ≤ (2 * n - s) * s * y s ^ 2 := by
          have : 0 ≤ 2 * n - s := by linarith
          positivity
        linarith
      have h9 : s ^ 2 * v s ^ 2 ≤ s ^ 2 * (2 * c * y s + c ^ 2) := by nlinarith
      have h10 := le_of_mul_le_mul_left h9 (by positivity)
      have h11 : v s ^ 2 ≤ (23 / R0 * (y s + 1)) ^ 2 := by
        have e1 : (23 / R0 * (y s + 1)) ^ 2 = c * (529 / 22) * (y s + 1) ^ 2 := by
          rw [hc]; field_simp; norm_num
        rw [e1]
        have e2 : 2 * c * y s + c ^ 2 ≤ c * (2 * y s + 22) := by nlinarith
        have e3 : 2 * y s + 22 ≤ (529 / 22) * (y s + 1) ^ 2 := by nlinarith
        calc v s ^ 2 ≤ c * (2 * y s + 22) := h10.trans e2
          _ ≤ c * ((529 / 22) * (y s + 1) ^ 2) := by gcongr
          _ = _ := by ring
      exact (abs_le_of_sq_le_sq' h11 (by positivity)).2
    have hd : ∀ s, HasDerivAt (fun s => (y s + 1) * Real.exp (-(23 / R0) * s))
        (v s * Real.exp (-(23 / R0) * s) + (y s + 1) * (Real.exp (-(23 / R0) * s) * (-(23 / R0)))) s := by
      intro s
      have h1 : HasDerivAt (fun s => -(23 / R0) * s) (-(23 / R0)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(23 / R0))
      exact ((hy s).add_const 1).mul h1.exp
    have h := aux_anti (a := 2 * n - R0) (b := 2 * n) hd (fun s h1 h2 => by
      have h3 := hvb s h1 h2
      have h4 := Real.exp_pos (-(23 / R0) * s)
      have : v s * Real.exp (-(23 / R0) * s) + (y s + 1) * (Real.exp (-(23 / R0) * s) * (-(23 / R0)))
        = (v s - 23 / R0 * (y s + 1)) * Real.exp (-(23 / R0) * s) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h4.le) (2 * n - R0) t le_rfl ht1 ht2
    have h2 := hmid (2 * n - R0) (by linarith) le_rfl
    have h3 : (y t + 1) ≤ (y (2 * n - R0) + 1) *
        (Real.exp (-(23 / R0) * (2 * n - R0)) * Real.exp ((23 / R0) * t)) := by
      have h4 := mul_le_mul_of_nonneg_right h (Real.exp_pos ((23 / R0) * t)).le
      rw [mul_assoc, ← Real.exp_add, show -(23 / R0) * t + 23 / R0 * t = 0 by ring, Real.exp_zero,
        mul_one] at h4
      linarith
    rw [← Real.exp_add] at h3
    have h5 : -(23 / R0) * (2 * n - R0) + 23 / R0 * t ≤ 23 := by
      have : -(23 / R0) * (2 * n - R0) + 23 / R0 * t = 23 / R0 * (t - (2 * n - R0)) := by ring
      rw [this, div_mul_eq_mul_div, div_le_iff₀ hR0p]; nlinarith
    have h6 := hpos (2 * n - R0) (by linarith)
    calc y t + 1 ≤ _ := h3
      _ ≤ 34 * Real.exp 23 := by
        gcongr
        linarith
  have hbig : ∀ t, 2 * n ≤ t → y t ≤ y (2 * n) := by
    intro t ht
    have hvn : ∀ s, 2 * n ≤ s → v s ≤ 0 := by
      intro s hs
      have h1 := aux_nonneg_of_deriv (a := 2 * n) (F := fun s => -(s * v s)) (fun s => (htv s).neg)
        (fun x hx => by
          have h2 := hM x
          have h3 := hpos x (by linarith)
          have h4 := hMnn x (by linarith)
          nlinarith) (by simpa using ltv.neg) s hs
      have hs0 : 0 < s := by linarith
      by_contra hc; push Not at hc
      have := mul_pos hs0 hc
      linarith
    exact aux_anti (a := 2 * n) (b := t) hy (fun x hx _ => hvn x hx) (2 * n) t le_rfl ht le_rfl
  have he : (1 : ℝ) ≤ Real.exp 23 := Real.one_le_exp (by norm_num)
  intro t ht
  rcases le_total t n with h1 | h1
  · linarith [hsmall t ht h1]
  rcases le_total t (2 * n - R0) with h2 | h2
  · linarith [hmid t h1 h2]
  rcases le_total t (2 * n) with h3 | h3
  · linarith [hedge t h2 h3]
  · linarith [hbig t h3, hedge (2 * n) (by linarith) le_rfl]

end
open Polynomial MeasureTheory

/-- `lag j (t) = L_j(2 t)` -/
noncomputable def lag : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 - 2 * X
  | (n + 2) => C (1 / ((n : ℝ) + 2)) * ((C (2 * (n : ℝ) + 3) - 2 * X) * lag (n + 1)
      - C ((n : ℝ) + 1) * lag n)

lemma lag_rec (n : ℕ) (t : ℝ) : ((n : ℝ) + 2) * (lag (n + 2)).eval t =
    (2 * n + 3 - 2 * t) * (lag (n + 1)).eval t - (n + 1) * (lag n).eval t := by
  have : ((n : ℝ) + 2) ≠ 0 := by positivity
  simp only [lag, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat]
  field_simp

lemma lag_deriv (n : ℕ) (t : ℝ) :
    (t * (derivative (lag (n + 1))).eval t = (n + 1) * ((lag (n + 1)).eval t - (lag n).eval t)) ∧
    (derivative (lag (n + 1))).eval t = (derivative (lag n)).eval t - 2 * (lag n).eval t := by
  induction n with
  | zero => simp [lag]; try ring
  | succ n ih =>
    obtain ⟨h1, h3⟩ := ih
    have h2 := lag_rec n t
    have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hd : ((n : ℝ) + 2) * (derivative (lag (n + 2))).eval t =
      (2 * n + 3 - 2 * t) * (derivative (lag (n + 1))).eval t - 2 * (lag (n + 1)).eval t
        - (n + 1) * (derivative (lag n)).eval t := by
      simp only [lag, derivative_mul, derivative_sub, derivative_C, derivative_X, eval_mul, eval_sub,
        eval_C, eval_X, eval_ofNat, eval_add, derivative_ofNat, eval_zero, eval_one]
      field_simp; ring
    have h3' : (derivative (lag (n + 2))).eval t
        = (derivative (lag (n + 1))).eval t - 2 * (lag (n + 1)).eval t := by
      apply mul_left_cancel₀ hn
      rw [hd]
      have : (derivative (lag n)).eval t = (derivative (lag (n + 1))).eval t + 2 * (lag n).eval t := by
        linarith
      rw [this]
      linear_combination (-2) * h1
    refine ⟨?_, h3'⟩
    push_cast
    rw [show n + 1 + 1 = n + 2 from rfl, h3']
    linear_combination h1 - h2

lemma lag_zero (n : ℕ) : (lag n).eval 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [lag]
    | 1 => simp [lag]
    | (n + 2) =>
      have h := lag_rec n 0
      rw [ih (n + 1) (by omega), ih n (by omega)] at h
      have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn
      rw [h]; ring

/-- `q k (s) = ∑_{j ≤ k} (-1)^j L_j(2 s)` -/
noncomputable def qq (k : ℕ) : ℝ[X] := ∑ j ∈ Finset.range (k + 1), (-1) ^ j * lag j

lemma qq_succ (k : ℕ) : qq (k + 1) = qq k + (-1) ^ (k + 1) * lag (k + 1) := by
  rw [qq, Finset.sum_range_succ]; rfl

lemma qq_deriv (k : ℕ) (t : ℝ) : (derivative (qq k)).eval t - (qq k).eval t =
    (-1) ^ k * (derivative (lag (k + 1))).eval t / 2 := by
  induction k with
  | zero => simp [qq, lag]
  | succ k ih =>
    rw [qq_succ]
    have h := (lag_deriv (k + 1) t).2
    have hd : derivative ((-1 : ℝ[X]) ^ (k + 1)) = 0 := by
      rw [show (-1 : ℝ[X]) ^ (k + 1) = C ((-1) ^ (k + 1)) by simp]; exact derivative_C
    simp only [derivative_add, derivative_mul, hd, eval_add, eval_mul, eval_pow, eval_neg, eval_one,
      zero_mul, zero_add]
    rw [h]
    linear_combination ih

lemma poly_exp_tendsto (p : ℝ[X]) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => p.eval t * Real.exp (-(c * t))) atTop (𝓝 0) := by
  have h := ((p.comp (C c⁻¹ * X)).tendsto_div_exp_atTop).comp (tendsto_id.const_mul_atTop hc)
  refine h.congr fun t => ?_
  simp only [Function.comp, eval_comp, eval_mul, eval_C, eval_X, id]
  rw [Real.exp_neg, div_eq_mul_inv, inv_mul_cancel_left₀ hc.ne']

lemma qq_zero (k : ℕ) : (qq k).eval 0 = (1 + (-1) ^ k) / 2 := by
  induction k with
  | zero => simp [qq, lag]
  | succ k ih =>
    rw [qq_succ, eval_add, ih, eval_mul, lag_zero]
    have : ((-1 : ℝ[X]) ^ (k + 1)).eval 0 = (-1) ^ (k + 1) := by simp
    rw [this, pow_succ]; ring

/-- the radial profile -/
noncomputable def yy (k : ℕ) (t : ℝ) : ℝ := (qq k).eval t * Real.exp (-t)

noncomputable def vv (k : ℕ) (t : ℝ) : ℝ :=
  (-1) ^ k * (derivative (lag (k + 1))).eval t / 2 * Real.exp (-t)

lemma hasDerivAt_expneg (t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_neg' t).exp

lemma yy_deriv (k : ℕ) (t : ℝ) : HasDerivAt (yy k) (vv k t) t := by
  refine (((qq k).hasDerivAt t).mul (hasDerivAt_expneg t)).congr_deriv ?_
  have := qq_deriv k t
  rw [vv, ← this]; ring

lemma vv_rel (k : ℕ) (t : ℝ) : vv (k + 1) t + vv k t = -yy (k + 1) t + yy k t := by
  have h := (lag_deriv (k + 1) t).2
  simp only [vv, yy, qq_succ, eval_add, eval_mul, eval_pow, eval_neg, eval_one]
  rw [h, pow_succ]; ring

/-- tail Laplace transform -/
noncomputable def zz (b : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => Real.exp (b * t) * Real.exp (-t) / (1 - b)
  | (k + 1) => fun t => (1 + b) / (1 - b) * zz b k t
      + Real.exp (b * t) * (yy (k + 1) t + yy k t) / (1 - b)

lemma hasDerivAt_expb (b t : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (b * t))
    (b * Real.exp (b * t)) t := by
  have h : HasDerivAt (fun t : ℝ => b * t) b t := by simpa using (hasDerivAt_id' t).const_mul b
  exact h.exp.congr_deriv (by ring)

lemma zz_deriv {b : ℝ} (hb : b < 1) (k : ℕ) (t : ℝ) :
    HasDerivAt (zz b k) (-(Real.exp (b * t) * yy k t)) t := by
  have hb' : 1 - b ≠ 0 := by linarith
  induction k with
  | zero =>
    refine (((hasDerivAt_expb b t).mul (hasDerivAt_expneg t)).div_const (1 - b)).congr_deriv ?_
    simp [yy, qq, lag]; field_simp; ring
  | succ k ih =>
    refine ((ih.const_mul ((1 + b) / (1 - b))).add (((hasDerivAt_expb b t).mul
      ((yy_deriv (k + 1) t).add (yy_deriv k t))).div_const (1 - b))).congr_deriv ?_
    have h := vv_rel k t
    simp only [Pi.add_apply]
    rw [h]; field_simp; ring

lemma zz_zero {b : ℝ} (hb0 : 0 < b) (hb : b < 1) (k : ℕ) :
    zz b k 0 = (((1 + b) / (1 - b)) ^ (k + 1) - 1) / (2 * b) := by
  have hb' : 1 - b ≠ 0 := by linarith
  induction k with
  | zero => simp [zz]; field_simp; ring
  | succ k ih =>
    have h1 : yy (k + 1) 0 + yy k 0 = 1 := by
      simp only [yy, qq_zero, neg_zero, Real.exp_zero, pow_succ]; ring
    simp only [zz]
    rw [ih, h1, pow_succ _ (k + 1)]
    simp only [mul_zero, Real.exp_zero]
    have h2 : (1 + b) / (1 - b) = 1 + 2 * b / (1 - b) := by field_simp; ring
    generalize hz : ((1 + b) / (1 - b)) ^ (k + 1) = z
    field_simp; ring

lemma yy_exp_lim {b : ℝ} (hb : b < 1) (p : ℝ[X]) :
    Tendsto (fun t => Real.exp (b * t) * (p.eval t * Real.exp (-t))) atTop (𝓝 0) := by
  refine (poly_exp_tendsto p (c := 1 - b) (by linarith)).congr fun t => ?_
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

lemma zz_lim {b : ℝ} (hb : b < 1) (k : ℕ) : Tendsto (zz b k) atTop (𝓝 0) := by
  induction k with
  | zero =>
    have := (yy_exp_lim hb 1).div_const (1 - b)
    simpa [zz] using this
  | succ k ih =>
    have h := (ih.const_mul ((1 + b) / (1 - b))).add
      (((yy_exp_lim hb (qq (k + 1))).add (yy_exp_lim hb (qq k))).div_const (1 - b))
    simp only [mul_zero, add_zero, zero_div] at h
    refine h.congr fun t => ?_
    simp only [zz, yy]; ring

lemma zeta_le {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 2 / 3) :
    (1 + b) / (1 - b) ≤ Real.exp (2 * (b + 2 * b ^ 3)) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 2 * (b + 2 * b ^ 3)) (by positivity)
  refine le_trans ?_ h
  rw [div_le_iff₀ (by linarith)]
  have h1 : 0 ≤ 2 + 4 * b - 8 * b ^ 2 + 8 * b ^ 3 - 8 * b ^ 4 := by
    have : 0 ≤ b ^ 3 := by positivity
    nlinarith [mul_nonneg this (by linarith : 0 ≤ 1 - b)]
  have h2 : 0 ≤ b ^ 3 * (2 + 4 * b - 8 * b ^ 2 + 8 * b ^ 3 - 8 * b ^ 4) := by positivity
  nlinarith

noncomputable def WW (k : ℕ) (t : ℝ) : ℝ :=
  -((-1) ^ k * ((k : ℝ) + 1) / 2 * ((lag k).eval t + (lag (k + 1)).eval t)) * Real.exp (-t)

noncomputable def MM (k : ℕ) (t : ℝ) : ℝ := WW k t + (2 * ((k : ℝ) + 1) - t) * yy k t

noncomputable def vv1 (k : ℕ) (t : ℝ) : ℝ :=
  (-1) ^ k / 2 * ((derivative (derivative (lag (k + 1)))).eval t
    - (derivative (lag (k + 1))).eval t) * Real.exp (-t)

lemma vv_deriv (k : ℕ) (t : ℝ) : HasDerivAt (vv k) (vv1 k t) t := by
  refine ((((derivative (lag (k + 1))).hasDerivAt t).const_mul ((-1) ^ k)).div_const 2 |>.mul
    (hasDerivAt_expneg t)).congr_deriv ?_
  rw [vv1]; ring

lemma WW_eq (k : ℕ) (t : ℝ) : WW k t = vv k t + t * vv1 k t := by
  have hp : X * derivative (lag (k + 1)) = C ((k : ℝ) + 1) * (lag (k + 1) - lag k) := by
    apply Polynomial.funext; intro x
    simpa using (lag_deriv k x).1
  have h1 := congrArg (fun p => (derivative p).eval t) hp
  simp only [derivative_mul, derivative_X, derivative_C, derivative_sub, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, eval_one, eval_zero, one_mul, zero_mul, zero_add] at h1
  obtain ⟨h2, h3⟩ := lag_deriv k t
  simp only [WW, vv, vv1]
  rw [h3] at h1 h2 ⊢
  linear_combination (-(-1) ^ k / 2 * Real.exp (-t)) * (h1 - h2)

lemma WW_deriv (k : ℕ) (t : ℝ) : HasDerivAt (WW k) (-(2 * ((k : ℝ) + 1) - t) * vv k t) t := by
  refine (((((lag k).hasDerivAt t).add ((lag (k + 1)).hasDerivAt t)).const_mul
    ((-1) ^ k * ((k : ℝ) + 1) / 2)).neg.mul (hasDerivAt_expneg t)).congr_deriv ?_
  obtain ⟨h2, h3⟩ := lag_deriv k t
  simp only [vv, Pi.add_apply, Pi.neg_apply]
  rw [h3] at h2 ⊢
  linear_combination (-(-1) ^ k / 2 * Real.exp (-t)) * h2

lemma poly_lim (p : ℝ[X]) : Tendsto (fun t => p.eval t * Real.exp (-t)) atTop (𝓝 0) := by
  simpa using poly_exp_tendsto p one_pos

/-- polynomial part of `MM` -/
noncomputable def Mp (k : ℕ) : ℝ[X] :=
  -(C ((-1) ^ k * ((k : ℝ) + 1) / 2) * (lag k + lag (k + 1))) + (C (2 * ((k : ℝ) + 1)) - X) * qq k

lemma MM_eq (k : ℕ) (t : ℝ) : MM k t = (Mp k).eval t * Real.exp (-t) := by
  simp only [MM, WW, Mp, yy, eval_add, eval_neg, eval_mul, eval_C, eval_sub, eval_X]; ring

lemma sigma_sq (k : ℕ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma yy_bound_pos (k : ℕ) (hk : 1 ≤ k) (hpos : ∀ t, 0 ≤ t → 0 ≤ yy k t) :
    ∀ t, 0 ≤ t → yy k t ≤ 34 * Real.exp 23 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hMd : ∀ t, HasDerivAt (MM k) (-yy k t) t := by
    intro t
    have h0 : HasDerivAt (fun t => 2 * ((k : ℝ) + 1) - t) (0 - 1) t :=
        (hasDerivAt_const t _).sub (hasDerivAt_id' t)
    exact ((WW_deriv k t).add (h0.mul (yy_deriv k t))).congr_deriv (by ring)
  have lM : Tendsto (MM k) atTop (𝓝 0) := (poly_lim (Mp k)).congr fun t => (MM_eq k t).symm
  have hMnn := aux_nonneg_of_deriv (a := 0) hMd (fun t ht => by linarith [hpos t ht]) lM
  have ltv : Tendsto (fun t => t * vv k t) atTop (𝓝 0) := by
    refine (poly_lim (X * (C ((-1) ^ k / 2) * derivative (lag (k + 1))))).congr fun t => ?_
    simp only [vv, eval_mul, eval_X, eval_C]; ring
  refine aux_core ((k : ℝ) + 1) (by linarith) (yy k) (vv k) (vv1 k) (WW k) (MM k)
    (fun t => rfl) (yy_deriv k) (vv_deriv k) (WW_eq k) (WW_deriv k) hpos ?_ ?_ lM ltv ?_ ?_
  · simp only [WW, lag_zero, neg_zero, Real.exp_zero]
    linear_combination ((k : ℝ) + 1) ^ 2 * sigma_sq k
  · simp only [MM, WW, yy, lag_zero, qq_zero, neg_zero, Real.exp_zero]; ring
  · have ly := poly_lim (qq k)
    have l1 := poly_lim ((C (2 * ((k : ℝ) + 1)) - X) * X * qq k)
    have l2 := poly_lim (C 2 * X * Mp k)
    have h := (((ltv.mul ltv).add (l1.mul ly)).sub (l2.mul ly)).sub (lM.mul lM)
    simp only [mul_zero, add_zero, sub_zero] at h
    refine h.congr fun t => ?_
    have e := MM_eq k t
    simp only [yy, eval_mul, eval_sub, eval_C, eval_X]
    rw [e]; ring
  · intro b hb0 hb t ht
    have hb1 : b < 1 := by linarith
    have h1 := aux_nonneg_of_deriv (a := 0) (F := fun t => zz b k t - Real.exp (b * t) * MM k t)
      (fun t => (zz_deriv hb1 k t).sub ((hasDerivAt_expb b t).mul (hMd t)))
      (fun t ht => by
        have h2 := hMnn t ht
        have h3 := Real.exp_pos (b * t)
        have : 0 ≤ b * Real.exp (b * t) * MM k t := by positivity
        linarith)
      (by
        have h := (zz_lim hb1 k).sub (yy_exp_lim hb1 (Mp k))
        simp only [sub_zero] at h
        refine h.congr fun t => ?_
        rw [MM_eq]) t ht
    have h2 := aux_anti (a := 0) (b := t) (zz_deriv hb1 k) (fun x hx _ => by
      have h2 := hpos x hx
      have h3 := Real.exp_pos (b * x)
      have : 0 ≤ Real.exp (b * x) * yy k x := by positivity
      linarith) 0 t le_rfl ht le_rfl
    rw [zz_zero hb0 hb1] at h2
    have h3 : ((1 + b) / (1 - b)) ^ (k + 1) ≤ Real.exp (2 * ((k : ℝ) + 1) * (b + 2 * b ^ 3)) := by
      have h4 : 0 ≤ (1 + b) / (1 - b) := div_nonneg (by linarith) (by linarith)
      calc ((1 + b) / (1 - b)) ^ (k + 1) ≤ Real.exp (2 * (b + 2 * b ^ 3)) ^ (k + 1) := by
            gcongr; exact zeta_le hb0 hb
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h5 : (((1 + b) / (1 - b)) ^ (k + 1) - 1) / (2 * b)
        ≤ Real.exp (2 * ((k : ℝ) + 1) * (b + 2 * b ^ 3)) / (2 * b) := by
      gcongr; linarith
    linarith

lemma yy_bound (k : ℕ) (hpos : ∀ t, 0 ≤ t → 0 ≤ yy k t) :
    ∀ t, 0 ≤ t → yy k t ≤ 34 * Real.exp 23 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    intro t ht
    have h1 : yy 0 t ≤ 1 := by simp [yy, qq, lag, ht]
    have he : (1 : ℝ) ≤ Real.exp 23 := Real.one_le_exp (by norm_num)
    linarith
  · exact yy_bound_pos k h hpos

/-- `hh n (x) = He_n(√2 x)` -/
noncomputable def hh : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (√2) * X
  | (n + 2) => C (√2) * X * hh (n + 1) - C ((n : ℝ) + 1) * hh n

lemma hh_rec (n : ℕ) (x : ℝ) : (hh (n + 2)).eval x =
    √2 * x * (hh (n + 1)).eval x - (n + 1) * (hh n).eval x := by
  simp [hh]

lemma hh_deriv (n : ℕ) (x : ℝ) :
    (derivative (hh (n + 1))).eval x = √2 * (n + 1) * (hh n).eval x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [hh]
    | 1 =>
      simp [hh]; ring
    | (n + 2) =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hr := hh_rec n x
      have : (derivative (hh (n + 3))).eval x = √2 * (hh (n + 2)).eval x
        + √2 * x * (derivative (hh (n + 2))).eval x
        - (n + 2) * (derivative (hh (n + 1))).eval x := by
        rw [show hh (n + 3) = C (√2) * X * hh (n + 2) - C (((n + 1 : ℕ) : ℝ) + 1) * hh (n + 1) from rfl]
        simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, eval_sub, eval_add,
          eval_mul, eval_C, eval_X, eval_zero, eval_one]
        push_cast; ring
      rw [this, h1, h0]
      push_cast
      linear_combination (-(√2) * (n + 2)) * hr

lemma hh_step (n : ℕ) (x : ℝ) :
    (derivative (hh n)).eval x - 2 * x * (hh n).eval x = -√2 * (hh (n + 1)).eval x := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  match n with
  | 0 => simp [hh]; linear_combination (-x) * h2
  | (n + 1) =>
    rw [hh_deriv, hh_rec]
    linear_combination (x * (hh (n + 1)).eval x) * h2

lemma hasDerivAt_gauss (x : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s ^ 2))
    (Real.exp (-x ^ 2) * (-(2 * x))) x := by
  have h : HasDerivAt (fun s : ℝ => -s ^ 2) (-(2 * x)) x :=
    (hasDerivAt_pow 2 x).neg.congr_deriv (by simp)
  exact h.exp

lemma hh_iter (k : ℕ) : iteratedDeriv k (fun s : ℝ => Real.exp (-s ^ 2)) =
    fun t => (-√2) ^ k * ((hh k).eval t * Real.exp (-t ^ 2)) := by
  induction k with
  | zero => funext t; simp [hh]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h := (((hh k).hasDerivAt t).mul (hasDerivAt_gauss t)).const_mul ((-√2) ^ k)
    have h3 := hh_step k t
    have key : ∀ E : ℝ, (-√2) ^ k * ((derivative (hh k)).eval t * E + (hh k).eval t * (E * (-(2 * t))))
        = (-√2) ^ (k + 1) * ((hh (k + 1)).eval t * E) := by
      intro E
      rw [pow_succ]
      linear_combination ((-√2) ^ k * E) * h3
    exact h.deriv.trans (key _)

lemma integrable_poly_gauss (p : ℝ[X]) : Integrable (fun x : ℝ => p.eval x * Real.exp (-x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr (Eventually.of_forall fun x => by simp [add_mul])
  | monomial n a =>
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := n)
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)).const_mul a
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp [mul_assoc]

lemma hh_int_succ (m n : ℕ) : ∫ x : ℝ, (hh (m + 1)).eval x * (hh (n + 1)).eval x * Real.exp (-x ^ 2)
    = (m + 1) * ∫ x : ℝ, (hh m).eval x * (hh n).eval x * Real.exp (-x ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (hh (m + 1) * hh n).eval x * Real.exp (-x ^ 2))
      (√2 * ((m + 1) * ((hh m).eval x * (hh n).eval x * Real.exp (-x ^ 2))
        - (hh (m + 1)).eval x * (hh (n + 1)).eval x * Real.exp (-x ^ 2))) x := by
    intro x
    refine (((hh (m + 1) * hh n).hasDerivAt x).mul (hasDerivAt_gauss x)).congr_deriv ?_
    have h1 := hh_step n x
    have h2 := hh_deriv m x
    simp only [derivative_mul, eval_add, eval_mul]
    linear_combination (Real.exp (-x ^ 2) * (hh n).eval x) * h2
      + ((hh (m + 1)).eval x * Real.exp (-x ^ 2)) * h1
  have i1 : Integrable (fun x : ℝ => (hh m).eval x * (hh n).eval x * Real.exp (-x ^ 2)) := by
    simpa using integrable_poly_gauss (hh m * hh n)
  have i2 : Integrable (fun x : ℝ => (hh (m + 1)).eval x * (hh (n + 1)).eval x * Real.exp (-x ^ 2)) := by
    simpa using integrable_poly_gauss (hh (m + 1) * hh (n + 1))
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (((i1.const_mul _).sub i2).const_mul _) (integrable_poly_gauss _)
  rw [integral_const_mul, integral_sub (i1.const_mul _) i2, integral_const_mul] at h
  have h2 : √2 ≠ (0 : ℝ) := by positivity
  have := (mul_eq_zero.1 h).resolve_left h2
  linarith

lemma hh_int_zero (n : ℕ) : ∫ x : ℝ, (hh (n + 1)).eval x * Real.exp (-x ^ 2) = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (hh n).eval x * Real.exp (-x ^ 2))
      (-√2 * ((hh (n + 1)).eval x * Real.exp (-x ^ 2))) x := by
    intro x
    refine (((hh n).hasDerivAt x).mul (hasDerivAt_gauss x)).congr_deriv ?_
    have h1 := hh_step n x
    linear_combination (Real.exp (-x ^ 2)) * h1
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((integrable_poly_gauss _).const_mul _) (integrable_poly_gauss _)
  rw [integral_const_mul] at h
  have h2 : -√2 ≠ (0 : ℝ) := by
    have : (0 : ℝ) < √2 := by positivity
    linarith
  exact (mul_eq_zero.1 h).resolve_left h2

lemma hh_orth (m n : ℕ) : ∫ x : ℝ, (hh m).eval x * (hh n).eval x * Real.exp (-x ^ 2)
    = if m = n then (m.factorial : ℝ) * √Real.pi else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      have := integral_gaussian 1
      simpa [hh] using this
    | succ n => simpa [hh] using hh_int_zero n
  | succ m ih =>
    cases n with
    | zero => simpa [hh] using hh_int_zero m
    | succ n =>
      rw [hh_int_succ, ih]
      by_cases h : m = n
      · simp [h, Nat.factorial_succ]; ring
      · simp [h]

/-- squares, normalised -/
noncomputable def pp (n : ℕ) (x : ℝ) : ℝ := (hh n).eval x ^ 2 / (n.factorial : ℝ)

lemma pp_rec (n : ℕ) (x : ℝ) : ((n : ℝ) + 3) * pp (n + 3) x =
    (2 * x ^ 2 - (n + 2)) * pp (n + 2) x + (n + 2 - 2 * x ^ 2) * pp (n + 1) x
      + (n + 1) * pp n x := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3 := hh_rec (n + 1) x
  have h4 := hh_rec n x
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  simp only [pp, Nat.factorial_succ]
  push_cast at h3 ⊢
  have e1 : (n : ℝ) + 2 + 1 = n + 3 := by ring
  have e2 : (n : ℝ) + 1 + 1 = n + 2 := by ring
  rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at h3
  rw [h3]
  set a := (hh (n + 1)).eval x
  set c := (hh n).eval x
  have hc : (n + 1) * c = √2 * x * a - (hh (n + 2)).eval x := by rw [h4]; ring
  set b := (hh (n + 2)).eval x
  have key : (√2 * x * b - (n + 2) * a) ^ 2 = (2 * x ^ 2 - (n + 2)) * b ^ 2
      + (n + 2 - 2 * x ^ 2) * (n + 2) * a ^ 2 + (n + 2) * ((n + 1) * c) ^ 2 := by
    rw [hc]; linear_combination (x ^ 2 * (b ^ 2 - (n + 2) * a ^ 2)) * h2
  rw [e1, e2]
  have e3 : ((n : ℝ) + 3) * ((√2 * x * b - (n + 2) * a) ^ 2 / ((n + 3) * ((n + 2) * ((n + 1) * n.factorial))))
      = (√2 * x * b - (n + 2) * a) ^ 2 / ((n + 2) * ((n + 1) * n.factorial)) := by
    field_simp
  rw [e3, key]
  field_simp

lemma coeff_ode (P : PowerSeries ℝ) (a c : ℝ)
    (F : PowerSeries ℝ) (hF : F = PowerSeries.derivative ℝ P + PowerSeries.X * PowerSeries.derivative ℝ P
      - PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℝ P)
      - PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℝ P))
      - PowerSeries.C a * (PowerSeries.X * P) - PowerSeries.C a * (PowerSeries.X * (PowerSeries.X * P))
      - PowerSeries.C c * P + PowerSeries.C c * (PowerSeries.X * P)) (p : ℕ → ℝ)
    (hp : ∀ n, PowerSeries.coeff n P = p n) :
    PowerSeries.coeff 0 F = p 1 - c * p 0 ∧
    PowerSeries.coeff 1 F = 2 * p 2 + p 1 - a * p 0 - c * p 1 + c * p 0 ∧
    PowerSeries.coeff 2 F = 3 * p 3 + 2 * p 2 - p 1 - a * p 1 - a * p 0 - c * p 2 + c * p 1 ∧
    ∀ n : ℕ, PowerSeries.coeff (n + 3) F = (n + 4) * p (n + 4) + (n + 3) * p (n + 3)
      - (n + 2) * p (n + 2) - (n + 1) * p (n + 1) - a * p (n + 2) - a * p (n + 1)
      - c * p (n + 3) + c * p (n + 2) := by
  have hx0 : ∀ Q : PowerSeries ℝ, PowerSeries.coeff 0 (PowerSeries.X * Q) = 0 := by
    intro Q; simp
  have hx : ∀ (Q : PowerSeries ℝ) (n : ℕ), PowerSeries.coeff (n + 1) (PowerSeries.X * Q)
      = PowerSeries.coeff n Q := fun Q n => PowerSeries.coeff_succ_X_mul n Q
  have hx1 : ∀ Q : PowerSeries ℝ, PowerSeries.coeff 1 (PowerSeries.X * Q)
      = PowerSeries.coeff 0 Q := fun Q => hx Q 0
  have hx2 : ∀ Q : PowerSeries ℝ, PowerSeries.coeff 2 (PowerSeries.X * Q)
      = PowerSeries.coeff 1 Q := fun Q => hx Q 1
  subst hF
  refine ⟨?_, ?_, ?_, fun n => ?_⟩
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hx0, PowerSeries.coeff_derivative, hp]
    push_cast; ring
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hx0, hx1, PowerSeries.coeff_derivative, hp,
      Nat.reduceAdd]
    push_cast; ring
  · simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hx0, hx1, hx2, PowerSeries.coeff_derivative,
      hp, Nat.reduceAdd]
    push_cast; ring
  · rw [show n + 3 = n + 1 + 1 + 1 from rfl]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hx, PowerSeries.coeff_derivative, hp]
    push_cast; ring

lemma pp_ode (x : ℝ) (P : PowerSeries ℝ) (hP : P = PowerSeries.mk fun n => pp n x) :
    (1 + PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * PowerSeries.derivative ℝ P
      = (PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.C (2 * x ^ 2) * (1 - PowerSeries.X)) * P := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : ∀ n, PowerSeries.coeff n P = pp n x := by intro n; rw [hP, PowerSeries.coeff_mk]
  obtain ⟨c0, c1, c2, c3⟩ := coeff_ode P 1 (2 * x ^ 2) _ rfl (fun n => pp n x) hp
  have hz : (PowerSeries.derivative ℝ P + PowerSeries.X * PowerSeries.derivative ℝ P
      - PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℝ P)
      - PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℝ P))
      - PowerSeries.C 1 * (PowerSeries.X * P) - PowerSeries.C 1 * (PowerSeries.X * (PowerSeries.X * P))
      - PowerSeries.C (2 * x ^ 2) * P + PowerSeries.C (2 * x ^ 2) * (PowerSeries.X * P)) = 0 := by
    ext n
    rw [map_zero]
    match n with
    | 0 =>
      rw [c0]; simp [pp, hh]; linear_combination (x ^ 2) * h2
    | 1 =>
      rw [c1]; simp [pp, hh]
      linear_combination (x ^ 2 * (1 - 2 * x ^ 2) + x ^ 2 * (x ^ 2 * (√2 ^ 2 + 2) - 2)) * h2
    | 2 =>
      rw [c2]
      have := pp_rec 0 x
      norm_num at this ⊢
      linear_combination this
    | (n + 3) =>
      rw [c3]
      have := pp_rec (n + 1) x
      push_cast at this
      rw [show n + 1 + 3 = n + 4 from rfl, show n + 1 + 2 = n + 3 from rfl,
        show n + 1 + 1 = n + 2 from rfl] at this
      linear_combination this
  rw [map_one] at hz
  linear_combination hz

lemma qq_rec (n : ℕ) (s : ℝ) : ((n : ℝ) + 3) * (qq (n + 3)).eval s =
    (2 * s - (n + 2)) * (qq (n + 2)).eval s + (n + 3 - 2 * s) * (qq (n + 1)).eval s
      + (n + 2) * (qq n).eval s := by
  have hl := lag_rec (n + 1) s
  have he : ∀ k : ℕ, ((-1 : ℝ[X]) ^ k).eval s = (-1) ^ k := by intro k; simp
  rw [qq_succ (n + 2), qq_succ (n + 1), qq_succ n]
  simp only [eval_add, eval_mul, he]
  push_cast at hl
  rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at hl
  rw [show n + 2 + 1 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl]
  simp only [pow_succ]
  linear_combination (-(-1) ^ n) * hl

lemma conv_eq (x y : ℝ) (k : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, pp p.1 x * pp p.2 y = (qq k).eval (x ^ 2 + y ^ 2) := by
  set P : PowerSeries ℝ := PowerSeries.mk fun n => pp n x with hP
  set Q : PowerSeries ℝ := PowerSeries.mk fun n => pp n y with hQ
  have h1 := pp_ode x P hP
  have h2 := pp_ode y Q hQ
  set r : ℕ → ℝ := fun n => PowerSeries.coeff n (P * Q) with hr
  have hc : ∀ k, r k = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, pp p.1 x * pp p.2 y := by
    intro k
    simp only [hr, PowerSeries.coeff_mul, hP, hQ, PowerSeries.coeff_mk]
  obtain ⟨c0, c1, c2, c3⟩ := coeff_ode (P * Q) 2 (2 * (x ^ 2 + y ^ 2)) _ rfl r (fun n => rfl)
  have hz : PowerSeries.derivative ℝ (P * Q) + PowerSeries.X * PowerSeries.derivative ℝ (P * Q)
      - PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℝ (P * Q))
      - PowerSeries.X * (PowerSeries.X * (PowerSeries.X * PowerSeries.derivative ℝ (P * Q)))
      - PowerSeries.C 2 * (PowerSeries.X * (P * Q))
      - PowerSeries.C 2 * (PowerSeries.X * (PowerSeries.X * (P * Q)))
      - PowerSeries.C (2 * (x ^ 2 + y ^ 2)) * (P * Q)
      + PowerSeries.C (2 * (x ^ 2 + y ^ 2)) * (PowerSeries.X * (P * Q)) = 0 := by
    have hd : PowerSeries.derivative ℝ (P * Q) = P * PowerSeries.derivative ℝ Q
      + Q * PowerSeries.derivative ℝ P := by
      rw [Derivation.leibniz]; simp [smul_eq_mul]
    have hC : (PowerSeries.C (2 * (x ^ 2 + y ^ 2)) : PowerSeries ℝ)
      = PowerSeries.C (2 * x ^ 2) + PowerSeries.C (2 * y ^ 2) := by rw [← map_add]; congr 1; ring
    have hC2 : (PowerSeries.C (2 : ℝ) : PowerSeries ℝ) = 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; norm_num
    rw [hd, hC, hC2]
    linear_combination Q * h1 + P * h2
  rw [hz] at c0 c1 c2 c3
  simp only [map_zero] at c0 c1 c2 c3
  have r0 : r 0 = 1 := by rw [hc]; simp [pp, hh]
  rw [← hc]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rw [r0]; simp [qq, lag]
    | 1 => simp [qq, lag, Finset.sum_range_succ]; rw [r0] at c0; linarith
    | 2 =>
      have i1 := ih 1 (by omega)
      have i0 := ih 0 (by omega)
      have e1 := qq_succ 1
      have l1 := lag_rec 0 (x ^ 2 + y ^ 2)
      simp [qq, lag, Finset.sum_range_succ] at i0 i1 ⊢
      rw [i0, i1] at c1
      linear_combination (-1 / 2) * c1
    | 3 =>
      have i2 := ih 2 (by omega)
      have i1 := ih 1 (by omega)
      have i0 := ih 0 (by omega)
      have hq := qq_rec 0 (x ^ 2 + y ^ 2)
      norm_num at hq
      rw [i0, i1, i2] at c2
      linear_combination (-1 / 3) * c2 - (1 / 3) * hq
    | (n + 4) =>
      have i3 := ih (n + 3) (by omega)
      have i2 := ih (n + 2) (by omega)
      have i1 := ih (n + 1) (by omega)
      have hq := qq_rec (n + 1) (x ^ 2 + y ^ 2)
      push_cast at hq
      rw [show n + 1 + 3 = n + 4 from rfl, show n + 1 + 2 = n + 3 from rfl,
        show n + 1 + 1 = n + 2 from rfl] at hq
      have h := c3 n
      rw [i1, i2, i3] at h
      have hn : ((n : ℝ) + 4) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn
      linear_combination (-1) * h - hq

lemma pp_nonneg (n : ℕ) (x : ℝ) : 0 ≤ pp n x := by unfold pp; positivity

lemma yy_nonneg (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ yy k t := by
  have h := conv_eq (√t) 0 k
  rw [Real.sq_sqrt ht] at h
  norm_num at h
  rw [yy, ← h]
  refine mul_nonneg (Finset.sum_nonneg fun p _ => mul_nonneg (pp_nonneg _ _) (pp_nonneg _ _))
    (Real.exp_pos _).le

lemma yy_le (k : ℕ) (t : ℝ) (ht : 0 ≤ t) : yy k t ≤ 34 * Real.exp 23 :=
  yy_bound k (yy_nonneg k) t ht

open OMA.S_arxiv_2006_11762_c2

lemma hermiteFun_mul (m n : ℕ) (t : ℝ) : hermiteFun m t * hermiteFun n t =
    ((√(2 ^ m * (m.factorial : ℝ) * √Real.pi))⁻¹ * √2 ^ m * ((√(2 ^ n * (n.factorial : ℝ) * √Real.pi))⁻¹
      * √2 ^ n)) * ((hh m).eval t * (hh n).eval t * Real.exp (-t ^ 2)) := by
  have h1 : Real.exp (t ^ 2 / 2) * Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have h2 : ∀ k : ℕ, (-1 : ℝ) ^ k * (-√2) ^ k = √2 ^ k := by
    intro k; rw [← mul_pow]; congr 1; ring
  simp only [hermiteFun, hh_iter]
  rw [← h2 m, ← h2 n]
  linear_combination (((√(2 ^ m * (m.factorial : ℝ) * √Real.pi))⁻¹ * ((-1 : ℝ) ^ m * (-√2) ^ m)
    * ((√(2 ^ n * (n.factorial : ℝ) * √Real.pi))⁻¹ * ((-1 : ℝ) ^ n * (-√2) ^ n))) *
    ((hh m).eval t * (hh n).eval t * Real.exp (-t ^ 2))) * h1

lemma norm_const (m : ℕ) : ((√(2 ^ m * (m.factorial : ℝ) * √Real.pi))⁻¹ * √2 ^ m) ^ 2
    = ((m.factorial : ℝ) * √Real.pi)⁻¹ := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, pow_mul, h2]
  field_simp

lemma hermiteFun_sq (m : ℕ) (t : ℝ) :
    hermiteFun m t ^ 2 = (√Real.pi)⁻¹ * (pp m t * Real.exp (-t ^ 2)) := by
  rw [pow_two, hermiteFun_mul, ← pow_two, norm_const, pp, mul_inv]
  ring

lemma hermiteFun_mul_integrable (m n : ℕ) :
    Integrable (fun t => hermiteFun m t * hermiteFun n t) := by
  simp only [hermiteFun_mul]
  refine Integrable.const_mul ?_ _
  simpa using integrable_poly_gauss (hh m * hh n)

lemma hermiteFun_orth (m n : ℕ) : ∫ t, hermiteFun m t * hermiteFun n t = if m = n then 1 else 0 := by
  simp only [hermiteFun_mul]
  rw [integral_const_mul, hh_orth]
  by_cases h : m = n
  · subst h
    simp only [if_true]
    rw [← pow_two, norm_const]
    have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
    field_simp
  · simp [h]

lemma hermiteFun_continuous (m : ℕ) : Continuous (hermiteFun m) := by
  unfold hermiteFun
  rw [hh_iter]
  have := (hh m).continuous
  fun_prop

lemma hermitePhi_continuous {d : ℕ} (α : Fin d → ℕ) : Continuous (hermitePhi α) := by
  unfold hermitePhi
  refine continuous_finsetProd _ fun j _ => (hermiteFun_continuous _).comp ?_
  fun_prop

lemma hermitePhi_mul_integrable {d : ℕ} (α β : Fin d → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => hermitePhi α x * hermitePhi β x) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h := Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
    (f := fun j t => hermiteFun (α j) t * hermiteFun (β j) t)
    (fun j => hermiteFun_mul_integrable (α j) (β j))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [hermitePhi, Finset.prod_mul_distrib]

lemma hermitePhi_orth {d : ℕ} (α β : Fin d → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), hermitePhi α x * hermitePhi β x = if α = β then 1 else 0 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    (f := fun (j : Fin d) (t : ℝ) => hermiteFun (α j) t * hermiteFun (β j) t)
  have h2 : ∀ x : Fin d → ℝ, hermitePhi α (WithLp.toLp 2 x) * hermitePhi β (WithLp.toLp 2 x)
      = ∏ j, hermiteFun (α j) (x j) * hermiteFun (β j) (x j) := by
    intro x; simp [hermitePhi, Finset.prod_mul_distrib]
  simp only [h2]
  rw [h]
  simp only [hermiteFun_orth]
  by_cases hab : α = β
  · simp [hab]
  · rw [if_neg hab]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hab
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- the uniform bound of the diagonal kernel in dimension two -/
lemma kernel_bound (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ α ∈ (Finset.univ : Finset (Fin 2)).piAntidiag k, hermitePhi α x ^ 2 ≤ 34 * Real.exp 23 := by
  have h1 : ∑ α ∈ (Finset.univ : Finset (Fin 2)).piAntidiag k, hermitePhi α x ^ 2
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, hermiteFun p.1 (x 0) ^ 2 * hermiteFun p.2 (x 1) ^ 2 := by
    refine Finset.sum_nbij' (fun α => (α 0, α 1)) (fun p => ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
    · intro α hα; simpa [Fin.sum_univ_two] using hα
    · intro p hp; simpa [Fin.sum_univ_two] using hp
    · intro α _; funext i; fin_cases i <;> rfl
    · intro p _; rfl
    · intro α _; simp [hermitePhi, Fin.prod_univ_two, mul_pow]
  rw [h1]
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, hermiteFun p.1 (x 0) ^ 2 * hermiteFun p.2 (x 1) ^ 2
      = Real.pi⁻¹ * yy k (x 0 ^ 2 + x 1 ^ 2) := by
    rw [yy, ← conv_eq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hermiteFun_sq, hermiteFun_sq]
    have e1 : Real.exp (-(x 0 ^ 2 + x 1 ^ 2)) = Real.exp (-x 0 ^ 2) * Real.exp (-x 1 ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.pi⁻¹ = (√Real.pi)⁻¹ * (√Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
    rw [e1, e2]; ring
  rw [h2]
  have h3 := yy_le k (x 0 ^ 2 + x 1 ^ 2) (by positivity)
  have h4 := yy_nonneg k (x 0 ^ 2 + x 1 ^ 2) (by positivity)
  have h5 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  calc Real.pi⁻¹ * yy k (x 0 ^ 2 + x 1 ^ 2) ≤ 1 * yy k (x 0 ^ 2 + x 1 ^ 2) := by gcongr
    _ ≤ _ := by linarith

/-- interpolation between `L^2` and `L^∞` for a single function -/
lemma lp_interp {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : X → ℂ} {B : ℝ}
    (hb : ∀ x, ‖P x‖ ≤ B) (h2 : ∫⁻ x, ‖P x‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal B ^ (2 : ℝ))
    (r : ENNReal) (hr : 2 ≤ r) : eLpNorm P r μ ≤ ENNReal.ofReal B := by
  by_cases hrt : r = ⊤
  · rw [hrt, eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hb)
  have hr0 : r ≠ 0 := by
    intro h; rw [h] at hr; norm_num at hr
  have hr2 : (2 : ℝ) ≤ r.toReal := by
    have := ENNReal.toReal_mono hrt hr; simpa using this
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrt]
  have hpt : ∀ x, ‖P x‖ₑ ≤ ENNReal.ofReal B := by
    intro x; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x)
  have h3 : ∫⁻ x, ‖P x‖ₑ ^ r.toReal ∂μ ≤ ENNReal.ofReal B ^ r.toReal := by
    calc ∫⁻ x, ‖P x‖ₑ ^ r.toReal ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal B ^ (r.toReal - 2) * ‖P x‖ₑ ^ (2 : ℝ) ∂μ := by
          refine lintegral_mono fun x => ?_
          have : r.toReal = (r.toReal - 2) + 2 := by ring
          conv_lhs => rw [this, ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
          gcongr
          exact hpt x
      _ = ENNReal.ofReal B ^ (r.toReal - 2) * ∫⁻ x, ‖P x‖ₑ ^ (2 : ℝ) ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal B ^ (r.toReal - 2) * ENNReal.ofReal B ^ (2 : ℝ) := by gcongr
      _ = ENNReal.ofReal B ^ r.toReal := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]; congr 1; ring
  calc (∫⁻ x, ‖P x‖ₑ ^ r.toReal ∂μ) ^ (1 / r.toReal)
      ≤ (ENNReal.ofReal B ^ r.toReal) ^ (1 / r.toReal) := by gcongr
    _ = ENNReal.ofReal B := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]

/-- The duality argument: a bounded diagonal kernel gives uniform `L^p - L^q` bounds. -/
lemma proj_bound {d : ℕ} (k : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (hK : ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ α ∈ (Finset.univ : Finset (Fin d)).piAntidiag k, hermitePhi α x ^ 2 ≤ D ^ 2)
    (p q : ENNReal) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hf : eLpNorm (fun x => f x) p volume ≤ 1) :
    eLpNorm (hermiteProj d k (fun x => f x)) q volume ≤ ENNReal.ofReal (D * D) := by
  set I := (Finset.univ : Finset (Fin d)).piAntidiag k with hI
  set c : (Fin d → ℕ) → ℂ := fun α => ∫ y, f y * (hermitePhi α y : ℂ) with hc
  set P : EuclideanSpace ℝ (Fin d) → ℂ := hermiteProj d k (fun x => f x) with hP
  have hPx : ∀ x, P x = ∑ α ∈ I, c α * (hermitePhi α x : ℂ) := fun x => rfl
  set N : ℝ := ∑ α ∈ I, ‖c α‖ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => by positivity
  have hD0 : 0 < D := by linarith
  have hPc : Continuous P := by
    have : P = fun x => ∑ α ∈ I, c α * (hermitePhi α x : ℂ) := funext hPx
    rw [this]
    exact continuous_finsetSum _ fun α _ => continuous_const.mul
      (Complex.continuous_ofReal.comp (hermitePhi_continuous α))
  -- pointwise bound
  have hpt : ∀ x, ‖P x‖ ≤ D * √N := by
    intro x
    have h1 : ‖P x‖ ≤ ∑ α ∈ I, ‖c α‖ * |hermitePhi α x| := by
      rw [hPx]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun α _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq I (fun α => ‖c α‖) (fun α => |hermitePhi α x|)
    simp only [sq_abs] at h2
    have h3 : (∑ α ∈ I, ‖c α‖ * |hermitePhi α x|) ^ 2 ≤ (D * √N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN0]
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left (hK x) hN0
      linarith
    exact h1.trans (abs_le_of_sq_le_sq' h3 (by positivity)).2
  -- `L^2` norm
  have hint : ∀ α β, Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ((hermitePhi α x : ℂ)) * (hermitePhi β x : ℂ)) := by
    intro α β
    have := (hermitePhi_mul_integrable α β).ofReal (𝕜 := ℂ)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp
  have horth : ∀ α β, ∫ x : EuclideanSpace ℝ (Fin d), ((hermitePhi α x : ℂ)) * (hermitePhi β x : ℂ)
      = if α = β then 1 else 0 := by
    intro α β
    have h := hermitePhi_orth α β
    have h2 := integral_ofReal (𝕜 := ℂ) (μ := volume)
      (f := fun x : EuclideanSpace ℝ (Fin d) => hermitePhi α x * hermitePhi β x)
    rw [h] at h2
    simp only [Complex.coe_algebraMap, RCLike.ofReal_mul] at h2
    refine Eq.trans ?_ (h2.trans ?_)
    · rfl
    · split_ifs <;> simp
  have hPP : ∀ x, P x * (starRingEnd ℂ) (P x)
      = ∑ α ∈ I, ∑ β ∈ I, (c α * (starRingEnd ℂ) (c β)) * ((hermitePhi α x : ℂ) * (hermitePhi β x : ℂ)) := by
    intro x
    rw [hPx, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, Complex.conj_ofReal]; ring
  have hNc : (N : ℂ) = ∑ α ∈ I, c α * (starRingEnd ℂ) (c α) := by
    rw [hN]; push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hPPi : ∫ x, P x * (starRingEnd ℂ) (P x) = (N : ℂ) := by
    simp only [hPP]
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => (hint α β).const_mul _, hNc]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [integral_finsetSum _ fun β _ => (hint α β).const_mul _]
    simp only [integral_const_mul, horth]
    simp [hα]
  have hPPint : Integrable (fun x => P x * (starRingEnd ℂ) (P x)) := by
    simp only [hPP]
    exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => (hint α β).const_mul _
  have hsq : ∀ x, P x * (starRingEnd ℂ) (P x) = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by
    intro x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hL2 : ∫⁻ x, ‖P x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal N := by
    have i1 : Integrable (fun x => ‖P x‖ ^ 2) := by
      have := hPPint.re
      refine this.congr (Eventually.of_forall fun x => ?_)
      change (P x * (starRingEnd ℂ) (P x)).re = ‖P x‖ ^ 2
      rw [hsq]; exact Complex.ofReal_re _
    have i2 : ∫ x, ‖P x‖ ^ 2 = N := by
      have h := hPPi
      simp only [hsq] at h
      have h2 := integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun x => ‖P x‖ ^ 2)
      have h3 : ((∫ x, ‖P x‖ ^ 2 : ℝ) : ℂ) = (N : ℂ) := h2.symm.trans h
      exact_mod_cast h3
    rw [← i2, ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  have hr : ∀ r : ENNReal, 2 ≤ r → eLpNorm P r volume ≤ ENNReal.ofReal (D * √N) := by
    refine fun r hr => lp_interp hpt ?_ r hr
    rw [hL2, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, Real.sq_sqrt hN0]
    exact le_mul_of_one_le_left hN0 (one_le_pow₀ hD)
  -- duality
  have hfi : ∀ α ∈ I, Integrable (fun x => f x * (hermitePhi α x : ℂ)) := by
    intro α hα
    refine (f.integrable (μ := volume)).mul_bdd (c := D)
      (Complex.continuous_ofReal.comp (hermitePhi_continuous α)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : hermitePhi α x ^ 2 ≤ D ^ 2 :=
      (Finset.single_le_sum (f := fun α => hermitePhi α x ^ 2) (fun _ _ => sq_nonneg _) hα).trans (hK x)
    exact abs_le_of_sq_le_sq h1 hD0.le
  have hdual : ∫ x, f x * (starRingEnd ℂ) (P x) = (N : ℂ) := by
    have h1 : ∀ x, f x * (starRingEnd ℂ) (P x)
        = ∑ α ∈ I, (starRingEnd ℂ) (c α) * (f x * (hermitePhi α x : ℂ)) := by
      intro x
      rw [hPx, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, Complex.conj_ofReal]; ring
    simp only [h1]
    rw [integral_finsetSum _ fun α hα => (hfi α hα).const_mul _, hNc]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul, mul_comm]
  set p' : ENNReal := (1 - p⁻¹)⁻¹ with hp'
  have hpi1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp1
  have hpi2 : 2⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.2 hp2
  have hp'2 : 2 ≤ p' := by
    rw [hp', ← ENNReal.inv_le_inv, inv_inv]
    calc 1 - p⁻¹ ≤ 1 - 2⁻¹ := tsub_le_tsub_left hpi2 1
      _ = 2⁻¹ := ENNReal.one_sub_inv_two
  haveI : ENNReal.HolderTriple p p' 1 := ⟨by
    rw [hp', inv_inv, inv_one, add_tsub_cancel_of_le hpi1]⟩
  have hH := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := p') (r := 1) (μ := volume)
    (f := fun x => (starRingEnd ℂ) (P x)) (φ := fun x => f x)
    (Complex.continuous_conj.comp hPc).aestronglyMeasurable f.continuous.aestronglyMeasurable
  have hconj : eLpNorm (fun x => (starRingEnd ℂ) (P x)) p' volume = eLpNorm P p' volume :=
    eLpNorm_congr_norm_ae (Eventually.of_forall fun x => by simp)
  have hNle : ENNReal.ofReal N ≤ ENNReal.ofReal (D * √N) := by
    calc ENNReal.ofReal N = ‖∫ x, f x * (starRingEnd ℂ) (P x)‖ₑ := by
          rw [hdual, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hN0]
      _ ≤ ∫⁻ x, ‖f x * (starRingEnd ℂ) (P x)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = eLpNorm ((fun x => f x) • (fun x => (starRingEnd ℂ) (P x))) 1 volume := by
          rw [eLpNorm_one_eq_lintegral_enorm]; rfl
      _ ≤ _ := hH
      _ ≤ 1 * ENNReal.ofReal (D * √N) := by
          rw [hconj]; exact mul_le_mul' hf (hr p' hp'2)
      _ = _ := one_mul _
  have h5 : N ≤ D * √N := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hNle
  have h6 : √N ≤ D := by
    by_contra h; push Not at h
    have h7 := Real.mul_self_sqrt hN0
    have h8 : 0 < √N := by linarith
    nlinarith
  refine (hr q hq).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11762_c2.main := by
  refine ⟨(34 * Real.exp 23).toNNReal, fun k p q hp1 hp2 hq => ?_⟩
  refine iSup_le fun f => iSup_le fun hf => ?_
  have h1 : (1 : ℝ) ≤ 34 * Real.exp 23 := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 23 by norm_num); linarith
  have h0 : (0 : ℝ) ≤ 34 * Real.exp 23 := by linarith
  have h := proj_bound (d := 2) k (√(34 * Real.exp 23)) (Real.one_le_sqrt.2 h1)
    (fun x => by rw [Real.sq_sqrt h0]; exact kernel_bound k x) p q hp1 hp2 hq f hf
  rw [Real.mul_self_sqrt h0] at h
  exact h

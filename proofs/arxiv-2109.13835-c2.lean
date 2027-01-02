import OMAStatements.S_arxiv_2109_13835_c2
import Mathlib

namespace JS21
open OMA.S_arxiv_2109_13835_c2

lemma const_of {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t) (h0 : ∀ t, f' t = 0) (s t : ℝ) :
    f s = f t :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => by rw [(h t).deriv, h0]) s t

lemma hd {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
  (h.differentiable (by norm_num) t).hasDerivAt

lemma len_geo {k : ℕ} {F : Polynomial ℝ} {γ : Curve} (h : IsGeodesicOf k F γ) (a b : ℝ) :
    length k γ a b = b - a := by
  obtain ⟨_, _, _, _, h1, h2⟩ := h
  simp [length, h2, h1]

/-- the key transfer: an isometry of `J^1` carries `γ` to its time translate -/
lemma transfer {F : Polynomial ℝ} {γ : Curve} (h : IsGeodesicOf 1 F γ) (s s' T : ℝ)
    (hm : Minimizing 1 γ s' (s' + T)) : Minimizing 1 γ s (s + T) := by
  have hg := h
  obtain ⟨hdeg, ⟨hx, hu, hh⟩, hx2, hacc, hunit, hu1⟩ := h
  intro c ⟨cx, cu, ch⟩ e1 e2 e3
  obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, zero_mul, zero_add, mul_one, add_zero] at hacc hunit hu1
  set D := s' - s with hD
  have hx' : ContDiff ℝ 1 (deriv γ.x) := hx2.iterate_deriv' 1 1
  -- derivatives
  have dp : ∀ t, HasDerivAt (deriv γ.x) (-((a * γ.x t + b) * a)) t := fun t => by
    rw [← hacc t]; exact hd hx' t
  have dq : ∀ t, HasDerivAt (fun t => a * γ.x t + b) (a * deriv γ.x t) t := fun t =>
    ((hd hx t).const_mul a).add_const b
  have dp' : ∀ t, HasDerivAt (fun t => deriv γ.x (t + D)) (-((a * γ.x (t + D) + b) * a)) t :=
    fun t => (dp (t + D)).comp_add_const t D
  have dq' : ∀ t, HasDerivAt (fun t => a * γ.x (t + D) + b) (a * deriv γ.x (t + D)) t :=
    fun t => (dq (t + D)).comp_add_const t D
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, deriv γ.x t * deriv γ.x (t + D)
      + (a * γ.x t + b) * (a * γ.x (t + D) + b) = C :=
    ⟨_, fun t => const_of (fun t => ((dp t).mul (dp' t)).add ((dq t).mul (dq' t)))
      (fun t => by ring) t 0⟩
  obtain ⟨S, hS⟩ : ∃ S, ∀ t, deriv γ.x t * (a * γ.x (t + D) + b)
      - (a * γ.x t + b) * deriv γ.x (t + D) = S :=
    ⟨_, fun t => const_of (fun t => ((dp t).mul (dq' t)).sub ((dq t).mul (dp' t)))
      (fun t => by ring) t 0⟩
  have hp : ∀ t, deriv γ.x (t + D) = C * deriv γ.x t - S * (a * γ.x t + b) := fun t => by
    rw [← hC t, ← hS t]; linear_combination (-deriv γ.x (t + D)) * hunit t
  have hq : ∀ t, a * γ.x (t + D) + b = S * deriv γ.x t + C * (a * γ.x t + b) := fun t => by
    rw [← hC t, ← hS t]; linear_combination (-(a * γ.x (t + D) + b)) * hunit t
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    have h1 := hunit (0 + D)
    rw [hp, hq] at h1
    linear_combination h1 - (C ^ 2 + S ^ 2) * hunit 0
  -- derivative facts for γ
  have gx := hd hx
  have gu1 : ∀ t, HasDerivAt (γ.u 1) (a * γ.x t + b) t := fun t => by
    rw [← hu1 t]; exact hd (hu 1 le_rfl) t
  have gu0 : ∀ t, HasDerivAt (γ.u 0) (γ.u 1 t * deriv γ.x t) t := fun t => by
    rw [← hh 0 one_pos t]; exact hd (hu 0 (by norm_num)) t
  have gx' : ∀ t, HasDerivAt (fun t => γ.x (t + D)) (deriv γ.x (t + D)) t :=
    fun t => (gx (t + D)).comp_add_const t D
  have gu1' : ∀ t, HasDerivAt (fun t => γ.u 1 (t + D)) (a * γ.x (t + D) + b) t :=
    fun t => (gu1 (t + D)).comp_add_const t D
  have gu0' : ∀ t, HasDerivAt (fun t => γ.u 0 (t + D)) (γ.u 1 (t + D) * deriv γ.x (t + D)) t :=
    fun t => (gu0 (t + D)).comp_add_const t D
  obtain ⟨c1, hc1⟩ : ∃ c1, ∀ t, γ.x (t + D) - (C * γ.x t - S * γ.u 1 t) = c1 :=
    ⟨_, fun t => const_of (fun t => (gx' t).sub (((gx t).const_mul C).sub ((gu1 t).const_mul S)))
      (fun t => by rw [hp]; ring) t 0⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, ∀ t, γ.u 1 (t + D) - (S * γ.x t + C * γ.u 1 t) = c2 :=
    ⟨_, fun t => const_of (fun t => (gu1' t).sub (((gx t).const_mul S).add ((gu1 t).const_mul C)))
      (fun t => by rw [hq]; ring) t 0⟩
  -- the isometry on the third coordinate
  let Φ : ℝ → ℝ → ℝ → ℝ := fun X U Y =>
    Y - S ^ 2 * (X * U) + S * C / 2 * (X * X - U * U) + c2 * (C * X - S * U)
  have dΦ : ∀ {X U Y : ℝ → ℝ} {X' U' : ℝ} {t : ℝ}, HasDerivAt X X' t → HasDerivAt U U' t →
      HasDerivAt Y (U t * X') t → HasDerivAt (fun t => Φ (X t) (U t) (Y t))
        ((S * X t + C * U t + c2) * (C * X' - S * U')) t := by
    intro X U Y X' U' t h1 h2 h3
    have := ((h3.sub ((h1.mul h2).const_mul (S ^ 2))).add
      (((h1.mul h1).sub (h2.mul h2)).const_mul (S * C / 2))).add
      (((h1.const_mul C).sub (h2.const_mul S)).const_mul c2)
    refine this.congr_deriv ?_
    linear_combination (-(U t * X')) * hCS
  obtain ⟨c3, hc3⟩ : ∃ c3, ∀ t, γ.u 0 (t + D) - Φ (γ.x t) (γ.u 1 t) (γ.u 0 t) = c3 :=
    ⟨_, fun t => const_of (fun t => (gu0' t).sub (dΦ (gx t) (gu1 t) (gu0 t)))
      (fun t => by rw [hp, ← hc2 t]; ring) t 0⟩
  -- transported competitor
  let c' : Curve := ⟨fun t => C * c.x (t - D) - S * c.u 1 (t - D) + c1, fun j t =>
    if j = 0 then Φ (c.x (t - D)) (c.u 1 (t - D)) (c.u 0 (t - D)) + c3
    else S * c.x (t - D) + C * c.u 1 (t - D) + c2⟩
  have kx : ∀ t, HasDerivAt (fun t => c.x (t - D)) (deriv c.x (t - D)) t :=
    fun t => (hd cx (t - D)).comp_sub_const t D
  have k1 : ∀ t, HasDerivAt (fun t => c.u 1 (t - D)) (deriv (c.u 1) (t - D)) t :=
    fun t => (hd (cu 1 le_rfl) (t - D)).comp_sub_const t D
  have k0 : ∀ t, HasDerivAt (fun t => c.u 0 (t - D)) (c.u 1 (t - D) * deriv c.x (t - D)) t :=
    fun t => by
      rw [← ch 0 one_pos (t - D)]
      exact (hd (cu 0 (by norm_num)) (t - D)).comp_sub_const t D
  have mx : ∀ t, HasDerivAt c'.x (C * deriv c.x (t - D) - S * deriv (c.u 1) (t - D)) t :=
    fun t => (((kx t).const_mul C).sub ((k1 t).const_mul S)).add_const c1
  have m1 : ∀ t, HasDerivAt (c'.u 1) (S * deriv c.x (t - D) + C * deriv (c.u 1) (t - D)) t :=
    fun t => (((kx t).const_mul S).add ((k1 t).const_mul C)).add_const c2
  have m0 : ∀ t, HasDerivAt (c'.u 0) (c'.u 1 t *
      (C * deriv c.x (t - D) - S * deriv (c.u 1) (t - D))) t :=
    fun t => (dΦ (kx t) (k1 t) (k0 t)).add_const c3
  have sx : ContDiff ℝ 1 fun t => c.x (t - D) := cx.comp (contDiff_id.sub contDiff_const)
  have s1 : ContDiff ℝ 1 fun t => c.u 1 (t - D) := (cu 1 le_rfl).comp (contDiff_id.sub contDiff_const)
  have s0 : ContDiff ℝ 1 fun t => c.u 0 (t - D) :=
    (cu 0 (by norm_num)).comp (contDiff_id.sub contDiff_const)
  have Hc' : Horizontal 1 c' := by
    refine ⟨?_, fun j hj => ?_, fun j hj t => ?_⟩
    · show ContDiff ℝ 1 fun t => C * c.x (t - D) - S * c.u 1 (t - D) + c1
      fun_prop
    · interval_cases j
      · show ContDiff ℝ 1 fun t => Φ (c.x (t - D)) (c.u 1 (t - D)) (c.u 0 (t - D)) + c3
        simp only [Φ]
        fun_prop
      · show ContDiff ℝ 1 fun t => S * c.x (t - D) + C * c.u 1 (t - D) + c2
        fun_prop
    · obtain rfl : j = 0 := by omega
      rw [(m0 t).deriv, (mx t).deriv]
  have ends : ∀ r, c.x r = γ.x r → c.u 0 r = γ.u 0 r → c.u 1 r = γ.u 1 r →
      c'.x (r + D) = γ.x (r + D) ∧ c'.u 0 (r + D) = γ.u 0 (r + D) ∧
        c'.u 1 (r + D) = γ.u 1 (r + D) := by
    intro r r1 r2 r3
    have q1 := hc1 r
    have q2 := hc2 r
    have q3 := hc3 r
    refine ⟨?_, ?_, ?_⟩
    · show C * c.x (r + D - D) - S * c.u 1 (r + D - D) + c1 = _
      rw [add_sub_cancel_right, r1, r3]; linarith
    · show Φ (c.x (r + D - D)) (c.u 1 (r + D - D)) (c.u 0 (r + D - D)) + c3 = _
      rw [add_sub_cancel_right, r1, r2, r3]; linarith
    · show S * c.x (r + D - D) + C * c.u 1 (r + D - D) + c2 = _
      rw [add_sub_cancel_right, r1, r3]; linarith
  have E1 := ends s e1 (e3 0 (by norm_num)).1 (e3 1 le_rfl).1
  have E2 := ends (s + T) e2 (e3 0 (by norm_num)).2 (e3 1 le_rfl).2
  rw [show s + D = s' by rw [hD]; ring] at E1
  rw [show s + T + D = s' + T by rw [hD]; ring] at E2
  have key := hm c' Hc' E1.1 E2.1 (fun j hj => by
    interval_cases j
    · exact ⟨E1.2.1, E2.2.1⟩
    · exact ⟨E1.2.2, E2.2.2⟩)
  rw [len_geo hg] at key ⊢
  have hl : length 1 c' s' (s' + T) = length 1 c s (s + T) := by
    unfold length
    have : ∀ t, Real.sqrt (deriv c'.x t ^ 2 + deriv (c'.u 1) t ^ 2)
        = (fun t => Real.sqrt (deriv c.x t ^ 2 + deriv (c.u 1) t ^ 2)) (t - D) := by
      intro t
      rw [(mx t).deriv, (m1 t).deriv]
      show _ = Real.sqrt (deriv c.x (t - D) ^ 2 + deriv (c.u 1) (t - D) ^ 2)
      congr 1
      linear_combination (deriv c.x (t - D) ^ 2 + deriv (c.u 1) (t - D) ^ 2) * hCS
    simp_rw [this]
    rw [intervalIntegral.integral_comp_sub_right (fun t => Real.sqrt (deriv c.x t ^ 2 + deriv (c.u 1) t ^ 2)) D]
    congr 1 <;> rw [hD] <;> ring
  rw [hl] at key
  linarith

lemma line_min {k : ℕ} {a : ℝ} {γ : Curve} (h : IsGeodesicOf k (Polynomial.C a) γ) (s T : ℝ)
    (hT : 0 ≤ T) : Minimizing k γ s (s + T) := by
  have hg := h
  obtain ⟨_, ⟨hx, hu, _⟩, hx2, hacc, hunit, huk⟩ := h
  simp only [Polynomial.eval_C, Polynomial.derivative_C, Polynomial.eval_zero, mul_zero,
    neg_zero] at hacc hunit huk
  intro c ⟨cx, cu, _⟩ e1 e2 e3
  have hx' : ContDiff ℝ 1 (deriv γ.x) := hx2.iterate_deriv' 1 1
  obtain ⟨p, hp⟩ : ∃ p, ∀ t, deriv γ.x t = p := ⟨_, fun t => const_of (fun t => hd hx' t) hacc t 0⟩
  have hpa : p ^ 2 + a ^ 2 = 1 := by rw [← hp 0]; exact hunit 0
  obtain ⟨c1, hc1⟩ : ∃ c1, ∀ t, γ.x t - p * t = c1 :=
    ⟨_, fun t => const_of (fun t => (hd hx t).sub ((hasDerivAt_id t).const_mul p))
      (fun t => by rw [hp]; ring) t 0⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, ∀ t, γ.u k t - a * t = c2 :=
    ⟨_, fun t => const_of (fun t => (hd (hu k le_rfl) t).sub ((hasDerivAt_id t).const_mul a))
      (fun t => by rw [huk]; ring) t 0⟩
  rw [len_geo hg]
  have cx' : Continuous (deriv c.x) := cx.continuous_deriv le_rfl
  have cu' : Continuous (deriv (c.u k)) := (cu k le_rfl).continuous_deriv le_rfl
  have hint : ∫ t in s..(s + T), (p * deriv c.x t + a * deriv (c.u k) t) = T := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => p * c.x t + a * c.u k t)
      (fun t _ => ((hd cx t).const_mul p).add ((hd (cu k le_rfl) t).const_mul a))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [e1, e2, (e3 k le_rfl).1, (e3 k le_rfl).2]
    linear_combination p * (hc1 (s + T) - hc1 s) + a * (hc2 (s + T) - hc2 s) + T * hpa
  have : ∫ t in s..(s + T), (p * deriv c.x t + a * deriv (c.u k) t) ≤ length k c s (s + T) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => ?_)
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (p * deriv (c.u k) t - a * deriv c.x t),
      congrArg (fun z => z * (deriv c.x t ^ 2 + deriv (c.u k) t ^ 2)) hpa]
  linarith

end JS21

open JS21 OMA.S_arxiv_2109_13835_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13835_c2.main := by
  refine ⟨fun F γ h s s' => ?_, fun k a γ h s => ?_⟩
  · have H : ∀ T, Minimizing 1 γ s (s + T) ↔ Minimizing 1 γ s' (s' + T) := fun T =>
      ⟨transfer h s' s T, transfer h s s' T⟩
    refine ⟨fun T _ => H T, ?_⟩
    unfold cutTime
    simp only [H]
  · rw [EReal.eq_top_iff_forall_lt]
    intro y
    have h1 : ((|y| + 1 : ℝ) : EReal) ≤ cutTime k γ s :=
      le_iSup₂_of_le (f := fun (T : ℝ) (_ : 0 ≤ T ∧ Minimizing k γ s (s + T)) => (T : EReal))
        (|y| + 1) ⟨by positivity, line_min h s _ (by positivity)⟩ le_rfl
    refine lt_of_lt_of_le ?_ h1
    exact_mod_cast lt_of_le_of_lt (le_abs_self y) (lt_add_one _)

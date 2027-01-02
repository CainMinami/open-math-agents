import OMAStatements.S_mo_329929_c2
import Mathlib

open Set MeasureTheory

namespace VarStokes

open OMA.S_mo_329929_c2

/-! ### Partial derivatives -/

theorem hdt {F : ℝ → ℝ → ℝ → ℝ} (h : Smooth 1 F) (t x y : ℝ) :
    HasDerivAt (fun s => F s x y) (fderiv ℝ (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) (t, x, y) (1, 0, 0)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x, y)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t y))
  exact ((h.differentiable (by norm_num)) (t, x, y)).hasFDerivAt.comp_hasDerivAt t h1

theorem hdx {F : ℝ → ℝ → ℝ → ℝ} (h : Smooth 1 F) (t x y : ℝ) :
    HasDerivAt (fun s => F t s y) (fderiv ℝ (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) (t, x, y) (0, 1, 0)) x := by
  have h1 : HasDerivAt (fun s : ℝ => (t, s, y)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact ((h.differentiable (by norm_num)) (t, x, y)).hasFDerivAt.comp_hasDerivAt x h1

theorem hdy {F : ℝ → ℝ → ℝ → ℝ} (h : Smooth 1 F) (t x y : ℝ) :
    HasDerivAt (fun s => F t x s) (fderiv ℝ (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) (t, x, y) (0, 0, 1)) y := by
  have h1 : HasDerivAt (fun s : ℝ => (t, x, s)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  exact ((h.differentiable (by norm_num)) (t, x, y)).hasFDerivAt.comp_hasDerivAt y h1

theorem hDt {F : ℝ → ℝ → ℝ → ℝ} (h : Smooth 1 F) (t x y : ℝ) :
    HasDerivAt (fun s => F s x y) (Dt F t x y) t := (hdt h t x y).differentiableAt.hasDerivAt
theorem hDx {F : ℝ → ℝ → ℝ → ℝ} (h : Smooth 1 F) (t x y : ℝ) :
    HasDerivAt (fun s => F t s y) (Dx F t x y) x := (hdx h t x y).differentiableAt.hasDerivAt
theorem hDy {F : ℝ → ℝ → ℝ → ℝ} (h : Smooth 1 F) (t x y : ℝ) :
    HasDerivAt (fun s => F t x s) (Dy F t x y) y := (hdy h t x y).differentiableAt.hasDerivAt

theorem smooth_dir {F : ℝ → ℝ → ℝ → ℝ} {n : ℕ} (h : Smooth (n + 1) F) (v : ℝ × ℝ × ℝ) :
    ContDiff ℝ n fun q : ℝ × ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2) q v :=
  (ContDiff.fderiv_right (m := n) h (by norm_cast)).clm_apply contDiff_const

theorem smooth_one {F : ℝ → ℝ → ℝ → ℝ} {n : ℕ} (h : Smooth (n + 1) F) : Smooth 1 F :=
  ContDiff.of_le h (by norm_cast; omega)

theorem sDt {F : ℝ → ℝ → ℝ → ℝ} {n : ℕ} (h : Smooth (n + 1) F) : Smooth n (Dt F) :=
  (congrArg (ContDiff ℝ n) (funext fun q : ℝ × ℝ × ℝ =>
    (hdt (smooth_one h) q.1 q.2.1 q.2.2).deriv)).mpr (smooth_dir h (1, 0, 0))
theorem sDx {F : ℝ → ℝ → ℝ → ℝ} {n : ℕ} (h : Smooth (n + 1) F) : Smooth n (Dx F) :=
  (congrArg (ContDiff ℝ n) (funext fun q : ℝ × ℝ × ℝ =>
    (hdx (smooth_one h) q.1 q.2.1 q.2.2).deriv)).mpr (smooth_dir h (0, 1, 0))
theorem sDy {F : ℝ → ℝ → ℝ → ℝ} {n : ℕ} (h : Smooth (n + 1) F) : Smooth n (Dy F) :=
  (congrArg (ContDiff ℝ n) (funext fun q : ℝ × ℝ × ℝ =>
    (hdy (smooth_one h) q.1 q.2.1 q.2.2).deriv)).mpr (smooth_dir h (0, 0, 1))

theorem cont {F : ℝ → ℝ → ℝ → ℝ} {n : ℕ} (h : Smooth n F) :
    Continuous fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 q.2.2 := ContDiff.continuous h

/-! ### Integrals over the unit square -/

/-- Integral over the unit square. -/
noncomputable def J (H : ℝ → ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, H x y

/-- Joint continuity. -/
def C2 (H : ℝ → ℝ → ℝ) : Prop := Continuous fun z : ℝ × ℝ => H z.1 z.2

theorem C2.inner {H : ℝ → ℝ → ℝ} (h : C2 H) (x : ℝ) : Continuous (H x) :=
  h.comp (continuous_const.prodMk continuous_id)

theorem C2.outer {H : ℝ → ℝ → ℝ} (h : C2 H) (a b : ℝ) : Continuous fun x => ∫ y in a..b, H x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h a b

theorem C2.swap {H : ℝ → ℝ → ℝ} (h : C2 H) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, H x y = ∫ y in c..d, ∫ x in a..b, H x y := by
  refine intervalIntegral_intervalIntegral_swap ?_
  have : Continuous (Function.uncurry H) := h
  exact (this.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem J_mono {H K : ℝ → ℝ → ℝ} (hH : C2 H) (hK : C2 K)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, H x y ≤ K x y) : J H ≤ J K :=
  intervalIntegral.integral_mono_on zero_le_one ((hH.outer 0 1).intervalIntegrable _ _)
    ((hK.outer 0 1).intervalIntegrable _ _) fun x hx =>
    intervalIntegral.integral_mono_on zero_le_one ((hH.inner x).intervalIntegrable _ _)
      ((hK.inner x).intervalIntegrable _ _) (h x hx)

theorem J_add {H K : ℝ → ℝ → ℝ} (hH : C2 H) (hK : C2 K) :
    J (fun x y => H x y + K x y) = J H + J K := by
  unfold J
  rw [← intervalIntegral.integral_add ((hH.outer 0 1).intervalIntegrable _ _)
    ((hK.outer 0 1).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_add
    ((hH.inner x).intervalIntegrable _ _) ((hK.inner x).intervalIntegrable _ _)

theorem J_mul (r : ℝ) (H : ℝ → ℝ → ℝ) : J (fun x y => r * H x y) = r * J H := by
  simp [J, intervalIntegral.integral_const_mul]

theorem J_nonneg {H : ℝ → ℝ → ℝ} (h : ∀ x y, 0 ≤ H x y) : 0 ≤ J H :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    intervalIntegral.integral_nonneg zero_le_one fun y _ => h x y

theorem J_zero {H : ℝ → ℝ → ℝ} (hH : C2 H) (h : ∀ x y, 0 ≤ H x y) (h0 : J H ≤ 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, H x y = 0 := by
  intro x hx y hy
  by_contra hne
  have h1 : 0 < ∫ y in (0 : ℝ)..1, H x y := intervalIntegral.integral_pos zero_lt_one
    (hH.inner x).continuousOn (fun y _ => h x y) ⟨y, hy, lt_of_le_of_ne (h x y) (Ne.symm hne)⟩
  have h2 : 0 < J H := intervalIntegral.integral_pos zero_lt_one (hH.outer 0 1).continuousOn
    (fun x _ => intervalIntegral.integral_nonneg zero_le_one fun y _ => h x y) ⟨x, hx, h1⟩
  linarith

theorem slice {F : ℝ → ℝ → ℝ → ℝ} (h : Smooth 0 F) (t : ℝ) : C2 (F t) :=
  (cont h).comp (continuous_const.prodMk continuous_id)

/-- The divergence theorem for a field whose normal component vanishes on the boundary. -/
theorem J_div {P Q : ℝ → ℝ → ℝ → ℝ} (hP : Smooth 1 P) (hQ : Smooth 1 Q) (t : ℝ)
    (h0 : ∀ y ∈ Icc (0 : ℝ) 1, P t 0 y = 0 ∧ P t 1 y = 0)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, Q t x 0 = 0 ∧ Q t x 1 = 0) :
    J (fun x y => Dx P t x y + Dy Q t x y) = 0 := by
  have cP : C2 (Dx P t) := slice (sDx (n := 0) hP) t
  have cQ : C2 (Dy Q t) := slice (sDy (n := 0) hQ) t
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  rw [J_add cP cQ]
  have e1 : J (Dx P t) = 0 := by
    unfold J
    rw [cP.swap]
    have : ∀ y ∈ uIcc (0 : ℝ) 1, ∫ x in (0 : ℝ)..1, Dx P t x y = (fun _ => (0 : ℝ)) y := fun y hy => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDx hP t x y)
        ((cP.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
      rw [hI] at hy
      simp [h0 y hy]
    rw [intervalIntegral.integral_congr this]; simp
  have e2 : J (Dy Q t) = 0 := by
    unfold J
    have : ∀ x ∈ uIcc (0 : ℝ) 1, ∫ y in (0 : ℝ)..1, Dy Q t x y = (fun _ => (0 : ℝ)) x := fun x hx => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hDy hQ t x y)
        ((cQ.inner x).intervalIntegrable _ _)]
      rw [hI] at hx
      simp [h1 x hx]
    rw [intervalIntegral.integral_congr this]; simp
  rw [e1, e2, add_zero]

/-- Integrals over the square depend continuously on time. -/
theorem J_cont {F : ℝ → ℝ → ℝ → ℝ} (h : Smooth 0 F) : Continuous fun t => J (F t) := by
  have h1 : C2 fun t x => ∫ y in (0 : ℝ)..1, F t x y := by
    have : Continuous (Function.uncurry fun (z : ℝ × ℝ) (y : ℝ) => F z.1 z.2 y) :=
      (cont h).comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1
  exact h1.outer 0 1

/-- Differentiation under the integral. -/
theorem J_deriv {F : ℝ → ℝ → ℝ → ℝ} (h : Smooth 1 F) (t : ℝ) :
    HasDerivAt (fun t => J (F t)) (J (Dt F t)) t := by
  have hD : Smooth 0 (Dt F) := sDt (n := 0) h
  have hc := cont hD
  have key : ∀ t, J (F t) = J (F 0) + ∫ s in (0 : ℝ)..t, J (Dt F s) := by
    intro t
    have h1 : C2 fun s x => ∫ y in (0 : ℝ)..1, Dt F s x y := by
      have : Continuous (Function.uncurry fun (z : ℝ × ℝ) (y : ℝ) => Dt F z.1 z.2 y) :=
        hc.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1
    have h2 : ∫ s in (0 : ℝ)..t, J (Dt F s) = J fun x y => F t x y + (-1) * F 0 x y := by
      unfold J
      rw [h1.swap]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have h3 : C2 fun s y => Dt F s x y :=
        hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      change ∫ s in (0 : ℝ)..t, ∫ y in (0 : ℝ)..1, Dt F s x y = _
      rw [h3.swap]
      refine intervalIntegral.integral_congr fun y _ => ?_
      change ∫ s in (0 : ℝ)..t, Dt F s x y = _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDt h s x y)
        ((h3.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
      ring
    have s0 : ∀ t, C2 (F t) := slice (ContDiff.of_le h (by norm_num))
    rw [h2, J_add (s0 t) (by
      have := s0 0
      unfold C2 at this ⊢
      fun_prop), J_mul]
    ring
  rw [funext key]
  exact ((J_cont hD).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

/-! ### The energy estimate -/

theorem bounds (c : ℝ → ℝ → ℝ) (hc : ContDiff ℝ 1 (fun z : ℝ × ℝ => c z.1 z.2)) (hpos : ∀ x y, 0 < c x y) :
    Smooth 1 (fun _ x y => (c x y)⁻¹) ∧ ∃ m A K : ℝ, 0 < m ∧ 0 < A ∧ 0 ≤ K ∧
      ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, m ≤ (c x y)⁻¹ ∧ (c x y)⁻¹ ≤ A ∧
        Dx (fun _ x y => (c x y)⁻¹) t x y ^ 2 + Dy (fun _ x y => (c x y)⁻¹) t x y ^ 2 ≤
          4 * K * ((c x y)⁻¹) ^ 2 := by
  have hs : Smooth 1 (fun _ x y => (c x y)⁻¹) := by
    have : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => c q.2.1 q.2.2 := hc.comp contDiff_snd
    exact this.inv fun q => (hpos _ _).ne'
  refine ⟨hs, ?_⟩
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hc.continuous.continuousOn
  have hi : C2 fun x y => (c x y)⁻¹ := slice (F := fun _ x y => (c x y)⁻¹) (ContDiff.of_le hs (by norm_num)) 0
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn hi.continuousOn
  have hdx : C2 (Dx (fun _ x y => (c x y)⁻¹) 0) := slice (sDx (n := 0) hs) 0
  have hdy : C2 (Dy (fun _ x y => (c x y)⁻¹) 0) := slice (sDy (n := 0) hs) 0
  have hq : Continuous fun z : ℝ × ℝ => (Dx (fun _ x y => (c x y)⁻¹) 0 z.1 z.2 ^ 2 +
      Dy (fun _ x y => (c x y)⁻¹) 0 z.1 z.2 ^ 2) * c z.1 z.2 ^ 2 :=
    ((hdx.pow 2).add (hdy.pow 2)).mul (hc.continuous.pow 2)
  obtain ⟨K, hK⟩ := hS.exists_bound_of_continuousOn hq.continuousOn
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by simp
  have hM0 : 0 < M := lt_of_lt_of_le (norm_pos_iff.2 (hpos 0 0).ne') (hM _ h00)
  have hA0 : 0 < A := lt_of_lt_of_le (norm_pos_iff.2 (inv_pos.2 (hpos 0 0)).ne') (hA _ h00)
  refine ⟨M⁻¹, A, K / 4, inv_pos.2 hM0, hA0, by have := (norm_nonneg _).trans (hK _ h00); positivity,
    fun t x hx y hy => ⟨?_, ?_, ?_⟩⟩
  · exact inv_anti₀ (hpos x y) ((le_abs_self _).trans (hM (x, y) ⟨hx, hy⟩))
  · exact (le_abs_self _).trans (hA (x, y) ⟨hx, hy⟩)
  · have h1 := (le_abs_self _).trans (hK (x, y) ⟨hx, hy⟩)
    have h2 : 0 < c x y := hpos x y
    change (Dx (fun _ x y => (c x y)⁻¹) 0 x y ^ 2 + Dy (fun _ x y => (c x y)⁻¹) 0 x y ^ 2) * c x y ^ 2 ≤ K at h1
    change Dx (fun _ x y => (c x y)⁻¹) 0 x y ^ 2 + Dy (fun _ x y => (c x y)⁻¹) 0 x y ^ 2 ≤ _
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith

/-- The pointwise inequality behind the energy estimate. -/
theorem pointwise {a ax ay K c u w ux uy wx wy uxx uyy wxx wyy ut wt p px py f₁ f₂ : ℝ}
    (ha : 0 < a) (hac : a * c = 1) (hK : ax ^ 2 + ay ^ 2 ≤ 4 * K * a ^ 2)
    (h1 : ut + c * px = uxx + uyy + f₁) (h2 : wt + c * py = wxx + wyy + f₂) (hd : ux + wy = 0) :
    a * (2 * u * ut + 2 * w * wt) ≤ (2 * K + 1) * (a * (u ^ 2 + w ^ 2)) + a * (f₁ ^ 2 + f₂ ^ 2) +
      ((2 * (ax * (u * ux + w * wx) + a * (ux * ux + u * uxx + (wx * wx + w * wxx))) -
          2 * (ux * p + u * px)) +
        (2 * (ay * (u * uy + w * wy) + a * (uy * uy + u * uyy + (wy * wy + w * wyy))) -
          2 * (wy * p + w * py))) := by
  have e1 : a * ut = a * (uxx + uyy + f₁) - px := by linear_combination a * h1 - px * hac
  have e2 : a * wt = a * (wxx + wyy + f₂) - py := by linear_combination a * h2 - py * hac
  have e3 : a * (2 * u * ut + 2 * w * wt) = 2 * u * (a * ut) + 2 * w * (a * wt) := by ring
  rw [e3, e1, e2]
  have q : 0 ≤ (2 * a * ux + ax * u) ^ 2 + (2 * a * uy + ay * u) ^ 2 + (2 * a * wx + ax * w) ^ 2 +
    (2 * a * wy + ay * w) ^ 2 := by positivity
  have q2 : (ax ^ 2 + ay ^ 2) * (u ^ 2 + w ^ 2) ≤ 4 * K * a ^ 2 * (u ^ 2 + w ^ 2) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have q3 : 0 ≤ (4 * a) * (a * (ux ^ 2 + uy ^ 2 + wx ^ 2 + wy ^ 2) + ax * (u * ux + w * wx) +
      ay * (u * uy + w * wy) + K * a * (u ^ 2 + w ^ 2)) := by nlinarith
  have q4 := nonneg_of_mul_nonneg_right q3 (by positivity)
  have q5 : 0 ≤ a * ((u - f₁) ^ 2 + (w - f₂) ^ 2) := by positivity
  have q6 : p * (ux + wy) = 0 := by rw [hd, mul_zero]
  nlinarith

theorem energy {c : ℝ → ℝ → ℝ} {T K : ℝ} (hs : Smooth 1 (fun _ x y => (c x y)⁻¹)) (hpos : ∀ x y, 0 < c x y)
    (hK0 : 0 ≤ K)
    (hK : ∀ t, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      Dx (fun _ x y => (c x y)⁻¹) t x y ^ 2 + Dy (fun _ x y => (c x y)⁻¹) t x y ^ 2 ≤ 4 * K * ((c x y)⁻¹) ^ 2)
    {f₁ f₂ u w p : ℝ → ℝ → ℝ → ℝ} (hf₁ : Smooth 0 f₁) (hf₂ : Smooth 0 f₂)
    (h : IsSolution c T f₁ f₂ (fun _ _ _ => 0) u w p) (t : ℝ) (ht : t ∈ Icc 0 T) :
    J (fun x y => (c x y)⁻¹ * (u t x y ^ 2 + w t x y ^ 2)) ≤ Real.exp ((2 * K + 1) * T) *
      (J (fun x y => (c x y)⁻¹ * (u 0 x y ^ 2 + w 0 x y ^ 2)) +
        ∫ s in (0 : ℝ)..T, J (fun x y => (c x y)⁻¹ * (f₁ s x y ^ 2 + f₂ s x y ^ 2))) := by
  obtain ⟨hu, hw, hp⟩ := h.smooth
  have hu1 : Smooth 1 u := smooth_one (n := 1) hu
  have hw1 : Smooth 1 w := smooth_one (n := 1) hw
  have hux : Smooth 1 (Dx u) := sDx (n := 1) hu
  have huy : Smooth 1 (Dy u) := sDy (n := 1) hu
  have hwx : Smooth 1 (Dx w) := sDx (n := 1) hw
  have hwy : Smooth 1 (Dy w) := sDy (n := 1) hw
  set a : ℝ → ℝ → ℝ → ℝ := fun _ x y => (c x y)⁻¹ with ha
  let G : ℝ → ℝ → ℝ → ℝ := fun t x y => a t x y * (u t x y ^ 2 + w t x y ^ 2)
  let Φ : ℝ → ℝ → ℝ → ℝ := fun t x y => a t x y * (f₁ t x y ^ 2 + f₂ t x y ^ 2)
  let P : ℝ → ℝ → ℝ → ℝ := fun t x y =>
    2 * (a t x y * (u t x y * Dx u t x y + w t x y * Dx w t x y)) - 2 * (u t x y * p t x y)
  let Q : ℝ → ℝ → ℝ → ℝ := fun t x y =>
    2 * (a t x y * (u t x y * Dy u t x y + w t x y * Dy w t x y)) - 2 * (w t x y * p t x y)
  have hG : Smooth 1 G := ContDiff.mul hs ((ContDiff.pow hu1 2).add (ContDiff.pow hw1 2))
  have hΦ : Smooth 0 Φ := ContDiff.mul (ContDiff.of_le hs (by norm_num))
    ((ContDiff.pow hf₁ 2).add (ContDiff.pow hf₂ 2))
  have hP : Smooth 1 P := (contDiff_const.mul (ContDiff.mul hs
    ((ContDiff.mul hu1 hux).add (ContDiff.mul hw1 hwx)))).sub (contDiff_const.mul (ContDiff.mul hu1 hp))
  have hQ : Smooth 1 Q := (contDiff_const.mul (ContDiff.mul hs
    ((ContDiff.mul hu1 huy).add (ContDiff.mul hw1 hwy)))).sub (contDiff_const.mul (ContDiff.mul hw1 hp))
  have h0G : Smooth 0 G := ContDiff.of_le hG (by norm_num)
  -- differential inequality
  have hdiff : ∀ s ∈ Icc 0 T, J (Dt G s) ≤ (2 * K + 1) * J (G s) + J (Φ s) := by
    intro s hs'
    have cDiv : C2 fun x y => Dx P s x y + Dy Q s x y :=
      (slice (sDx (n := 0) hP) s).add (slice (sDy (n := 0) hQ) s)
    have cG : C2 fun x y => (2 * K + 1) * G s x y := continuous_const.mul (slice h0G s)
    have cGΦ : C2 fun x y => (2 * K + 1) * G s x y + Φ s x y := cG.add (slice hΦ s)
    have hle : J (Dt G s) ≤ J fun x y => ((2 * K + 1) * G s x y + Φ s x y) +
        (Dx P s x y + Dy Q s x y) := by
      refine J_mono (slice (sDt (n := 0) hG) s) (cGΦ.add cDiv) fun x hx y hy => ?_
      have eG : Dt G s x y = a s x y * (2 * u s x y * Dt u s x y + 2 * w s x y * Dt w s x y) := by
        have := (((hDt hu1 s x y).pow 2).add ((hDt hw1 s x y).pow 2)).const_mul ((c x y)⁻¹)
        refine (HasDerivAt.deriv this).trans ?_
        simp [ha]
      have eP : Dx P s x y = 2 * (Dx a s x y * (u s x y * Dx u s x y + w s x y * Dx w s x y) +
          a s x y * (Dx u s x y * Dx u s x y + u s x y * Dx (Dx u) s x y +
            (Dx w s x y * Dx w s x y + w s x y * Dx (Dx w) s x y))) -
          2 * (Dx u s x y * p s x y + u s x y * Dx p s x y) :=
        HasDerivAt.deriv ((((hDx hs s x y).mul (((hDx hu1 s x y).mul (hDx hux s x y)).add
          ((hDx hw1 s x y).mul (hDx hwx s x y)))).const_mul 2).sub
          (((hDx hu1 s x y).mul (hDx hp s x y)).const_mul 2))
      have eQ : Dy Q s x y = 2 * (Dy a s x y * (u s x y * Dy u s x y + w s x y * Dy w s x y) +
          a s x y * (Dy u s x y * Dy u s x y + u s x y * Dy (Dy u) s x y +
            (Dy w s x y * Dy w s x y + w s x y * Dy (Dy w) s x y))) -
          2 * (Dy w s x y * p s x y + w s x y * Dy p s x y) :=
        HasDerivAt.deriv ((((hDy hs s x y).mul (((hDy hu1 s x y).mul (hDy huy s x y)).add
          ((hDy hw1 s x y).mul (hDy hwy s x y)))).const_mul 2).sub
          (((hDy hw1 s x y).mul (hDy hp s x y)).const_mul 2))
      rw [eG, eP, eQ]
      exact pointwise (inv_pos.2 (hpos x y)) (inv_mul_cancel₀ (hpos x y).ne') (hK s x hx y hy)
        (h.eq₁ s hs' x hx y hy) (h.eq₂ s hs' x hx y hy) (h.div s hs' x hx y hy)
    have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rw [J_add cGΦ cDiv, J_div hP hQ s
      (fun y hy => by
        simp [P, h.boundary s hs' 0 z y hy (by simp), h.boundary s hs' 1 o y hy (by simp)])
      (fun x hx => by
        simp [Q, h.boundary s hs' x hx 0 z (by simp), h.boundary s hs' x hx 1 o (by simp)]),
      J_add cG (slice hΦ s), J_mul, add_zero] at hle
    exact hle
  have hΦ0 : ∀ s, 0 ≤ J (Φ s) := fun s => J_nonneg fun x y =>
    mul_nonneg (inv_pos.2 (hpos x y)).le (by positivity)
  set M := 2 * K + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  -- integrate it
  have hder : ∀ s, HasDerivAt (fun s => Real.exp (-M * s) * J (G s) - ∫ r in (0 : ℝ)..s, J (Φ r))
      (Real.exp (-M * s) * (-M) * J (G s) + Real.exp (-M * s) * J (Dt G s) - J (Φ s)) s := by
    intro s
    have e1 : HasDerivAt (fun s : ℝ => Real.exp (-M * s)) (Real.exp (-M * s) * (-M)) s := by
      have : HasDerivAt (fun s : ℝ => -M * s) (-M) s := by
        simpa using (hasDerivAt_id s).const_mul (-M)
      exact this.exp
    exact (e1.mul (J_deriv hG s)).sub ((J_cont hΦ).integral_hasStrictDerivAt 0 s).hasDerivAt
  have hanti : AntitoneOn (fun s => Real.exp (-M * s) * J (G s) - ∫ r in (0 : ℝ)..s, J (Φ r)) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => (hder s).hasDerivWithinAt) ?_
    intro s hs'
    rw [interior_Icc] at hs'
    have h1 := hdiff s ⟨hs'.1.le, hs'.2.le⟩
    have h2 : Real.exp (-M * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs'.1])
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-M * s)).le
    have h4 := mul_le_mul_of_nonneg_right h2 (hΦ0 s)
    nlinarith
  have hfin := hanti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  simp only [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at hfin
  have hmono : ∫ r in (0 : ℝ)..t, J (Φ r) ≤ ∫ r in (0 : ℝ)..T, J (Φ r) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((J_cont hΦ).intervalIntegrable 0 t) ((J_cont hΦ).intervalIntegrable t T)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) ht.2 fun s _ => hΦ0 s]
  have hstep : Real.exp (-M * t) * J (G t) ≤ J (G 0) + ∫ r in (0 : ℝ)..T, J (Φ r) := by linarith
  have hR : 0 ≤ J (G 0) + ∫ r in (0 : ℝ)..T, J (Φ r) :=
    (mul_nonneg (Real.exp_pos _).le (J_nonneg fun x y =>
      mul_nonneg (inv_pos.2 (hpos x y)).le (by positivity))).trans hstep
  calc J (G t) = Real.exp (M * t) * (Real.exp (-M * t) * J (G t)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (M * t) * (J (G 0) + ∫ r in (0 : ℝ)..T, J (Φ r)) :=
        mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    _ ≤ Real.exp (M * T) * (J (G 0) + ∫ r in (0 : ℝ)..T, J (Φ r)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hM0)) hR

theorem sq_cont {f g : ℝ → ℝ → ℝ → ℝ} (hf : Smooth 0 f) (hg : Smooth 0 g) :
    Smooth 0 fun t x y => f t x y ^ 2 + g t x y ^ 2 := (ContDiff.pow hf 2).add (ContDiff.pow hg 2)

theorem estimate (c : ℝ → ℝ → ℝ) (hc : ContDiff ℝ 1 (fun z : ℝ × ℝ => c z.1 z.2)) (hpos : ∀ x y, 0 < c x y)
    (T : ℝ) (hT : 0 < T) : ∃ C : ℝ, ∀ f₁ f₂ u w p : ℝ → ℝ → ℝ → ℝ, Smooth 0 f₁ → Smooth 0 f₂ →
      IsSolution c T f₁ f₂ (fun _ _ _ => 0) u w p → ∀ t ∈ Icc 0 T,
        normSq u w t ≤ C * (normSq u w 0 + ∫ s in (0 : ℝ)..T, normSq f₁ f₂ s) := by
  obtain ⟨hs, m, A, K, hm, hA, hK, hb⟩ := bounds c hc hpos
  have hs0 : Smooth 0 (fun _ x y => (c x y)⁻¹) := ContDiff.of_le hs (by norm_num)
  refine ⟨m⁻¹ * (Real.exp ((2 * K + 1) * T) * A), fun f₁ f₂ u w p hf₁ hf₂ h t ht => ?_⟩
  have he := energy hs hpos hK (fun t x hx y hy => (hb t x hx y hy).2.2) hf₁ hf₂ h t ht
  have hu : Smooth 0 u := ContDiff.of_le h.smooth.1 (by norm_num)
  have hw : Smooth 0 w := ContDiff.of_le h.smooth.2.1 (by norm_num)
  have up : ∀ {f g : ℝ → ℝ → ℝ → ℝ}, Smooth 0 f → Smooth 0 g → ∀ s,
      J (fun x y => (c x y)⁻¹ * (f s x y ^ 2 + g s x y ^ 2)) ≤ A * normSq f g s := by
    intro f g hf hg s
    change _ ≤ A * J (fun x y => f s x y ^ 2 + g s x y ^ 2)
    rw [← J_mul]
    exact J_mono ((slice hs0 s).mul (slice (sq_cont hf hg) s))
      (continuous_const.mul (slice (sq_cont hf hg) s)) fun x hx y hy =>
      mul_le_mul_of_nonneg_right (hb s x hx y hy).2.1 (by positivity)
  have low : m * normSq u w t ≤ J (fun x y => (c x y)⁻¹ * (u t x y ^ 2 + w t x y ^ 2)) := by
    change m * J (fun x y => u t x y ^ 2 + w t x y ^ 2) ≤ _
    rw [← J_mul]
    exact J_mono (continuous_const.mul (slice (sq_cont hu hw) t))
      ((slice hs0 t).mul (slice (sq_cont hu hw) t)) fun x hx y hy =>
      mul_le_mul_of_nonneg_right (hb t x hx y hy).1 (by positivity)
  have hint : ∫ s in (0 : ℝ)..T, J (fun x y => (c x y)⁻¹ * (f₁ s x y ^ 2 + f₂ s x y ^ 2)) ≤
      A * ∫ s in (0 : ℝ)..T, normSq f₁ f₂ s := by
    rw [← intervalIntegral.integral_const_mul]
    have hΦ : Smooth 0 fun s x y => (c x y)⁻¹ * (f₁ s x y ^ 2 + f₂ s x y ^ 2) :=
      ContDiff.mul hs0 (sq_cont hf₁ hf₂)
    exact intervalIntegral.integral_mono_on hT.le
      ((J_cont hΦ).intervalIntegrable _ _)
      ((continuous_const.mul (J_cont (sq_cont hf₁ hf₂))).intervalIntegrable _ _) fun s _ => up hf₁ hf₂ s
  have hall : m * normSq u w t ≤ Real.exp ((2 * K + 1) * T) *
      (A * (normSq u w 0 + ∫ s in (0 : ℝ)..T, normSq f₁ f₂ s)) := by
    refine low.trans (he.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
    rw [mul_add]
    exact add_le_add (up hu hw 0) hint
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hm]
  linarith

/-! ### Uniqueness -/

theorem dsub {u u' : ℝ → ℝ → ℝ → ℝ} (h : Smooth 1 u) (h' : Smooth 1 u') :
    Dt (fun t x y => u t x y - u' t x y) = (fun t x y => Dt u t x y - Dt u' t x y) ∧
    Dx (fun t x y => u t x y - u' t x y) = (fun t x y => Dx u t x y - Dx u' t x y) ∧
    Dy (fun t x y => u t x y - u' t x y) = (fun t x y => Dy u t x y - Dy u' t x y) :=
  ⟨funext fun t => funext fun x => funext fun y => ((hDt h t x y).sub (hDt h' t x y)).deriv,
    funext fun t => funext fun x => funext fun y => ((hDx h t x y).sub (hDx h' t x y)).deriv,
    funext fun t => funext fun x => funext fun y => ((hDy h t x y).sub (hDy h' t x y)).deriv⟩

theorem sol_sub {c : ℝ → ℝ → ℝ} {T : ℝ} {f₁ f₂ g u w p u' w' p' : ℝ → ℝ → ℝ → ℝ}
    (h : IsSolution c T f₁ f₂ g u w p) (h' : IsSolution c T f₁ f₂ g u' w' p') :
    IsSolution c T (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
      (fun t x y => u t x y - u' t x y) (fun t x y => w t x y - w' t x y)
      (fun t x y => p t x y - p' t x y) := by
  obtain ⟨hu, hw, hp⟩ := h.smooth
  obtain ⟨hu', hw', hp'⟩ := h'.smooth
  obtain ⟨u1, u2, u3⟩ := dsub (smooth_one (n := 1) hu) (smooth_one (n := 1) hu')
  obtain ⟨w1, w2, w3⟩ := dsub (smooth_one (n := 1) hw) (smooth_one (n := 1) hw')
  obtain ⟨-, p2, p3⟩ := dsub hp hp'
  obtain ⟨-, ux, -⟩ := dsub (sDx (n := 1) hu) (sDx (n := 1) hu')
  obtain ⟨-, -, uy⟩ := dsub (sDy (n := 1) hu) (sDy (n := 1) hu')
  obtain ⟨-, wx, -⟩ := dsub (sDx (n := 1) hw) (sDx (n := 1) hw')
  obtain ⟨-, -, wy⟩ := dsub (sDy (n := 1) hw) (sDy (n := 1) hw')
  refine ⟨⟨hu.sub hu', hw.sub hw', hp.sub hp'⟩, fun t ht x hx y hy => ?_, fun t ht x hx y hy => ?_,
    fun t ht x hx y hy => ?_, fun t ht x hx y hy hb => ?_⟩
  · rw [u1, u2, u3, p2, ux, uy]
    linear_combination h.eq₁ t ht x hx y hy - h'.eq₁ t ht x hx y hy
  · rw [w1, w2, w3, p3, wx, wy]
    linear_combination h.eq₂ t ht x hx y hy - h'.eq₂ t ht x hx y hy
  · rw [u2, w3]
    linear_combination h.div t ht x hx y hy - h'.div t ht x hx y hy
  · obtain ⟨a, b⟩ := h.boundary t ht x hx y hy hb
    obtain ⟨a', b'⟩ := h'.boundary t ht x hx y hy hb
    exact ⟨by rw [a, a', sub_zero], by rw [b, b', sub_zero]⟩

/-- A function vanishing on the closed box has vanishing derivatives inside. -/
theorem inside {u : ℝ → ℝ → ℝ → ℝ} {T : ℝ}
    (h : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, u t x y = 0)
    {t x y : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    Dt u t x y = 0 ∧ Dx (Dx u) t x y = 0 ∧ Dy (Dy u) t x y = 0 := by
  have hxx : ∀ x ∈ Ioo (0 : ℝ) 1, Dx u t x y = 0 := fun x hx => by
    have : (fun s => u t s y) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
      exact h t (Ioo_subset_Icc_self ht) s (Ioo_subset_Icc_self hs) y (Ioo_subset_Icc_self hy)
    unfold Dx; rw [this.deriv_eq]; simp
  have hyy : ∀ y ∈ Ioo (0 : ℝ) 1, Dy u t x y = 0 := fun y hy => by
    have : (fun s => u t x s) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      exact h t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx) s (Ioo_subset_Icc_self hs)
    unfold Dy; rw [this.deriv_eq]; simp
  refine ⟨?_, ?_, ?_⟩
  · have : (fun s => u s x y) =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact h s (Ioo_subset_Icc_self hs) x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)
    unfold Dt; rw [this.deriv_eq]; simp
  · have : (fun s => Dx u t s y) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs using hxx s hs
    change deriv (fun s => Dx u t s y) x = 0
    rw [this.deriv_eq]; simp
  · have : (fun s => Dy u t x s) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs using hyy s hs
    change deriv (fun s => Dy u t x s) y = 0
    rw [this.deriv_eq]; simp

/-- A continuous function vanishing inside the box vanishes on the closed box. -/
theorem to_closed {F : ℝ → ℝ → ℝ → ℝ} (hF : Smooth 0 F) {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, F t x y = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, F t x y = 0 := by
  have hcl : IsClosed {q : ℝ × ℝ × ℝ | F q.1 q.2.1 q.2.2 = 0} := isClosed_eq (cont hF) continuous_const
  have hsub : closure (Ioo 0 T ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ⊆
      {q : ℝ × ℝ × ℝ | F q.1 q.2.1 q.2.2 = 0} :=
    closure_minimal (fun q hq => h q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2) hcl
  rw [closure_prod_eq, closure_prod_eq, closure_Ioo hT.ne, closure_Ioo zero_ne_one] at hsub
  exact fun t ht x hx y hy => hsub (show (t, x, y) ∈ _ from ⟨ht, hx, hy⟩)

theorem unique (c : ℝ → ℝ → ℝ) (hc : ContDiff ℝ 1 (fun z : ℝ × ℝ => c z.1 z.2)) (hpos : ∀ x y, 0 < c x y)
    (T : ℝ) (hT : 0 < T) (u w p : ℝ → ℝ → ℝ → ℝ)
    (h : IsSolution c T (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) u w p)
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, u 0 x y = 0 ∧ w 0 x y = 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        u t x y = 0 ∧ w t x y = 0 ∧ Dx p t x y = 0 ∧ Dy p t x y = 0 := by
  obtain ⟨C, hC⟩ := estimate c hc hpos T hT
  have hz : Smooth 0 fun _ _ _ => (0 : ℝ) := contDiff_const
  have hu : Smooth 0 u := ContDiff.of_le h.smooth.1 (by norm_num)
  have hw : Smooth 0 w := ContDiff.of_le h.smooth.2.1 (by norm_num)
  have hn0 : normSq u w 0 = 0 := by
    refine le_antisymm ?_ (J_nonneg (H := fun x y => u 0 x y ^ 2 + w 0 x y ^ 2) fun x y => by positivity)
    have := J_mono (slice (sq_cont hu hw) 0) (slice hz 0) fun x hx y hy => by
      simp [h0 x hx y hy]
    refine this.trans (le_of_eq ?_)
    simp [J]
  have hv : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, u t x y = 0 ∧ w t x y = 0 := by
    intro t ht x hx y hy
    have h1 := hC _ _ u w p hz hz h t ht
    rw [hn0] at h1
    have h2 : normSq u w t ≤ 0 := by simpa [normSq] using h1
    have h3 := J_zero (slice (sq_cont hu hw) t) (fun x y => by positivity) h2 x hx y hy
    constructor <;> nlinarith [sq_nonneg (u t x y), sq_nonneg (w t x y)]
  have hpx : Smooth 0 (Dx p) := sDx (n := 0) h.smooth.2.2
  have hpy : Smooth 0 (Dy p) := sDy (n := 0) h.smooth.2.2
  have gx := to_closed hpx hT fun t ht x hx y hy => by
    obtain ⟨a1, a2, a3⟩ := inside (fun t ht x hx y hy => (hv t ht x hx y hy).1) ht hx hy
    have := h.eq₁ t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)
    rw [a1, a2, a3] at this
    simpa [(hpos x y).ne'] using this
  have gy := to_closed hpy hT fun t ht x hx y hy => by
    obtain ⟨a1, a2, a3⟩ := inside (fun t ht x hx y hy => (hv t ht x hx y hy).2) ht hx hy
    have := h.eq₂ t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)
    rw [a1, a2, a3] at this
    simpa [(hpos x y).ne'] using this
  exact fun t ht x hx y hy => ⟨(hv t ht x hx y hy).1, (hv t ht x hx y hy).2, gx t ht x hx y hy,
    gy t ht x hx y hy⟩

end VarStokes

open VarStokes OMA.S_mo_329929_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_329929_c2.main := by
  intro c hc hpos T hT
  refine ⟨estimate c hc hpos T hT, ?_⟩
  intro f₁ f₂ g u w p u' w' p' h h' h0 t ht x hx y hy
  obtain ⟨a1, a2, a3, a4⟩ := unique c hc hpos T hT _ _ _ (sol_sub h h')
    (fun x hx y hy => ⟨sub_eq_zero.2 (h0 x hx y hy).1, sub_eq_zero.2 (h0 x hx y hy).2⟩) t ht x hx y hy
  obtain ⟨-, p2, p3⟩ := dsub h.smooth.2.2 h'.smooth.2.2
  rw [p2] at a3
  rw [p3] at a4
  exact ⟨sub_eq_zero.1 a1, sub_eq_zero.1 a2, sub_eq_zero.1 a3, sub_eq_zero.1 a4⟩

import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H1.R2 of step NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
Endpoint regularity via fixed-scale concentration and half-space backward uniqueness

For a velocity with bounded spatial L³ norm, the same time slice can contain
only finitely many disjoint balls with a fixed positive cubic mass. We turn
this observation into a bound on speed, conditional on three local results.

* H1 is a small local energy criterion on a fixed cylinder.
* H2 asks for compactness on the exterior of a ball and a single nonzero
  analytic vorticity slice. There is no terminal vanishing assumption.
* H3 is backward uniqueness for a linear parabolic inequality in a half-space.

The argument uses the backward uniqueness method of Escauriaza, Seregin and
Šverák (Russian Math. Surveys 58, 2003) and the single-time annulus summation
in Tao, arXiv:1908.04958, section 5. Here compactness on a fixed cylinder,
the real analytic identity theorem and a Taylor estimate give a uniform
ball of large speed. No trace of the original solution at time T is used.

For early times we prove a separate spatial H² estimate by integrating the
Taylor formula from x+y back toward x, along the path x+s²y.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R2

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open Metric Filter
open scoped Laplacian ENNReal Topology

/-- Smallness criterion on one normalized slab. A possible route is local
energy control from the cubic bound, interpolation of L² with L^(10/3),
then epsilon regularity on a smaller cylinder after pressure localization. -/
def H1 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ M : ℝ, 0 < M ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Icc (-4) 0) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Icc (-4) 0) ∧
        (∀ y, ∀ s ∈ Ioo (-4) 0, deriv (v y) s +
          fderiv ℝ (v · s) y (v y s) = Δ (v · s) y - gradient (p · s) y) ∧
        (∀ y, ∀ s ∈ Ioo (-4) 0, ∇⬝ (v · s) y = 0) ∧
        (∀ s ∈ Icc (-4) 0, (∫⁻ y, ‖v y s‖ₑ ^ (3 : ℕ)) ≤ ENNReal.ofReal A ^ 3)) →
      M < ‖v 0 0‖ →
      ENNReal.ofReal ε ≤ ∫⁻ s in Ioo (-1 : ℝ) 0, ∫⁻ y in ball (0 : ℝ³) 1, ‖v y s‖ₑ ^ (2 : ℕ)

/-- Compactness for a sequence with positive local kinetic energy. Extract
a strong local limit, retain a nonzero regular analytic slice, and obtain
uniform spatial estimates on fixed exterior cylinders by epsilon regularity.
Only the terminal curl is required to converge, component by component.
The index after which the unit ball estimates hold may depend on its center. -/
def H2 : Prop :=
  ∀ A ε : ℝ, 0 < A → 0 < ε →
    ∀ (v : ℕ → ℝ³ → ℝ → ℝ³) (p : ℕ → ℝ³ → ℝ → ℝ),
      (∀ n, (ContDiffOn ℝ ∞ (↿(v n)) (univ ×ˢ Icc (-4) 0) ∧
        ContDiffOn ℝ ∞ (↿(p n)) (univ ×ˢ Icc (-4) 0) ∧
        (∀ y, ∀ s ∈ Ioo (-4) 0, deriv (v n y) s +
          fderiv ℝ (v n · s) y (v n y s) = Δ (v n · s) y - gradient (p n · s) y) ∧
        (∀ y, ∀ s ∈ Ioo (-4) 0, ∇⬝ (v n · s) y = 0) ∧
        (∀ s ∈ Icc (-4) 0, (∫⁻ y, ‖v n y s‖ₑ ^ (3 : ℕ)) ≤ ENNReal.ofReal A ^ 3)) ∧
        ENNReal.ofReal ε ≤ ∫⁻ s in Ioo (-1 : ℝ) 0, ∫⁻ y in ball (0 : ℝ³) 1, ‖v n y s‖ₑ ^ (2 : ℕ)) →
      ∃ R : ℝ, 2 < R ∧ ∃ C : ℝ, 0 < C ∧ ∃ w : ℝ³ → ℝ → ℝ³,
        (ContinuousOn (↿w) ({x | R < ‖x‖} ×ˢ Icc (-1) 0) ∧
        (∀ x, R < ‖x‖ → ∀ s ∈ Ioo (-1) 0,
          DifferentiableAt ℝ (w x) s ∧ ContDiffAt ℝ 2 (w · s) x ∧
          ‖w x s‖ + ‖fderiv ℝ (w · s) x‖ + ‖fderiv ℝ (fderiv ℝ (w · s)) x‖ ≤ C ∧
          ‖deriv (w x) s - Δ (w · s) x‖ ≤ C * (‖w x s‖ + ‖fderiv ℝ (w · s) x‖))) ∧
        (∃ s ∈ Ioo (-1) 0, AnalyticOnNhd ℝ (w · s) univ ∧ ∃ q, w q s ≠ 0) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x, R < ‖x‖ →
          (∀ i : Fin 3, Tendsto (fun n =>
            let e := EuclideanSpace.basisFun (Fin 3) ℝ
            let L := fderiv ℝ (v (φ n) · 0) x
            inner ℝ (L (e (i + 1))) (e (i + 2)) - inner ℝ (L (e (i + 2))) (e (i + 1)))
            atTop (𝓝 (w x 0 i))) ∧
          ∀ᶠ n in atTop, ∀ y ∈ ball x 1, ‖fderiv ℝ (v (φ n) · 0) y‖ ≤ C ∧
            ‖fderiv ℝ (fderiv ℝ (v (φ n) · 0)) y‖ ≤ C

/-- Half-space backward uniqueness, in forward time with zero final data.
The time derivative and Laplacian are required only in the open slab. -/
def H3 : Prop :=
  ∀ a : ℝ³, a ≠ 0 → ∀ b C : ℝ, 0 < C → ∀ w : ℝ³ → ℝ → ℝ³,
      (ContinuousOn (↿w) ({x | b < inner ℝ a x} ×ˢ Icc (-1) 0) ∧
        (∀ x, b < inner ℝ a x → ∀ s ∈ Ioo (-1) 0,
          DifferentiableAt ℝ (w x) s ∧ ContDiffAt ℝ 2 (w · s) x ∧
          ‖w x s‖ + ‖fderiv ℝ (w · s) x‖ + ‖fderiv ℝ (fderiv ℝ (w · s)) x‖ ≤ C ∧
          ‖deriv (w x) s - Δ (w · s) x‖ ≤ C * (‖w x s‖ + ‖fderiv ℝ (w · s) x‖))) →
      (∀ x, b < inner ℝ a x → w x 0 = 0) →
      ∀ x, b < inner ℝ a x → ∀ s ∈ Ioo (-1) 0, w x s = 0

lemma cube_budget {f : ℝ³ → ℝ³} {C : ℝ}
    (hc : eLpNorm f 3 volume ≤ ENNReal.ofReal C) :
    (∫⁻ x, ‖f x‖ₑ ^ (3 : ℕ)) ≤ ENNReal.ofReal C ^ 3 := by
  have he : (∫⁻ x, ‖f x‖ₑ ^ (3 : ℕ)) = eLpNorm f 3 volume ^ (3 : ℕ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  rw [he]
  exact pow_le_pow_left₀ bot_le hc 3

lemma zero_slice {f : ℝ³ → ℝ³} (hf : Continuous f) {C : ℝ}
    (hc : eLpNorm f 3 volume ≤ ENNReal.ofReal C) (hC : C ≤ 0) : f = 0 := by
  rw [ENNReal.ofReal_of_nonpos hC] at hc
  exact (hf.ae_eq_iff_eq volume continuous_zero).mp
    ((eLpNorm_eq_zero_iff hf.aestronglyMeasurable (by norm_num)).mp (le_bot_iff.mp hc))

lemma finite_budget {B m : ℝ≥0∞} (hb : B ≠ ⊤) (hm : 0 < m) :
    ∃ n : ℕ, B < n * m := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hb hm.ne')
  exact ⟨n, (ENNReal.div_lt_iff (Or.inl hm.ne') (Or.inr hb)).mp hn⟩

lemma ball_mass {f : ℝ³ → ℝ³} {z : ℝ³} {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hf : ∀ y ∈ ball z r, a ≤ ‖f y‖) :
    ENNReal.ofReal (a * r) ^ 3 * volume (ball (0 : ℝ³) 1) ≤
    ∫⁻ y in ball z r, ‖f y‖ₑ ^ (3 : ℕ) := by
  calc
    _ = ∫⁻ _ in ball z r, ENNReal.ofReal a ^ 3 := by
      rw [setLIntegral_const, Measure.addHaar_ball volume z hr.le]
      simp only [finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le,
        ENNReal.ofReal_mul ha.le, mul_pow, mul_assoc]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_ball
      intro y hy
      apply pow_le_pow_left₀ bot_le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hf y hy)

lemma pack_budget {f : ℝ³ → ℝ³} {C : ℝ}
    (hc : eLpNorm f 3 volume ≤ ENNReal.ofReal C)
    {m : ℝ≥0∞} {n : ℕ} (s : ℕ → Set ℝ³)
    (hdisj : Pairwise (fun i j => Disjoint (s i) (s j)))
    (hm : ∀ i, MeasurableSet (s i))
    (hw : ∀ i < n, m ≤ ∫⁻ y in s i, ‖f y‖ₑ ^ (3 : ℕ)) :
    n * m ≤ ENNReal.ofReal C ^ 3 := by
  calc
    _ = ∑ _i ∈ Finset.range n, m := by simp
    _ ≤ ∑ i ∈ Finset.range n, ∫⁻ y in s i, ‖f y‖ₑ ^ (3 : ℕ) :=
      Finset.sum_le_sum (fun i hi => hw i (Finset.mem_range.mp hi))
    _ = ∫⁻ y in ⋃ i ∈ Finset.range n, s i, ‖f y‖ₑ ^ (3 : ℕ) :=
      (lintegral_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun i _ => hm i) _).symm
    _ ≤ ∫⁻ y, ‖f y‖ₑ ^ (3 : ℕ) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := cube_budget hc

/-- Large derivative and local second derivative control force speed nearby. -/
lemma large_nearby {f : ℝ³ → ℝ³} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (fderiv ℝ f)) {x : ℝ³} {a C r : ℝ}
    (ha : 0 < a) (hc : 0 < C) (hr : 0 < r) (hr' : r ≤ 1 / 2) (hcr : C * r ≤ a)
    (hx : 2 * a < ‖fderiv ℝ f x‖)
    (hb : ∀ y ∈ ball x 1, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C) :
    ∃ z ∈ ball x r, r * a / 2 ≤ ‖f z‖ := by
  obtain ⟨u, hu, hu'⟩ := (fderiv ℝ f x).exists_lt_apply_of_lt_opNorm hx
  let z := x + r • u
  have hz : ‖z - x‖ < r := by
    simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  have hzb : z ∈ ball x r := by rwa [mem_ball, dist_eq_norm]
  have hd' : ∀ y ∈ ball x r, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ a := by
    intro y hy
    have hy' := ball_subset_ball (show r ≤ 1 by linarith) hy
    have hm := (convex_ball x 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) hb (mem_ball_self zero_lt_one) hy'
    rw [mem_ball, dist_eq_norm] at hy
    exact hm.trans ((mul_le_mul_of_nonneg_left hy.le hc.le).trans hcr)
  have he := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => hf y) hd' (mem_ball_self hr) hzb
  have hp : r * (2 * a) < ‖fderiv ℝ f x (z - x)‖ := by
    simp only [z, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left hu' hr
  have he' := norm_sub_norm_le (fderiv ℝ f x (z - x)) (f z - f x)
  rw [norm_sub_rev _ (f z - f x)] at he'
  by_cases h : r * a / 2 ≤ ‖f x‖
  · exact ⟨x, mem_ball_self hr, h⟩
  · exact ⟨z, hzb, by nlinarith [norm_sub_le (f z) (f x)]⟩

lemma ball_of_gradient {C a : ℝ} (hc : 0 < C) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 2 ∧ ∀ (f : ℝ³ → ℝ³) (x : ℝ³),
      ContDiff ℝ ∞ f → 2 * a < ‖fderiv ℝ f x‖ →
      (∀ y ∈ ball x 1, ‖fderiv ℝ f y‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C) →
      ∃ z ∈ ball x (1 / 2), ∀ y ∈ ball z b, b ≤ ‖f y‖ := by
  let r := min (1 / 2) (a / C)
  let b := min (1 / 2) (min (r * a / 4) (r * a / 4 / C))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 / 2 := min_le_left _ _
  have hcr : C * r ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 / 2 := min_le_left _ _
  have hb1 : b ≤ r * a / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hb2 : b * C ≤ r * a / 4 :=
    (le_div_iff₀ hc).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b, hb, hb', ?_⟩
  intro f x hf hx h
  have hf' := hf.differentiable (by simp)
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  obtain ⟨z, hz, hz'⟩ := large_nearby hf' hd ha hc hr hr' hcr hx (fun y hy => (h y hy).2)
  refine ⟨z, ball_subset_ball hr' hz, ?_⟩
  intro y hy
  have hz1 := ball_subset_ball (show r ≤ 1 by linarith) hz
  rw [mem_ball] at hz hy
  have hy1 : y ∈ ball x 1 := mem_ball.mpr (by linarith [dist_triangle y z x])
  have hm := (convex_ball x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hf' u) (fun u hu => (h u hu).1) hy1 hz1
  rw [dist_comm, dist_eq_norm] at hy
  nlinarith [norm_sub_norm_le (f z) (f y)]

lemma scale_ball {f : ℝ³ → ℝ³} {x z : ℝ³} {r b D : ℝ} (hr : 0 < r)
    (hb : 0 < b) (hb' : b ≤ 1 / 2) (hz : 3 / 2 < ‖z‖) (hz' : ‖z‖ + 1 ≤ D)
    (hf : ∀ y ∈ ball z b, b ≤ ‖r • f (x + r • y)‖) :
    ENNReal.ofReal (b * b) ^ 3 * volume (ball (0 : ℝ³) 1) ≤
      ∫⁻ y in {y | r < dist y x ∧ dist y x < D * r}, ‖f y‖ₑ ^ (3 : ℕ) := by
  let w := x + r • z
  have hw : dist w x = r * ‖z‖ := by
    simp [w, dist_eq_norm, norm_smul, abs_of_pos hr]
  have hs : ball w (r * b) ⊆ {y | r < dist y x ∧ dist y x < D * r} := by
    intro y hy
    rw [mem_ball] at hy
    constructor
    · nlinarith [dist_triangle w y x, dist_comm w y]
    · nlinarith [dist_triangle y w x]
  have hv : ∀ y ∈ ball w (r * b), b / r ≤ ‖f y‖ := by
    intro y hy
    let u := r⁻¹ • (y - x)
    have he : x + r • u = y := by simp [u, smul_inv_smul₀ hr.ne']
    have hu : u ∈ ball z b := by
      rw [mem_ball] at hy ⊢
      change dist y (x + r • z) < _ at hy
      rw [← he, dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr] at hy
      exact (mul_lt_mul_iff_right₀ hr).mp hy
    have := hf u hu
    rwa [he, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm,
      ← div_le_iff₀ hr] at this
  have h := ball_mass (mul_pos hr hb) (div_pos hb hr) hv
  rw [show b / r * (r * b) = b * b by field_simp] at h
  exact h.trans (lintegral_mono_set hs)

/-- Scales spaced by D give disjoint annuli, all measured on the same time slice. -/
lemma scale_excluded {C D b : ℝ} (hd : 1 < D) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    ∃ n : ℕ, ∀ (f : ℝ³ → ℝ³) (x : ℝ³) (s : ℝ), 0 < s →
      eLpNorm f 3 volume ≤ ENNReal.ofReal C →
      ∃ i < n, ¬ ∃ z : ℝ³, 3 / 2 < ‖z‖ ∧ ‖z‖ + 1 ≤ D ∧
        ∀ y ∈ ball z b, b ≤ ‖(s / D ^ i) • f (x + (s / D ^ i) • y)‖ := by
  let m := ENNReal.ofReal (b * b) ^ 3 * volume (ball (0 : ℝ³) 1)
  have hm : 0 < m := ENNReal.mul_pos (by positivity) (measure_ball_pos _ _ zero_lt_one).ne'
  obtain ⟨n, hn⟩ := finite_budget (B := ENNReal.ofReal C ^ 3) (by finiteness) hm
  refine ⟨n, ?_⟩
  intro f x s hs hf
  by_contra! hall
  have hd0 := zero_lt_one.trans hd
  let r : ℕ → ℝ := fun i => s / D ^ i
  have hr (i : ℕ) : 0 < r i := by unfold r; positivity
  let A (i : ℕ) := {y | r i < dist y x ∧ dist y x < D * r i}
  have hlt (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
    have he : D * r j ≤ r i := by
      calc
        _ ≤ D * r (i + 1) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hs.le (by positivity)
            (pow_le_pow_right₀ hd.le hij)) hd0.le
        _ = _ := by unfold r; rw [pow_succ]; field_simp
    exact Set.disjoint_left.mpr (fun y hi hj => (hi.1.trans (hj.2.trans_le he)).false)
  have hdj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hmeas (i : ℕ) : MeasurableSet (A i) :=
    ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).measurableSet
  apply hn.not_ge
  apply pack_budget hf A hdj hmeas
  intro i hi
  obtain ⟨z, hz, hz', h⟩ := hall i hi
  exact scale_ball (hr i) hb hb' hz hz' h

/-- Invariance of the spatial cubic integral under parabolic rescaling. -/
lemma cubic_rescale {f : ℝ³ → ℝ³} (hf : Continuous f) (x : ℝ³) {r : ℝ} (hr : 0 < r) :
    (∫⁻ y : ℝ³, ‖r • f (x + r • y)‖ₑ ^ (3 : ℕ)) = ∫⁻ y, ‖f y‖ₑ ^ (3 : ℕ) := by
  have he (y : ℝ³) : ‖r • f (x + r • y)‖ₑ ^ (3 : ℕ) =
      ENNReal.ofReal (r ^ 3) * ‖f (x + r • y)‖ₑ ^ (3 : ℕ) := by
    rw [← ofReal_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      ENNReal.ofReal_mul hr.le, ofReal_norm, mul_pow, ENNReal.ofReal_pow hr.le]
  have hm : Measurable (fun z : ℝ³ => ‖f (x + z)‖ₑ ^ (3 : ℕ)) :=
    (hf.comp (continuous_const.add continuous_id)).enorm.measurable.pow_const _
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map (g := fun y : ℝ³ => r • y) hm (by fun_prop),
    Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace_fin,
    lintegral_smul_measure, smul_eq_mul, abs_of_pos (by positivity : 0 < (r ^ 3)⁻¹),
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.mul_inv_cancel_left
      (by positivity) ENNReal.ofReal_ne_top]
  exact lintegral_add_left_eq_self (fun y => ‖f y‖ₑ ^ (3 : ℕ)) x

lemma affine_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ³ → F) (r c : ℝ) (x : ℝ³) :
    fderiv ℝ (fun y => c • f (x + r • y)) =
      fun y => (c * r) • fderiv ℝ f (x + r • y) := by
  change fderiv ℝ (c • (fun y : ℝ³ => f (x + r • y))) = _
  rw [fderiv_const_smul_field]
  funext y
  rw [Pi.smul_apply, fderiv_comp_smul (f := fun u => f (x + u)), fderiv_comp_add_left,
    smul_smul]

lemma affine_lap (f : ℝ³ → ℝ³) (r : ℝ) (x y : ℝ³) :
    Δ (fun u => r • f (x + r • u)) y = (r ^ 3) • Δ f (x + r • y) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f e, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [iteratedFDeriv_two_apply, affine_deriv, smul_apply,
    show r * r * r = r ^ 3 by ring]

lemma affine_gradient (p : ℝ³ → ℝ) (r : ℝ) (x y : ℝ³) :
    gradient (fun u => r ^ 2 * p (x + r • u)) y =
      (r ^ 3) • gradient p (x + r • y) := by
  change gradient (fun u => (r ^ 2) • p (x + r • u)) y = _
  simp only [gradient, affine_deriv, show r ^ 2 * r = r ^ 3 by ring]
  simp

-- Spatial slicing adapts slice_x in the imported viscosity normalization.
-- Source: reductions/NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.lean, line 69
lemma spatial_smooth {v : ℝ³ → ℝ → ℝ³} {s : ℝ}
    {S : Set ℝ} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ S)) (hs : s ∈ S) :
    ContDiff ℝ ∞ (v · s) := by
  have h : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿v) (x, s)) univ :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨mem_univ _, hs⟩)
  exact contDiffOn_univ.mp h

lemma time_rescale {T t r : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) (x : ℝ³) {s : ℝ}
    (hs : t + r ^ 2 * s ∈ Ioo 0 T) :
    deriv (fun l => r • v x (t + r ^ 2 * l)) s =
    (r ^ 3) • derivWithin (v x) (Ici 0) (t + r ^ 2 * s) := by
  have ht : ContDiffOn ℝ ∞ (v x) (Ico 0 T) :=
    hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => ⟨mem_univ _, h⟩)
  have hv' := (ht.differentiableOn (by simp)).differentiableAt (Ico_mem_nhds hs.1 hs.2)
  have he : HasDerivAt (fun l : ℝ => t + r ^ 2 * l) (r ^ 2) s := by
    simpa using (((hasDerivAt_id' s).const_mul (r ^ 2)).const_add t)
  have hvd : HasDerivAt (fun l => r • v x (t + r ^ 2 * l))
      (r • (r ^ 2 • deriv (v x) (t + r ^ 2 * s))) s :=
    (hv'.hasDerivAt.scomp s he).const_smul r
  rw [hvd.deriv, derivWithin_of_mem_nhds (Ici_mem_nhds hs.1), smul_smul,
    show r * r ^ 2 = r ^ 3 by ring]

/-- Rescale a backward cylinder, using the original solution only at positive interior
times for the equations. The closed slab is needed for the terminal derivative estimates. -/
lemma normalized_slab {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ} {T A : ℝ}
    (hn : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t +
      fderiv ℝ (v · t) x (v x t) = Δ (v · t) x - gradient (p · t) x)
    (hd : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (ha : ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal A)
    (x : ℝ³) {t r : ℝ} (ht : t < T) (hr : 0 < r) (htr : 4 * r ^ 2 ≤ t) :
    let u := fun (y : ℝ³) (s : ℝ) => r • v (x + r • y) (t + r ^ 2 * s)
    let q := fun (y : ℝ³) (s : ℝ) => r ^ 2 * p (x + r • y) (t + r ^ 2 * s)
    ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Icc (-4) 0) ∧
        ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Icc (-4) 0) ∧
        (∀ y, ∀ s ∈ Ioo (-4) 0, deriv (u y) s +
          fderiv ℝ (u · s) y (u y s) = Δ (u · s) y - gradient (q · s) y) ∧
        (∀ y, ∀ s ∈ Ioo (-4) 0, ∇⬝ (u · s) y = 0) ∧
        (∀ s ∈ Icc (-4) 0, (∫⁻ y, ‖u y s‖ₑ ^ (3 : ℕ)) ≤ ENNReal.ofReal A ^ 3) := by
  intro u q
  let φ := fun z : ℝ³ × ℝ => (x + r • z.1, t + r ^ 2 * z.2)
  have hφ : ContDiff ℝ ∞ φ := by unfold φ; fun_prop
  have hi (s : ℝ) (hs : s ∈ Icc (-4 : ℝ) 0) : t + r ^ 2 * s ∈ Ico 0 T := by
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hs.1 (sq_nonneg r)]
    · nlinarith [mul_le_mul_of_nonneg_left hs.2 (sq_nonneg r)]
  have hm : MapsTo φ (univ ×ˢ Icc (-4) 0) (univ ×ˢ Ico 0 T) :=
    fun z hz => ⟨mem_univ _, hi z.2 hz.2⟩
  refine ⟨(hv.comp hφ.contDiffOn hm).const_smul r,
    (contDiffOn_const (c := r ^ 2)).mul (hp.comp hφ.contDiffOn hm), ?_, ?_, ?_⟩
  · intro y s hs
    have ht' := hi s (Ioo_subset_Icc_self hs)
    have ht'' : t + r ^ 2 * s ∈ Ioo 0 T :=
      ⟨by nlinarith [mul_lt_mul_of_pos_left hs.1 (sq_pos_of_pos hr)], ht'.2⟩
    have h := hn (x + r • y) _ ht'
    let f := fun z => v z (t + r ^ 2 * s)
    let g := fun z => p z (t + r ^ 2 * s)
    change deriv (fun l => r • v (x + r • y) (t + r ^ 2 * l)) s +
      fderiv ℝ (fun z => r • f (x + r • z)) y (r • f (x + r • y)) =
      Δ (fun z => r • f (x + r • z)) y - gradient (fun z => r ^ 2 * g (x + r • z)) y
    rw [time_rescale hv _ ht'', affine_deriv, affine_lap, affine_gradient]
    simp only [smul_apply, map_smul, smul_smul, show r * (r * r) = r ^ 3 by ring]
    rw [← smul_add, ← smul_sub]
    exact congrArg (fun z : ℝ³ => (r ^ 3) • z) h
  · intro y s hs
    have h := hd (x + r • y) _ (hi s (Ioo_subset_Icc_self hs))
    let f := fun z => v z (t + r ^ 2 * s)
    change ∇⬝ (fun z => r • f (x + r • z)) y = 0
    change ∇⬝ f (x + r • y) = 0 at h
    unfold NavierStokes.divergence at *
    rw [affine_deriv]
    change LinearMap.trace ℝ ℝ³ ((r * r) •
      (fderiv ℝ f (x + r • y)).toLinearMap) = 0
    rw [map_smul, h, smul_zero]
  · intro s hs
    have hf := spatial_smooth hv (hi s hs)
    exact (cubic_rescale hf.continuous x hr).trans_le (cube_budget (ha _ (hi s hs)))

/-- Restrict to tangent half-spaces outside the ball. An analytic slice
which vanishes there vanishes everywhere by the real identity theorem. -/
lemma terminal_nonzero (hu : H3) {R C : ℝ} (hR : 2 < R) (hC : 0 < C)
    {w : ℝ³ → ℝ → ℝ³}
    (hw : ContinuousOn (↿w) ({x | R < ‖x‖} ×ˢ Icc (-1) 0) ∧
        (∀ x, R < ‖x‖ → ∀ s ∈ Ioo (-1) 0,
          DifferentiableAt ℝ (w x) s ∧ ContDiffAt ℝ 2 (w · s) x ∧
          ‖w x s‖ + ‖fderiv ℝ (w · s) x‖ + ‖fderiv ℝ (fderiv ℝ (w · s)) x‖ ≤ C ∧
          ‖deriv (w x) s - Δ (w · s) x‖ ≤ C * (‖w x s‖ + ‖fderiv ℝ (w · s) x‖)))
    {s : ℝ} (hs : s ∈ Ioo (-1) 0) (ha : AnalyticOnNhd ℝ (w · s) univ)
    {q : ℝ³} (hq : w q s ≠ 0) :
    ∃ x, R < ‖x‖ ∧ w x 0 ≠ 0 := by
  by_contra! hzero
  have hext (x : ℝ³) (hx : R < ‖x‖) : w x s = 0 := by
    have hx0 : 0 < ‖x‖ := by linarith
    have hsub (y : ℝ³) (hy : ‖x‖ * R < inner ℝ x y) : R < ‖y‖ := by
      have h := norm_inner_le_norm (𝕜 := ℝ) x y
      rw [Real.norm_eq_abs] at h
      exact (mul_lt_mul_iff_right₀ hx0).mp
        (hy.trans_le ((le_abs_self _).trans h))
    apply hu x (norm_pos_iff.mp hx0) (‖x‖ * R) C hC w
      ⟨hw.1.mono (fun z hz => ⟨hsub z.1 hz.1, hz.2⟩), fun y hy => hw.2 y (hsub y hy)⟩
      (fun y hy => hzero y (hsub y hy)) x _ s hs
    rw [real_inner_self_eq_norm_sq, sq]
    exact mul_lt_mul_of_pos_left hx hx0
  obtain ⟨x, hx⟩ := exists_norm_eq ℝ³ (show 0 ≤ R + 1 by linarith)
  have hmem : {y : ℝ³ | R < ‖y‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds (show R < ‖x‖ by linarith)
  have heq : (w · s) =ᶠ[𝓝 x] (fun _ => 0) :=
    (eventually_mem_set.mpr hmem).mono hext
  exact hq (congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const heq) q)

lemma component_bound (L : ℝ³ →L[ℝ] ℝ³) (i j : Fin 3) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    ‖inner ℝ (L (e i)) (e j)‖ ≤ ‖L‖ := by
  intro e
  calc
    _ ≤ ‖L (e i)‖ * ‖e j‖ := norm_inner_le_norm _ _
    _ = ‖L (e i)‖ := by rw [e.norm_eq_one, mul_one]
    _ ≤ ‖L‖ * ‖e i‖ := L.le_opNorm _
    _ = _ := by rw [e.norm_eq_one, mul_one]

lemma curl_persists {d : ℕ → ℝ³ →L[ℝ] ℝ³} {u : ℝ³} (hu : u ≠ 0)
    (h : ∀ i : Fin 3, Tendsto (fun n =>
      let e := EuclideanSpace.basisFun (Fin 3) ℝ
      inner ℝ (d n (e (i + 1))) (e (i + 2)) - inner ℝ (d n (e (i + 2))) (e (i + 1)))
      atTop (𝓝 (u i))) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, 2 * a < ‖d n‖ := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, u i ≠ 0 := by
    by_contra! hz
    exact hu (by ext j; exact hz j)
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hi0 := norm_pos_iff.mpr hi
  refine ⟨‖u i‖ / 8, by positivity, ?_⟩
  filter_upwards [(h i).norm.eventually (lt_mem_nhds (show ‖u i‖ / 2 < ‖u i‖ by linarith))] with n hn
  have hb := (norm_sub_le (inner ℝ (d n (e (i + 1))) (e (i + 2)))
    (inner ℝ (d n (e (i + 2))) (e (i + 1)))).trans
      (add_le_add (component_bound (d n) (i + 1) (i + 2))
        (component_bound (d n) (i + 2) (i + 1)))
  have hlt : ‖u i‖ / 2 < ‖d n‖ + ‖d n‖ := lt_of_lt_of_le hn hb
  linarith

/-- Compactness and backward uniqueness yield uniform speed on a ball
in a fixed annulus. The subsequence may depend on the exterior point. -/
lemma terminal_ball (hc : H2) (hu : H3) {A ε : ℝ} (ha : 0 < A) (he : 0 < ε) :
    ∃ D : ℝ, 1 < D ∧ ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 2 ∧
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Icc (-4) 0) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Icc (-4) 0) ∧
        (∀ y, ∀ s ∈ Ioo (-4) 0, deriv (v y) s +
          fderiv ℝ (v · s) y (v y s) = Δ (v · s) y - gradient (p · s) y) ∧
        (∀ y, ∀ s ∈ Ioo (-4) 0, ∇⬝ (v · s) y = 0) ∧
        (∀ s ∈ Icc (-4) 0, (∫⁻ y, ‖v y s‖ₑ ^ (3 : ℕ)) ≤ ENNReal.ofReal A ^ 3)) →
      (ENNReal.ofReal ε ≤ ∫⁻ s in Ioo (-1 : ℝ) 0, ∫⁻ y in ball (0 : ℝ³) 1, ‖v y s‖ₑ ^ (2 : ℕ)) →
      ∃ z : ℝ³, 3 / 2 < ‖z‖ ∧ ‖z‖ + 1 ≤ D ∧
        ∀ y ∈ ball z b, b ≤ ‖v y 0‖ := by
  by_contra! bad
  have hd (n : ℕ) : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hb' (n : ℕ) : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by simp)
  choose v p hv hmass hn using fun n : ℕ =>
    bad (n + 2) (hd n) (1 / ((n : ℝ) + 2)) (hb n) (hb' n)
  obtain ⟨R, hR, C, hC, w, hw, ⟨t, ht, han, q, hwq⟩, φ, hφ, hcurl⟩ :=
    hc A ε ha he v p (fun n => ⟨hv n, hmass n⟩)
  obtain ⟨x, hx, hwx⟩ := terminal_nonzero hu hR hC hw ht han hwq
  obtain ⟨hlim, hbnd⟩ := hcurl x hx
  obtain ⟨a, ha', hbig⟩ := curl_persists (d := fun n => fderiv ℝ (v (φ n) · 0) x) hwx hlim
  obtain ⟨b, hb0, _, hball⟩ := ball_of_gradient hC ha'
  have hg : ∀ᶠ n : ℕ in atTop, ‖x‖ < (n : ℝ) ∧ 1 / b < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / b)))
  obtain ⟨n, hn', hder, hxn, hbn⟩ := (hbig.and (hbnd.and (hφ.tendsto_atTop.eventually hg))).exists
  have hs := spatial_smooth (hv (φ n)).1 (show (0 : ℝ) ∈ Icc (-4) 0 by norm_num)
  obtain ⟨z, hz, hz'⟩ := hball (v (φ n) · 0) x hs hn' hder
  rw [mem_ball, dist_eq_norm] at hz
  have hz1 : 3 / 2 < ‖z‖ := by linarith [norm_sub_norm_le x z, norm_sub_rev z x]
  have hz2 : ‖z‖ + 1 ≤ (φ n : ℝ) + 2 := by linarith [norm_sub_norm_le z x]
  obtain ⟨y, hy, hsmall⟩ := hn (φ n) z hz1 hz2
  have hle : 1 / ((φ n : ℝ) + 2) ≤ b := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hb0).mp hbn]
  exact hsmall.not_ge (hle.trans (hz' y (ball_subset_ball hle hy)))

lemma late_bound (h1 : H1) (h2 : H2) (h3 : H3)
    {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ} {T A : ℝ} (hT : 0 < T) (ha0 : 0 < A)
    (hn : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t +
      fderiv ℝ (v · t) x (v x t) = Δ (v · t) x - gradient (p · t) x)
    (hd : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (ha : ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal A) :
    ∃ K : ℝ, ∀ x, ∀ t ∈ Ico (T / 2) T, ‖v x t‖ ≤ K := by
  obtain ⟨M, hM, ε, he, hreg⟩ := h1 A ha0
  obtain ⟨D, hD, b, hb, hb', hball⟩ := terminal_ball h2 h3 ha0 he
  obtain ⟨n, hmiss⟩ := scale_excluded (C := A) hD hb hb'
  let s := Real.sqrt (T / 8)
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s ^ 2 = T / 8 := Real.sq_sqrt (by positivity)
  have hd0 := zero_lt_one.trans hD
  refine ⟨M / (s / D ^ n), ?_⟩
  intro x t ht
  obtain ⟨i, hi, hno⟩ := hmiss (v · t) x s hs (ha t ⟨by linarith [ht.1], ht.2⟩)
  let r := s / D ^ i
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ s := div_le_self hs.le (one_le_pow₀ hD.le)
  have htr : 4 * r ^ 2 ≤ t := by nlinarith [ht.1]
  let u := fun (y : ℝ³) (a : ℝ) => r • v (x + r • y) (t + r ^ 2 * a)
  let q := fun (y : ℝ³) (a : ℝ) => r ^ 2 * p (x + r • y) (t + r ^ 2 * a)
  have hu := normalized_slab hn hd hv hp ha x ht.2 hr htr
  have hle : ‖u 0 0‖ ≤ M := by
    by_contra! h
    obtain ⟨z, hz, hz', hw⟩ := hball u q hu (hreg u q hu h)
    apply hno
    exact ⟨z, hz, hz', by simpa [u, r] using hw⟩
  have heq : ‖u 0 0‖ = r * ‖v x t‖ := by simp [u, norm_smul, abs_of_pos hr]
  have hlo : s / D ^ n ≤ r :=
    div_le_div_of_nonneg_left hs.le (by positivity) (pow_le_pow_right₀ hD.le hi.le)
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hlo (norm_nonneg _)).trans (by linarith)

/-- Taylor's formula from x + y back to x. Parametrizing by s² makes the
square of the remainder weight exactly match the three-dimensional Jacobian. -/
lemma radial_formula {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) (x y : ℝ³) :
    f (x + y) - fderiv ℝ f (x + y) y - f x =
      ∫ s in Icc (0 : ℝ) 1, (-(2 * s ^ 3)) •
        fderiv ℝ (fderiv ℝ f) (x + s ^ 2 • y) y y := by
  let z (s : ℝ) := x + s ^ 2 • y
  let g (s : ℝ) := f (z s) - fderiv ℝ f (z s) (s ^ 2 • y)
  let e (s : ℝ) := (-(2 * s ^ 3)) • fderiv ℝ (fderiv ℝ f) (z s) y y
  have hd := hf.fderiv_right (m := ∞) (by simp)
  have hg (s : ℝ) : HasDerivAt g (e s) s := by
    have h1 : HasDerivAt (fun l : ℝ => l ^ 2 • y) ((2 * s) • y) s := by
      simpa using! (((hasDerivAt_id' s).pow 2).smul (hasDerivAt_const s y))
    have hz : HasDerivAt z ((2 * s) • y) s := h1.const_add x
    have h2 := (hf.differentiable (by simp) (z s)).hasFDerivAt.comp_hasDerivAt s hz
    have h3 := (hd.differentiable (by simp) (z s)).hasFDerivAt.comp_hasDerivAt s hz
    have h := h2.sub (h3.clm_apply h1)
    convert! h using 1
    simp only [e, Function.comp_apply, map_smul, smul_apply, smul_smul]
    module
  have hcont := hd.continuous_fderiv (by simp)
  have ce : Continuous e := by unfold e z; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg s)
    (ce.intervalIntegrable (0 : ℝ) 1)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h
  simpa [g, e, z] using h.symm

lemma radial_bound {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) (x y : ℝ³) (hy : ‖y‖ ≤ 1) :
    ‖f x‖ ≤ 3 + ‖f (x + y)‖ ^ 2 + ‖fderiv ℝ f (x + y)‖ ^ 2 +
      ∫ s in Icc (0 : ℝ) 1, s ^ 6 * ‖fderiv ℝ (fderiv ℝ f) (x + s ^ 2 • y)‖ ^ 2 := by
  let d := fderiv ℝ (fderiv ℝ f)
  let e (s : ℝ) := (-(2 * s ^ 3)) • d (x + s ^ 2 • y) y y
  let a (s : ℝ) := s ^ 6 * ‖d (x + s ^ 2 • y)‖ ^ 2
  have cd : Continuous d := (hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have ce : Continuous e := by unfold e; fun_prop
  have cd' : Continuous (fun u => ‖d u‖) := by
    have c := Continuous.norm (f := d) cd
    exact c
  have ca : Continuous a := by
    have cg := cd'.comp (show Continuous (fun s : ℝ => x + s ^ 2 • y) by fun_prop)
    exact (continuous_id.pow 6).mul (cg.pow 2)
  have he : (∫ s in Icc (0 : ℝ) 1, ‖e s‖) ≤ 1 + ∫ s in Icc (0 : ℝ) 1, a s := by
    have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    have ha := ca.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := 1)) (μ := volume)
    calc
      _ ≤ ∫ s in Icc (0 : ℝ) 1, 1 + a s := by
        apply setIntegral_mono_on (ce.norm.continuousOn.integrableOn_compact isCompact_Icc)
          (hi.add ha) measurableSet_Icc
        intro s hs
        have hs0 := hs.1
        let L := d (x + s ^ 2 • y)
        have hL : ‖L y y‖ ≤ ‖L‖ := calc
          _ ≤ ‖L y‖ * ‖y‖ := (L y).le_opNorm y
          _ ≤ ‖L y‖ := mul_le_of_le_one_right (norm_nonneg _) hy
          _ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
          _ ≤ ‖L‖ := mul_le_of_le_one_right (norm_nonneg L) hy
        change ‖(-(2 * s ^ 3)) • L y y‖ ≤ 1 + s ^ 6 * ‖L‖ ^ 2
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2 * s ^ 3)).trans
          (by nlinarith [sq_nonneg (s ^ 3 * ‖L‖ - 1)])
      _ = _ := by rw [integral_add hi ha, setIntegral_const]; simp
  have h := norm_sub_norm_le (f x) (f (x + y) - fderiv ℝ f (x + y) y)
  rw [norm_sub_rev (f x), radial_formula hf x y] at h
  have h' := h.trans ((norm_integral_le_integral_norm e).trans he)
  have hD := (fderiv ℝ f (x + y)).le_opNorm y
  have hD' := hD.trans (mul_le_of_le_one_right (norm_nonneg (fderiv ℝ f (x + y))) hy)
  change ‖f x‖ ≤ 3 + ‖f (x + y)‖ ^ 2 + ‖fderiv ℝ f (x + y)‖ ^ 2 +
      ∫ s in Icc (0 : ℝ) 1, a s
  nlinarith [norm_sub_le (f (x + y)) (fderiv ℝ f (x + y) y),
    sq_nonneg (‖f (x + y)‖ - 1 / 2), sq_nonneg (‖fderiv ℝ f (x + y)‖ - 1 / 2)]

lemma weighted_integral {g : ℝ³ → ℝ} (hg : Integrable g) (hn : ∀ z, 0 ≤ g z)
    (x : ℝ³) (s : ℝ) :
    (∫ y in closedBall (0 : ℝ³) 1, s ^ 6 * g (x + s ^ 2 • y)) ≤ ∫ z, g z := by
  by_cases hs : s = 0
  · simpa [hs] using (integral_nonneg hn : 0 ≤ ∫ z, g z)
  have h := (measurePreserving_add_left volume x).integrable_comp_of_integrable hg
  have hi := (integrable_comp_smul_iff volume _ (pow_ne_zero 2 hs)).mpr h
  calc
    _ ≤ ∫ y : ℝ³, s ^ 6 * g (x + s ^ 2 • y) :=
      setIntegral_le_integral (hi.const_mul _) (Eventually.of_forall
        (fun y => mul_nonneg (by positivity) (hn _)))
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg
        (f := fun z => g (x + z)) _ _ (hR := sq_nonneg s),
        finrank_euclideanSpace_fin, integral_add_left_eq_self, smul_eq_mul]
      field_simp

lemma radial_average {g : ℝ³ → ℝ} (hc : Continuous g) (hg : Integrable g)
    (hn : ∀ z, 0 ≤ g z) (x : ℝ³) :
    IntegrableOn (fun y : ℝ³ => ∫ s in Icc (0 : ℝ) 1, s ^ 6 * g (x + s ^ 2 • y))
      (closedBall 0 1) ∧
    (∫ y in closedBall (0 : ℝ³) 1, ∫ s in Icc (0 : ℝ) 1, s ^ 6 * g (x + s ^ 2 • y)) ≤
      ∫ z, g z := by
  let F (y : ℝ³) (s : ℝ) := s ^ 6 * g (x + s ^ 2 • y)
  let B := closedBall (0 : ℝ³) 1
  let I := Icc (0 : ℝ) 1
  have c : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    fun_prop
  have hB : IsCompact B := isCompact_closedBall _ _
  have hI : IsCompact I := isCompact_Icc
  have hi : Integrable (Function.uncurry F) ((volume.restrict B).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact c.continuousOn.integrableOn_compact (hB.prod hI)
  refine ⟨hi.integral_prod_left, ?_⟩
  calc
    _ = ∫ s in I, ∫ y in B, F y s := integral_integral_swap hi
    _ ≤ ∫ _ in I, ∫ z, g z :=
      setIntegral_mono_on hi.integral_prod_right
        (continuousOn_const.integrableOn_compact hI) measurableSet_Icc
        (fun s _ => weighted_integral hg hn x s)
    _ = _ := by rw [setIntegral_const]; simp [I]

lemma sq_budget {F : Type*} [NormedAddCommGroup F] {f : ℝ³ → F}
    (hf : Continuous f) {C : ℝ} (hc : eLpNorm f 2 volume ≤ ENNReal.ofReal C) :
    Integrable (fun z => ‖f z‖ ^ 2) ∧
      (∫ z, ‖f z‖ ^ 2) ≤ (ENNReal.ofReal C).toReal ^ 2 := by
  have hmem : MemLp f 2 volume :=
    ⟨hf.aestronglyMeasurable, hc.trans_lt ENNReal.ofReal_lt_top⟩
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hmem
  have he : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ)) = eLpNorm f 2 volume ^ (2 : ℕ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
    norm_num
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun x => sq_nonneg ‖f x‖)) hi.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  rw [he, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc) 2

/-- A pointwise bound in three dimensions from the first three spatial L² norms. -/
lemma htwo_bound {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) (x : ℝ³)
    (C : ℕ → ℝ) (hc : ∀ m : ℕ, eLpNorm (iteratedFDeriv ℝ m f) 2 volume ≤
        ENNReal.ofReal (C m)) :
    let V := volume.real (closedBall (0 : ℝ³) 1)
    let L := fun m => (ENNReal.ofReal (C m)).toReal ^ 2
    ‖f x‖ ≤ (V * 3 + L 0 + L 1 + L 2) / V := by
  intro V L
  let B := closedBall (0 : ℝ³) 1
  have hv : 0 < V :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  let g := fun m y => ‖iteratedFDeriv ℝ m f y‖ ^ 2
  have hd (m : ℕ) : Continuous (iteratedFDeriv ℝ m f) :=
    (contDiff_infty.mp hf m).continuous_iteratedFDeriv le_rfl
  have hi (m : ℕ) : Integrable (g m) ∧ (∫ z, g m z) ≤ L m := sq_budget (hd m) (hc m)
  have hnon (m : ℕ) (y : ℝ³) : 0 ≤ g m y := sq_nonneg _
  have hgi (m : ℕ) : Integrable (fun y => g m (x + y)) :=
    (measurePreserving_add_left volume x).integrable_comp_of_integrable (hi m).1
  have hgb (m : ℕ) : (∫ y in B, g m (x + y)) ≤ L m := by
    refine (setIntegral_le_integral (hgi m) (Eventually.of_forall (fun _ => hnon m _))).trans ?_
    rw [integral_add_left_eq_self]
    exact (hi m).2
  let a (y : ℝ³) := ∫ s in Icc (0 : ℝ) 1, s ^ 6 * g 2 (x + s ^ 2 • y)
  obtain ⟨ha, ha'⟩ := radial_average (g := g 2) ((hd 2).norm.pow 2) (hi 2).1 (hnon 2) x
  have hc3 : IntegrableOn (fun _ : ℝ³ => (3 : ℝ)) B :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  have h0 : IntegrableOn (fun y => g 0 (x + y)) B := (hgi 0).integrableOn
  have h1 : IntegrableOn (fun y => g 1 (x + y)) B := (hgi 1).integrableOn
  rw [le_div_iff₀ hv, mul_comm]
  calc
    _ = ∫ _ in B, ‖f x‖ := (setIntegral_const _).symm
    _ ≤ ∫ y in B, 3 + g 0 (x + y) + g 1 (x + y) + a y := by
      refine setIntegral_mono_on (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _))
        (((hc3.add h0).add h1).add ha) measurableSet_closedBall ?_
      intro y hy
      have hy' : ‖y‖ ≤ 1 := by simpa [B, mem_closedBall] using hy
      have hD (z : ℝ³) : ‖iteratedFDeriv ℝ 2 f z‖ = ‖fderiv ℝ (fderiv ℝ f) z‖ := by
        rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      simpa only [a, g, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, hD]
        using radial_bound hf x y hy'
    _ ≤ _ := by
      have h03 : IntegrableOn (fun y => 3 + g 0 (x + y)) B := hc3.add h0
      have h013 : IntegrableOn (fun y => 3 + g 0 (x + y) + g 1 (x + y)) B := h03.add h1
      have hai : IntegrableOn a B := ha
      rw [integral_add h013 hai, integral_add h03 h1,
        integral_add hc3 h0, setIntegral_const, smul_eq_mul]
      exact add_le_add (add_le_add (add_le_add le_rfl (hgb 0)) (hgb 1)) (ha'.trans (hi 2).2)

lemma early_bound {T : ℝ} {v : ℝ³ → ℝ → ℝ³} (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hs : ∀ m : ℕ, ∀ t' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 t',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    ∃ K : ℝ, ∀ x, ∀ t ∈ Icc 0 (T / 2), ‖v x t‖ ≤ K := by
  have hmid : T / 2 < T := by linarith
  choose C hc using fun m => hs m _ hmid
  let V := volume.real (closedBall (0 : ℝ³) 1)
  let L := fun m => (ENNReal.ofReal (C m)).toReal ^ 2
  refine ⟨(V * 3 + L 0 + L 1 + L 2) / V, ?_⟩
  intro x t ht
  exact htwo_bound (spatial_smooth hv ⟨ht.1, ht.2.trans_lt hmid⟩) x C (fun m => hc m t ht)

theorem main : H1 → H2 → H3 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1.H1 := by
  intro h1 h2 h3 u₀ _ T hT v p hsol hcrit
  obtain ⟨hn, hd, _, hv, hp, hs⟩ := hsol
  obtain ⟨A, ha⟩ := hcrit
  by_cases ha0 : 0 < A
  · obtain ⟨E, he⟩ := early_bound hT hv hs
    obtain ⟨L, hl⟩ := late_bound h1 h2 h3 hT ha0 hn hd hv hp ha
    refine ⟨max E L, ?_⟩
    intro x t ht
    rcases le_total t (T / 2) with h | h
    · exact (he x t ⟨ht.1, h⟩).trans (le_max_left _ _)
    · exact (hl x t ⟨h, ht.2⟩).trans (le_max_right _ _)
  · refine ⟨0, ?_⟩
    intro x t ht
    have hz := zero_slice (spatial_smooth hv ht).continuous (ha t ht) (le_of_not_gt ha0)
    rw [show v x t = 0 from congrFun hz x, norm_zero]

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R2

import OMAReductions.R_mo_481060_R2
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-481060.R2.H1:
-- Proves the area-to-pointwise Fubini bridge, second-moment L2 concentration
-- with Markov/Chebyshev, polar-coordinate integration, radial Jensen inequality,
-- and summability HasSum p 1 inside main.
-- H2 (affine stretch and rotational Jensen comparison) and H3 (exact ellipse log
-- integral and directional error bound) are proved in companion step proofs.
-- Only H1 (finite-n local limit and pairwise asymptotic independence at fixed interior
-- points) remains open, eliminating all affine-stretch, Jensen, quadrature, polar,
-- and area-concentration arguments from the target.

noncomputable section
open scoped Classical BigOperators ENNReal Topology
open OMA.S_mo_481060 MeasureTheory Set Filter

namespace OMA.R_mo_481060_R2_H1_R1

/-- Pointwise local limit, pairwise asymptotic independence, joint measurability, and
normalization of the local limiting side-count probabilities. -/
def H1 : Prop :=
  let localProb (f : ℝ → ℝ) (j : ℕ) : ℝ :=
    ((j.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x : Fin j → ℝ × ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
        let cell : Set ℂ := ⋂ m : Fin j, {z : ℂ | z.re * Real.cos (x m).2 + z.im * Real.sin (x m).2 ≤ (x m).1}
        let valid : Prop :=
          Bornology.IsBounded cell ∧
          ∀ m : Fin j, ∃ s : ℚ, ∀ k : Fin j, k ≠ m →
            ((x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2) * Real.cos (x k).2 +
            ((x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2) * Real.sin (x k).2 < (x k).1
        if valid then
          (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) *
          ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f θ * sSup ((fun z : ℂ => z.re * Real.cos θ + z.im * Real.sin θ) '' cell)))
        else 0).toReal
  let rad (r ψ : ℝ) : ℝ := 1 / (Real.pi ^ 2 * Real.sqrt (1 - r ^ 2 * Real.cos ψ ^ 2))
  (∀ n j : ℕ, MeasurableSet {p : (Fin n → Angle × Angle) × ℂ |
    ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F}) ∧
  (∀ j : ℕ, ∀ x ∈ Metric.ball (0 : ℂ) 1,
    Tendsto (fun n : ℕ =>
      (configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}).toReal)
      atTop (𝓝 (localProb (rad ‖x‖) j))) ∧
  (∀ j ∈ ({3, 4, 5} : Finset ℕ), ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
    x ≠ y →
    Tendsto (fun n : ℕ =>
      (configLaw n {c | (∃ F : Face c, x ∈ F.val ∧ IsKGon c j F) ∧
        (∃ G : Face c, y ∈ G.val ∧ IsKGon c j G)}).toReal)
      atTop (𝓝 (localProb (rad ‖x‖) j * localProb (rad ‖y‖) j))) ∧
  (∀ r ∈ Set.Ico (0 : ℝ) 1, HasSum (fun j : ℕ => localProb (rad r) j) 1)

/-- Affine stretch and rotational Jensen lower bound comparing radius r = sqrt(1 - b^6)
to the isotropic central cell. -/
def H2 : Prop :=
  let localProb (f : ℝ → ℝ) (j : ℕ) : ℝ :=
    ((j.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ x : Fin j → ℝ × ℝ in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
        let cell : Set ℂ := ⋂ m : Fin j, {z : ℂ | z.re * Real.cos (x m).2 + z.im * Real.sin (x m).2 ≤ (x m).1}
        let valid : Prop :=
          Bornology.IsBounded cell ∧
          ∀ m : Fin j, ∃ s : ℚ, ∀ k : Fin j, k ≠ m →
            ((x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2) * Real.cos (x k).2 +
            ((x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2) * Real.sin (x k).2 < (x k).1
        if valid then
          (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) *
          ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f θ * sSup ((fun z : ℂ => z.re * Real.cos θ + z.im * Real.sin θ) '' cell)))
        else 0).toReal
  let rad (r ψ : ℝ) : ℝ := 1 / (Real.pi ^ 2 * Real.sqrt (1 - r ^ 2 * Real.cos ψ ^ 2))
  let g (b ψ : ℝ) : ℝ :=
    1 / ((Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2) * Real.sqrt (b ^ 4 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2))
  let divD (b : ℝ) : ℝ :=
    Real.log ((2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ) -
    (2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.log (g b ψ)
  ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℕ,
    localProb (rad 0) j * Real.exp (-(divD b * (j : ℝ))) ≤
      localProb (rad (Real.sqrt (1 - b ^ 6))) j

/-- Nonnegativity, integrability, and upper bound for the integrated directional divergence. -/
def H3 : Prop :=
  let g (b ψ : ℝ) : ℝ :=
    1 / ((Real.cos ψ ^ 2 / b ^ 2 + Real.sin ψ ^ 2) * Real.sqrt (b ^ 4 * Real.cos ψ ^ 2 + Real.sin ψ ^ 2))
  let divD (b : ℝ) : ℝ :=
    Real.log ((2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), g b ψ) -
    (2 / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), Real.log (g b ψ)
  (∀ b ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ divD b) ∧
  IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * divD b) volume 0 1 ∧
  (∫ b in (0 : ℝ)..1, 6 * b ^ 5 * divD b) ≤
    12 / Real.pi * (∫ b in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      b ^ 5 * (1 + b) ^ 2 * (1 + b ^ 2) * Real.sqrt (1 + t ^ 2) / 8 *
        (1 / ((1 + b ^ 2 * t ^ 2) * Real.sqrt (b ^ 4 + t ^ 2)) +
         1 / ((b ^ 2 + t ^ 2) * Real.sqrt (1 + b ^ 4 * t ^ 2)))) - 1

section Helpers

private lemma configLaw_prob (n : ℕ) : IsProbabilityMeasure (configLaw n) := by
  unfold configLaw chordLaw
  infer_instance

private lemma region_measurable {n : ℕ} (c : Fin n → Angle × Angle) :
    MeasurableSet (region c) := by
  refine Metric.isClosed_closedBall.measurableSet.diff (MeasurableSet.iUnion fun i => ?_)
  rw [chord, ← convexHull_pair]
  exact ((Set.finite_singleton _).insert _ |>.isCompact_convexHull ℝ).isClosed.measurableSet

private lemma chordUnion_isClosed {n : ℕ} (c : Fin n → Angle × Angle) :
    IsClosed (chordUnion c) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  rw [chord, ← convexHull_pair]
  exact ((Set.finite_singleton _).insert _ |>.isCompact_convexHull ℝ).isClosed

private lemma face_measurable {n : ℕ} {c : Fin n → Angle × Angle} (F : Face c) :
    MeasurableSet F.val := by
  obtain ⟨x, hx, heq⟩ := F.property
  rw [heq, connectedComponentIn_eq_image hx]
  exact (MeasurableEmbedding.subtype_coe (region_measurable c)).measurableSet_image.mpr
    isClosed_connectedComponent.measurableSet

private lemma face_subset_disk {n : ℕ} {c : Fin n → Angle × Angle} (F : Face c) :
    F.val ⊆ disk := by
  obtain ⟨x, _, heq⟩ := F.property
  rw [heq]
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

private lemma faces_disjoint {n : ℕ} {c : Fin n → Angle × Angle} :
    Pairwise fun F G : Face c => Disjoint F.val G.val := by
  intro F G hFG
  obtain ⟨x, _, hx⟩ := F.property
  obtain ⟨y, _, hy⟩ := G.property
  rw [hx, hy]
  refine Set.disjoint_left.mpr fun z hzF hzG => ?_
  exact hFG (Subtype.ext (hx.trans ((connectedComponentIn_eq hzF).trans
    (connectedComponentIn_eq hzG).symm) |>.trans hy.symm))

private lemma inner_face_isOpen {n : ℕ} {c : Fin n → Angle × Angle} (F : Face c)
    (hF : IsInner F) : IsOpen F.val := by
  obtain ⟨x, hx, heq⟩ := F.property
  have hsub : F.val ⊆ Metric.ball (0 : ℂ) 1 \ chordUnion c := by
    intro z hz
    have hzd : z ∈ region c := by
      rw [heq] at hz
      exact connectedComponentIn_subset _ _ hz
    have hzns : z ∉ Metric.sphere (0 : ℂ) 1 :=
      Set.disjoint_left.mp hF (subset_closure hz)
    refine ⟨?_, hzd.2⟩
    have hle : dist z 0 ≤ 1 := Metric.mem_closedBall.mp hzd.1
    exact Metric.mem_ball.mpr (lt_of_le_of_ne hle (fun h => hzns (Metric.mem_sphere.mpr h)))
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1 \ chordUnion c) :=
    Metric.isOpen_ball.sdiff (chordUnion_isClosed c)
  have hsub_reg : Metric.ball (0 : ℂ) 1 \ chordUnion c ⊆ region c :=
    Set.diff_subset_diff_left Metric.ball_subset_closedBall
  have hx_open : x ∈ Metric.ball (0 : ℂ) 1 \ chordUnion c := by
    apply hsub
    rw [heq]
    exact mem_connectedComponentIn hx
  have heq_open : F.val = connectedComponentIn (Metric.ball (0 : ℂ) 1 \ chordUnion c) x := by
    apply Set.Subset.antisymm
    · rw [heq]
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) (by rw [← heq]; exact hsub)
    · rw [heq]
      exact connectedComponentIn_mono x hsub_reg
  rw [heq_open]
  exact hopen.connectedComponentIn

private lemma inner_face_nonempty {n : ℕ} {c : Fin n → Angle × Angle} (F : Face c) :
    F.val.Nonempty := by
  obtain ⟨x, hx, heq⟩ := F.property
  exact ⟨x, by rw [heq]; exact mem_connectedComponentIn hx⟩

private lemma kgon_faces_countable {n : ℕ} (c : Fin n → Angle × Angle) (j : ℕ) :
    Countable ({F : Face c | IsKGon c j F} : Set (Face c)) := by
  have hdisj : Pairwise fun F G : ({F : Face c | IsKGon c j F} : Set (Face c)) => Disjoint F.1.val G.1.val := by
    intro F G hne
    exact faces_disjoint (fun h => hne (Subtype.ext h))
  have hopen : ∀ F : ({F : Face c | IsKGon c j F} : Set (Face c)), IsOpen F.1.val :=
    fun F => inner_face_isOpen F.1 F.2.1
  have hne : ∀ F : ({F : Face c | IsKGon c j F} : Set (Face c)), F.1.val.Nonempty :=
    fun F => inner_face_nonempty F.1
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  choose f hfF hfD using fun F : ({F : Face c | IsKGon c j F} : Set (Face c)) =>
    hDd.inter_open_nonempty F.1.val (hopen F) (hne F)
  have hinj : Function.Injective (fun F => (⟨f F, hfD F⟩ : D)) := by
    intro F G hFG
    by_contra hneFG
    have hfEq : f F = f G := congrArg Subtype.val hFG
    exact Set.disjoint_left.mp (hdisj hneFG) (hfF F) (hfEq ▸ hfF G)
  haveI : Countable D := hDc.to_subtype
  exact hinj.countable

private lemma totalArea_eq_volume_set {n : ℕ} (c : Fin n → Angle × Angle) (j : ℕ) :
    totalArea c j = volume {x : ℂ | x ∈ disk ∧ ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F} := by
  let S : Set (Face c) := {F : Face c | IsKGon c j F}
  haveI : Countable S := kgon_faces_countable c j
  have hset : {x : ℂ | x ∈ disk ∧ ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F} =
      ⋃ F : S, F.1.val := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, Subtype.exists, S]
    constructor
    · rintro ⟨_, F, hxF, hFG⟩
      exact ⟨F, hFG, hxF⟩
    · rintro ⟨F, hFG, hxF⟩
      exact ⟨face_subset_disk F hxF, F, hxF, hFG⟩
  rw [hset, measure_iUnion]
  · unfold totalArea
    have hsupp : Function.support (fun F : Face c => if IsKGon c j F then volume F.val else 0) ⊆ S := by
      intro F hF
      simp only [Function.mem_support, ne_eq] at hF
      by_contra hnot
      exact hF (if_neg hnot)
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun F => ?_
    have hF : IsKGon c j F.1 := F.2
    simp [hF]
  · intro F G hne
    exact faces_disjoint (fun h => hne (Subtype.ext h))
  · intro F
    exact face_measurable F.1

private lemma volume_sphere_zero : volume (Metric.sphere (0 : ℂ) 1) = 0 :=
  Measure.addHaar_sphere volume (0 : ℂ) 1

private lemma ball_ae_eq_disk : (Metric.ball (0 : ℂ) 1 : Set ℂ) =ᵐ[volume] disk := by
  have hdiff : disk \ Metric.ball (0 : ℂ) 1 = Metric.sphere (0 : ℂ) 1 :=
    Metric.closedBall_diff_ball
  exact Filter.eventuallyEq_set.mpr (by
    filter_upwards [compl_mem_ae_iff.mpr volume_sphere_zero] with x hx
    constructor
    · exact fun h => Metric.ball_subset_closedBall h
    · intro h
      by_contra hnb
      exact hx (hdiff ▸ ⟨h, hnb⟩))

private lemma integral_ball_radial (f : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : ℂ) 1, f ‖x‖ = (2 * Real.pi) * ∫ r in (0 : ℝ)..1, r * f r := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  rw [← Complex.integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget]
  have hcongr : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z => f ‖z‖) (Complex.polarCoord.symm p) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun r => r * f r) p.1 * (1 : ℝ) := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.polarCoord_symm_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1.le]
      have h1 : ‖(Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_zero, zero_mul, add_zero, zero_add]
        have hcs : Real.cos p.2 * Real.cos p.2 + Real.sin p.2 * Real.sin p.2 = 1 := by
          linear_combination Real.cos_sq_add_sin_sq p.2
        rw [hcs, Real.sqrt_one]
      rw [h1, mul_one]
    simp only [smul_eq_mul, Set.indicator, Metric.mem_ball, dist_zero_right, hnorm, Set.mem_Ioo,
      hp1, true_and]
    split_ifs <;> ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (f := (Set.Ioo (0 : ℝ) 1).indicator (fun r => r * f r)) (g := fun _ : ℝ => (1 : ℝ))]
  have htheta : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hr : ∫ r in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator (fun r => r * f r) r =
      ∫ r in (0 : ℝ)..1, r * f r := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (fun x hx => hx.1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  calc
    (∫ r in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator (fun r => r * f r) r) *
        (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ))
      = (∫ r in (0 : ℝ)..1, r * f r) * (2 * Real.pi) := by rw [hr, htheta]
    _ = (2 * Real.pi) * ∫ r in (0 : ℝ)..1, r * f r := mul_comm _ _

private lemma volume_disk_toReal : (volume disk).toReal = Real.pi := by
  have h1 : (volume disk).toReal = ∫ x in Metric.ball (0 : ℂ) 1, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, measure_congr ball_ae_eq_disk]
  rw [h1]
  have h2 := integral_ball_radial (fun _ => (1 : ℝ))
  simp only [mul_one] at h2
  rw [h2]
  have h3 : ∫ r in (0 : ℝ)..1, r = 1 / 2 := by
    simp [integral_id]
  rw [h3]
  ring

private lemma integral_r_eq_integral_b (f : ℝ → ℝ) :
    2 * ∫ r in (0 : ℝ)..1, r * f r =
      ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * f (Real.sqrt (1 - b ^ 6)) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [← integral_const_mul]
  have h1 : ∫ r in Set.Ioo (0 : ℝ) 1, 2 * (r * f r) =
      ∫ u in Set.Ioo (0 : ℝ) 1, f (Real.sqrt u) := by
    have himg : (fun r : ℝ => r ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext u
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
        exact ⟨sq_pos_of_pos hr0, by nlinarith⟩
      · rintro ⟨hu0, hu1⟩
        refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
    have hinj : Set.InjOn (fun r : ℝ => r ^ 2) (Set.Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      nlinarith [hx.1, hy.1]
    have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * r) (Set.Ioo 0 1) r :=
      fun r _ => (by
        have h : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
        exact h.hasDerivWithinAt)
    conv_rhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [smul_eq_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hr.1),
      Real.sqrt_sq hr.1.le]
    ring
  have h2 : ∫ b in Set.Ioo (0 : ℝ) 1, 6 * b ^ 5 * f (Real.sqrt (1 - b ^ 6)) =
      ∫ u in Set.Ioo (0 : ℝ) 1, f (Real.sqrt u) := by
    have himg : (fun b : ℝ => 1 - b ^ 6) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext u
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨b, ⟨hb0, hb1⟩, rfl⟩
        have hb6_pos : 0 < b ^ 6 := pow_pos hb0 6
        have hb6_lt : b ^ 6 < 1 := pow_lt_one₀ hb0.le hb1 (by norm_num)
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hu0, hu1⟩
        refine ⟨(1 - u) ^ ((1 : ℝ) / 6), ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩, ?_⟩
        · exact Real.rpow_lt_one (by linarith) (by linarith) (by norm_num)
        · have hpow : ((1 - u) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = 1 - u := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
          linarith
    have hinj : Set.InjOn (fun b : ℝ => 1 - b ^ 6) (Set.Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      have heq : x ^ 6 = y ^ 6 := by linarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_left₀ hlt hx.1.le (by norm_num : 6 ≠ 0)).ne heq
      · exact (pow_lt_pow_left₀ hgt hy.1.le (by norm_num : 6 ≠ 0)).ne heq.symm
    have hderiv : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun b : ℝ => 1 - b ^ 6) (-(6 * b ^ 5)) (Set.Ioo 0 1) b := by
      intro b _
      have hd : HasDerivAt (fun b : ℝ => 1 - b ^ 6) (-(6 * b ^ 5)) b :=
        ((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_pow 6 b)).congr_deriv (by simp)
      exact hd.hasDerivWithinAt
    conv_rhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
    have hpos : 0 < 6 * b ^ 5 := mul_pos (by norm_num) (pow_pos hb.1 5)
    simp only [smul_eq_mul, abs_neg, abs_of_pos hpos]
  rw [h1, h2]

private lemma jensen_exp_weight (f : ℝ → ℝ) (hf_le : ∀ b ∈ Set.Ioo (0 : ℝ) 1, f b ≤ 0)
    (hf_int : IntervalIntegrable (fun b => 6 * b ^ 5 * f b) volume 0 1) :
    Real.exp (∫ b in (0 : ℝ)..1, 6 * b ^ 5 * f b) ≤
      ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * Real.exp (f b) := by
  let m : ℝ := ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * f b
  have hwt : ∫ b in (0 : ℝ)..1, (6 * b ^ 5 : ℝ) = 1 := by
    have h := integral_pow (a := (0 : ℝ)) (b := 1) 5
    rw [intervalIntegral.integral_const_mul, h]
    norm_num
  have hlin_int : IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * (Real.exp m * (1 + (f b - m)))) volume 0 1 := by
    have h1 : IntervalIntegrable (fun b : ℝ => Real.exp m * (1 - m) * (6 * b ^ 5)) volume 0 1 :=
      (continuous_pow 5 |>.const_mul (6 : ℝ) |>.const_mul _).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun b : ℝ => Real.exp m * (6 * b ^ 5 * f b)) volume 0 1 :=
      hf_int.const_mul (Real.exp m)
    have hfun : (fun b : ℝ => Real.exp m * (1 - m) * (6 * b ^ 5) + Real.exp m * (6 * b ^ 5 * f b)) =
        (fun b : ℝ => 6 * b ^ 5 * (Real.exp m * (1 + (f b - m)))) := by ext b; ring
    rw [← hfun]
    exact h1.add h2
  have hexp_meas : AEStronglyMeasurable (fun b : ℝ => 6 * b ^ 5 * Real.exp (f b))
      (volume.restrict (Set.Ioc 0 1)) := by
    have hf_meas : AEStronglyMeasurable (fun b : ℝ => 6 * b ^ 5 * f b)
        (volume.restrict (Set.Ioc 0 1)) := hf_int.1.aestronglyMeasurable
    have hf_meas' : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)) := by
      have hdiv : AEStronglyMeasurable (fun b : ℝ => (6 * b ^ 5)⁻¹ * (6 * b ^ 5 * f b))
          (volume.restrict (Set.Ioc 0 1)) :=
        ((continuous_pow 5 |>.const_mul (6 : ℝ)).measurable.inv.aestronglyMeasurable).mul hf_meas
      refine hdiv.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
      have hb0 : 6 * b ^ 5 ≠ 0 := ne_of_gt (mul_pos (by norm_num) (pow_pos hb.1 5))
      rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
    exact ((continuous_pow 5 |>.const_mul (6 : ℝ)).aestronglyMeasurable).mul
      (Real.continuous_exp.comp_aestronglyMeasurable hf_meas')
  have hexp_int : IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * Real.exp (f b)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine Integrable.mono' (g := fun b : ℝ => 6 * b ^ 5) ?_ hexp_meas ?_
    · exact ((continuous_pow 5 |>.const_mul (6 : ℝ)).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        (ae_restrict_iff' measurableSet_Ioc).mpr (by
          filter_upwards [compl_mem_ae_iff.mpr (show volume ({1} : Set ℝ) = 0 by simp)] with b hb _
          exact hb)] with b hb hb1
      have hlt : b < 1 := lt_of_le_of_ne hb.2 hb1
      have hle0 : f b ≤ 0 := hf_le b ⟨hb.1, hlt⟩
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hb.1.le 5)) (Real.exp_pos _).le)]
      have hexp1 : Real.exp (f b) ≤ 1 := Real.exp_le_one_iff.mpr hle0
      nlinarith [pow_nonneg hb.1.le 5]
  have hle_int : ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * (Real.exp m * (1 + (f b - m))) ≤
      ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * Real.exp (f b) := by
    refine intervalIntegral.integral_mono_on (by norm_num) hlin_int hexp_int fun b hb => ?_
    have hnonneg : 0 ≤ 6 * b ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hb.1 5)
    refine mul_le_mul_of_nonneg_left ?_ hnonneg
    have h1 := Real.add_one_le_exp (f b - m)
    have h2 : Real.exp m * (1 + (f b - m)) ≤ Real.exp m * Real.exp (f b - m) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos m).le
    rw [← Real.exp_add, add_sub_cancel] at h2
    exact h2
  have heval : ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * (Real.exp m * (1 + (f b - m))) = Real.exp m := by
    have hrewrite : (fun b : ℝ => 6 * b ^ 5 * (Real.exp m * (1 + (f b - m)))) =
        fun b => (Real.exp m * (1 - m)) * (6 * b ^ 5) + Real.exp m * (6 * b ^ 5 * f b) := by
      ext b; ring
    rw [hrewrite, intervalIntegral.integral_add
      ((continuous_pow 5 |>.const_mul (6 : ℝ) |>.const_mul _).intervalIntegrable 0 1)
      (hf_int.const_mul (Real.exp m))]
    have hpart1 : ∫ b in (0 : ℝ)..1, (Real.exp m * (1 - m)) * (6 * b ^ 5) = Real.exp m * (1 - m) := by
      rw [intervalIntegral.integral_const_mul (Real.exp m * (1 - m)) (fun b => 6 * b ^ 5), hwt, mul_one]
    have hpart2 : ∫ b in (0 : ℝ)..1, Real.exp m * (6 * b ^ 5 * f b) = Real.exp m * m := by
      rw [intervalIntegral.integral_const_mul (Real.exp m) (fun b => 6 * b ^ 5 * f b)]
    rw [hpart1, hpart2]
    ring
  linarith

private theorem main_abstract (loc : ℝ → ℕ → ℝ) (divD : ℝ → ℝ) (d : ℝ)
    (hmeas : ∀ n j : ℕ, MeasurableSet {p : (Fin n → Angle × Angle) × ℂ |
      ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F})
    (hpt : ∀ j : ℕ, ∀ x ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n : ℕ =>
        (configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}).toReal)
        atTop (𝓝 (loc ‖x‖ j)))
    (hpair : ∀ j ∈ ({3, 4, 5} : Finset ℕ), ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1,
      x ≠ y →
      Tendsto (fun n : ℕ =>
        (configLaw n {c | (∃ F : Face c, x ∈ F.val ∧ IsKGon c j F) ∧
          (∃ G : Face c, y ∈ G.val ∧ IsKGon c j G)}).toReal)
        atTop (𝓝 (loc ‖x‖ j * loc ‖y‖ j)))
    (hsum_r : ∀ r ∈ Set.Ico (0 : ℝ) 1, HasSum (fun j : ℕ => loc r j) 1)
    (hcomp : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℕ,
      loc 0 j * Real.exp (-(divD b * (j : ℝ))) ≤ loc (Real.sqrt (1 - b ^ 6)) j)
    (hdiv_nonneg : ∀ b ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ divD b)
    (hdiv_int : IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * divD b) volume 0 1)
    (hdiv_le : (∫ b in (0 : ℝ)..1, 6 * b ^ 5 * divD b) ≤ d)
    (q : ℕ → ℝ)
    (hq : ∀ j : ℕ, Tendsto (fun n : ℕ =>
      (configLaw n {c | ∃ F : Face c, (0 : ℂ) ∈ F.val ∧ IsKGon c j F}).toReal)
      atTop (𝓝 (q j))) :
    ∃ p : ℕ → ℝ, HasSum p 1 ∧
      (∀ j : ℕ, q j * Real.exp (-(d * (j : ℝ))) ≤ p j) ∧
      (∀ j : ℕ, j ∈ ({3, 4, 5} : Finset ℕ) → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => configLaw n {c |
          ε ≤ |(totalArea c j).toReal / (volume disk).toReal - p j|}) atTop (𝓝 0)) := by
  let E (n j : ℕ) : Set ((Fin n → Angle × Angle) × ℂ) :=
    {p | ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F}
  have hq_eq : ∀ j : ℕ, q j = loc 0 j := by
    intro j
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self (by norm_num)
    have ht := hpt j (0 : ℂ) h0
    simp only [norm_zero] at ht
    exact tendsto_nhds_unique (hq j) ht
  have hlp_nonneg : ∀ j : ℕ, ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 ≤ loc r j := by
    intro j r hr
    have hx : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2
    have ht := hpt j (r : ℂ) hx
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1] at ht
    exact ge_of_tendsto ht (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hlp_le_one : ∀ j : ℕ, ∀ r ∈ Set.Ico (0 : ℝ) 1, loc r j ≤ 1 := by
    intro j r hr
    have hx : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact hr.2
    have ht := hpt j (r : ℂ) hx
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1] at ht
    refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
    haveI := configLaw_prob n
    exact measureReal_le_one
  have hprob_meas : ∀ n j : ℕ, Measurable (fun x : ℂ =>
      (configLaw n {c | (c, x) ∈ E n j}).toReal) := by
    intro n j
    haveI := configLaw_prob n
    have hm : Measurable (fun x : ℂ => ∫⁻ c, (E n j).indicator (fun _ => (1 : ℝ≥0∞)) (c, x) ∂configLaw n) :=
      Measurable.lintegral_prod_left' (measurable_const.indicator (hmeas n j))
    have hfun : (fun x : ℂ => (∫⁻ c, (E n j).indicator (fun _ => (1 : ℝ≥0∞)) (c, x) ∂configLaw n).toReal) =
        (fun x : ℂ => (configLaw n {c | (c, x) ∈ E n j}).toReal) := by
      funext x
      congr 1
      have hms : MeasurableSet {c : Fin n → Angle × Angle | (c, x) ∈ E n j} :=
        (hmeas n j).preimage (measurable_id.prodMk measurable_const)
      rw [← lintegral_indicator_one hms]
      refine lintegral_congr fun c => ?_
      by_cases h : (c, x) ∈ E n j <;> simp [Set.indicator, h]
    rw [← hfun]
    exact ENNReal.measurable_toReal.comp hm
  have hlp_ball_meas : ∀ j : ℕ,
      AEStronglyMeasurable (fun x : ℂ => loc ‖x‖ j) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
    intro j
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hprob_meas n j).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hpt j x hx
  have hlp_ball_int : ∀ j : ℕ,
      IntegrableOn (fun x : ℂ => loc ‖x‖ j) (Metric.ball (0 : ℂ) 1) volume := by
    intro j
    refine Integrable.mono' (g := fun _ : ℂ => (1 : ℝ)) ?_ (hlp_ball_meas j) ?_
    · exact integrableOn_const (by
        have hlt : volume (Metric.ball (0 : ℂ) 1) < ⊤ :=
          (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.trans_le' (measure_mono Metric.ball_subset_closedBall)
        exact hlt.ne)
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      have hr : ‖x‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg x, by simpa [Metric.mem_ball] using hx⟩
      rw [Real.norm_of_nonneg (hlp_nonneg j ‖x‖ hr)]
      exact hlp_le_one j ‖x‖ hr
  let p (j : ℕ) : ℝ := (Real.pi)⁻¹ * ∫ x in Metric.ball (0 : ℂ) 1, loc ‖x‖ j
  have hp_eq_b : ∀ j : ℕ, p j = ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * loc (Real.sqrt (1 - b ^ 6)) j := by
    intro j
    dsimp [p]
    rw [integral_ball_radial (fun r => loc r j), ← mul_assoc]
    have hpi : Real.pi⁻¹ * (2 * Real.pi) = 2 := by field_simp [Real.pi_ne_zero]
    rw [hpi]
    exact integral_r_eq_integral_b (fun r => loc r j)
  have hp_nonneg : ∀ j : ℕ, 0 ≤ p j := by
    intro j
    dsimp [p]
    refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) ?_
    refine setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x hx => ?_
    exact hlp_nonneg j ‖x‖ ⟨norm_nonneg x, by simpa [Metric.mem_ball] using hx⟩
  have hp_sum : HasSum p 1 := by
    have h_enn : ∑' j : ℕ, ENNReal.ofReal (p j) = 1 := by
      have hterm : ∀ j : ℕ, ENNReal.ofReal (p j) =
          ENNReal.ofReal Real.pi⁻¹ * ∫⁻ x in Metric.ball (0 : ℂ) 1, ENNReal.ofReal (loc ‖x‖ j) := by
        intro j
        dsimp [p]
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
        congr 1
        rw [← ofReal_integral_eq_lintegral_ofReal (hlp_ball_int j)]
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        exact hlp_nonneg j ‖x‖ ⟨norm_nonneg x, by simpa [Metric.mem_ball] using hx⟩
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, ← lintegral_tsum (fun j => (hlp_ball_meas j).aemeasurable.ennreal_ofReal)]
      have hsum_ae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : ℂ) 1),
          (∑' j : ℕ, ENNReal.ofReal (loc ‖x‖ j)) = 1 := by
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
        have hr : ‖x‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg x, by simpa [Metric.mem_ball] using hx⟩
        have hs := hsum_r ‖x‖ hr
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hlp_nonneg j ‖x‖ hr) hs.summable, hs.tsum_eq,
          ENNReal.ofReal_one]
      rw [lintegral_congr_ae hsum_ae, lintegral_const, Measure.restrict_apply_univ,
        measure_congr ball_ae_eq_disk]
      have hvd : volume disk = ENNReal.ofReal Real.pi := by
        rw [← volume_disk_toReal, ENNReal.ofReal_toReal (show volume disk ≠ ⊤ from (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne)]
      rw [hvd, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_cancel₀ Real.pi_ne_zero,
        ENNReal.ofReal_one]
    have hne_top : (∑' j : ℕ, ENNReal.ofReal (p j)) ≠ ⊤ := by
      rw [h_enn]; exact ENNReal.one_ne_top
    have hsumm : Summable p := by
      have h := ENNReal.summable_toReal hne_top
      exact h.congr fun j => ENNReal.toReal_ofReal (hp_nonneg j)
    have htsum : ∑' j : ℕ, p j = 1 := by
      have h1 : ENNReal.ofReal (∑' j : ℕ, p j) = ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_tsum_of_nonneg hp_nonneg hsumm, h_enn, ENNReal.ofReal_one]
      exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hp_nonneg) zero_le_one).mp h1
    rw [← htsum]
    exact hsumm.hasSum
  refine ⟨p, hp_sum, ?_, ?_⟩
  · intro j
    rw [hq_eq j, hp_eq_b j]
    have hq0 : 0 ≤ loc 0 j := hlp_nonneg j 0 ⟨le_rfl, by norm_num⟩
    have hj_int : IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * (-(divD b * (j : ℝ)))) volume 0 1 := by
      have h := hdiv_int.const_mul (-(j : ℝ))
      have hfun : (fun b : ℝ => -(j : ℝ) * (6 * b ^ 5 * divD b)) =
          (fun b : ℝ => 6 * b ^ 5 * (-(divD b * (j : ℝ)))) := by ext b; ring
      rw [← hfun]
      exact h
    have hj_le : ∀ b ∈ Set.Ioo (0 : ℝ) 1, -(divD b * (j : ℝ)) ≤ 0 := by
      intro b hb
      have hd0 : 0 ≤ divD b := hdiv_nonneg b hb
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hjensen := jensen_exp_weight (fun b => -(divD b * (j : ℝ))) hj_le hj_int
    have h_exp_mono : Real.exp (-(d * (j : ℝ))) ≤
        Real.exp (∫ b in (0 : ℝ)..1, 6 * b ^ 5 * (-(divD b * (j : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have heq : ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * (-(divD b * (j : ℝ))) =
          -(j : ℝ) * ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * divD b := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext b; ring
      rw [heq]
      nlinarith [hdiv_le, Nat.cast_nonneg (α := ℝ) j]
    have hp_b_int : IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * loc (Real.sqrt (1 - b ^ 6)) j) volume 0 1 := by
      have hmeas_b : AEStronglyMeasurable (fun b : ℝ => loc (Real.sqrt (1 - b ^ 6)) j)
          (volume.restrict (Set.Ioc 0 1)) := by
        have hcont : Continuous (fun b : ℝ => ((Real.sqrt (1 - b ^ 6) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (fun n => ((hprob_meas n j).comp hcont.measurable).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          (ae_restrict_iff' measurableSet_Ioc).mpr (by
            filter_upwards [compl_mem_ae_iff.mpr (show volume ({1} : Set ℝ) = 0 by simp)] with b hb _
            exact hb)] with b hb hb1
        have hlt : b < 1 := lt_of_le_of_ne hb.2 hb1
        have h1m : 0 < 1 - b ^ 6 := sub_pos.mpr (pow_lt_one₀ hb.1.le hlt (by norm_num))
        have hsq_lt : Real.sqrt (1 - b ^ 6) < 1 := by
          rw [Real.sqrt_lt' (by norm_num)]
          have : 0 < b ^ 6 := pow_pos hb.1 6
          linarith
        have hx : ((Real.sqrt (1 - b ^ 6) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact hsq_lt
        have ht := hpt j ((Real.sqrt (1 - b ^ 6) : ℝ) : ℂ) hx
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at ht
        exact ht
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine Integrable.mono' (g := fun b : ℝ => 6 * b ^ 5)
        (((continuous_pow 5 |>.const_mul (6 : ℝ)).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (((continuous_pow 5 |>.const_mul (6 : ℝ)).aestronglyMeasurable).mul hmeas_b) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        (ae_restrict_iff' measurableSet_Ioc).mpr (by
          filter_upwards [compl_mem_ae_iff.mpr (show volume ({1} : Set ℝ) = 0 by simp)] with b hb _
          exact hb)] with b hb hb1
      have hlt : b < 1 := lt_of_le_of_ne hb.2 hb1
      have hsq_lt : Real.sqrt (1 - b ^ 6) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith [pow_pos hb.1 6]
      have hr : Real.sqrt (1 - b ^ 6) ∈ Set.Ico (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, hsq_lt⟩
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hb.1.le 5)) (hlp_nonneg j _ hr))]
      nlinarith [hlp_le_one j _ hr, pow_nonneg hb.1.le 5]
    have hlhs_int : IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * (loc 0 j * Real.exp (-(divD b * (j : ℝ))))) volume 0 1 := by
      have hexp_int : IntervalIntegrable (fun b : ℝ => 6 * b ^ 5 * Real.exp (-(divD b * (j : ℝ)))) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        have hf_meas : AEStronglyMeasurable (fun b : ℝ => -(divD b * (j : ℝ)))
            (volume.restrict (Set.Ioc 0 1)) := by
          have hdiv : AEStronglyMeasurable (fun b : ℝ => (6 * b ^ 5)⁻¹ * (6 * b ^ 5 * (-(divD b * (j : ℝ)))))
              (volume.restrict (Set.Ioc 0 1)) :=
            ((continuous_pow 5 |>.const_mul (6 : ℝ)).measurable.inv.aestronglyMeasurable).mul hj_int.1.aestronglyMeasurable
          refine hdiv.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
          have hb0 : 6 * b ^ 5 ≠ 0 := ne_of_gt (mul_pos (by norm_num) (pow_pos hb.1 5))
          rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
        refine Integrable.mono' (g := fun b : ℝ => 6 * b ^ 5)
          (((continuous_pow 5 |>.const_mul (6 : ℝ)).continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (((continuous_pow 5 |>.const_mul (6 : ℝ)).aestronglyMeasurable).mul
            (Real.continuous_exp.comp_aestronglyMeasurable hf_meas)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          (ae_restrict_iff' measurableSet_Ioc).mpr (by
            filter_upwards [compl_mem_ae_iff.mpr (show volume ({1} : Set ℝ) = 0 by simp)] with b hb _
            exact hb)] with b hb hb1
        have hlt : b < 1 := lt_of_le_of_ne hb.2 hb1
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hb.1.le 5)) (Real.exp_pos _).le)]
        nlinarith [Real.exp_le_one_iff.mpr (hj_le b ⟨hb.1, hlt⟩), pow_nonneg hb.1.le 5]
      have hfun : (fun b : ℝ => loc 0 j * (6 * b ^ 5 * Real.exp (-(divD b * (j : ℝ))))) =
          (fun b : ℝ => 6 * b ^ 5 * (loc 0 j * Real.exp (-(divD b * (j : ℝ))))) := by ext b; ring
      rw [← hfun]
      exact hexp_int.const_mul (loc 0 j)
    calc
      loc 0 j * Real.exp (-(d * (j : ℝ)))
        ≤ loc 0 j * Real.exp (∫ b in (0 : ℝ)..1, 6 * b ^ 5 * (-(divD b * (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left h_exp_mono hq0
      _ ≤ loc 0 j * ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * Real.exp (-(divD b * (j : ℝ))) :=
          mul_le_mul_of_nonneg_left hjensen hq0
      _ = ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * (loc 0 j * Real.exp (-(divD b * (j : ℝ)))) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext b; ring
      _ ≤ ∫ b in (0 : ℝ)..1, 6 * b ^ 5 * loc (Real.sqrt (1 - b ^ 6)) j := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
          refine setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hlhs_int)
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hp_b_int)
            measurableSet_Ioo fun b hb => ?_
          exact mul_le_mul_of_nonneg_left (hcomp b hb j)
            (mul_nonneg (by norm_num) (pow_nonneg hb.1.le 5))
  · intro j hj ε hε
    let Y (n : ℕ) (c : Fin n → Angle × Angle) : ℝ :=
      (totalArea c j).toReal / (volume disk).toReal
    have hY_eq : ∀ n c, Y n c =
        Real.pi⁻¹ * ∫ x in Metric.ball (0 : ℂ) 1, (E n j).indicator (fun _ => (1 : ℝ)) (c, x) := by
      intro n c
      dsimp [Y]
      rw [volume_disk_toReal, div_eq_inv_mul, totalArea_eq_volume_set c j]
      congr 1
      have hset_ae : {x : ℂ | x ∈ disk ∧ ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F} =ᵐ[volume]
          (Metric.ball (0 : ℂ) 1 ∩ {x : ℂ | (c, x) ∈ E n j} : Set ℂ) := by
        refine Filter.eventuallyEq_set.mpr ?_
        filter_upwards [Filter.eventuallyEq_set.mp ball_ae_eq_disk] with x hx
        simp only [mem_setOf_eq, mem_inter_iff, E]
        exact ⟨fun h => ⟨hx.mpr h.1, h.2⟩, fun h => ⟨hx.mp h.1, h.2⟩⟩
      rw [measure_congr hset_ae]
      have hms : MeasurableSet {x : ℂ | (c, x) ∈ E n j} :=
        (hmeas n j).preimage (measurable_const.prodMk measurable_id)
      rw [← measureReal_def, ← integral_indicator_one (Metric.isOpen_ball.measurableSet.inter hms),
        ← integral_indicator Metric.isOpen_ball.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hb : x ∈ Metric.ball (0 : ℂ) 1 <;> by_cases he : (c, x) ∈ E n j <;>
        simp [Set.indicator, hb, he]
    have hY_meas : ∀ n, Measurable (Y n) := by
      intro n
      have h1 : Measurable (fun c => ∫ x in Metric.ball (0 : ℂ) 1, (E n j).indicator (fun _ => (1 : ℝ)) (c, x)) :=
        (StronglyMeasurable.integral_prod_right' (measurable_const.indicator (hmeas n j)).stronglyMeasurable).measurable
      have hfun : (fun c => Real.pi⁻¹ * ∫ x in Metric.ball (0 : ℂ) 1, (E n j).indicator (fun _ => (1 : ℝ)) (c, x)) = Y n := by
        funext c; exact (hY_eq n c).symm
      rw [← hfun]
      exact measurable_const.mul h1
    have hY_bound : ∀ n c, 0 ≤ Y n c ∧ Y n c ≤ 1 := by
      intro n c
      dsimp [Y]
      have hdpos : 0 < (volume disk).toReal := by rw [volume_disk_toReal]; exact Real.pi_pos
      have hle : totalArea c j ≤ volume disk := by
        rw [totalArea_eq_volume_set]
        exact measure_mono (fun x hx => hx.1)
      have hfin : volume disk ≠ ⊤ := (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
      exact ⟨div_nonneg ENNReal.toReal_nonneg hdpos.le,
        (div_le_one hdpos).mpr (ENNReal.toReal_mono hfin hle)⟩
    have hY_int : ∀ n, Integrable (Y n) (configLaw n) := by
      intro n
      haveI := configLaw_prob n
      refine Integrable.of_bound (hY_meas n).aestronglyMeasurable 1 (Eventually.of_forall fun c => ?_)
      rw [Real.norm_of_nonneg (hY_bound n c).1]
      exact (hY_bound n c).2
    have hM1 : Tendsto (fun n => ∫ c, Y n c ∂configLaw n) atTop (𝓝 (p j)) := by
      have hEq1 : ∀ n, ∫ c, Y n c ∂configLaw n =
          Real.pi⁻¹ * ∫ x in Metric.ball (0 : ℂ) 1, (configLaw n {c | (c, x) ∈ E n j}).toReal := by
        intro n
        haveI := configLaw_prob n
        simp_rw [hY_eq n]
        rw [integral_const_mul]
        congr 1
        have hint_prod : Integrable (fun q : (Fin n → Angle × Angle) × ℂ =>
            (E n j).indicator (fun _ => (1 : ℝ)) q) ((configLaw n).prod (volume.restrict (Metric.ball (0 : ℂ) 1))) := by
          have hfin : IsFiniteMeasure ((configLaw n).prod (volume.restrict (Metric.ball (0 : ℂ) 1))) := by
            haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.trans_le' (measure_mono Metric.ball_subset_closedBall)⟩
            infer_instance
          refine Integrable.of_bound (measurable_const.indicator (hmeas n j)).aestronglyMeasurable 1
            (Eventually.of_forall fun q => ?_)
          by_cases h : q ∈ E n j <;> simp [Set.indicator, h]
        rw [integral_integral_swap hint_prod]
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
        have hms : MeasurableSet {c | (c, x) ∈ E n j} :=
          (hmeas n j).preimage (measurable_id.prodMk measurable_const)
        rw [← measureReal_def, ← integral_indicator_one hms]
        refine integral_congr_ae (Eventually.of_forall fun c => ?_)
        by_cases h : (c, x) ∈ E n j <;> simp [Set.indicator, h]
      simp_rw [hEq1]
      dsimp [p]
      refine Tendsto.const_mul Real.pi⁻¹ ?_
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (hprob_meas n j).aestronglyMeasurable)
        (integrableOn_const (by
          exact ((isCompact_closedBall (0 : ℂ) 1).measure_lt_top.trans_le'
            (measure_mono Metric.ball_subset_closedBall)).ne))
        (fun n => Eventually.of_forall fun x => by
          haveI := configLaw_prob n
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact measureReal_le_one)
        ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hpt j x hx
    have hM2 : Tendsto (fun n => ∫ c, (Y n c) ^ 2 ∂configLaw n) atTop (𝓝 (p j ^ 2)) := by
      let B := Metric.ball (0 : ℂ) 1
      have hB_fin : IsFiniteMeasure (volume.restrict B) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.trans_le' (measure_mono Metric.ball_subset_closedBall)⟩
      have hEq2 : ∀ n, ∫ c, (Y n c) ^ 2 ∂configLaw n =
          (Real.pi⁻¹) ^ 2 * ∫ xy in B ×ˢ B,
            (configLaw n {c | (c, xy.1) ∈ E n j ∧ (c, xy.2) ∈ E n j}).toReal := by
        intro n
        haveI := configLaw_prob n
        have hsq : ∀ c, (Y n c) ^ 2 = (Real.pi⁻¹) ^ 2 *
            ∫ xy : ℂ × ℂ, ((E n j).indicator (fun _ => (1 : ℝ)) (c, xy.1) *
              (E n j).indicator (fun _ => (1 : ℝ)) (c, xy.2)) ∂((volume.restrict B).prod (volume.restrict B)) := by
          intro c
          rw [hY_eq n c, mul_pow, sq (∫ x in B, _), ← integral_prod_mul]
        simp_rw [hsq]
        rw [integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict]
        congr 1
        have hmeas_2 : Measurable (fun q : (Fin n → Angle × Angle) × (ℂ × ℂ) =>
            (E n j).indicator (fun _ => (1 : ℝ)) (q.1, q.2.1) *
            (E n j).indicator (fun _ => (1 : ℝ)) (q.1, q.2.2)) := by
          have hm1 : Measurable (fun q : (Fin n → Angle × Angle) × (ℂ × ℂ) =>
              (E n j).indicator (fun _ => (1 : ℝ)) (q.1, q.2.1)) :=
            (measurable_const.indicator (hmeas n j)).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
          have hm2 : Measurable (fun q : (Fin n → Angle × Angle) × (ℂ × ℂ) =>
              (E n j).indicator (fun _ => (1 : ℝ)) (q.1, q.2.2)) :=
            (measurable_const.indicator (hmeas n j)).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
          exact hm1.mul hm2
        have hint_2 : Integrable (fun q : (Fin n → Angle × Angle) × (ℂ × ℂ) =>
            (E n j).indicator (fun _ => (1 : ℝ)) (q.1, q.2.1) *
            (E n j).indicator (fun _ => (1 : ℝ)) (q.1, q.2.2))
            ((configLaw n).prod ((volume.restrict B).prod (volume.restrict B))) := by
          refine Integrable.of_bound hmeas_2.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
          by_cases h1 : (q.1, q.2.1) ∈ E n j <;> by_cases h2 : (q.1, q.2.2) ∈ E n j <;>
            simp [Set.indicator, h1, h2]
        rw [integral_integral_swap hint_2]
        refine integral_congr_ae (Eventually.of_forall fun xy => ?_)
        dsimp only
        have hms1 : MeasurableSet {c | (c, xy.1) ∈ E n j} :=
          (hmeas n j).preimage (measurable_id.prodMk measurable_const)
        have hms2 : MeasurableSet {c | (c, xy.2) ∈ E n j} :=
          (hmeas n j).preimage (measurable_id.prodMk measurable_const)
        have hinter : {c | (c, xy.1) ∈ E n j ∧ (c, xy.2) ∈ E n j} =
            {c | (c, xy.1) ∈ E n j} ∩ {c | (c, xy.2) ∈ E n j} := rfl
        rw [hinter, ← measureReal_def, ← integral_indicator_one (hms1.inter hms2)]
        refine integral_congr_ae (Eventually.of_forall fun c => ?_)
        by_cases h1 : (c, xy.1) ∈ E n j <;> by_cases h2 : (c, xy.2) ∈ E n j <;>
          simp [Set.indicator, h1, h2]
      simp_rw [hEq2]
      have hp2 : p j ^ 2 = (Real.pi⁻¹) ^ 2 * ∫ xy in B ×ˢ B,
          loc ‖xy.1‖ j * loc ‖xy.2‖ j := by
        dsimp [p]
        rw [mul_pow, sq (∫ x in B, _), Measure.volume_eq_prod, ← Measure.prod_restrict, ← integral_prod_mul]
      rw [hp2]
      refine Tendsto.const_mul ((Real.pi⁻¹) ^ 2) ?_
      have hdiag_zero : volume ({xy : ℂ × ℂ | xy.1 = xy.2}) = 0 := by
        have hms : MeasurableSet {xy : ℂ × ℂ | xy.1 = xy.2} :=
          isClosed_eq continuous_fst continuous_snd |>.measurableSet
        simp only [Measure.volume_eq_prod, Measure.prod_apply hms]
        have hsec : ∀ x : ℂ, volume (Prod.mk x ⁻¹' {xy : ℂ × ℂ | xy.1 = xy.2}) = 0 := by
          intro x
          have heq : Prod.mk x ⁻¹' {xy : ℂ × ℂ | xy.1 = xy.2} = {x} := by
            ext y; simp [eq_comm]
          rw [heq]
          simp
        simp_rw [hsec]
        simp
      have hmeas_pair : ∀ n, Measurable (fun xy : ℂ × ℂ =>
          (configLaw n {c | (c, xy.1) ∈ E n j ∧ (c, xy.2) ∈ E n j}).toReal) := by
        intro n
        haveI := configLaw_prob n
        let S2 : Set ((Fin n → Angle × Angle) × (ℂ × ℂ)) :=
          {q | (q.1, q.2.1) ∈ E n j ∧ (q.1, q.2.2) ∈ E n j}
        have hS2 : MeasurableSet S2 :=
          ((hmeas n j).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
          ((hmeas n j).preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        have hm : Measurable (fun xy : ℂ × ℂ => ∫⁻ c, S2.indicator (fun _ => (1 : ℝ≥0∞)) (c, xy) ∂configLaw n) :=
          Measurable.lintegral_prod_left' (measurable_const.indicator hS2)
        have hfun : (fun xy : ℂ × ℂ => (∫⁻ c, S2.indicator (fun _ => (1 : ℝ≥0∞)) (c, xy) ∂configLaw n).toReal) =
            (fun xy : ℂ × ℂ => (configLaw n {c | (c, xy.1) ∈ E n j ∧ (c, xy.2) ∈ E n j}).toReal) := by
          funext xy
          congr 1
          have hms : MeasurableSet {c : Fin n → Angle × Angle | (c, xy.1) ∈ E n j ∧ (c, xy.2) ∈ E n j} :=
            ((hmeas n j).preimage (measurable_id.prodMk measurable_const)).inter
            ((hmeas n j).preimage (measurable_id.prodMk measurable_const))
          rw [← lintegral_indicator_one hms]
          refine lintegral_congr fun c => ?_
          by_cases h : (c, xy.1) ∈ E n j ∧ (c, xy.2) ∈ E n j <;> simp [Set.indicator, S2, h]
        rw [← hfun]
        exact ENNReal.measurable_toReal.comp hm
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (hmeas_pair n).aestronglyMeasurable)
        (by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact integrable_const (1 : ℝ))
        (fun n => Eventually.of_forall fun xy => by
          haveI := configLaw_prob n
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact measureReal_le_one)
        ?_
      filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet),
        (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)).mpr
          (by filter_upwards [compl_mem_ae_iff.mpr hdiag_zero] with xy hne _; exact hne)]
        with xy hxy hne
      exact hpair j hj xy.1 hxy.1 xy.2 hxy.2 hne
    have hL2 : Tendsto (fun n => ∫ c, (Y n c - p j) ^ 2 ∂configLaw n) atTop (𝓝 0) := by
      have hexp : ∀ n, ∫ c, (Y n c - p j) ^ 2 ∂configLaw n =
          (∫ c, (Y n c) ^ 2 ∂configLaw n) - 2 * p j * (∫ c, Y n c ∂configLaw n) + p j ^ 2 := by
        intro n
        haveI := configLaw_prob n
        have hsq_int : Integrable (fun c => (Y n c) ^ 2) (configLaw n) := by
          refine Integrable.of_bound ((hY_meas n).pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun c => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [(hY_bound n c).1, (hY_bound n c).2]
        have h1 : (fun c => (Y n c - p j) ^ 2) = fun c => ((Y n c) ^ 2 - (2 * p j) * Y n c) + p j ^ 2 := by
          ext c; ring
        have hsub_int : Integrable (fun c => (Y n c) ^ 2 - (2 * p j) * Y n c) (configLaw n) :=
          hsq_int.sub ((hY_int n).const_mul (2 * p j))
        have hadd := integral_add hsub_int (integrable_const (p j ^ 2))
        have hsub := integral_sub hsq_int ((hY_int n).const_mul (2 * p j))
        rw [h1, hadd, hsub, integral_const_mul, integral_const]
        simp
      simp_rw [hexp]
      have ht := (hM2.sub (hM1.const_mul (2 * p j))).add (tendsto_const_nhds (x := p j ^ 2))
      convert ht using 1
      ring
    have hmarkov : ∀ n, configLaw n {c | ε ≤ |Y n c - p j|} ≤
        ENNReal.ofReal ((∫ c, (Y n c - p j) ^ 2 ∂configLaw n) / ε ^ 2) := by
      intro n
      haveI := configLaw_prob n
      have hsq_int : Integrable (fun c => (Y n c - p j) ^ 2) (configLaw n) := by
        refine Integrable.of_bound (((hY_meas n).sub measurable_const).pow_const 2).aestronglyMeasurable
          ((1 + |p j|) ^ 2) (Eventually.of_forall fun c => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have habs : |Y n c - p j| ≤ 1 + |p j| := by
          calc
            |Y n c - p j| ≤ |Y n c| + |p j| := abs_sub _ _
            _ ≤ 1 + |p j| := by rw [abs_of_nonneg (hY_bound n c).1]; linarith [(hY_bound n c).2]
        nlinarith [sq_abs (Y n c - p j), abs_nonneg (Y n c - p j)]
      have hmul : ENNReal.ofReal (ε ^ 2) * configLaw n {c | ε ≤ |Y n c - p j|} ≤
          ENNReal.ofReal (∫ c, (Y n c - p j) ^ 2 ∂configLaw n) := by
        rw [ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun c => sq_nonneg _)]
        have hsub : {c | ε ≤ |Y n c - p j|} ⊆ {c | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((Y n c - p j) ^ 2)} := by
          intro c hc
          have hc' : ε ≤ |Y n c - p j| := hc
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_abs (Y n c - p j), abs_nonneg (Y n c - p j)]
        exact (mul_le_mul' le_rfl (measure_mono hsub)).trans
          (mul_meas_ge_le_lintegral₀ (((hY_meas n).sub measurable_const).pow_const 2).aemeasurable.ennreal_ofReal _)
      have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
      rw [ENNReal.ofReal_div_of_pos hε2]
      exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε2).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hmul)
    have ht_rhs : Tendsto (fun n => ENNReal.ofReal ((∫ c, (Y n c - p j) ^ 2 ∂configLaw n) / ε ^ 2)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n => (∫ c, (Y n c - p j) ^ 2 ∂configLaw n) / ε ^ 2) atTop (𝓝 0) := by
        simpa using hL2.div_const (ε ^ 2)
      have hof : Tendsto ENNReal.ofReal (𝓝 0) (𝓝 0) := by
        simpa using ENNReal.continuous_ofReal.tendsto 0
      exact hof.comp hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
      (fun _ => bot_le) hmarkov

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_481060_R2.H1 := by
  rintro ⟨hmeas, hpt, hpair, hsum_r⟩ hcomp ⟨hdiv_nonneg, hdiv_int, hdiv_le⟩ q hq
  exact main_abstract _ _ _ hmeas hpt hpair hsum_r hcomp hdiv_nonneg hdiv_int hdiv_le q hq

end OMA.R_mo_481060_R2_H1_R1

import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
-- Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @drdedge. Projective geometry adapted from @longvvy and @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363294
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400267
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401175

/-!
# Generic dependence loci for a constant-rank polynomial matrix

Project to independent output coordinates locally. Varying the linear columns
then supplies arbitrary first jets. Normalize two kernel vectors to exclude
double drops. Normalize a kernel vector and an annihilating covector to
exclude failure of transversality. Each incidence projects to a Haar-null set.

At a simple drop use an inner inverse of the central map. A nearby kernel
vector must be a multiple of the transported central vector. Projecting its
residual to the central cokernel gives independent local equations. Implicit
coordinates give charts and compactness follows by projection from unit spheres.
-/
noncomputable section
namespace Dependency

section
open OMA.S_wp_hodge_conjecture Set Filter Topology

-- Projector lemmas adapted from @longvvy, OMA #363294.
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)
lemma projPt_denom_pos {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩

lemma projPt_denom_eq_ofReal {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma projPt_denom_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [projPt_denom_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (projPt_denom_pos hz))

lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * (∑ j : Fin (n + 1), z j * star (z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

lemma contDiffOn_projPt (n : ℕ) :
    ContDiffOn ℝ CInf (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [contDiffOn_pi]
  intro ij
  have hproj : ∀ j : Fin (n + 1), ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) j).contDiff
  have hnum : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2)) :=
    (hproj ij.1).mul (Complex.conjCLE.contDiff.comp (hproj ij.2))
  have hden : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), z j * star (z j)) :=
    ContDiff.sum fun j _ => (hproj j).mul (Complex.conjCLE.contDiff.comp (hproj j))
  have hdiv : (fun z : Fin (n + 1) → ℂ => projPt z ij) =
      fun z => (z ij.1 * star (z ij.2)) * (∑ j : Fin (n + 1), z j * star (z j))⁻¹ := by
    ext z; simp [projPt, div_eq_mul_inv]
  rw [hdiv]
  exact hnum.contDiffOn.mul (hden.contDiffOn.inv fun z hz => projPt_denom_ne_zero hz)

lemma eval_smul {n e : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e) (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin (n + 1), d i = e := by
    have hcoeff : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hw := hf hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hprod : (∏ i : Fin (n + 1), (c * z i) ^ d i) = c ^ e * ∏ i : Fin (n + 1), (z i) ^ d i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, hprod]
  ring

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := Metric.sphere 0 1
  let Z0 : Set (Fin (n + 1) → ℂ) := S ∩ ⋂ f ∈ eqs, {w | MvPolynomial.eval w f = 0}
  have hZ0_closed : IsClosed Z0 :=
    Metric.isClosed_sphere.inter (isClosed_biInter fun f _ =>
      isClosed_eq (MvPolynomial.continuous_eval f) continuous_const)
  have hZ0_compact : IsCompact Z0 := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).of_isClosed_subset
    hZ0_closed Set.inter_subset_left
  have hZ0_ne : ∀ w ∈ Z0, w ≠ 0 := by
    intro w hw h0
    have h1 : ‖w‖ = 1 := by simpa [S, Z0] using hw.1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have himg : projPt '' Z0 = X := by
    ext x
    rw [hmem x]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hZ0_ne w hw, rfl, fun f hf => ?_⟩
      have hwf := hw.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hwf
      exact hwf f hf
    · rintro ⟨z, hz, rfl, heval⟩
      let c : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹
      have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc z⟩
      · simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, c, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        rw [eval_smul he c z, heval f hf, mul_zero]
  rw [← himg]
  exact hZ0_compact.image_of_continuousOn
    ((contDiffOn_projPt n).continuousOn.mono fun w hw => hZ0_ne w hw)
theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (projPt_denom_ne_zero hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)
lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]
end

section
-- Multivariable Cauchy argument from proofs/wp-hodge-conjecture.R1.H3.R2.H2.R1.H1.lean (@drdedge).
namespace JetHol
open Filter MeasureTheory Set Topology
lemma circleIntegral_dslope_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    deriv f 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (f (Complex.exp (θ * Complex.I)) - f 0) := by
  have hcb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR
  have h0_mem_R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [show (0 : ℝ) < R by linarith]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hc_dslope : ContinuousOn (dslope f 0) (Metric.closedBall 0 1) := by
    rw [continuousOn_dslope (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)]
    exact ⟨hf.continuousOn.mono hcb, hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem_R)⟩
  have hd_dslope : ∀ x ∈ Metric.ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ (dslope f 0) x := by
    intro x hx
    exact (differentiableAt_dslope_of_ne hx.2).mpr
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb (Metric.ball_subset_closedBall hx.1))))
  have hcif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (Set.countable_singleton (0 : ℂ)) h0_mem hc_dslope hd_dslope
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv : deriv f 0 = dslope f 0 0 := (dslope_same f 0).symm
  rw [hderiv]
  calc
    dslope f 0 0
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) • dslope f 0 0) := by
          rw [inv_smul_smul₀ hpi]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • dslope f 0 z := by
          rw [hcif]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (f (Complex.exp (θ * Complex.I)) - f 0) := by
          congr 1
          simp only [circleIntegral, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
            deriv_circleMap]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hexp : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
          rw [dslope_of_ne _ hexp, slope_def_module, sub_zero, smul_smul, smul_smul]
          congr 1
          rw [Complex.exp_neg]
          field_simp [hexp]

lemma differentiableOn_complex_fderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fderiv ℂ g) U := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  have h3r : Metric.closedBall x₀ (3 * r) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have : dist z x₀ ≤ 3 * r := hz
    linarith [show 3 * r < ρ by dsimp [r]; linarith]
  have hcomp : IsCompact (Metric.closedBall x₀ (3 * r)) := isCompact_closedBall x₀ (3 * r)
  have hg_cont : ContinuousOn g (Metric.closedBall x₀ (3 * r)) := hg.continuousOn.mono h3r
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let B : ℝ := max M 0
  have hB : ∀ z ∈ Metric.closedBall x₀ (3 * r), ‖g z‖ ≤ B := fun z hz =>
    (hM z hz).trans (le_max_left M 0)
  have hformula : ∀ y ∈ Metric.closedBall x₀ (2 * r), ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      fderiv ℂ g y v =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • v) - g y) := by
    intro y hy v hv
    let φ : ℂ → Fin d → ℂ := fun w => y + w • v
    have hφ_maps : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2), φ w ∈ U := by
      intro w hw
      apply h3r
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw' : ‖w‖ < 3 / 2 := by simpa using hw
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
      calc ‖y + w • v - x₀‖ = ‖(y - x₀) + w • v‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ 2 * r + (3 / 2) * (r / 2) := by gcongr
        _ ≤ 3 * r := by linarith
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const y).add (differentiable_id.smul_const v)
    have hcomp_diff : DifferentiableOn ℂ (g ∘ φ) (Metric.ball 0 (3 / 2)) :=
      hg.comp hφ_diff.differentiableOn hφ_maps
    have h0U : y ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hderiv_eq : deriv (g ∘ φ) 0 = fderiv ℂ g y v := by
      have hg_at : HasFDerivAt g (fderiv ℂ g y) (φ 0) := by
        simpa [φ] using (hg.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
      have hφ_at : HasDerivAt φ v 0 := by
        simpa [φ] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
      exact (hg_at.comp_hasDerivAt 0 hφ_at).deriv
    rw [← hderiv_eq]
    simpa [φ] using circleIntegral_dslope_deriv (show (1 : ℝ) < 3 / 2 by norm_num) hcomp_diff
  have hfderiv_bound : ∀ y ∈ Metric.closedBall x₀ (2 * r),
      ‖fderiv ℂ g y‖ ≤ (4 * B) / r := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    let w : Fin d → ℂ := (c : ℂ) • v
    have hwn : ‖w‖ ≤ r / 2 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, c]
      rw [div_mul_cancel₀ _ hvn.ne']
    have hfw := hformula y hy w hwn
    have hnorm_fw : ‖fderiv ℂ g y w‖ ≤ 2 * B := by
      rw [hfw, norm_smul, norm_inv]
      have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hint_le : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖ ≤
          (2 * B) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
        have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
          rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_mul]
        have hy3 : y ∈ Metric.closedBall x₀ (3 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        have hyw3 : y + Complex.exp (θ * Complex.I) • w ∈ Metric.closedBall x₀ (3 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
          have he2 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          calc ‖y + Complex.exp (θ * Complex.I) • w - x₀‖
              = ‖(y - x₀) + Complex.exp (θ * Complex.I) • w‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I) • w‖ := norm_add_le _ _
            _ = ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖w‖ := by rw [norm_smul]
            _ ≤ 2 * r + 1 * (r / 2) := by rw [he2]; gcongr
            _ ≤ 3 * r := by linarith
        calc ‖g (y + Complex.exp (θ * Complex.I) • w) - g y‖
            ≤ ‖g (y + Complex.exp (θ * Complex.I) • w)‖ + ‖g y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB _ hyw3) (hB _ hy3)
          _ = 2 * B := by ring
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [habs] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * B * (2 * Real.pi)) := by gcongr
        _ = 2 * B := by field_simp [Real.pi_ne_zero]
    have hscale : ‖fderiv ℂ g y w‖ = c * ‖fderiv ℂ g y v‖ := by
      rw [show fderiv ℂ g y w = (c : ℂ) • fderiv ℂ g y v from map_smul _ _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [hscale] at hnorm_fw
    have : ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := (le_div_iff₀' hc).mpr hnorm_fw
    calc ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := this
      _ = 4 * B / r * ‖v‖ := by dsimp [c]; field_simp [hr.ne', hvn.ne']; ring
  have hdiff_v : ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v hv
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let K : (Fin d → ℂ) → ℝ → F := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (g (x + Complex.exp (θ * Complex.I) • v) - g x)
    let K' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] F) := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x)
    have hmem_cb : ∀ x ∈ Metric.ball x₀ r, ∀ θ : ℝ,
        x + Complex.exp (θ * Complex.I) • v ∈ Metric.closedBall x₀ (2 * r) := by
      intro x hx θ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      calc ‖x + Complex.exp (θ * Complex.I) • v - x₀‖
          = ‖(x - x₀) + Complex.exp (θ * Complex.I) • v‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I) • v‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ r + 1 * (r / 2) := by rw [he]; linarith
        _ ≤ 2 * r := by linarith
    have hK_diff : ∀ θ : ℝ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (K · θ) (K' x θ) x := by
      intro θ x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      have hx_U : x ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hx_cb)
      have hxv_U : x + Complex.exp (θ * Complex.I) • v ∈ U :=
        h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      have hd1 : HasFDerivAt (fun y => g (y + Complex.exp (θ * Complex.I) • v))
          (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)) x := by
        have h1 : HasFDerivAt g (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v))
            (x + Complex.exp (θ * Complex.I) • v) :=
          (hg.differentiableAt (hU.mem_nhds hxv_U)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Fin d → ℂ => y + Complex.exp (θ * Complex.I) • v)
            (ContinuousLinearMap.id ℂ (Fin d → ℂ)) x :=
          (hasFDerivAt_id (𝕜 := ℂ) x).add_const (Complex.exp (θ * Complex.I) • v)
        simpa [Function.comp_def] using h1.comp x h2
      have hd2 : HasFDerivAt g (fderiv ℂ g x) x :=
        (hg.differentiableAt (hU.mem_nhds hx_U)).hasFDerivAt
      exact (hd1.sub hd2).const_smul (Complex.exp (-(θ * Complex.I)) * Complex.I)
    have hK_cont : ∀ x ∈ Metric.ball x₀ r, Continuous (K x) := by
      intro x hx
      have hc1 : Continuous (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) := by
        fun_prop
      have hc2 : Continuous (fun θ : ℝ => g (x + Complex.exp (θ * Complex.I) • v)) := by
        refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        exact h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      exact hc1.smul (hc2.sub continuous_const)
    have hK'_meas : AEStronglyMeasurable (K' x₀) μ := by
      have hpoint : ∀ w : Fin d → ℂ, StronglyMeasurable
          (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) := by
        intro w
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / r)
        let seq' : ℕ → ℝ → F := fun m θ =>
          (((m + N + 1 : ℕ) : ℂ)) •
            (g (x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w) -
             g (x₀ + Complex.exp (θ * Complex.I) • v))
        refine stronglyMeasurable_of_tendsto atTop (f := seq') (fun m => ?_)
          (tendsto_pi_nhds.mpr fun θ => ?_)
        · have hcont_m : Continuous (seq' m) := by
            dsimp [seq']
            refine Continuous.const_smul ?_ _
            refine Continuous.sub ?_ ?_
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              apply h3r
              rw [Metric.mem_closedBall, dist_eq_norm]
              have h1 : ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ ≤ 2 * r := by
                simpa [dist_eq_norm] using hmem_cb x₀ (Metric.mem_ball_self hr) θ
              have hstep : ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ ≤ r := by
                rw [norm_smul, norm_inv, Complex.norm_natCast]
                have hmN : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by positivity
                rw [inv_mul_le_iff₀ hmN]
                have hwr : ‖w‖ < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
                have hNle : (N : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + N + 1)
                nlinarith
              calc ‖x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w - x₀‖
                  = ‖(x₀ + Complex.exp (θ * Complex.I) • v - x₀) + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ := by
                      congr 1; abel
                _ ≤ ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ + ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ :=
                      norm_add_le _ _
                _ ≤ 2 * r + r := add_le_add h1 hstep
                _ = 3 * r := by ring
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              exact h3r (Metric.closedBall_subset_closedBall (by linarith)
                (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          exact hcont_m.stronglyMeasurable
        · have hyU : x₀ + Complex.exp (θ * Complex.I) • v ∈ U :=
            h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          have hd := (hg.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℂ => g (x₀ + Complex.exp (θ * Complex.I) • v + t • w))
              (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) 0 := by
            have h2 : HasDerivAt (fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add
                (x₀ + Complex.exp (θ * Complex.I) • v)
            have hd' : HasFDerivAt g (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v))
                ((fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) 0) := by
              simpa using hd
            exact hd'.comp_hasDerivAt 0 h2
          have ht0 : Tendsto (fun m : ℕ => ((((m + N + 1 : ℕ) : ℂ))⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            constructor
            · have hnat : Tendsto (fun m : ℕ => m + N + 1) atTop atTop := by
                simpa [add_assoc] using tendsto_add_atTop_nat (N + 1)
              have hreal : Tendsto (fun m : ℕ => (((m + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnat)
              have hcomp : Tendsto (fun m : ℕ => Complex.ofReal (((m + N + 1 : ℕ) : ℝ)⁻¹))
                  atTop (𝓝 (Complex.ofReal 0)) :=
                (Complex.continuous_ofReal.tendsto 0).comp hreal
              simpa [Complex.ofReal_inv] using hcomp
            · exact Eventually.of_forall fun m => by
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
                omega
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hline).comp ht0
          refine hlim.congr fun m => ?_
          simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv,
            zero_smul, add_zero, seq']
      have hclm_eq : (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) =
          fun θ : ℝ => ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
            (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) (Pi.single j (1 : ℂ))) := by
        ext θ w
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply]
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hsm1 : StronglyMeasurable (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) := by
        rw [hclm_eq]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        have hcont_sm : Continuous (fun y : F =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight y) :=
          (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).continuous
        exact hcont_sm.comp_stronglyMeasurable (hpoint (Pi.single j 1))
      have hsm_coeff : StronglyMeasurable (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) :=
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I).stronglyMeasurable
      exact (hsm_coeff.smul (hsm1.sub stronglyMeasurable_const)).aestronglyMeasurable
    have hK'_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball x₀ r, ‖K' x θ‖ ≤ 2 * ((4 * B) / r) := by
      refine Eventually.of_forall fun θ x hx => ?_
      dsimp [K']
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
      have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
        rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul]
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      calc ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x‖
          ≤ ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)‖ + ‖fderiv ℂ g x‖ := norm_sub_le _ _
        _ ≤ (4 * B) / r + (4 * B) / r :=
            add_le_add (hfderiv_bound _ (hmem_cb x hx θ)) (hfderiv_bound _ hx_cb)
        _ = 2 * ((4 * B) / r) := by ring
    have hIoc_fin : μ Set.univ < ⊤ := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
    have hderiv_int : HasFDerivAt (fun x => ∫ θ, K x θ ∂μ) (∫ θ, K' x₀ θ ∂μ) x₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx =>
          (hK_cont x hx).aestronglyMeasurable)
        ((hK_cont x₀ (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        hK'_meas hK'_bound (integrable_const _) (Eventually.of_forall hK_diff)
    have heq_nhds : (fun x => fderiv ℂ g x v) =ᶠ[𝓝 x₀]
        fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ, K x θ ∂μ := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      rw [hformula x hx_cb v hv, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (hderiv_int.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt.congr_of_eventuallyEq
      heq_nhds
  have hdiff_all_v : ∀ v : Fin d → ℂ, DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    have hwn : ‖(c : ℂ) • v‖ ≤ r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hvn.ne']
    have hdv := hdiff_v ((c : ℂ) • v) hwn
    have hfeq : (fun x => fderiv ℂ g x v) = fun x => ((c : ℂ)⁻¹) • fderiv ℂ g x ((c : ℂ) • v) := by
      ext x
      rw [map_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rw [hfeq]
    exact hdv.const_smul _
  have hclm_eq : fderiv ℂ g = fun x =>
      ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (fderiv ℂ g x (Pi.single j (1 : ℂ))) := by
    ext x w
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hdiff_at : DifferentiableAt ℂ (fderiv ℂ g) x₀ := by
    rw [hclm_eq]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).differentiableAt.comp x₀
      (hdiff_all_v (Pi.single j 1))
  exact hdiff_at.differentiableWithinAt

lemma differentiableOn_complex_contDiffOn_nat {d : ℕ} (r : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F},
      IsOpen U → DifferentiableOn ℂ g U → ContDiffOn ℂ r g U := by
  induction r with
  | zero =>
    intro F _ _ _ U g _ hg
    exact contDiffOn_zero.mpr hg.continuousOn
  | succ r ih =>
    intro F _ _ _ U g hU hg
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨hg, ?_, ?_⟩
    · simp
    · have hf : ContDiffOn ℂ r (fderiv ℂ g) U :=
        ih hU (differentiableOn_complex_fderiv hU hg)
      refine hf.congr fun x hx => ?_
      exact fderivWithin_of_isOpen hU hx
end JetHol
end

section
open MeasureTheory Module Set Topology Filter
open scoped NNReal ENNReal


theorem localNull {E A : Type} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace A] (s : Set E) (g : E → A) (μ : Measure A)
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, μ (g '' (U ∩ s)) = 0) : μ (g '' s) = 0 := by
  choose! U hU hn using h
  obtain ⟨t, ht, hs, hc⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_nhds_subcover U hU
  refine measure_mono_null (t := ⋃ x ∈ t, g '' (U x ∩ s)) ?_
    ((measure_biUnion_null_iff ht).mpr fun x hx => hn x (hs x hx))
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_iUnion₂.mpr ⟨i,hi,x,⟨hu,hx⟩,rfl⟩

theorem thinNull {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [Measure.IsAddHaarMeasure μ]
    (hd : finrank ℝ E < finrank ℝ A) {f : E → A} {s : Set E} {K : ℝ≥0}
    (hl : LipschitzOnWith K f s) : μ (f '' s) = 0 := by
  apply measure_zero_of_dimH_lt (d := (finrank ℝ A : ℝ≥0))
  · rw [NNReal.coe_natCast]
    exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
  refine lt_of_le_of_lt (hl.dimH_image_le.trans (dimH_mono (subset_univ _))) ?_
  rw [Real.dimH_univ_eq_finrank, ENNReal.coe_natCast]
  exact_mod_cast hd

theorem submLocal {V A B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : Set (V × A)) (f : V × A → B) (hd : Module.finrank ℂ V < Module.finrank ℂ B)
    (x : V × A) (hf : ∀ y ∈ s, f y = f x)
    (D : V × A →L[ℂ] B) (hD : HasStrictFDerivAt f D x) (hs : Function.Surjective D)
    (μ : Measure A) [Measure.IsAddHaarMeasure μ] :
    ∃ U ∈ 𝓝 x, μ (Prod.snd '' (U ∩ s)) = 0 := by
  let := NormedSpace.restrictScalars ℝ ℂ V
  let := NormedSpace.restrictScalars ℝ ℂ A
  have := FiniteDimensional.trans ℝ ℂ V
  have := FiniteDimensional.trans ℝ ℂ A
  have := FiniteDimensional.complete ℂ (V × A)
  have hr := LinearMap.range_eq_top.mpr (show Function.Surjective D.toLinearMap from hs)
  let T := hD.implicitToOpenPartialHomeomorph f D hr
  have ht : Tendsto (fun y => (T y).2) (𝓝 x) (𝓝 0) := by
    have h := (T.continuousAt (hD.mem_implicitToOpenPartialHomeomorph_source hr)).snd
    simpa only [T, HasStrictFDerivAt.implicitToOpenPartialHomeomorph_self] using h.tendsto
  obtain ⟨K,U,hu,hl⟩ := (hD.to_implicitFunction hr).exists_lipschitzOnWith
  let g := hD.implicitFunction f D hr (f x)
  have hm : ∀ᶠ y in 𝓝 x, y ∈ s → y.2 ∈ (Prod.snd ∘ g) '' U := by
    filter_upwards [ht hu,hD.eq_implicitFunction hr] with y hy he hys
    refine ⟨(T y).2,hy,?_⟩
    rw [hf y hys] at he
    exact congrArg Prod.snd he
  refine ⟨_, hm, measure_mono_null ?_ (thinNull μ ?_
    ((ContinuousLinearMap.snd ℂ V A).lipschitz.comp_lipschitzOnWith hl))⟩
  · rintro _ ⟨y,⟨hy,hy'⟩,rfl⟩
    exact hy hy'
  · have he := D.toLinearMap.finrank_range_add_finrank_ker
    rw [hr,finrank_top,Module.finrank_prod] at he
    rw [← Module.finrank_mul_finrank ℝ ℂ _, ← Module.finrank_mul_finrank ℝ ℂ A, Complex.finrank_real_complex]
    omega

theorem submNull {V A B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A] [MeasurableSpace A] [BorelSpace A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : Set (V × A)) (f : V × A → B) (hd : Module.finrank ℂ V < Module.finrank ℂ B)
    (hf : ∀ x ∈ s, f x = 0 ∧ ∃ D : V × A →L[ℂ] B, HasStrictFDerivAt f D x ∧ Function.Surjective D)
    (μ : Measure A) [Measure.IsAddHaarMeasure μ] : μ (Prod.snd '' s) = 0 := by
  let := NormedSpace.restrictScalars ℝ ℂ V
  let := NormedSpace.restrictScalars ℝ ℂ A
  have := FiniteDimensional.trans ℝ ℂ V
  have := FiniteDimensional.trans ℝ ℂ A
  have := FiniteDimensional.complete ℂ (V × A)
  apply localNull
  intro x hx
  obtain ⟨hz,D,hD,hs⟩ := hf x hx
  exact submLocal s f hd x (fun y hy => (hf y hy).1.trans hz.symm) D hD hs μ
end

section
open MeasureTheory Module Set Topology Filter

namespace JetNull
noncomputable section

-- The normalizations are affine and the remaining equations restrict
-- to a surjective linear map on an affine slice of their common fibre.
theorem alongSlice {X B C R : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup R] [NormedSpace ℂ R] [FiniteDimensional ℂ R]
    (x : X) (g : X →L[ℂ] B) (h : X → C) (b : B) (hg : Function.Surjective g)
    (hh : ContDiffAt ℂ 1 h x)
    (s : R → X) (r : R) (he : s r = x) (hd : DifferentiableAt ℂ s r)
    (h₀ : ∀ y, g (s y) = b)
    (ha : ∀ u v, h (s (u+v)) = h (s u) + h (s v))
    (hm : ∀ (c : ℂ) u, h (s (c • u)) = c • h (s u))
    (hs : ∀ z, ∃ y, h (s y) = z) :
    ∃ D : X →L[ℂ] B × C,
      HasStrictFDerivAt (fun z => (g z - b, h z)) D x ∧ Function.Surjective D := by
  subst x
  let T := LinearMap.toContinuousLinearMap
    (show R →ₗ[ℂ] C from { toFun := fun y => h (s y), map_add' := ha, map_smul' := hm })
  have ht := hh.hasStrictFDerivAt (by decide)
  have h₁ := (ht.hasFDerivAt.comp r hd.hasFDerivAt).unique T.hasFDerivAt
  have h₂ := ((g.hasFDerivAt.comp r hd.hasFDerivAt).congr_of_eventuallyEq
    (show (fun _ => b) =ᶠ[𝓝 r] g ∘ s from Eventually.of_forall fun y => (h₀ y).symm)).unique
      (hasFDerivAt_const b r)
  refine ⟨_,(g.hasStrictFDerivAt.sub_const b).prodMk ht,?_⟩
  rintro ⟨y,z⟩
  obtain ⟨w,rfl⟩ := hg y
  obtain ⟨u,hu⟩ := hs (z - fderiv ℂ h (s r) w)
  refine ⟨w + fderiv ℂ s r u, Prod.ext ?_ ?_⟩
  · change g (w + fderiv ℂ s r u) = g w
    rw [map_add, show g (fderiv ℂ s r u) = 0 from DFunLike.congr_fun h₂ u, add_zero]
  · change fderiv ℂ h (s r) (w + fderiv ℂ s r u) = z
    rw [map_add, show fderiv ℂ h (s r) (fderiv ℂ s r u) = h (s u)
      from DFunLike.congr_fun h₁ u, hu, add_sub_cancel]

abbrev N (n : ℕ) := Fin n → ℂ

variable {V P E C : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup C] [NormedSpace ℂ C]

def First (f : V → P →L[ℂ] E →L[ℂ] C) (x : V) : Prop :=
  ∀ (A : E →L[ℂ] C) (B : V →L[ℂ] E →L[ℂ] C),
    ∃ p, f x p = A ∧ ∀ u, fderiv ℂ f x u p = B u

def inc (f : V → P →L[ℂ] E →L[ℂ] C) (u : V) (p : P) (v : E) : V →L[ℂ] C :=
  ((fderiv ℂ f u).flip p).flip v

theorem inc_c2 {f : V → P →L[ℂ] E →L[ℂ] C} {u : V} (h : ContDiffAt ℂ 2 f u)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    {a : X → V} {b : X → P} {c : X → E} (ha : ContDiffAt ℂ 1 a x)
    (hb : ContDiffAt ℂ 1 b x) (hc : ContDiffAt ℂ 1 c x) (he : a x = u) :
    ContDiffAt ℂ 1 (fun z => inc f (a z) (b z) (c z)) x := by
  subst u
  let ev := ContinuousLinearMap.apply ℂ (E →L[ℂ] C) (E:=P)
  let ew := ContinuousLinearMap.apply ℂ C (E:=E)
  exact (ew.contDiff.contDiffAt.comp x hc).clm_comp
    ((ev.contDiff.contDiffAt.comp x hb).clm_comp
      ((h.fderiv_right (m:=1) (by decide)).comp x ha))

theorem cert_surj {f : V → P →L[ℂ] E →L[ℂ] C} {u : V} (jet : First f u)
    (a : E →L[ℂ] ℂ) (v : E) (ha : a v = 1)
    (b : C →L[ℂ] ℂ) (w : C) (hb : b w = 1)
    (z : C × (E →L[ℂ] ℂ) × (V →L[ℂ] ℂ)) :
    ∃ r : ℂ × P, (f u r.2 v, b.comp (f u r.2) + r.1 • a, b.comp (inc f u r.2 v)) = z := by
  obtain ⟨x,y,h⟩ := z
  let c := y v - b x
  let q := y - (y v) • a
  let A := a.smulRight x + q.smulRight w
  let B := h.smulRight (a.smulRight w)
  obtain ⟨p,hp,hp'⟩ := jet A B
  refine ⟨(c,p),Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change f u p v = x
    simp [hp,A,q,ha]
  · ext e
    change b (f u p e) + c * a e = y e
    simp [hp,A,q,hb,c]
    ring
  · ext e
    change b (fderiv ℂ f u e p v) = h e
    simp [hp',B,ha,hb]
end
end JetNull
open MeasureTheory Module Set Topology Filter
namespace JetNull
noncomputable section
variable {V P E C : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
    [MeasurableSpace P] [BorelSpace P]

lemma dual_size (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y] :
    finrank ℂ (Y →L[ℂ] ℂ) = finrank ℂ Y := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Y) (F' := ℂ)).finrank_eq,
    finrank_linearMap_self]

theorem noCriticalFixed (U : Set V) (f : V → P →L[ℂ] E →L[ℂ] C)
    (hf : ∀ u ∈ U, ContDiffAt ℂ 2 f u) (hj : ∀ u ∈ U, First f u)
    (a : E →L[ℂ] ℂ) (w : C) (μ : Measure P) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ p ∂μ, ∀ u ∈ U, ∀ v, a v = 1 → f u p v = 0 →
      ∀ b : C →L[ℂ] ℂ, b w = 1 → b.comp (f u p) = 0 → b.comp (inc f u p v) ≠ 0 := by
  let s : Set ((V × E × (C →L[ℂ] ℂ) × ℂ) × P) := {z | z.1.1 ∈ U ∧ a z.1.2.1 = 1 ∧ z.1.2.2.1 w = 1 ∧ z.1.2.2.2 = 0 ∧
    f z.1.1 z.2 z.1.2.1 = 0 ∧ z.1.2.2.1.comp (f z.1.1 z.2) = 0 ∧
    z.1.2.2.1.comp (inc f z.1.1 z.2 z.1.2.1) = 0}
  let g : ((V × E × (C →L[ℂ] ℂ) × ℂ) × P) →L[ℂ] ℂ × ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun z => (a z.1.2.1, z.1.2.2.1 w)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let h := fun z : ((V × E × (C →L[ℂ] ℂ) × ℂ) × P) =>
    (f z.1.1 z.2 z.1.2.1, z.1.2.2.1.comp (f z.1.1 z.2) + z.1.2.2.2 • a,
      z.1.2.2.1.comp (inc f z.1.1 z.2 z.1.2.1))
  rw [ae_iff]
  refine measure_mono_null (t := Prod.snd '' s) ?_
    (submNull s (fun z => (g z - (1,1), h z)) ?_ ?_ μ)
  · intro p hp
    change ¬ ∀ u ∈ U, ∀ v, a v = 1 → f u p v = 0 →
      ∀ b : C →L[ℂ] ℂ, b w = 1 → b.comp (f u p) = 0 → b.comp (inc f u p v) ≠ 0 at hp
    push Not at hp
    obtain ⟨u,hu,v,hv,hv',b,hb,hb',hc⟩ := hp
    exact ⟨((u,v,b,0),p), ⟨hu,hv,hb,rfl,hv',hb',hc⟩, rfl⟩
  · simp only [finrank_prod,dual_size,finrank_self]
    omega
  rintro ⟨⟨u,v,b,c⟩,p⟩ ⟨hu,hv,hb,hc,hv',hb',hc'⟩
  change c = 0 at hc
  subst c
  change a v = 1 at hv
  change b w = 1 at hb
  change f u p v = 0 at hv'
  change b.comp (f u p) = 0 at hb'
  change b.comp (inc f u p v) = 0 at hc'
  let x : ((V × E × (C →L[ℂ] ℂ) × ℂ) × P) := ((u,v,b,0),p)
  refine ⟨?_, alongSlice x g h (1,1) ?_ ?_
    (fun r : ℂ × P => ((u,v,b,r.1),r.2)) (0,p) rfl ?_ ?_ ?_ ?_ ?_⟩
  · change ((a v,b w) - ((1,1) : ℂ × ℂ), h x) = 0
    simp [x,h,hv,hb,hv',hb',hc', zero_smul ℂ a]
  · rintro ⟨r,t⟩
    refine ⟨((u,r • v,t • b,0),p), ?_⟩
    change (a (r • v), (t • b) w) = _
    simp [hv,hb]
  · have h1 : ContDiffAt ℂ 1 (fun z : ((V × E × (C →L[ℂ] ℂ) × ℂ) × P) => f z.1.1 z.2) x :=
      (((hf u hu).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp
        (f := fun z : ((V × E × (C →L[ℂ] ℂ) × ℂ) × P) => z.1.1) x contDiffAt_fst.fst).clm_apply contDiffAt_snd
    have h2 : ContDiffAt ℂ 1 (fun z : ((V × E × (C →L[ℂ] ℂ) × ℂ) × P) => z.1.2.2.1) x := by fun_prop
    have h3 : ContDiffAt ℂ 1 (fun z : ((V × E × (C →L[ℂ] ℂ) × ℂ) × P) => z.1.2.1) x := by fun_prop
    exact (h1.clm_apply h3).prodMk (((h2.clm_comp h1).add
      ((show ContDiffAt ℂ 1 (fun z : ((V × E × (C →L[ℂ] ℂ) × ℂ) × P) => z.1.2.2.2) x by fun_prop).smul contDiffAt_const)).prodMk
        (h2.clm_comp (inc_c2 (hf u hu) contDiffAt_fst.fst contDiffAt_snd h3 rfl)))
  · fun_prop
  · intro y
    exact Prod.ext hv hb
  · intro i j
    simp only [h, Prod.fst_add, Prod.snd_add, map_add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · ext; simp; ring
    · ext; simp [inc]
  · intro c r
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [h]
    · ext; simp [h,mul_assoc]
    · ext; simp [h,inc]
  · exact cert_surj (hj u hu) a v hv b w hb
end
end JetNull
open MeasureTheory Module Set Topology Filter
namespace JetNull
noncomputable section
variable {V P E C : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup C] [NormedSpace ℂ C] [FiniteDimensional ℂ C]
    [MeasurableSpace P] [BorelSpace P]

theorem simpleFixed (U : Set V) (f : V → P →L[ℂ] E →L[ℂ] C)
    (hf : ∀ u ∈ U, ContDiffAt ℂ 2 f u) (hj : ∀ u ∈ U, First f u)
    (hd : finrank ℂ V + 2 * finrank ℂ E ≤ 2 * finrank ℂ C)
    (a : E →L[ℂ] ℂ) (μ : Measure P) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ p ∂μ, ∀ u ∈ U, ∀ v, a v = 1 → f u p v = 0 →
      ∀ w : E, a w = 0 → f u p w = 0 → ∀ b : E →L[ℂ] ℂ, b w ≠ 1 := by
  let s : Set ((V × E × E) × P) := {z | z.1.1 ∈ U ∧ a z.1.2.1 = 1 ∧ a z.1.2.2 = 0 ∧
    f z.1.1 z.2 z.1.2.1 = 0 ∧ f z.1.1 z.2 z.1.2.2 = 0 ∧ ∃ b : E →L[ℂ] ℂ, b z.1.2.2 = 1}
  let g : ((V × E × E) × P) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun z => a z.1.2.1
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let h := fun z : ((V × E × E) × P) => (f z.1.1 z.2 z.1.2.1, f z.1.1 z.2 z.1.2.2)
  rw [ae_iff]
  refine measure_mono_null (t := Prod.snd '' s) ?_
    (submNull s (fun z => (g z - 1, h z)) ?_ ?_ μ)
  · intro p hp
    change ¬ ∀ u ∈ U, ∀ v, a v = 1 → f u p v = 0 →
      ∀ w : E, a w = 0 → f u p w = 0 → ∀ b : E →L[ℂ] ℂ, b w ≠ 1 at hp
    push Not at hp
    obtain ⟨u,hu,v,hv,hv',w,hw,hw',b,hb⟩ := hp
    exact ⟨((u,v,w),p), ⟨hu,hv,hw,hv',hw',b,hb⟩, rfl⟩
  · simp only [finrank_prod,finrank_self]
    omega
  rintro ⟨⟨u,v,w⟩,p⟩ ⟨hu,hv,hw,hv',hw',b,hb⟩
  change a v = 1 at hv
  change a w = 0 at hw
  change b w = 1 at hb
  change f u p v = 0 at hv'
  change f u p w = 0 at hw'
  let x : ((V × E × E) × P) := ((u,v,w),p)
  refine ⟨?_, alongSlice x g h 1 ?_ ?_
    (fun r : P => ((u,v,w),r)) p rfl ?_ ?_ ?_ ?_ ?_⟩
  · change (a v - 1, h x) = 0
    simp [x,h,hv,hv',hw']
  · intro r
    refine ⟨((u,r • v,w),p), ?_⟩
    change a (r • v) = r
    simp [hv]
  · have h1 : ContDiffAt ℂ 1 (fun z : ((V × E × E) × P) => f z.1.1 z.2) x :=
      (((hf u hu).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp
        (f := fun z : ((V × E × E) × P) => z.1.1) x contDiffAt_fst.fst).clm_apply contDiffAt_snd
    exact (h1.clm_apply contDiffAt_fst.snd.fst).prodMk
      (h1.clm_apply contDiffAt_fst.snd.snd)
  · fun_prop
  · exact fun _ => hv
  · intros; simp [h]
  · intros; simp [h]
  · rintro ⟨j,l⟩
    obtain ⟨r,hr,_⟩ := hj u hu (a.smulRight j + (b - (b v) • a).smulRight l) 0
    exact ⟨r, by simp [h,hr,hv,hw,hb]⟩
end
end JetNull
open MeasureTheory Module Set Topology Filter
namespace JetNull
noncomputable section
variable {V Z Q E C P : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup C] [NormedSpace ℂ C]

def lifted (j : P →L[ℂ] Z →L[ℂ] E →L[ℂ] Q) (B : V → Q →L[ℂ] C) (g : V → Z) (u : V) :
    P →L[ℂ] E →L[ℂ] C :=
  (ContinuousLinearMap.compL ℂ E Q C (B u)).comp (j.flip (g u))

variable [FiniteDimensional ℂ P]

theorem lifted_c2 (j : P →L[ℂ] Z →L[ℂ] E →L[ℂ] Q) {B : V → Q →L[ℂ] C} {g : V → Z} {u : V}
    (hb : ContDiffAt ℂ 2 B u) (hg : ContDiffAt ℂ 2 g u) :
    ContDiffAt ℂ 2 (lifted j B g) u := by
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp ((hg.eventually (by decide)).and (hb.eventually (by decide)))
  refine ContDiffOn.contDiffAt ?_ (ho.mem_nhds hu)
  apply contDiffOn_clm_apply.mpr
  intro p y hy
  exact ((hU hy).2.clm_comp ((j p).contDiff.contDiffAt.comp y (hU hy).1)).contDiffWithinAt

theorem lifted_fderiv (j : P →L[ℂ] Z →L[ℂ] E →L[ℂ] Q) {B : V → Q →L[ℂ] C} {g : V → Z} {u : V}
    (hb : ContDiffAt ℂ 2 B u) (hg : ContDiffAt ℂ 2 g u)
    (T : P) (w : V) :
    fderiv ℂ (lifted j B g) u w T = (fderiv ℂ B u w).comp (j T (g u)) +
      (B u).comp (j T (fderiv ℂ g u w)) := by
  have hA := ((lifted_c2 j hb hg).differentiableAt (by decide)).hasFDerivAt.clm_apply
      (hasFDerivAt_const T u (𝕜 := ℂ))
  have hB := (hb.differentiableAt (by decide)).hasFDerivAt.clm_comp
    ((j T).hasFDerivAt.comp u (hg.differentiableAt (by decide)).hasFDerivAt)
  have he := DFunLike.congr_fun (hA.unique hB) w
  simpa [add_comm] using he

variable [FiniteDimensional ℂ Z] [FiniteDimensional ℂ C]

theorem lifted_jet (j : P →L[ℂ] Z →L[ℂ] E →L[ℂ] Q) (hJ : Function.Surjective j)
    {B : V → Q →L[ℂ] C} {g : V → Z} {u : V}
    (hb : ContDiffAt ℂ 2 B u) (hg : ContDiffAt ℂ 2 g u)
    (hs : Function.Surjective (B u))
    (hi : Function.Injective (fun a : ℂ × V => a.1 • g u + fderiv ℂ g u a.2)) :
    First (lifted j B g) u := by
  let J := (ContinuousLinearMap.toSpanSingleton ℂ (g u)).coprod (fderiv ℂ g u)
  obtain ⟨L₀,hL₀⟩ := J.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨R₀,hR₀⟩ := (B u).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let L := LinearMap.toContinuousLinearMap L₀
  let R := LinearMap.toContinuousLinearMap R₀
  have hL : ∀ t v, L (t • g u + fderiv ℂ g u v) = (t,v) :=
    fun t v => DFunLike.congr_fun hL₀ (t,v)
  have hL₁ : L (g u) = (1,0) := by simpa using hL 1 0
  have hL₂ : ∀ v, L (fderiv ℂ g u v) = (0,v) := fun v => by simpa using hL 0 v
  have hR : ∀ v, B u (R v) = v := fun v => DFunLike.congr_fun hR₀ v
  intro A D
  let A' := R.comp A
  let D' := (ContinuousLinearMap.compL ℂ E C Q R).comp
    (D - ((ContinuousLinearMap.compL ℂ E Q C).flip A').comp (fderiv ℂ B u))
  let T := ((ContinuousLinearMap.toSpanSingleton ℂ A').coprod D').comp L
  have hT₁ : T (g u) = A' := by
    change (L (g u)).1 • A' + D' (L (g u)).2 = A'
    simp [hL₁]
  have hT₂ (v : V) : T (fderiv ℂ g u v) = D' v := by
    change (L (fderiv ℂ g u v)).1 • A' + D' (L (fderiv ℂ g u v)).2 = D' v
    simp [hL₂]
  obtain ⟨p,hp⟩ := hJ T
  refine ⟨p,?_,?_⟩
  · ext y
    change B u (j p (g u) y) = A y
    rw [hp,hT₁]; exact hR _
  · intro v
    rw [lifted_fderiv j hb hg, hp, hT₁, hT₂]
    ext y
    change fderiv ℂ B u v (A' y) + B u (R (D v y - fderiv ℂ B u v (A' y))) = D v y
    rw [hR, add_sub_cancel]
end
end JetNull
open MeasureTheory Module Set Topology Filter
namespace JetNull
noncomputable section

private theorem pointExists {t : ℕ} {v : N t} (hv : v ≠ 0) :
    ∃ i, v i ≠ 0 := by
  by_contra! h
  exact hv (funext h)

private theorem unrank {t : ℕ} {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C]
    (A : N t →L[ℂ] C) (v : N t) (i : Fin t) (hi : v i ≠ 0) (hv : A v = 0)
    (h : ∀ w : N t, w i = 0 → A w = 0 → ∀ b : N t →L[ℂ] ℂ, b w ≠ 1) :
    ∀ w, A w = 0 → ∃ c : ℂ, w = c • v := by
  intro w hw
  let c := w i / v i
  let z := w - c • v
  have hz : z i = 0 := by simp [z,c,div_mul_cancel₀ _ hi]
  have hA : A z = 0 := by simp [z,hv,hw]
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra hn
  obtain ⟨j,hj⟩ := pointExists hn
  let b : N t →L[ℂ] ℂ := (z j)⁻¹ • ContinuousLinearMap.proj j
  exact h z hz hA b (inv_mul_cancel₀ hj)

private theorem surjPair {t r : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : N t →L[ℂ] N r) (D : V →L[ℂ] N r)
    (h : ∀ j, ∀ b : N r →L[ℂ] ℂ, b (Pi.basisFun ℂ (Fin r) j) = 1 →
      b.comp A = 0 → b.comp D ≠ 0) :
    Function.Surjective (fun w : N t × V => A w.1 + D w.2) := by
  let F := A.coprod D
  change Function.Surjective F.toLinearMap
  rw [← LinearMap.range_eq_top]
  by_contra ne
  obtain ⟨l,hl,hk⟩ := (LinearMap.range F.toLinearMap).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ne)
  have hx : ∃ j, l (Pi.basisFun ℂ (Fin r) j) ≠ 0 := by
    by_contra! hn
    exact hl ((Pi.basisFun ℂ (Fin r)).ext hn)
  obtain ⟨j,hj⟩ := hx
  let b := (l (Pi.basisFun ℂ (Fin r) j))⁻¹ • l.toContinuousLinearMap
  have zero : ∀ w, b (F w) = 0 := by
    intro w
    have hy : l (F w) = 0 := hk ⟨w,rfl⟩
    simp [b,hy]
  apply h j b (inv_mul_cancel₀ hj)
  · ext v
    simpa [F] using zero (v,0)
  · ext v
    simpa [F] using zero (0,v)

variable {V P : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [MeasurableSpace P] [BorelSpace P]

theorem first_transverse {t r : ℕ} (U : Set V) (f : V → P →L[ℂ] N t →L[ℂ] N r)
    (hf : ∀ u ∈ U, ContDiffAt ℂ 2 f u) (hj : ∀ u ∈ U, First f u)
    (hd : finrank ℂ V + 2*t ≤ 2*r)
    (μ : Measure P) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ p ∂μ, ∀ u ∈ U, ∀ v, v ≠ 0 → f u p v = 0 →
      (∀ w, f u p w = 0 → ∃ c : ℂ, w = c • v) ∧
      Function.Surjective (fun w : N t × V => f u p w.1 + inc f u p v w.2) := by
  have h₁ := ae_all_iff.mpr (fun i : Fin t =>
    simpleFixed U f hf hj (by simpa [N] using hd) (ContinuousLinearMap.proj i) μ)
  have h₂ := ae_all_iff.mpr (fun i : Fin t => ae_all_iff.mpr (fun j : Fin r =>
    noCriticalFixed U f hf hj (ContinuousLinearMap.proj i) (Pi.basisFun ℂ (Fin r) j) μ))
  filter_upwards [h₁,h₂] with p hp hp'
  intro u hu v hn hv
  obtain ⟨i,hi⟩ := pointExists hn
  let v' := (v i)⁻¹ • v
  have hi' : v' i = 1 := inv_mul_cancel₀ hi
  have hv' : f u p v' = 0 := by simp [v',hv]
  refine ⟨unrank _ v i hi hv (hp i u hu v' hi' hv'), surjPair _ _ ?_⟩
  intro j b hb he hf'
  apply hp' i j u hu v' hi' hv' b hb he
  ext z
  have hzero : b (fderiv ℂ f u z p v) = 0 := DFunLike.congr_fun hf' z
  change b (fderiv ℂ f u z p ((v i)⁻¹ • v)) = 0
  rw [map_smul,map_smul,hzero,smul_zero]
end
end JetNull
open MeasureTheory Module Set Topology Filter
namespace JetNull
noncomputable section

theorem lifted_generic {t r n d q : ℕ} {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [MeasurableSpace P] [BorelSpace P]
    (j : P →L[ℂ] N n →L[ℂ] N t →L[ℂ] N q) (hJ : Function.Surjective j) (U : Set (N d))
    (B : N d → N q →L[ℂ] N r) (g : N d → N n)
    (hb : ∀ u ∈ U, ContDiffAt ℂ 2 B u) (hg : ∀ u ∈ U, ContDiffAt ℂ 2 g u)
    (hs : ∀ u ∈ U, Function.Surjective (B u))
    (hi : ∀ u ∈ U, Function.Injective (fun a : ℂ × N d => a.1 • g u + fderiv ℂ g u a.2))
    (hd : d + 2*t ≤ 2*r)
    (μ : Measure P) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ T ∂μ, ∀ u ∈ U, ∀ v, v ≠ 0 → B u (j T (g u) v) = 0 →
      (∀ w, B u (j T (g u) w) = 0 → ∃ c : ℂ, w = c • v) ∧
      Function.Surjective (fun w : N t × N d =>
        B u (j T (g u) w.1) + fderiv ℂ (fun y => B y (j T (g y) v)) u w.2) := by
  let f := lifted j B g
  have hf : ∀ u ∈ U, ContDiffAt ℂ 2 f u :=
    fun u hu => lifted_c2 j (hb u hu) (hg u hu)
  have hj : ∀ u ∈ U, First (P:=P) (E:=N t) (C:=N r) f u :=
    fun u hu => lifted_jet j hJ (hb u hu) (hg u hu) (hs u hu) (hi u hu)
  filter_upwards [first_transverse (P:=P)
    (t:=t) (r:=r) U f hf hj (by simpa [N] using hd) μ] with T hT
  intro u hu v hv he
  obtain ⟨hm,hd'⟩ := hT u hu v hv he
  refine ⟨hm, ?_⟩
  have h₁ := ((hf u hu).differentiableAt (by decide)).hasFDerivAt.clm_apply
    (hasFDerivAt_const T u (𝕜 := ℂ))
  have h₂ := h₁.clm_apply (hasFDerivAt_const v u (𝕜 := ℂ))
  have eq : fderiv ℂ (fun y => B y (j T (g y) v)) u = inc f u T v := by
    change fderiv ℂ (fun y => f y T v) u = _
    rw [h₂.fderiv]
    ext
    simp [inc]
  rw [eq]
  exact hd'

set_option maxHeartbeats 1000000 in
theorem lifted_transverse {t r n d q : ℕ} (U : Set (N d))
    (B : N d → N q →L[ℂ] N r) (g : N d → N n)
    (hb : ∀ u ∈ U, ContDiffAt ℂ 2 B u) (hg : ∀ u ∈ U, ContDiffAt ℂ 2 g u)
    (hs : ∀ u ∈ U, Function.Surjective (B u))
    (hi : ∀ u ∈ U, Function.Injective (fun a : ℂ × N d => a.1 • g u + fderiv ℂ g u a.2))
    (hd : d + 2*t ≤ 2*r)
    (μ : Measure (N n →L[ℂ] N t →L[ℂ] N q)) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ T ∂μ, ∀ u ∈ U, ∀ v, v ≠ 0 → B u (T (g u) v) = 0 →
      (∀ w, B u (T (g u) w) = 0 → ∃ c : ℂ, w = c • v) ∧
      Function.Surjective (fun w : N t × N d =>
        B u (T (g u) w.1) + fderiv ℂ (fun y => B y (T (g y) v)) u w.2) := by
  exact lifted_generic (n:=n) (t:=t) (q:=q) (r:=r) (d:=d)
    (P:=N n →L[ℂ] N t →L[ℂ] N q) (ContinuousLinearMap.id ℂ _) (fun y => ⟨y,rfl⟩)
    U B g hb hg hs hi hd μ
end
end JetNull
end

section
open Module Set Filter Topology

namespace Schur
variable {t c : ℕ} {V E W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma innerInv (M : E →L[ℂ] W) : ∃ K : W →L[ℂ] E, ∀ z, M (K (M z)) = M z := by
  let S := M.toLinearMap.range
  obtain ⟨P,hP⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨R,hR⟩ := M.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr M.toLinearMap.surjective_rangeRestrict)
  refine ⟨(R.comp P).toContinuousLinearMap,fun z => ?_⟩
  have p (x : S) : P x.val = x := DFunLike.congr_fun hP x
  have r (x : S) : M (R x) = x.val := congrArg Subtype.val (DFunLike.congr_fun hR x)
  change M (R (P (M.toLinearMap.rangeRestrict z).val)) = _
  rw [p,r]
  rfl

lemma quotientMap (M : E →L[ℂ] W) (v : E) (hv : v ≠ 0) (hm : M v = 0)
    (hk : ∀ z, M z = 0 → ∃ a : ℂ, z = a • v)
    (he : finrank ℂ E = t+1) (hw : finrank ℂ W = t+c) :
    ∃ Q : W →L[ℂ] (Fin c → ℂ), (∀ y, Q y = 0 ↔ ∃ w, M w = y) ∧ Function.Surjective Q := by
  have k : M.toLinearMap.ker = Submodule.span ℂ {v} := by
    ext z
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    exact ⟨fun h => (hk z h).imp fun _ e => e.symm, by
      rintro ⟨a,rfl⟩
      change M (a • v) = 0
      rw [map_smul,hm,smul_zero]⟩
  let S := M.toLinearMap.range
  have hs : finrank ℂ S = t := by
    have h := M.toLinearMap.finrank_range_add_finrank_ker
    rw [k,finrank_span_singleton hv,he] at h
    exact Nat.add_right_cancel h
  let D : (W ⧸ S) ≃ₗ[ℂ] (Fin c → ℂ) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Submodule.finrank_quotient,hw,hs,finrank_fin_fun]; omega)
  refine ⟨(D.toLinearMap.comp S.mkQ).toContinuousLinearMap,fun y => ?_,
    D.surjective.comp S.mkQ_surjective⟩
  change D (S.mkQ y) = 0 ↔ y ∈ S
  rw [map_eq_zero_iff D D.injective]
  exact Submodule.Quotient.mk_eq_zero S

lemma localCut (M : V → E →L[ℂ] W) (x : V) (hd : ContDiffAt ℂ 1 M x)
    (v : E) (hv : v ≠ 0) (hm : M x v = 0)
    (hk : ∀ z, M x z = 0 → ∃ a : ℂ, z = a • v)
    (ht : ∀ y, ∃ w u, M x w + fderiv ℂ (fun y => M y v) x u = y)
    (he : finrank ℂ E = t+1) (hw : finrank ℂ W = t+c) :
    ∃ g : V → (Fin c → ℂ), ContDiffAt ℂ 1 g x ∧ Function.Surjective (fderiv ℂ g x) ∧
      ∀ᶠ y in 𝓝 x, g y = 0 ↔ ∃ z, z ≠ 0 ∧ M y z = 0 := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨K,hK⟩ := innerInv (M x)
  obtain ⟨Q,hQ,hs⟩ := quotientMap (M x) v hv hm hk he hw
  have q (z) : Q (M x z) = 0 := (hQ _).mpr ⟨z,rfl⟩
  let A := fun y => ContinuousLinearMap.id ℂ E + K.comp (M y - M x)
  have ax : A x = ContinuousLinearMap.id ℂ E := by simp [A]
  have ha : ContDiffAt ℂ 1 A x := contDiffAt_const.add (contDiffAt_const.clm_comp (hd.sub contDiffAt_const))
  have hi : (A x).IsInvertible := by rw [ax]; exact ⟨ContinuousLinearEquiv.refl ℂ E,rfl⟩
  let z := fun y => (A y).inverse v
  have dz : ContDiffAt ℂ 1 z x :=
    (hi.contDiffAt_map_inverse.comp x ha).clm_apply contDiffAt_const
  have zx : z x = v := by simp [z,ax]
  have dn : ∀ᶠ y in 𝓝 x, z y ≠ 0 := dz.continuousAt.eventually_ne (zx ▸ hv)
  refine ⟨fun y => Q (M y (z y)),Q.contDiff.contDiffAt.comp x (hd.clm_apply dz), ?_, ?_⟩
  · have d := (hd.differentiableAt one_ne_zero).hasFDerivAt
    have e := (dz.differentiableAt one_ne_zero).hasFDerivAt
    intro a
    obtain ⟨b,rfl⟩ := hs a
    obtain ⟨w,u,rfl⟩ := ht b
    refine ⟨u,?_⟩
    erw [(Q.hasFDerivAt.comp x (d.clm_apply e)).fderiv,
      (d.clm_apply (hasFDerivAt_const v x)).fderiv]
    simp [ContinuousLinearMap.comp_apply,zx,map_add,q]
  filter_upwards [dn] with y hy
  have iy : (A y).IsInvertible := by
    by_contra h
    apply hy
    simp [z,ContinuousLinearMap.inverse_of_not_isInvertible h]
  have eq (w) : M x (A y w) = M x (K (M y w)) := by
    simp [A,map_sub,map_add,hK]
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (hQ _).mp h
    refine ⟨z y,hy,?_⟩
    have e := eq (z y)
    rw [show A y (z y) = v from iy.self_apply_inverse _,hm,← hw,hK] at e
    exact hw.symm.trans e.symm
  · rintro ⟨w,hw,hwy⟩
    obtain ⟨a,ea⟩ := hk (A y w) (by rw [eq,hwy,map_zero,map_zero])
    have aw : w = a • z y := by
      rw [← iy.inverse_apply_self w,ea,map_smul]
    have na : a ≠ 0 := by intro h; exact hw (by rw [aw,h,zero_smul])
    rw [aw,map_smul] at hwy
    rw [(smul_eq_zero.mp hwy).resolve_left na,map_zero]
end Schur
end

section
open Module Set Topology Filter

namespace Schur
variable {q p r d : ℕ}
abbrev N (n : ℕ) := Fin n → ℂ

lemma projection (A : N q →L[ℂ] N p) (h : finrank ℂ A.toLinearMap.range = r) :
    ∃ P : N p →L[ℂ] N r, Function.Surjective (P.comp A) := by
  let S := A.toLinearMap.range
  let B : S ≃ₗ[ℂ] N r := LinearEquiv.ofFinrankEq _ _ (h.trans (finrank_fin_fun ℂ).symm)
  obtain ⟨L,hL⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨(B.toLinearMap.comp L).toContinuousLinearMap,fun y => ?_⟩
  obtain ⟨v,hv⟩ := (B.symm y).property
  refine ⟨v,?_⟩
  change B (L (A.toLinearMap v)) = _
  have hl (x : S) : L x.val = x := DFunLike.congr_fun hL x
  rw [hv,hl,B.apply_symm_apply]

lemma faithful (A : N q →L[ℂ] N p) (h : finrank ℂ A.toLinearMap.range = r)
    (P : N p →L[ℂ] N r) (hs : Function.Surjective (P.comp A)) (v : N q) :
    P (A v) = 0 ↔ A v = 0 := by
  let S := A.toLinearMap.range
  let J := P.toLinearMap.comp S.subtype
  have hj : Function.Surjective J := by
    intro y
    obtain ⟨w,hw⟩ := hs y
    exact ⟨⟨A w,w,rfl⟩,hw⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h.trans (finrank_fin_fun ℂ).symm) (f := J)).mpr hj
  refine ⟨fun he => ?_,fun he => by rw [he,map_zero]⟩
  exact congrArg Subtype.val (hi (show J ⟨A v,v,rfl⟩ = J 0 by rw [map_zero]; exact he))

lemma openSurj (A : N d → N q →L[ℂ] N r) {u : N d} (h : ContDiffAt ℂ 1 A u)
    (s : Function.Surjective (A u)) : ∀ᶠ x in 𝓝 u, Function.Surjective (A x) := by
  by_cases hr : r = 0
  · subst r
    exact Eventually.of_forall fun x y => ⟨0,Subsingleton.elim _ _⟩
  obtain ⟨R,hR⟩ := (A u).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr s)
  let B := fun x => (A x).comp R.toContinuousLinearMap
  have bu : B u = ContinuousLinearMap.id ℂ (N r) := by
    apply ContinuousLinearMap.ext; intro v
    exact DFunLike.congr_fun hR v
  have hi : (B u).IsInvertible := by rw [bu]; exact ⟨ContinuousLinearEquiv.refl ℂ _,rfl⟩
  have hb : ContDiffAt ℂ 1 B u := h.clm_comp contDiffAt_const
  have hc : ContDiffAt ℂ 1 (fun x => (B x).inverse) u := hi.contDiffAt_map_inverse.comp u hb
  have hn : (B u).inverse ≠ 0 := by
    have : NeZero r := ⟨hr⟩
    rw [bu,ContinuousLinearMap.inverse_id]
    obtain ⟨v,hv⟩ := exists_ne (0 : N r)
    exact fun h => hv (DFunLike.congr_fun h v)
  filter_upwards [hc.continuousAt.eventually_ne hn] with x hx
  have ix : (B x).IsInvertible := by
    by_contra hi'
    exact hx (ContinuousLinearMap.inverse_of_not_isInvertible hi')
  exact fun y => ⟨R ((B x).inverse y),ix.self_apply_inverse _⟩
end Schur
end

section
open Module Set MeasureTheory Filter Topology
namespace Schur
noncomputable section
variable {q p r d t c n : ℕ}
set_option maxHeartbeats 1800000 in
theorem chart_cut (U : Set (N d)) (ho : IsOpen U)
    (A : N d → N q →L[ℂ] N p) (g : N d → N n)
    (ha : ∀ u ∈ U, ContDiffAt ℂ 2 A u) (hg : ∀ u ∈ U, ContDiffAt ℂ 2 g u)
    (hr : ∀ u ∈ U, finrank ℂ (A u).toLinearMap.range = t+c)
    (hi : ∀ u ∈ U, Function.Injective (fun a : ℂ × N d => a.1 • g u + fderiv ℂ g u a.2))
    (hd : d + 2*(t+1) ≤ 2*(t+c))
    (μ : Measure (N n →L[ℂ] N (t+1) →L[ℂ] N q)) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ T ∂μ, ∀ x ∈ U, ∀ v, v ≠ 0 → A x (T (g x) v) = 0 →
      ∃ f : N d → N c, ContDiffAt ℂ 1 f x ∧ Function.Surjective (fderiv ℂ f x) ∧
        ∀ᶠ y in 𝓝 x, f y = 0 ↔ ∃ w, w ≠ 0 ∧ A y (T (g y) w) = 0 := by
  have localP (x) (hx : x ∈ U) : ∃ P : N p →L[ℂ] N (t+c), ∃ V ∈ 𝓝 x, V ⊆ U ∧
      IsOpen V ∧ ∀ u ∈ V, Function.Surjective (P.comp (A u)) := by
    obtain ⟨P,hP⟩ := projection _ (hr x hx)
    have hb : ContDiffAt ℂ 1 (fun y => P.comp (A y)) x :=
      contDiffAt_const.clm_comp ((ha x hx).of_le (by norm_num))
    obtain ⟨V,hV,hvo,hxv⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) (openSurj _ hb hP))
    exact ⟨P,V,hvo.mem_nhds hxv,fun u h => (hV h).1,hvo,fun u h => (hV h).2⟩
  choose! P V hV hsu hvo hsur using localP
  obtain ⟨I,hI,his,hc⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover V hV
  have block (x) (hx : x ∈ I) := JetNull.lifted_transverse (t:=t+1) (V x)
    (fun y => (P x).comp (A y)) g
    (fun y hy => contDiffAt_const.clm_comp (ha y (hsu x (his x hx) hy)))
    (fun y hy => hg y (hsu x (his x hx) hy)) (hsur x (his x hx))
    (fun y hy => hi y (hsu x (his x hx) hy)) hd μ
  filter_upwards [(ae_ball_iff hI).mpr block] with T hT
  intro x hx v hv hz
  obtain ⟨i,hi',hxi⟩ := mem_iUnion₂.mp (hc hx)
  have ui := his i hi'
  let M := fun y => ((P i).comp (A y)).comp (T (g y))
  have mm : ContDiffAt ℂ 2 M x :=
    (contDiffAt_const.clm_comp (ha x hx)).clm_comp (T.contDiff.contDiffAt.comp x (hg x hx))
  have mh : P i (A x (T (g x) v)) = 0 := by rw [hz,map_zero]
  obtain ⟨simple,tr⟩ := hT i hi' x hxi v hv mh
  have hh (y) : ∃ w u, M x w + fderiv ℂ (fun z => M z v) x u = y := by
    obtain ⟨⟨w,u⟩,h⟩ := tr y
    exact ⟨w,u,h⟩
  obtain ⟨f,df,sf,eq⟩ := localCut M x (mm.of_le (by norm_num)) v hv mh simple hh
    (finrank_fin_fun ℂ (n:=t+1)) (finrank_fin_fun ℂ (n:=t+c))
  refine ⟨f,df,sf,?_⟩
  filter_upwards [eq,(hvo i ui).mem_nhds hxi] with y he hy
  rw [he]
  exact exists_congr fun w => and_congr_right fun _ =>
    faithful _ (hr y (hsu i ui hy)) _ (hsur i ui y hy) _
end
end Schur
end

section
noncomputable section
open OMA.S_wp_hodge_conjecture Set Matrix Module Metric

namespace Degen
variable {n p q t l : ℕ} {X : Set (HSpace n)}

lemma deficient (A : Matrix (Fin p) (Fin t) ℂ) :
    A.rank < t ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = 0 := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at h
  have h' : A.rank < t ↔ finrank ℂ A.mulVecLin.ker ≠ 0 := by
    unfold Matrix.rank
    omega
  rw [h', ne_eq, Submodule.finrank_eq_zero, ← ne_eq, Submodule.ne_bot_iff]
  simp only [LinearMap.mem_ker, mulVecLin_apply, and_comm]

lemma evalDeficient (A : Matrix (Fin p) (Fin q) ℂ)
    (S : HChartSpace t →L[ℂ] HChartSpace q) :
    (A * Matrix.of (fun i j => S (Pi.single j 1) i)).rank < t ↔
      ∃ v, v ≠ 0 ∧ A *ᵥ S v = 0 := by
  have e : Matrix.of (fun i j => S (Pi.single j 1) i) =
      LinearMap.toMatrix' S.toLinearMap := by
    ext i j
    exact (LinearMap.toMatrix'_apply _ i j).symm
  rw [e, deficient]
  simp only [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    ContinuousLinearMap.coe_coe]

lemma rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E} (hx : x ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ a • x ∈ Metric.sphere (0 : E) 1 := by
  have hn := norm_ne_zero_iff.mpr hx
  refine ⟨((‖x‖ : ℝ) : ℂ)⁻¹,inv_ne_zero (Complex.ofReal_ne_zero.mpr hn),?_⟩
  simpa only [mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg x)] using inv_mul_cancel₀ hn

lemma sphere_ne {E : Type} [NormedAddCommGroup E] {x : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

theorem geometry (hx : ProjAlg n X)
    (M : Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ)
    (hm : ∀ i j, (M i j).IsHomogeneous (l+1))
    (T : HChartSpace (n+1) →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q) :
    let A := fun z => Matrix.of fun i j => MvPolynomial.eval z (M i j)
    let B := fun z => (A z).mulVecLin.toContinuousLinearMap
    let W := {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (A z * Matrix.of (fun i j => T z (Pi.single j 1) i)).rank < t}
    IsCompact W ∧ ∀ z, z ≠ 0 → projPt z ∈ X →
      (projPt z ∈ W ↔ ∃ v, v ≠ 0 ∧ B z (T z v) = 0) := by
  intro A B W
  have scale (a : ℂ) (z : HChartSpace (n+1)) (v : HChartSpace t)
      (hv : A z *ᵥ T z v = 0) : A (a • z) *ᵥ T (a • z) v = 0 := by
    have h : A (a • z) = a^(l+1) • A z := by
      ext i j
      exact eval_smul (hm i j) a z
    rw [h,map_smul,_root_.smul_apply,Matrix.smul_mulVec,
      Matrix.mulVec_smul,hv,smul_zero,smul_zero]
  have mem (z : HChartSpace (n+1)) (hz : z ≠ 0) (hX : projPt z ∈ X) :
      projPt z ∈ W ↔ ∃ v, v ≠ 0 ∧ A z *ᵥ T z v = 0 := by
    constructor
    · rintro ⟨_,w,hw,e,h⟩
      obtain ⟨v,hv,eq⟩ := (evalDeficient (A w) (T w)).mp h
      obtain ⟨a,_,ha⟩ := exists_smul_of_projPt_eq hz hw e.symm
      exact ⟨v,hv,ha.symm ▸ scale a w v eq⟩
    · exact fun h => ⟨hX,z,hz,rfl,(evalDeficient (A z) (T z)).mpr h⟩
  refine ⟨?_,mem⟩
  let K := (Metric.sphere (0 : HChartSpace (n+1)) 1 ×ˢ Metric.sphere (0 : HChartSpace t) 1)
    ∩ {x | A x.1 *ᵥ T x.1 x.2 = 0}
  have ca : Continuous A :=
    continuous_matrix fun i j => MvPolynomial.continuous_eval (M i j)
  have ck : IsCompact K :=
    ((isCompact_sphere _ _).prod (isCompact_sphere _ _)).inter_right
      (isClosed_eq ((ca.comp continuous_fst).matrix_mulVec
        ((T.continuous.comp continuous_fst).clm_apply continuous_snd)) continuous_const)
  have cp : IsCompact ((projPt ∘ Prod.fst) '' K) :=
    ck.image_of_continuousOn ((contDiffOn_projPt n).continuousOn.comp continuous_fst.continuousOn
      fun _ hk => sphere_ne hk.1.1)
  have e : W = X ∩ (projPt ∘ Prod.fst) '' K := by
    ext x
    constructor
    · rintro ⟨hX,z,hz,rfl,h⟩
      obtain ⟨v,hv,eq⟩ := (evalDeficient (A z) (T z)).mp h
      obtain ⟨a,ha,za⟩ := rescale hz
      obtain ⟨b,_,vb⟩ := rescale hv
      refine ⟨hX,(a • z,b • v),⟨⟨za,vb⟩,?_⟩,projPt_smul ha z⟩
      change A (a • z) *ᵥ T (a • z) (b • v) = 0
      rw [map_smul,Matrix.mulVec_smul,scale a z v eq,smul_zero]
    · rintro ⟨hX,⟨z,v⟩,⟨⟨hz,hv⟩,eq⟩,rfl⟩
      exact (mem z (sphere_ne hz) hX).mpr ⟨v,sphere_ne hv,eq⟩
  rw [e]
  exact (isCompact_of_projAlg hx).inter_right cp.isClosed

theorem matCD {d : ℕ} (M : Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ)
    {g : HChartSpace d → HChartSpace (n+1)} {u : HChartSpace d} (hg : ContDiffAt ℂ 2 g u) :
    ContDiffAt ℂ 2 (fun y =>
      (Matrix.of fun i j => MvPolynomial.eval (g y) (M i j)).mulVecLin.toContinuousLinearMap) u := by
  suffices H : ContDiff ℂ 2 (fun z : HChartSpace (n+1) =>
      (Matrix.of fun i j => MvPolynomial.eval z (M i j)).mulVecLin.toContinuousLinearMap) from
    H.contDiffAt.comp u hg
  have h (f : MvPolynomial (Fin (n+1)) ℂ) :
      ContDiff ℂ 2 (fun z : HChartSpace (n+1) => MvPolynomial.eval z f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
    | add f g a b => simp only [map_add]; exact a.add b
    | mul_X f i a =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact a.mul (contDiff_pi.mp contDiff_id i)
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_pi]
  intro i
  change ContDiff ℂ 2 (fun z : HChartSpace (n+1) => ∑ j, MvPolynomial.eval z (M i j) * v j)
  exact ContDiff.sum fun j _ => (h (M i j)).mul contDiff_const

end Degen
end
end

section
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric OMA.S_wp_hodge_conjecture
namespace MultiCut

-- Credit: @William7743, generalized from the one-equation case.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a97cdc1beae15b09c737cc670f14120008f638f/proofs/wp-hodge-conjecture.R1.H3.R1.H1.R2.H1.lean#L9124-L9356
-- Implicit coordinates adapted from the hyperplane case in OMA #401175.
section
variable {d m c : ℕ} {f : HChartSpace m → HChartSpace c} {u : HChartSpace m}
    {U : Set (HChartSpace m)}

lemma multiCoordinate (hd : m = c+d) {A : (HChartSpace m →L[ℂ] HChartSpace c)} (surj : Function.Surjective A.toLinearMap) :
    ∃ (P : HChartSpace m →L[ℂ] HChartSpace d)
      (e : HChartSpace m ≃L[ℂ] HChartSpace c × HChartSpace d),
      (e : HChartSpace m →L[ℂ] HChartSpace c × HChartSpace d) = A.prod P := by
  let K := A.toLinearMap.ker
  have dim : finrank ℂ K = finrank ℂ (HChartSpace d) := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top] at h
    simp only [HChartSpace,finrank_fin_fun] at h ⊢
    unfold K
    omega
  let B : K ≃L[ℂ] HChartSpace d := ContinuousLinearEquiv.ofFinrankEq dim
  obtain ⟨D,hD⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P := (B : K →L[ℂ] HChartSpace d).comp D.toContinuousLinearMap
  have inj : Function.Injective (A.prod P).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have z : v ∈ K := congrArg Prod.fst hv
    have p : P v = 0 := congrArg Prod.snd hv
    have eq : D v = ⟨v,z⟩ := LinearMap.congr_fun hD ⟨v,z⟩
    change B (D v) = 0 at p
    rw [eq] at p
    exact congrArg Subtype.val (B.injective (p.trans (map_zero B).symm))
  have same : finrank ℂ (HChartSpace m) = finrank ℂ (HChartSpace c × HChartSpace d) := by
    rw [finrank_prod]
    simp [HChartSpace,hd]
  exact ⟨P,((A.prod P).toLinearMap.linearEquivOfInjective inj same).toContinuousLinearEquiv,rfl⟩

theorem multiPatch (hd : m = c+d) (ou : IsOpen U) (hu : u ∈ U)
    (hf : ContDiffAt ℂ 1 f u) (nz : Function.Surjective (fderiv ℂ f u)) :
    ∃ (P : HChartSpace m →L[ℂ] HChartSpace d)
      (a : HChartSpace d → HChartSpace m) (W : Set (HChartSpace m))
      (T : Set (HChartSpace d)), IsOpen W ∧ W ⊆ U ∧ u ∈ W ∧ IsOpen T ∧
      DifferentiableOn ℂ a T ∧ (∀ v ∈ T, P (a v) = v) ∧
      a '' T = {x ∈ W | f x = 0} := by
  obtain ⟨P,e,id⟩ := multiCoordinate hd (A := fderiv ℂ f u) nz
  let F := fun x => (f x,P x)
  have cf : ContDiffAt ℂ 1 F u := hf.prodMk P.contDiff.contDiffAt
  have df : HasFDerivAt F (e : HChartSpace m →L[ℂ] HChartSpace c × HChartSpace d) u := by
    rw [id]
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt.prodMk P.hasFDerivAt
  let H := cf.toOpenPartialHomeomorph F df one_ne_zero
  have hs : u ∈ H.source := cf.mem_toOpenPartialHomeomorph_source df one_ne_zero
  have ht : F u ∈ H.target := cf.image_mem_toOpenPartialHomeomorph_target df one_ne_zero
  have dh : ContDiffAt ℂ 1 H.symm (F u) := cf.to_localInverse df one_ne_zero
  have back : H.symm (F u) = u := H.left_inv hs
  obtain ⟨B,sub,ob,fb⟩ := _root_.mem_nhds_iff.mp
    (show {y | y ∈ H.target ∧ H.symm y ∈ U ∧ ContDiffAt ℂ 1 H.symm y} ∈ 𝓝 (F u) from
      by
        filter_upwards [H.open_target.mem_nhds ht,
          dh.continuousAt.preimage_mem_nhds (ou.mem_nhds (show H.symm (F u) ∈ U by rwa [back])),
          dh.eventually (by simp)] with y hy hy' dy
        exact ⟨hy,hy',dy⟩)
  let W := (H.source ∩ H ⁻¹' B) ∩ U
  let i : HChartSpace d → HChartSpace c × HChartSpace d := fun v => (0,v)
  let T := i ⁻¹' B
  let a := H.symm ∘ i
  have ow : IsOpen W :=
    (H.continuousOn.isOpen_inter_preimage H.open_source ob).inter ou
  have pair (v) (hv : v ∈ T) : F (a v) = i v := H.right_inv (sub hv).1
  refine ⟨P,a,W,T,ow,inter_subset_right,⟨⟨hs,fb⟩,hu⟩,
    ob.preimage (continuous_const.prodMk continuous_id),?_,fun v hv => congrArg Prod.snd (pair v hv),?_⟩
  · intro v hv
    exact (((sub hv).2.2.differentiableAt one_ne_zero).comp v
      (show DifferentiableAt ℂ i v by unfold i; fun_prop)).differentiableWithinAt
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    have p := pair v hv
    refine ⟨⟨⟨H.map_target (sub hv).1,?_⟩,(sub hv).2.1⟩,congrArg Prod.fst p⟩
    change F (a v) ∈ B
    rw [p]
    exact hv
  rintro ⟨⟨⟨sx,hx⟩,_⟩,ex⟩
  have q : i (P x) = F x := Prod.ext ex.symm rfl
  refine ⟨P x,?_,?_⟩
  · change i (P x) ∈ B
    rw [q]
    exact hx
  change H.symm (i (P x)) = x
  rw [q]
  exact H.left_inv sx

end
section
variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}

lemma multiSliceRank {T : Set (HChartSpace k)} {a : HChartSpace k → HChartSpace d}
    (P : HChartSpace d →L[ℂ] HChartSpace k) (op : IsOpen T) (da : DifferentiableOn ℂ a T)
    (e : ∀ v ∈ T, P (a v) = v) {v} (hv : v ∈ T) :
    Function.Injective (fderiv ℝ a v) := by
  have d := (da.differentiableAt (op.mem_nhds hv)).restrictScalars ℝ
  have same : id =ᶠ[𝓝 v] P ∘ a :=
    (op.eventually_mem hv).mono fun _ hw => (e _ hw).symm
  have left := ((((P.restrictScalars ℝ).hasFDerivAt).comp v d.hasFDerivAt).congr_of_eventuallyEq
    same).unique (hasFDerivAt_id v)
  have inv (x) : P (fderiv ℝ a v x) = x := DFunLike.congr_fun left x
  exact Function.LeftInverse.injective (g:=P) inv



theorem submCharts {n m k : ℕ} {X W : Set (HSpace n)}
    (sub : W ⊆ X)
    (h : ∀ x ∈ W, ∃ (U : Set (HChartSpace m)) (V : Set (HSpace n))
      (g : HChartSpace m → HChartSpace (n+1)) (h : HSpace n → HChartSpace m),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      (∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u)) ∧
      ∀ u ∈ U, projPt (g u) = x → ∃ (c : ℕ) (f : HChartSpace m → HChartSpace c),
        m = c+k ∧ ContDiffAt ℂ 1 f u ∧ Function.Surjective (fderiv ℂ f u) ∧
        ∀ᶠ y in 𝓝 u, projPt (g y) ∈ W ↔ f y = 0) :
    ∀ x ∈ W, ∃ (V : Set (HChartSpace k)) (O : Set (HSpace n))
      (g : HChartSpace k → HChartSpace (n+1)) (h : HSpace n → HChartSpace k),
      HolLiftInto W V g ∧ IsOpen O ∧ x ∈ O ∧
      (fun u => projPt (g u)) '' V = W ∩ O ∧
      ContinuousOn h (W ∩ O) ∧ (∀ u ∈ V, h (projPt (g u)) = u) ∧
      ∀ u ∈ V, Function.Injective (fderiv ℝ (fun y => projPt (g y)) u) := by
  intro x hx
  obtain ⟨U,V,g,b,hol,op,xv,im,c,inv,inj,atx⟩ := h x hx
  change (projPt ∘ g) '' U = X ∩ V at im
  obtain ⟨u,hu,ex⟩ := (show x ∈ (projPt ∘ g) '' U by rw [im]; exact ⟨sub hx,xv⟩)
  change projPt (g u) = x at ex
  obtain ⟨r,f,hd,a1,nz,near⟩ := atx u hu ex
  obtain ⟨D,hdD,od,ud⟩ := _root_.mem_nhds_iff.mp near
  obtain ⟨P,a,R,T,ow,wu,uw,ot,da,ea,img⟩ :=
    multiPatch hd (hol.1.inter od) ⟨hu,ud⟩ a1 nz
  obtain ⟨O,oo,vo⟩ := continuousOn_iff'.mp c R ow
  have inc (v) (hv : v ∈ T) : a v ∈ R ∧ f (a v) = 0 := by
    have h := mem_image_of_mem a hv
    rwa [img] at h
  have map (v) (hv : v ∈ T) : a v ∈ U := (wu (inc v hv).1).1
  have hit (v) (hv : v ∈ T) : projPt (g (a v)) ∈ W :=
    (hdD (wu (inc v hv).1).2).mpr (inc v hv).2
  have range (v) (hv : v ∈ U) : projPt (g v) ∈ X ∩ V :=
    im ▸ mem_image_of_mem (projPt ∘ g) hv
  have visible (v) (hv : v ∈ R) : projPt (g v) ∈ O := by
    have h' : projPt (g v) ∈ b ⁻¹' R ∩ (X ∩ V) :=
      ⟨show b (projPt (g v)) ∈ R by rw [inv _ (wu hv).1]; exact hv,range _ (wu hv).1⟩
    rw [vo] at h'
    exact h'.1
  refine ⟨T,V ∩ O,g ∘ a,P ∘ b,
    ⟨ot,hol.2.1.comp da (fun _ hv => map _ hv),
      fun v hv => ⟨(hol.2.2 _ (map v hv)).1,hit v hv⟩⟩,
    op.inter oo,⟨xv,ex ▸ visible u uw⟩,?_,?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hit v hv,(range _ (map v hv)).2,visible _ (inc v hv).1⟩
    rintro ⟨hy,yv,yo⟩
    have hxy : y ∈ X ∩ V := ⟨sub hy,yv⟩
    have hw : b y ∈ R :=
      (show y ∈ b ⁻¹' R ∩ (X ∩ V) by rw [vo]; exact ⟨yo,hxy⟩).1
    have ey : projPt (g (b y)) = y := by
      obtain ⟨w,hw,wye⟩ := (show y ∈ (projPt ∘ g) '' U from im.symm ▸ hxy)
      change projPt (g w) = y at wye
      rw [← wye,inv _ hw]
    have yz : f (b y) = 0 := (hdD (wu hw).2).mp (ey.symm ▸ hy)
    obtain ⟨v,hv,av⟩ := (show b y ∈ a '' T by rw [img]; exact ⟨hw,yz⟩)
    refine ⟨v,hv,?_⟩
    change projPt (g (a v)) = y
    rw [av,ey]
  · exact P.continuous.comp_continuousOn (c.mono fun _ h => ⟨sub h.1,h.2.1⟩)
  · intro v hv
    change P (b (projPt (g (a v)))) = v
    rw [inv _ (map v hv),ea _ hv]
  intro v hv
  change Function.Injective (fderiv ℝ ((projPt ∘ g) ∘ a) v)
  have df : DifferentiableAt ℝ (projPt ∘ g) (a v) :=
    ((contDiffOn_projPt n).differentiableOn (by simp [CInf]) |>.differentiableAt
      (isOpen_ne.mem_nhds (hol.2.2 _ (map v hv)).1)).comp _
      ((hol.2.1.differentiableAt (hol.1.mem_nhds (map v hv))).restrictScalars ℝ)
  rw [fderiv_comp _ df ((da.differentiableAt (ot.mem_nhds hv)).restrictScalars ℝ)]
  exact (inj _ (map v hv)).comp (multiSliceRank P ot da ea hv)
end

end MultiCut
end
end

section
open MeasureTheory Filter Topology Module
namespace MatrixCut
lemma compactParam (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P] : LocallyCompactSpace P := by
  have := FiniteDimensional.proper ℂ P
  infer_instance
open OMA.S_wp_hodge_conjecture
section Conormal
open OMA.S_wp_hodge_conjecture Filter Topology Set

variable {n d k r m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

-- Cone derivative adapted from the projective chart argument in
-- proofs/wp-hodge-conjecture.R1.H3.R2.H2.R1.H1.lean.
lemma cnProjDiff {z : HChartSpace (n+1)} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z :=
  ((contDiffOn_projPt n).contDiffAt
    ((isOpen_ne_fun continuous_id continuous_const).mem_nhds nz)).differentiableAt (by simp [CInf])

lemma cnRadial (z : HChartSpace (n+1)) (nz : z ≠ 0) (a : ℂ) :
    fderiv ℝ projPt z (a • z) = 0 := by
  let s : ℝ → ℂ := fun t => 1 + t • a
  have h : HasDerivAt s a 0 := by
    have h' := ((hasDerivAt_id (0:ℝ)).smul_const a).const_add 1
    rw [one_smul] at h'
    exact h'
  have e : s 0 = 1 := by simp [s]
  have dz : DifferentiableAt ℝ (projPt (n:=n)) (s 0 • z) := by
    rw [e,one_smul]
    exact cnProjDiff nz
  have same : (fun _ : ℝ => projPt z) =ᶠ[𝓝 0] projPt ∘ (fun t => s t • z) := by
    filter_upwards [h.continuousAt.eventually_ne (e.trans_ne one_ne_zero)] with t ht
    exact (projPt_smul ht z).symm
  have der := (dz.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.smul_const z)).congr_of_eventuallyEq same
  have t := der.unique (hasDerivAt_const _ _)
  rwa [e,one_smul] at t

lemma cnCone {g : HChartSpace d → HChartSpace (n+1)} {u : HChartSpace d}
    (dg : DifferentiableAt ℂ g u) (nz : g u ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) u)) :
    Function.Injective (fun a : ℂ × HChartSpace d => a.1 • g u + fderiv ℂ g u a.2) := by
  let T := ((ContinuousLinearMap.id ℂ ℂ).smulRight (g u)).coprod (fderiv ℂ g u)
  change Function.Injective T
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,v⟩ eq
  change a • g u + fderiv ℂ g u v = 0 at eq
  have e := (((cnProjDiff nz).hasFDerivAt).comp u
    (dg.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [e] at inj
  have zero : v = 0 := by
    apply inj
    rw [map_zero]
    change fderiv ℝ projPt (g u) (fderiv ℂ g u v) = 0
    rw [eq_neg_of_add_eq_zero_right eq,map_neg,cnRadial _ nz,neg_zero]
  subst v
  rw [map_zero,add_zero] at eq
  have az := (smul_eq_zero.mp eq).resolve_right nz
  rw [az]
  rfl
end Conormal
open OMA.S_wp_hodge_conjecture Set Submodule

set_option maxHeartbeats 2400000 in
theorem finish :
  ∀ n d X, SmoothProj n (d+2) X → ∀ k, 2*(k+1) ≤ d →
  ∀ (p q t l : ℕ) (M : Fin p → Fin q → MvPolynomial (Fin (n+1)) ℂ),
    let A := fun z => Matrix.of fun i j => MvPolynomial.eval z (M i j)
    0 < t → (∀ i j, (M i j).IsHomogeneous (l+1)) →
    (∀ z, z ≠ 0 → projPt z ∈ X → (A z).rank + k = d + t) →
    ∀ U : Set (HChartSpace (n+1) →L[ℂ] HChartSpace t →L[ℂ] HChartSpace q),
      IsOpen U → U.Nonempty →
    ∃ T ∈ U,
    let W := {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
      (A z * Matrix.of (fun i j => T z (Pi.single j 1) i)).rank < t}
    IsCompact W ∧ ∀ x ∈ W,
      ∃ (V : Set (HChartSpace (k+1))) (O : Set (HSpace n))
        (g : HChartSpace (k+1) → HChartSpace (n+1)) (h : HSpace n → HChartSpace (k+1)),
        HolLiftInto W V g ∧ IsOpen O ∧ x ∈ O ∧
        (fun u => projPt (g u)) '' V = W ∩ O ∧
        ContinuousOn h (W ∩ O) ∧ (∀ u ∈ V, h (projPt (g u)) = u) ∧
        ∀ u ∈ V, Function.Injective (fderiv ℝ (fun y => projPt (g y)) u) := by
  classical
  intro n d X sm k hk p q t l M
  cases t with
  | zero => intro _ h; omega
  | succ t =>
    intro A ht hm hr S hs hn
    let B := fun z => (A z).mulVecLin.toContinuousLinearMap
    choose! U V g h hg hv hx he hc hh hi using sm.2.2
    obtain ⟨I,hI,hIX,hcov⟩ :=
      (HereditarilyLindelofSpace.isLindelof X).elim_nhds_subcover V
        (fun x hx' => (hv x hx').mem_nhds (hx x hx'))
    let P := (HChartSpace (n+1) →L[ℂ] HChartSpace (t+1) →L[ℂ] HChartSpace q)
    have : ProperSpace P := FiniteDimensional.proper ℂ P
    have : LocallyCompactSpace P := compactParam P
    let μ : Measure P := Measure.addHaar
    have hμ : μ.IsAddHaarMeasure := by unfold μ; infer_instance
    have block (x) (hix : x ∈ I) := by
      have xi := hIX x hix
      have hol := hg x xi
      have diff (u) (hu : u ∈ U x) : ContDiffAt ℂ 2 (g x) u :=
        (JetHol.differentiableOn_complex_contDiffOn_nat 2 hol.1 hol.2.1).contDiffAt
          (hol.1.mem_nhds hu)
      exact Schur.chart_cut (t:=t) (c:=d+1-k) (U x) hol.1 (fun u => B (g x u)) (g x)
        (fun u hu => Degen.matCD M (diff u hu)) diff (fun u hu => by
          have h1 := hr (g x u) (hol.2.2 u hu).1 (hol.2.2 u hu).2
          change (A (g x u)).rank = _
          omega)
        (fun u hu => cnCone (hol.2.1.differentiableAt (hol.1.mem_nhds hu))
          (hol.2.2 u hu).1 (hi x xi u hu)) (by omega) μ
    obtain ⟨T,hT,hall⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hs.measure_pos μ hn).ne'
      (ae_restrict_of_ae ((ae_ball_iff hI).mpr block))
    obtain ⟨ck,geom⟩ := Degen.geometry sm.1 M hm T
    refine ⟨T,hT,ck, MultiCut.submCharts (m:=d+2) (fun _ h => h.1) ?_⟩
    intro x hW
    obtain ⟨i,hii,hxi⟩ := mem_iUnion₂.mp (hcov hW.1)
    have hy := hIX i hii
    refine ⟨U i,V i,g i,h i,hg i hy,hv i hy,hxi,he i hy,hc i hy,hh i hy,hi i hy,?_⟩
    intro u hu eu
    have hit (y) (hy' : y ∈ U i) := geom _ ((hg i hy).2.2 y hy').1 ((hg i hy).2.2 y hy').2
    obtain ⟨v,hv',ev⟩ := (hit u hu).mp (by rw [eu];exact hW)
    obtain ⟨f,cf,sf,eq⟩ := hall i hii u hu v hv' ev
    refine ⟨d+1-k,f,by omega,cf,sf,?_⟩
    filter_upwards [eq,(hg i hy).1.mem_nhds hu] with y ey hyy
    exact (hit y hyy).trans ey.symm
end MatrixCut
end
end Dependency
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := Dependency.MatrixCut.finish

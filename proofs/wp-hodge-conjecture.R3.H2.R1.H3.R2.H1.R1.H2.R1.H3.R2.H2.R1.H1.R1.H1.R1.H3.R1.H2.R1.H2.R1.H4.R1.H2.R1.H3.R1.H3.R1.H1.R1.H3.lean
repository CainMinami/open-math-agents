import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
-- Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H1.R1.H3
-- Credit: @Zihanbubu for the rank hypotheses in #421832.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421832
-- Credit: @William7743 for implicit coordinates, slice_rank and the hyperplane chart argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a97cdc1beae15b09c737cc670f14120008f638f/proofs/wp-hodge-conjecture.R1.H3.R1.H1.R2.H1.lean#L9124-L9356
-- Credit: @longvvy for the projective model and @William7743 for lift comparison.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/363294
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400267

/-!
# Smooth sections through a prescribed base locus

Away from the base locus the evaluation and all first derivatives give independent
conditions on the coefficients. At a base point use c independent equations on the
point and c derivative conditions on the coefficients. Their combined derivative
is block triangular and 2c exceeds the chart dimension. Both bad sets therefore
project to Haar-null sets, even where the rank jumps.

For connectedness use the squared norm of the section. A positive level has
two real descending directions, obtained by cancelling the holomorphic quadratic
term on a complex line. A first joining level of distinct components is impossible.
Finally use implicit coordinates at regular zeros.
-/
noncomputable section
namespace PrescribedSection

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
    ((ContinuousLinearMap.snd ℂ V A).lipschitzWith.comp_lipschitzOnWith hl))⟩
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
section
variable {V W E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem jetBaseLocal (s : Set (V × (W →L[ℂ] ℂ))) (p : V → W)
    (hs : ∀ y ∈ s, p y.1 = 0 ∧ y.2.comp (fderiv ℂ p y.1) = 0)
    (x : V × (W →L[ℂ] ℂ)) (hx : x ∈ s)
    (hp : ContDiffAt ℂ 2 p x.1) (L : W →L[ℂ] E)
    (hc : finrank ℂ V < 2 * finrank ℂ E)
    (hr : Function.Surjective (L.comp (fderiv ℂ p x.1)))
    (μ : Measure (W →L[ℂ] ℂ)) [Measure.IsAddHaarMeasure μ] :
    ∃ U ∈ 𝓝 x, μ (Prod.snd '' (U ∩ s)) = 0 := by
  obtain ⟨R₀,hR₀⟩ := (L.comp (fderiv ℂ p x.1)).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hr)
  let R := LinearMap.toContinuousLinearMap R₀
  have hR : ∀ v, L (fderiv ℂ p x.1 (R v)) = v := fun v => DFunLike.congr_fun hR₀ v
  let G := fun y : V × (W →L[ℂ] ℂ) => y.2.comp ((fderiv ℂ p y.1).comp R)
  have hg : ContDiffAt ℂ 1 G x :=
    contDiffAt_snd.clm_comp (((hp.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).comp
      x contDiffAt_fst).clm_comp contDiffAt_const)
  have hG := hg.hasStrictFDerivAt (by simp)
  have hF := L.hasStrictFDerivAt.comp x ((hp.hasStrictFDerivAt (by norm_num)).comp x
    (ContinuousLinearMap.fst ℂ V (W →L[ℂ] ℂ)).hasStrictFDerivAt)
  refine submLocal s _ ?_ x ?_ _ (hF.prodMk hG) ?_ μ
  · rw [finrank_prod, ← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := ℂ)).finrank_eq,
      finrank_linearMap_self]
    omega
  · intro y hy
    change (L (p y.1), G y) = (L (p x.1), G x)
    simp only [G, (hs y hy).1, (hs x hx).1, ← ContinuousLinearMap.comp_assoc,
      (hs y hy).2, (hs x hx).2]
  · rintro ⟨a,b⟩
    obtain ⟨v,hv⟩ := hr a
    let T := b - fderiv ℂ G x (v,0)
    have hh : HasFDerivAt (fun t : W →L[ℂ] ℂ => (x.1,t))
        (ContinuousLinearMap.inr ℂ V (W →L[ℂ] ℂ)) x.2 :=
      (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
    have he := (hG.hasFDerivAt.comp (g := G) x.2 hh).unique
      (((fderiv ℂ p x.1).comp R).precomp ℂ).hasFDerivAt
    have he' : fderiv ℂ G x (0,T.comp L) = T := by
      refine (DFunLike.congr_fun he (T.comp L)).trans ?_
      ext w
      change T (L (fderiv ℂ p x.1 (R w))) = T w
      rw [hR]
    refine ⟨(v,T.comp L), Prod.ext hv ?_⟩
    change fderiv ℂ G x (v,T.comp L) = b
    rw [show (v,T.comp L) = (v,0) + (0,T.comp L) by simp, map_add, he']
    exact add_sub_cancel _ _
end
theorem jetBaseNull {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (U : Set V) (p : V → W) (ho : IsOpen U) (hp : ContDiffOn ℂ 2 p U)
    (hi : ∀ u ∈ U, p u = 0 → ∃ c : ℕ, finrank ℂ V < 2*c ∧
      ∃ L : W →L[ℂ] (Fin c → ℂ), Function.Surjective (L.comp (fderiv ℂ p u)))
    (μ : Measure (W →L[ℂ] ℂ)) [Measure.IsAddHaarMeasure μ] :
    μ {L | ∃ u ∈ U, p u = 0 ∧ L.comp (fderiv ℂ p u) = 0} = 0 := by
  let := NormedSpace.restrictScalars ℝ ℂ V
  have := FiniteDimensional.trans ℝ ℂ V
  let s : Set (V × (W →L[ℂ] ℂ)) :=
    {x | x.1 ∈ U ∧ p x.1 = 0 ∧ x.2.comp (fderiv ℂ p x.1) = 0}
  refine measure_mono_null (t := Prod.snd '' s) ?_ (localNull _ _ _ ?_)
  · rintro L ⟨u,hu⟩
    exact ⟨(u,L),hu,rfl⟩
  intro x hx
  obtain ⟨c,hc,L,hL⟩ := hi x.1 hx.1 hx.2.1
  exact jetBaseLocal s p (fun _ hy => hy.2) x hx (hp.contDiffAt (ho.mem_nhds hx.1))
    L (by simpa using hc) hL μ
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
section JetAway

open Set MeasureTheory Module

variable {V W E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem jetExtend (J : E →L[ℂ] W) (hj : Function.Injective J) (T : E →L[ℂ] ℂ) :
    ∃ L : W →L[ℂ] ℂ, L.comp J = T := by
  obtain ⟨B, hB⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨T.comp (LinearMap.toContinuousLinearMap B), ?_⟩
  ext y
  change T ((B.comp J.toLinearMap) y) = T y
  rw [hB, LinearMap.id_apply]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem jetSubm (J : V → E →L[ℂ] W) (u : V) (L : W →L[ℂ] ℂ)
    (hd : ContDiffAt ℂ 1 J u) (hj : Function.Injective (J u)) :
    ∃ D : V × (W →L[ℂ] ℂ) →L[ℂ] E →L[ℂ] ℂ,
      HasStrictFDerivAt (fun x : V × (W →L[ℂ] ℂ) => x.2.comp (J x.1)) D (u, L) ∧
      Function.Surjective D := by
  let f := fun x : V × (W →L[ℂ] ℂ) => x.2.comp (J x.1)
  have h : ContDiffAt ℂ 1 f (u, L) :=
    contDiffAt_snd.clm_comp (hd.comp (u, L) contDiffAt_fst)
  have hf := h.hasStrictFDerivAt (by simp)
  refine ⟨_, hf, ?_⟩
  have hh : HasFDerivAt (fun t : W →L[ℂ] ℂ => (u,t))
      (ContinuousLinearMap.inr ℂ V (W →L[ℂ] ℂ)) L :=
    (hasFDerivAt_const u L).prodMk (hasFDerivAt_id L)
  have hc := hf.hasFDerivAt.comp L hh
  have he := hc.unique ((J u).precomp ℂ).hasFDerivAt
  intro T
  obtain ⟨M, hM⟩ := jetExtend (J u) hj T
  refine ⟨(0,M), ?_⟩
  exact (DFunLike.congr_fun he M).trans hM

theorem jetAwayNull (U : Set V) (p : V → W) (ho : IsOpen U)
    (hp : ContDiffOn ℂ 2 p U)
    (hi : ∀ u ∈ U, p u ≠ 0 →
      Function.Injective (fun w : ℂ × V => w.1 • p u + fderiv ℂ p u w.2))
    (μ : Measure (W →L[ℂ] ℂ)) [Measure.IsAddHaarMeasure μ] :
    μ {L | ∃ u ∈ U, p u ≠ 0 ∧ L (p u) = 0 ∧ L.comp (fderiv ℂ p u) = 0} = 0 := by
  let J : V → ℂ × V →L[ℂ] W := fun u =>
    (ContinuousLinearMap.fst ℂ ℂ V).smulRight (p u) +
    (fderiv ℂ p u).comp (ContinuousLinearMap.snd ℂ ℂ V)
  let s : Set (V × (W →L[ℂ] ℂ)) :=
    {x | x.1 ∈ U ∧ p x.1 ≠ 0 ∧ x.2 (p x.1) = 0 ∧ x.2.comp (fderiv ℂ p x.1) = 0}
  refine measure_mono_null (t := Prod.snd '' s) ?_
    (submNull s (fun x => x.2.comp (J x.1)) ?_ ?_ μ)
  · rintro L ⟨u, hu⟩
    exact ⟨(u,L), hu, rfl⟩
  · rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := ℂ × V) (F' := ℂ)).finrank_eq,
      finrank_linearMap_self, finrank_prod, finrank_self]
    omega
  · rintro ⟨u,L⟩ ⟨hu, hne, hL, hLD⟩
    constructor
    · apply ContinuousLinearMap.ext
      intro w
      change L (w.1 • p u + (fderiv ℂ p u) w.2) = 0
      rw [map_add, map_smul, hL, smul_zero, zero_add]
      exact DFunLike.congr_fun hLD w.2
    · refine jetSubm J u L ?_ (hi u hu hne)
      have ha := hp.contDiffAt (ho.mem_nhds hu)
      exact (contDiffAt_const.smulRight (ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).add
        ((ha.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_comp contDiffAt_const)

end JetAway
end

section
section GenericCut

open Set MeasureTheory Module OMA.S_wp_hodge_conjecture

theorem jetEval {d n : ℕ} {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    (hg : DifferentiableOn ℂ g U) (p : MvPolynomial (Fin (n+1)) ℂ) :
    DifferentiableOn ℂ (fun u => MvPolynomial.eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact differentiableOn_const c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiableOn_pi.mp hg i)

theorem jetPolynomial {n r m : ℕ} (F : Fin (r+1) → MvPolynomial (Fin (n+1)) ℂ)
    (hF : ∀ i, (F i).IsHomogeneous (m+1)) (L : HChartSpace (r+1) →L[ℂ] ℂ) :
    ∃ Q : MvPolynomial (Fin (n+1)) ℂ, Q.IsHomogeneous (m+1) ∧
    ∀ z, MvPolynomial.eval z Q = L (fun i => MvPolynomial.eval z (F i)) := by
  classical
  let b : Fin (r+1) → HChartSpace (r+1) := fun i => Pi.single i (1 : ℂ)
  refine ⟨∑ i, MvPolynomial.C (L (b i)) * F i,
    MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => (hF i).C_mul _), ?_⟩
  intro z
  let w := fun i => MvPolynomial.eval z (F i)
  have hw : (∑ i, w i • b i) = w := by
    ext j
    simp [b, Finset.sum_apply, Pi.single_apply]
  change MvPolynomial.eval z _ = L w
  rw [← hw, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [map_mul, MvPolynomial.eval_C, map_smul, smul_eq_mul, w, mul_comm]

theorem jetGlobal :
  ∀ n d X, SmoothProj n (d+2) X →
  ∀ W ⊆ X, ∀ (r m : ℕ) (F : Fin (r+1) → MvPolynomial (Fin (n+1)) ℂ),
  (∀ i, (F i).IsHomogeneous (m+1)) →
  (∀ x ∈ W, ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ i, MvPolynomial.eval z (F i) = 0) →
  (∀ (U : Set (HChartSpace (d+2))) (g : HChartSpace (d+2) → HChartSpace (n+1)),
    HolLiftInto X U g → ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u) →
    let p := fun t i => MvPolynomial.eval (g t) (F i)
    let D := fderiv ℂ p u
    (p u ≠ 0 → Function.Injective (fun w : ℂ × HChartSpace (d+2) => w.1 • p u + D w.2)) ∧
    (p u = 0 → ∃ c : ℕ, d+2 < 2*c ∧ ∃ L : HChartSpace (r+1) →L[ℂ] HChartSpace c,
      Function.Surjective (L.comp D))) →
  ∃ Q : MvPolynomial (Fin (n+1)) ℂ, Q.IsHomogeneous (m+1) ∧
    (∀ x ∈ W, ∃ z, z ≠ 0 ∧ projPt z = x ∧ MvPolynomial.eval z Q = 0) ∧
    ∀ x ∈ X, ∃ (U : Set (HChartSpace (d+2))) (V : Set (HSpace n))
      (g : HChartSpace (d+2) → HChartSpace (n+1)) (h : HSpace n → HChartSpace (d+2)),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      (∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u)) ∧
      ∀ u ∈ U, MvPolynomial.eval (g u) Q = 0 →
        fderiv ℂ (fun v => MvPolynomial.eval (g v) Q) u ≠ 0 := by
  classical
  intro n d X hx W _ r m F hF hW hr
  choose! U V g h hg hv hmem he hc hh hi using hx.2.2
  obtain ⟨t, ht, hs, htX⟩ :=
    (HereditarilyLindelofSpace.isLindelof X).elim_nhds_subcover V
      (fun x hx' => (hv x hx').mem_nhds (hmem x hx'))
  let p := fun (x : HSpace n) (u : HChartSpace (d+2)) (i : Fin (r+1)) =>
    MvPolynomial.eval (g x u) (F i)
  let bad := fun x => { L : HChartSpace (r+1) →L[ℂ] ℂ |
      ∃ u ∈ U x, L (p x u) = 0 ∧ L.comp (fderiv ℂ (p x) u) = 0 }
  let μ : Measure (HChartSpace (r+1) →L[ℂ] ℂ) := Measure.addHaar
  have hd (x) (hX : x ∈ X) : DifferentiableOn ℂ (p x) (U x) :=
    differentiableOn_pi.mpr fun i => jetEval (hg x hX).2.1 (F i)
  have hz : μ (⋃ x ∈ t, bad x) = 0 := by
    apply (measure_biUnion_null_iff ht).mpr
    intro x hxt
    have hX := hs x hxt
    have op := (hg x hX).1
    have sm : ContDiffOn ℂ 2 (p x) (U x) :=
      JetHol.differentiableOn_complex_contDiffOn_nat 2 op (hd x hX)
    have a := jetAwayNull (U x) (p x) op sm (fun u hu =>
      (hr _ _ (hg x hX) u hu (hi x hX u hu)).1) μ
    have b := jetBaseNull (U x) (p x) op sm (fun u hu => by
      rw [finrank_fin_fun]
      exact (hr _ _ (hg x hX) u hu (hi x hX u hu)).2) μ
    refine measure_mono_null ?_ (measure_union_null a b)
    rintro L ⟨u, hu, hl, hl'⟩
    by_cases hp : p x u = 0
    · exact Or.inr ⟨u,hu,hp,hl'⟩
    · exact Or.inl ⟨u,hu,hp,hl,hl'⟩
  obtain ⟨L, hL⟩ : ∃ L, L ∉ ⋃ x ∈ t, bad x := by
    by_contra! hAll
    exact (isOpen_univ.measure_pos μ univ_nonempty).ne'
      (measure_mono_null (fun L _ => hAll L) hz)
  obtain ⟨Q, hQ, hq⟩ := jetPolynomial F hF L
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro x hx'
    obtain ⟨z,hz',ez,hzF⟩ := hW x hx'
    refine ⟨z,hz',ez,?_⟩
    rw [hq, show (fun i => MvPolynomial.eval z (F i)) = 0 from funext hzF, map_zero]
  · intro x hx'
    obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (htX hx')
    have hY := hs y hyt
    refine ⟨U y, V y, g y, h y, hg y hY, hv y hY, hy, he y hY, hc y hY, hh y hY,
      hi y hY, ?_⟩
    intro u hu hzQ hder
    apply hL
    refine mem_iUnion₂.mpr ⟨y,hyt,u,hu,(hq _).symm.trans hzQ,?_⟩
    have hpy := (hd y hY).differentiableAt ((hg y hY).1.mem_nhds hu)
    have e : (fun v => MvPolynomial.eval (g y v) Q) = L ∘ p y := funext fun v => hq _
    rw [e, (L.hasFDerivAt.comp u hpy.hasFDerivAt).fderiv] at hder
    exact hder

end GenericCut
end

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
open scoped Classical ContDiff Topology
open Set Filter Module Metric OMA.S_wp_hodge_conjecture
-- Implicit coordinates adapted from the hyperplane case in OMA #401175.
section
variable {d : ℕ} {f : HChartSpace (d+1) → ℂ} {u : HChartSpace (d+1)}
    {U : Set (HChartSpace (d+1))}

lemma complete_coordinate {A : (HChartSpace (d+1) →L[ℂ] ℂ)} (nz : A ≠ 0) :
    ∃ (P : HChartSpace (d+1) →L[ℂ] HChartSpace d)
      (e : HChartSpace (d+1) ≃L[ℂ] ℂ × HChartSpace d),
      (e : HChartSpace (d+1) →L[ℂ] ℂ × HChartSpace d) = A.prod P := by
  let K := A.toLinearMap.ker
  have surj : Function.Surjective A.toLinearMap := by
    obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp nz
    change A v ≠ 0 at hv
    intro z
    refine ⟨(z / A v) • v,?_⟩
    change A _ = _
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  have dim : finrank ℂ K = finrank ℂ (HChartSpace d) := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self] at h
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
  have same : finrank ℂ (HChartSpace (d+1)) = finrank ℂ (ℂ × HChartSpace d) := by
    rw [finrank_prod,finrank_self]
    simp [HChartSpace,add_comm]
  exact ⟨P,((A.prod P).toLinearMap.linearEquivOfInjective inj same).toContinuousLinearEquiv,rfl⟩

theorem implicit_patch (ou : IsOpen U) (hu : u ∈ U)
    (hf : ContDiffAt ℂ 1 f u) (nz : fderiv ℂ f u ≠ 0) :
    ∃ (P : HChartSpace (d+1) →L[ℂ] HChartSpace d)
      (a : HChartSpace d → HChartSpace (d+1)) (W : Set (HChartSpace (d+1)))
      (T : Set (HChartSpace d)), IsOpen W ∧ W ⊆ U ∧ u ∈ W ∧ IsOpen T ∧
      DifferentiableOn ℂ a T ∧ (∀ v ∈ T, P (a v) = v) ∧
      a '' T = {x ∈ W | f x = 0} := by
  obtain ⟨P,e,id⟩ := complete_coordinate nz
  let F := fun x => (f x,P x)
  have cf : ContDiffAt ℂ 1 F u := hf.prodMk P.contDiff.contDiffAt
  have df : HasFDerivAt F (e : HChartSpace (d+1) →L[ℂ] ℂ × HChartSpace d) u := by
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
  let i : HChartSpace d → ℂ × HChartSpace d := fun v => (0,v)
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

lemma slice_rank {T : Set (HChartSpace k)} {a : HChartSpace k → HChartSpace d}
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


lemma allLifts {m : ℕ} {Q : MvPolynomial (Fin (n+1)) ℂ} (hQ : Q.IsHomogeneous (m+1))
    {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (h : ∃ w, w ≠ 0 ∧ projPt w = projPt z ∧ MvPolynomial.eval w Q = 0) :
    MvPolynomial.eval z Q = 0 := by
  obtain ⟨w,hw,e,q⟩ := h
  obtain ⟨a,_,rfl⟩ := exists_smul_of_projPt_eq hz hw e.symm
  rw [eval_smul hQ, q, mul_zero]

lemma section_alg {m : ℕ} {Q : MvPolynomial (Fin (n+1)) ℂ} (hQ : Q.IsHomogeneous (m+1))
    (hX : ProjAlg n X) :
    ProjAlg n {x | x ∈ X ∧ ∃ z, z ≠ 0 ∧ projPt z = x ∧ MvPolynomial.eval z Q = 0} := by
  obtain ⟨S,hS,he⟩ := hX
  refine ⟨insert Q S, ?_, ?_⟩
  · rintro f (rfl|hf)
    · exact ⟨_,hQ⟩
    · exact hS f hf
  intro x
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨z,hz,rfl,ev⟩ := (he x).mp hx
    refine ⟨z,hz,rfl,?_⟩
    rintro f (rfl|hf)
    · exact allLifts hQ hz h
    · exact ev f hf
  · rintro ⟨z,hz,rfl,ev⟩
    exact ⟨(he _).mpr ⟨z,hz,rfl,fun f hf => ev f (mem_insert_of_mem _ hf)⟩,
      z,hz,rfl,ev Q (mem_insert _ _)⟩

set_option maxHeartbeats 1200000 in
theorem smooth_section (sm : SmoothProj n (d+2) X)
    {Q : MvPolynomial (Fin (n+1)) ℂ} (hQ : Q.IsHomogeneous (m+1))
    (conn : IsConnected {x | x ∈ X ∧ ∃ z, z ≠ 0 ∧ projPt z = x ∧ MvPolynomial.eval z Q = 0})
    (good :
    ∀ x ∈ X, ∃ (U : Set (HChartSpace (d+2))) (V : Set (HSpace n))
      (g : HChartSpace (d+2) → HChartSpace (n+1)) (h : HSpace n → HChartSpace (d+2)),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      (∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u)) ∧
      ∀ u ∈ U, MvPolynomial.eval (g u) Q = 0 →
        fderiv ℂ (fun v => MvPolynomial.eval (g v) Q) u ≠ 0) :
    SmoothProj n (d+1) {x | x ∈ X ∧ ∃ z, z ≠ 0 ∧ projPt z = x ∧ MvPolynomial.eval z Q = 0} := by
  refine ⟨section_alg hQ sm.1,conn,?_⟩
  intro x hx
  obtain ⟨U,V,g,h,hol,op,xv,im,c,inv,inj,reg⟩ := good x hx.1
  change (projPt ∘ g) '' U = X ∩ V at im
  obtain ⟨u,hu,ex⟩ := (show x ∈ (projPt ∘ g) '' U by rw [im]; exact ⟨hx.1,xv⟩)
  change projPt (g u) = x at ex
  have z := allLifts hQ (hol.2.2 u hu).1 (by rw [ex]; exact hx.2)
  have a1 : ContDiffAt ℂ 1 (fun v => MvPolynomial.eval (g v) Q) u :=
    (JetHol.differentiableOn_complex_contDiffOn_nat 1 hol.1 (jetEval hol.2.1 Q)).contDiffAt
      (hol.1.mem_nhds hu)
  have nz := reg u hu z
  obtain ⟨P,a,W,T,ow,wu,uw,ot,da,ea,img⟩ := implicit_patch hol.1 hu a1 nz
  obtain ⟨O,oo,vo⟩ := continuousOn_iff'.mp c W ow
  have inc (v) (hv : v ∈ T) : a v ∈ W ∧ MvPolynomial.eval (g (a v)) Q = 0 := by
    have h := mem_image_of_mem a hv
    rwa [img] at h
  have map (v) (hv : v ∈ T) : a v ∈ U := wu (inc v hv).1

  have hit (v) (hv : v ∈ T) : projPt (g (a v)) ∈
      {x | x ∈ X ∧ ∃ z, z ≠ 0 ∧ projPt z = x ∧ MvPolynomial.eval z Q = 0} :=
    ⟨(hol.2.2 _ (map v hv)).2,_,(hol.2.2 _ (map v hv)).1,rfl,(inc v hv).2⟩
  have range (v) (hv : v ∈ U) : projPt (g v) ∈ X ∩ V :=
    im ▸ mem_image_of_mem (projPt ∘ g) hv
  have visible (v) (hv : v ∈ W) : projPt (g v) ∈ O := by
    have h' : projPt (g v) ∈ h ⁻¹' W ∩ (X ∩ V) :=
      ⟨show h (projPt (g v)) ∈ W by rw [inv _ (wu hv)]; exact hv,range _ (wu hv)⟩
    rw [vo] at h'
    exact h'.1
  refine ⟨T,V ∩ O,g ∘ a,P ∘ h,
    ⟨ot,hol.2.1.comp da (fun _ hv => map _ hv),
      fun v hv => ⟨(hol.2.2 _ (map v hv)).1,hit v hv⟩⟩,
    op.inter oo,⟨xv,ex ▸ visible u uw⟩,?_,?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hit v hv,(range _ (map v hv)).2,visible _ (inc v hv).1⟩
    rintro ⟨hy,yv,yo⟩
    have hxy : y ∈ X ∩ V := ⟨hy.1,yv⟩
    have hw : h y ∈ W :=
      (show y ∈ h ⁻¹' W ∩ (X ∩ V) by rw [vo]; exact ⟨yo,hxy⟩).1
    have ey : projPt (g (h y)) = y := by
      obtain ⟨w,hw,wye⟩ := (show y ∈ (projPt ∘ g) '' U from im.symm ▸ hxy)
      change projPt (g w) = y at wye
      rw [← wye,inv _ hw]
    have yz := allLifts hQ (hol.2.2 _ (wu hw)).1 (by rw [ey]; exact hy.2)
    obtain ⟨v,hv,av⟩ := (show h y ∈ a '' T by rw [img]; exact ⟨hw,yz⟩)
    refine ⟨v,hv,?_⟩
    change projPt (g (a v)) = y
    rw [av,ey]
  · exact P.continuous.comp_continuousOn (c.mono fun _ h => ⟨h.1.1,h.2.1⟩)
  · intro v hv
    change P (h (projPt (g (a v)))) = v
    rw [inv _ (map v hv),ea _ hv]
  intro v hv
  change Function.Injective (fderiv ℝ ((projPt ∘ g) ∘ a) v)
  have df : DifferentiableAt ℝ (projPt ∘ g) (a v) :=
    ((contDiffOn_projPt n).differentiableOn (by simp [CInf]) |>.differentiableAt
      (isOpen_ne.mem_nhds (hol.2.2 _ (map v hv)).1)).comp _
      ((hol.2.1.differentiableAt (hol.1.mem_nhds (map v hv))).restrictScalars ℝ)
  rw [fderiv_comp _ df ((da.differentiableAt (ot.mem_nhds hv)).restrictScalars ℝ)]
  exact (inj _ (map v hv)).comp (slice_rank P ot da ea hv)
end
end

section
section
open Filter Topology Set
open scoped InnerProductSpace

private theorem isotropicDir {d : ℕ}
    (H : (Fin (d+2) → ℂ) →L[ℂ] (Fin (d+2) → ℂ) →L[ℂ] ℂ) :
    ∃ v, v ≠ 0 ∧ H v v = 0 := by
  let e : Fin (d+2) → ℂ := Pi.single 0 1
  let f : Fin (d+2) → ℂ := Pi.single 1 1
  by_cases ha : H e e = 0
  · exact ⟨e, by simp [e], ha⟩
  let b := H e f + H f e
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim (H e e) b (H f f)) (n := 2) (by decide)
  let t := (-b + s) / (2 * H e e)
  have ht := (quadratic_eq_zero_iff ha (by simpa [pow_two] using hs.symm :
      discrim (H e e) b (H f f) = s * s) t).2 (Or.inl rfl)
  refine ⟨t • e + f, ?_, ?_⟩
  · intro hz
    have := congrFun hz 1
    simp [e, f] at this
  · simp
    dsimp [b] at ht
    linear_combination ht

private theorem hessNorm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℂ 2 f x) (v : E) :
    iteratedFDeriv ℝ 2 (fun y => ‖f y‖^2) x ![v,v] =
      2 * ((⟪f x, fderiv ℂ (fderiv ℂ f) x v v⟫_ℂ).re + ‖fderiv ℂ f x v‖^2) := by
  let := InnerProductSpace.rclikeToReal ℂ F
  have hf₁ := (hf.differentiableAt (by decide)).hasFDerivAt
  have hf₂ := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have hg := (hf.restrict_scalars ℝ).norm_sq ℂ
  have hi := (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have heq : (fun y => fderiv ℝ (fun z => ‖f z‖^2) y v) =ᶠ[𝓝 x]
      fun y => 2 * ⟪f y, fderiv ℂ f y v⟫_ℝ := by
    filter_upwards [hf.eventually (by decide)] with y hy
    rw [((hy.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv]
    simp
  have hleft := hi.hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))
  have hright := (((hf₁.restrictScalars ℝ).inner ℝ
    ((hf₂.clm_apply (hasFDerivAt_const v x (𝕜 := ℂ))).restrictScalars ℝ))).const_mul (2 : ℝ)
  have h := hleft.unique (hright.congr_of_eventuallyEq heq)
  rw [iteratedFDeriv_two_apply]
  have hx := DFunLike.congr_fun h v
  simp [fderivInnerCLM_apply] at hx
  simpa [real_inner_eq_re_inner ℂ] using hx

theorem planeNormSq {d : ℕ} {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {f : (Fin (d+2) → ℂ) → F} {x : Fin (d+2) → ℂ}
    (hf : ContDiffAt ℂ 2 f x) (hi : Function.Injective (fderiv ℂ f x)) :
    ∃ T : ℂ →L[ℂ] (Fin (d+2) → ℂ), ∀ v : ℂ, v ≠ 0 →
      0 < iteratedFDeriv ℝ 2 (fun y => ‖f y‖^2) x ![T v,T v] := by
  let L := innerSL ℂ (f x)
  let D := fderiv ℂ (fderiv ℂ f) x
  obtain ⟨w, hw, hz⟩ := isotropicDir ((ContinuousLinearMap.compL ℂ _ _ _ L) ∘L D)
  change ⟪f x, D w w⟫_ℂ = 0 at hz
  refine ⟨ContinuousLinearMap.toSpanSingleton ℂ w, fun v hv => ?_⟩
  rw [hessNorm hf]
  have hn := hi.ne (smul_ne_zero hv hw)
  rw [map_zero] at hn
  change 0 < 2 * ((⟪f x, D (v • w) (v • w)⟫_ℂ).re + ‖fderiv ℂ f x (v • w)‖^2)
  have hzero : ⟪f x, D (v • w) (v • w)⟫_ℂ = 0 := by simp [hz]
  rw [hzero, Complex.zero_re, zero_add]
  positivity

private theorem branchedScale {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E → ℂ} {x : E} (ha : ContDiffAt ℂ 2 a x) (ha₀ : a x ≠ 0) (m : ℕ) :
    ∃ c : E → ℂ, ContDiffAt ℂ 2 c x ∧ c x = 1 ∧ ∀ y, c y ^ (m+1) = a x / a y := by
  let t : ℂ := ((m+1:ℕ) : ℂ)⁻¹
  have hp : DifferentiableOn ℂ (fun z : ℂ => z ^ t) Complex.slitPlane :=
    fun z hz => ((show DifferentiableAt ℂ (fun w : ℂ => w) z from differentiableAt_id).cpow_const hz).differentiableWithinAt
  have hd : ContDiffAt ℂ 2 (fun z : ℂ => z ^ t) (a x / a x) :=
    (hp.contDiffOn Complex.isOpen_slitPlane).contDiffAt
      (Complex.isOpen_slitPlane.mem_nhds (by rw [div_self ha₀]; exact Complex.one_mem_slitPlane))
  refine ⟨fun y => (a x / a y) ^ t, ?_, ?_, ?_⟩
  · have hq : ContDiffAt ℂ 2 (fun y => a x / a y) x := contDiffAt_const.div ha ha₀
    exact hd.comp (f := fun y => a x / a y) x hq
  · simp [div_self ha₀]
  · intro y
    rw [← Complex.cpow_mul_nat, show t * ((m+1:ℕ) : ℂ) = 1 from inv_mul_cancel₀
      (by exact_mod_cast Nat.succ_ne_zero m), Complex.cpow_one]

theorem ratioPlane {n d m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {π : (Fin (n+1) → ℂ) → V} {g : (Fin (d+2) → ℂ) → (Fin (n+1) → ℂ)}
    {a : (Fin (d+2) → ℂ) → ℂ} {x : Fin (d+2) → ℂ}
    (hp : ∀ (c : ℂ), c ≠ 0 → ∀ z, π (c • z) = π z)
    (hπ : DifferentiableAt ℝ π (g x))
    (hg : ContDiffAt ℂ 2 g x) (ha : ContDiffAt ℂ 2 a x)
    (hg₀ : g x ≠ 0) (ha₀ : a x ≠ 0) (hi : Function.Injective (fderiv ℝ (π ∘ g) x)) :
    let f := fun y => ‖a y‖^2 / (∑ i, ‖g y i‖^2)^(m+1)
    ∃ G : (Fin (d+2) → ℂ) → ℝ, ContDiffAt ℝ 2 G x ∧
      (∃ T : ℂ →L[ℝ] (Fin (d+2) → ℂ), ∀ v : ℂ, v ≠ 0 →
        0 < iteratedFDeriv ℝ 2 G x ![T v,T v]) ∧ ∀ᶠ y in 𝓝 x, f y < f x ↔ G x < G y := by
  intro f
  obtain ⟨c, hc, hx, he⟩ := branchedScale ha ha₀ m
  let J := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n+1) => ℂ)
  let F := fun y => J.symm (c y • g y)
  have hF : ContDiffAt ℂ 2 F x := J.symm.comp_contDiffAt_iff.mpr (hc.smul hg)
  have hJ : J (F x) = g x := by simp [F, hx]
  have h₀ : F x ≠ 0 := by intro h; apply hg₀; rw [← hJ, h, map_zero]
  have heq : (π ∘ g) =ᶠ[𝓝 x] (π ∘ J) ∘ F := by
    filter_upwards [hc.continuousAt.eventually_ne (by rw [hx]; exact one_ne_zero)] with y hy
    simp [F, hp (c y) hy]
  have hj : DifferentiableAt ℝ (π ∘ J) (F x) :=
    (show DifferentiableAt ℝ π (J (F x)) by rwa [hJ]).comp _
      (J.differentiableAt.restrictScalars ℝ)
  have hinj : Function.Injective (fderiv ℂ F x) := by
    rw [heq.fderiv_eq, fderiv_comp x hj ((hF.differentiableAt (by decide)).restrictScalars ℝ),
      ((hF.differentiableAt (by decide)).hasFDerivAt.restrictScalars ℝ).fderiv] at hi
    intro y z hyz
    apply hi
    exact congrArg (fderiv ℝ (π ∘ J) (F x)) hyz
  obtain ⟨T, hT⟩ := planeNormSq hF hinj
  refine ⟨fun y => ‖F y‖^2, (hF.restrict_scalars ℝ).norm_sq ℂ, ⟨T.restrictScalars ℝ, hT⟩, ?_⟩
  have form : ∀ y, a y ≠ 0 → f y = ‖a x‖^2 / (‖F y‖^2)^(m+1) := by
    intro y hy
    have hn : ‖J.symm (g y)‖^2 = ∑ i, ‖g y i‖^2 := EuclideanSpace.norm_sq_eq _
    dsimp [F, f]
    rw [map_smul, norm_smul, mul_pow, hn, mul_pow, pow_right_comm ‖c y‖,
      ← norm_pow (c y), he, norm_div, div_pow, div_mul_eq_div_div]
    congr 1
    field_simp
  filter_upwards [ha.continuousAt.eventually_ne ha₀, hF.continuousAt.eventually_ne h₀] with y hy hy'
  rw [form y hy, form x ha₀, div_lt_div_iff_of_pos_left (by positivity) (by positivity)
    (by positivity), pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega)]
end
section
open Filter Topology Set Metric

def HasBridge {V : Type} [TopologicalSpace V] (x : V) (L : Set V) : Prop :=
  x ∈ closure L ∧ ∃ W : Set V, IsOpen W ∧ x ∈ W ∧
    ∀ y ∈ W ∩ L, ∀ z ∈ W ∩ L,
      ∃ K ⊆ L, IsCompact K ∧ IsPreconnected K ∧ y ∈ K ∧ z ∈ K

private theorem bridge_chart {E V : Type} [TopologicalSpace E] [TopologicalSpace V]
    {U : Set E} {X O : Set V} {F : E → V} {h : V → E} {x : V}
    (ho : IsOpen O) (hx : x ∈ X ∩ O) (hF : ContinuousOn F U)
    (hi : F '' U = X ∩ O) (hh : ContinuousOn h (X ∩ O))
    (hleft : ∀ u ∈ U, h (F u) = u)
    {L : Set V} (hL : L ⊆ X) {S : Set E}
    (hs : S ⊆ U) (hmap : MapsTo F S L)
    (hback : ∀ᶠ u in 𝓝 (h x), F u ∈ L → u ∈ S)
    (hb : HasBridge (h x) S) : HasBridge x L := by
  have hinv : ∀ y ∈ X ∩ O, h y ∈ U ∧ F (h y) = y := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ : y ∈ F '' U := hi.symm ▸ hy
    rw [hleft u hu]
    exact ⟨hu, rfl⟩
  obtain ⟨hcl, W, hw, hxw, hpath⟩ := hb
  constructor
  · have hcl' := ((hF (h x) (hinv x hx).1).mono hs).mem_closure hcl hmap
    rwa [(hinv x hx).2] at hcl'
  obtain ⟨A,hA,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hh x hx).preimage_mem_nhdsWithin (inter_mem (hw.mem_nhds hxw) hback))
  obtain ⟨B, hBA, hB, hxb⟩ := _root_.mem_nhds_iff.mp hA
  refine ⟨B ∩ O, hB.inter ho, ⟨hxb, hx.2⟩, ?_⟩
  have hboth : ∀ y ∈ (B ∩ O) ∩ L, h y ∈ W ∩ S ∧ F (h y) = y := by
    intro y hy
    have hy' : y ∈ X ∩ O := ⟨hL hy.2, hy.1.2⟩
    have heq := (hinv y hy').2
    have ha := hsub (show y ∈ A ∩ (X ∩ O) from ⟨hBA hy.1.1, hy'⟩)
    exact ⟨⟨ha.1, ha.2 (by rw [heq]; exact hy.2)⟩, heq⟩
  intro y hy z hz
  obtain ⟨K, hks, hkc, hkp, hyk, hzk⟩ := hpath (h y) (hboth y hy).1 (h z) (hboth z hz).1
  have hc := hF.mono (hks.trans hs)
  exact ⟨F '' K, (hmap.mono_left hks).image_subset, hkc.image_of_continuousOn hc,
    hkp.image F hc, ⟨h y, hyk, (hboth y hy).2⟩, ⟨h z, hzk, (hboth z hz).2⟩⟩

theorem bridge_from_ratio {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace V]
    {U : Set E} {X O : Set V} {F : E → V} {h : V → E} {x : V}
    (hu : IsOpen U) (ho : IsOpen O) (hx : x ∈ X ∩ O) (hF : ContinuousOn F U)
    (hi : F '' U = X ∩ O) (hh : ContinuousOn h (X ∩ O))
    (hleft : ∀ u ∈ U, h (F u) = u)
    {f : V → ℝ} (hc : ContinuousAt (f ∘ F) (h x))
    (hp : 0 < f x → ∃ G : E → ℝ, ContDiffAt ℝ 2 G (h x) ∧
      (∃ T : ℂ →L[ℝ] E, ∀ v : ℂ, v ≠ 0 →
        0 < iteratedFDeriv ℝ 2 G (h x) ![T v,T v]) ∧
        ∀ᶠ y in 𝓝 (h x), f (F y) < f x ↔ G (h x) < G y)
    (rise : ∀ (u : E) (A : Set E), IsOpen A → u ∈ A →
      ∀ G : E → ℝ, ContDiffOn ℝ 2 G A → ∀ T : ℂ →L[ℝ] E,
        (∀ v : ℂ, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 G u ![T v,T v]) →
        HasBridge u {z | z ∈ A ∧ G u < G z})
    (t : ℝ) (ht : 0 < t) (hle : f x ≤ t) :
    HasBridge x {z | z ∈ X ∧ f z < t} := by
  have hinv : h x ∈ U ∧ F (h x) = x := by
    obtain ⟨u, hu', he⟩ : x ∈ F '' U := hi.symm ▸ hx
    rw [← he, hleft u hu']
    exact ⟨hu', rfl⟩
  have fx : ∀ u ∈ U, F u ∈ X := fun u hw =>
    (show F u ∈ X ∩ O from hi ▸ mem_image_of_mem F hw).1
  rcases hle.lt_or_eq with hlt|rfl
  · have hsmall : ∀ᶠ u in 𝓝 (h x), u ∈ U ∧ f (F u) < t :=
      (eventually_mem_set.mpr (hu.mem_nhds hinv.1)).and
        (hc.eventually (gt_mem_nhds (by simpa [Function.comp, hinv.2] using hlt :
          (f ∘ F) (h x) < t)))
    obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.eventually_iff.mp hsmall
    refine bridge_chart ho hx hF hi hh hleft (fun _ h => h.1)
      (S := closedBall (h x) r) (fun u hu' => (hr' hu').1)
      (fun u hu' => ⟨fx u (hr' hu').1, (hr' hu').2⟩) ?_ ?_
    · exact (eventually_mem_set.mpr (closedBall_mem_nhds _ hr)).mono fun _ h _ => h
    · exact ⟨subset_closure (mem_closedBall_self hr.le), univ, isOpen_univ, mem_univ _,
        fun y hy z hz => ⟨_, Subset.rfl, isCompact_closedBall _ _,
          (convex_closedBall _ _).isPreconnected, hy.2, hz.2⟩⟩
  obtain ⟨G,hG,⟨T,hT⟩,heq⟩ := hp ht
  obtain ⟨A,hA,ha,hxa⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hu.mem_nhds hinv.1) ((hG.eventually (by decide)).and heq))
  refine bridge_chart ho hx hF hi hh hleft (fun _ h => h.1)
    (S := {z | z ∈ A ∧ G (h x) < G z}) (fun u h => (hA h.1).1)
    (fun u h => ⟨fx u (hA h.1).1, (hA h.1).2.2.mpr h.2⟩) ?_
    (rise _ _ ha hxa G (fun u h => (hA h).2.1.contDiffWithinAt) T hT)
  filter_upwards [ha.mem_nhds hxa] with u hu' h
  exact ⟨hu', (hA hu').2.2.mp h.2⟩
end
section
open Set Topology Metric Filter

lemma uniform_dir {A : Type} [TopologicalSpace A] {D : Set ℂ} (cD : IsCompact D)
    (P : A × ℂ → Prop) {x : A}
    (h : ∀ v ∈ D, ∀ᶠ p in 𝓝 (x,v), P p) :
    ∀ᶠ y in 𝓝 x, ∀ v ∈ D, P (y,v) := by
  have sub : ({x} : Set A) ×ˢ D ⊆ interior {p | P p} := by
    rintro ⟨y,v⟩ ⟨rfl : y = x,hv⟩
    exact mem_interior_iff_mem_nhds.mpr (h v hv)
  obtain ⟨U,V,oU,_,subU,subV,b⟩ :=
    generalized_tube_lemma isCompact_singleton cD isOpen_interior sub
  filter_upwards [oU.mem_nhds (subU (mem_singleton _))] with y hy v hv
  exact interior_subset (b (show (y,v) ∈ U ×ˢ V from ⟨hy,subV hv⟩))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {g : E → ℝ}

lemma ray_rise (hu : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {y v : E} {r : ℝ}
    (hr : 0 < r) (h0 : 0 ≤ fderiv ℝ g y v)
    (h : ∀ s ∈ Icc (0 : ℝ) r,
      y + s • v ∈ U ∧ 0 < fderiv ℝ (fderiv ℝ g) (y + s • v) v v) :
    g y < g (y + r • v) := by
  let l := fun s : ℝ => y + s • v
  have ld (s : ℝ) : HasDerivAt l v s := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id' s).smul_const v).const_add y)
  have df : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hu (by norm_num)
  let d := fun s : ℝ => fderiv ℝ g (l s) v
  have d1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) : HasDerivAt (g ∘ l) (d s) s :=
    ((hg.differentiableOn (by norm_num) (l s) (h s hs).1).differentiableAt
      (hu.mem_nhds (h s hs).1)).hasFDerivAt.comp_hasDerivAt s (ld s)
  have d2 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) :
      HasDerivAt d (fderiv ℝ (fderiv ℝ g) (l s) v v) s := by
    have H := ((df.differentiableOn (by norm_num) (l s) (h s hs).1).differentiableAt
      (hu.mem_nhds (h s hs).1)).hasFDerivAt.comp_hasDerivAt s (ld s)
    simpa only [map_zero,add_zero] using! H.clm_apply (hasDerivAt_const s v)
  have md : StrictMonoOn d (Icc (0 : ℝ) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (d2 s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [(d2 s (interior_subset hs)).deriv]
    exact (h s (interior_subset hs)).2
  have mg : StrictMonoOn (g ∘ l) (Icc (0 : ℝ) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (d1 s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [(d1 s (interior_subset hs)).deriv]
    have hzero : 0 ≤ d 0 := by simpa [d,l] using h0
    exact hzero.trans_lt (md (left_mem_Icc.mpr hr.le) (interior_subset hs)
      ((interior_Icc (a:=0) (b:=r)) ▸ hs : s ∈ Ioo (0:ℝ) r).1)
  simpa [l] using mg (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr

lemma choose_dir {x : E} (hu : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 2 g U)
    (T : ℂ →L[ℝ] E) :
    ∃ D : Set ℂ, IsCompact D ∧ IsConnected D ∧
      (∀ v ∈ D, v ≠ 0 ∧ 0 ≤ fderiv ℝ g x (T v)) ∧
      ∀ᶠ y in 𝓝 x, ∃ v ∈ D, 0 ≤ fderiv ℝ g y (T v) := by
  by_cases h : ∃ v : ℂ, 0 < fderiv ℝ g x (T v)
  · obtain ⟨v,hv⟩ := h
    have hn : v ≠ 0 := by intro e; simp [e] at hv
    refine ⟨{v},isCompact_singleton,isConnected_singleton,by simpa using And.intro hn hv.le,?_⟩
    have df : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hu (by norm_num)
    have c : ContinuousAt (fun y => fderiv ℝ g y (T v)) x :=
      (df.continuousOn.continuousAt (hu.mem_nhds hx)).clm_apply continuousAt_const
    filter_upwards [continuousAt_const.eventually_lt c hv] with y hy
    exact ⟨v,mem_singleton _,hy.le⟩
  push Not at h
  refine ⟨sphere 0 1,isCompact_sphere _ _,isConnected_sphere (by simp) _ (by norm_num),?_,?_⟩
  · intro v hv
    have hh := h (-v)
    simp only [map_neg,neg_nonpos] at hh
    exact ⟨by intro e; simp [e] at hv,hh⟩
  · refine Eventually.of_forall fun y => ?_
    rcases le_total 0 (fderiv ℝ g y (T 1)) with hf|hf
    · exact ⟨1,by simp,hf⟩
    · exact ⟨-1,by simp,by simpa using hf⟩

lemma uniform_ray {x : E} (hu : IsOpen U) (hx : x ∈ U) (hg : ContDiffOn ℝ 2 g U)
    (T : ℂ →L[ℝ] E)
    (ht : ∀ v : ℂ, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 g x ![T v,T v])
    {D : Set ℂ} (cD : IsCompact D) (nD : ∀ v ∈ D, v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ y in 𝓝 x, ∀ v ∈ D, 0 ≤ fderiv ℝ g y (T v) →
      ∀ s ∈ Icc (0:ℝ) r, y + s • T v ∈ U ∧ (0 < s → g y < g (y + s • T v)) := by
  let a := fun p : (E × ℝ) × ℂ => p.1.1 + p.1.2 • T p.2
  let d := fun p : (E × ℝ) × ℂ => fderiv ℝ (fderiv ℝ g) (a p) (T p.2) (T p.2)
  have df : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hu (by norm_num)
  have d2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ g)) U := df.fderiv_of_isOpen hu (by norm_num)
  have h : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ v ∈ D, a (p,v) ∈ U ∧ 0 < d (p,v) := by
    refine uniform_dir cD (fun p => a p ∈ U ∧ 0 < d p) ?_
    intro v hv
    let p := ((x,(0:ℝ)),v)
    have ca : ContinuousAt a p := by unfold a; fun_prop
    have xa : a p = x := by simp [a,p]
    have ua : U ∈ 𝓝 (a p) := hu.mem_nhds (xa.symm ▸ hx)
    have ct : ContinuousAt (fun q : (E × ℝ) × ℂ => T q.2) p := by fun_prop
    have cd : ContinuousAt d p :=
      (((d2.continuousOn.continuousAt ua).comp ca).clm_apply ct).clm_apply ct
    have dp : 0 < d p := by
      unfold d
      rw [xa]
      have pos := ht v (nD v hv)
      rw [iteratedFDeriv_two_apply] at pos
      exact pos
    exact (ca.eventually (show ∀ᶠ z in 𝓝 (a p), z ∈ U from ua)).and
      (continuousAt_const.eventually_lt cd dp)
  obtain ⟨Y,hy,I,hi,H⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,ri⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi
  refine ⟨r,hr,?_⟩
  filter_upwards [hy] with y yY v hv pos s hs
  have hn : ∀ l ∈ Icc (0:ℝ) r, (y + l • T v ∈ U ∧
      0 < fderiv ℝ (fderiv ℝ g) (y + l • T v) (T v) (T v)) := by
    intro l hl
    have ll : l ∈ closedBall (0:ℝ) r := by
      rw [mem_closedBall, Real.dist_eq, sub_zero,abs_of_nonneg hl.1]
      exact hl.2
    exact H (show (y,l) ∈ Y ×ˢ I from ⟨yY,ri ll⟩) v hv
  exact ⟨(hn s hs).1,fun hs' => ray_rise hu hg hs' pos fun l hl =>
    hn l ⟨hl.1,hl.2.trans hs.2⟩⟩

end

/-- At a point with a positive Hessian plane, the strict superlevel is locally joined.
A compact connected family of directions rises strictly at the centre and contains
a direction of nonnegative first derivative at every nearby point. Endpoints of
all these short segments lie together in a compact connected subset. -/
lemma local_rise {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} {U : Set E}
    (hu : IsOpen U) (hx : x ∈ U) {g : E → ℝ} (hg : ContDiffOn ℝ 2 g U)
    (T : ℂ →L[ℝ] E) (ht : ∀ v : ℂ, v ≠ 0 → 0 < iteratedFDeriv ℝ 2 g x ![T v,T v])
    {b : ℝ} (hb : b ≤ g x) :
    let L := {z | z ∈ U ∧ b < g z}
    x ∈ closure L ∧ ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W ∩ L, ∀ z ∈ W ∩ L,
        ∃ K ⊆ L, IsCompact K ∧ IsPreconnected K ∧ y ∈ K ∧ z ∈ K := by
  intro L
  obtain ⟨D,cD,kD,d0,near⟩ := choose_dir hu hx hg T
  obtain ⟨r,hr,ray⟩ := uniform_ray hu hx hg T ht cD fun v hv => (d0 v hv).1
  have cent : ∀ v ∈ D, ∀ s ∈ Ioc (0:ℝ) r, x + s • T v ∈ L := by
    intro v hv s hs
    have h := ray.self_of_nhds v hv (d0 v hv).2 s ⟨hs.1.le,hs.2⟩
    exact ⟨h.1,hb.trans_lt (h.2 hs.1)⟩
  constructor
  · rw [_root_.mem_closure_iff]
    intro W oW xW
    obtain ⟨v,hv⟩ := kD.nonempty
    have c : Continuous (fun s : ℝ => x + s • T v) := by fun_prop
    have h : ∀ᶠ s : ℝ in 𝓝[>] 0, x + s • T v ∈ W :=
      (c.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ))).eventually
        (oW.mem_nhds (by simpa using xW))
    have lo : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, s < r := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hr)
    obtain ⟨s,sw,hs,hs'⟩ := (h.and (lo.and hi)).exists
    exact ⟨_,sw,cent v hv s ⟨hs,hs'.le⟩⟩
  let F := fun p : E × ℂ => p.1 + r • T p.2
  have cf : Continuous F := by unfold F; fun_prop
  have endpoints : ∀ᶠ y in 𝓝 x, ∀ v ∈ D, F (y,v) ∈ L := by
    refine uniform_dir cD (fun p => F p ∈ L) ?_
    intro v hv
    have h : F (x,v) ∈ L := cent v hv r ⟨hr,le_rfl⟩
    have hn := hu.mem_nhds h.1
    exact cf.continuousAt.eventually ((show ∀ᶠ y in 𝓝 (F (x,v)), y ∈ U from hn).and
      (continuousAt_const.eventually_lt (hg.continuousOn.continuousAt hn) h.2))
  obtain ⟨δ,hδ,H⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (endpoints.and (near.and ray))
  let B := closedBall x δ
  let C := F '' (B ×ˢ D)
  have cc : IsCompact C := ((isCompact_closedBall x δ).prod cD).image cf
  have kc : IsPreconnected C :=
    ((convex_closedBall x δ).isPreconnected.prod kD.2).image F cf.continuousOn
  have sub : C ⊆ L := by
    rintro _ ⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩
    exact (H hy).1 v hv
  have connect : ∀ y ∈ ball x δ ∩ L, ∃ K ⊆ L, IsCompact K ∧ IsPreconnected K ∧
      y ∈ K ∧ (C ∩ K).Nonempty := by
    intro y hy
    have yb := ball_subset_closedBall hy.1
    obtain ⟨v,hv,hv'⟩ := (H yb).2.1
    let a := fun s : ℝ => y + s • T v
    have ca : Continuous a := by unfold a; fun_prop
    refine ⟨a '' Icc 0 r,?_,isCompact_Icc.image ca,isPreconnected_Icc.image a ca.continuousOn,
      ⟨0,left_mem_Icc.mpr hr.le,by simp [a]⟩,
      ⟨a r,⟨(y,v),⟨yb,hv⟩,rfl⟩,r, right_mem_Icc.mpr hr.le,rfl⟩⟩
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with hs0|hs0
    · simpa [a,← hs0] using hy.2
    have h := (H yb).2.2 v hv hv' s hs
    exact ⟨h.1,hy.2.2.trans (h.2 hs0)⟩
  refine ⟨ball x δ,isOpen_ball,mem_ball_self hδ,?_⟩
  intro y hy z hz
  obtain ⟨A,sA,cA,kA,ya,p,pc,pa⟩ := connect y hy
  obtain ⟨B',sB,cB,kB,zb,q,qc,qb⟩ := connect z hz
  exact ⟨C ∪ A ∪ B',union_subset (union_subset sub sA) sB,(cc.union cA).union cB,
    (kc.union p pc pa kA).union q (Or.inl qc) qb kB,Or.inl (Or.inr ya),Or.inr zb⟩
end
section
open Set Topology

/-- A positive sublevel cannot join two components if every point at the joining
height is approached by just one local piece of the strict sublevel. -/
lemma mountain {E : Type} [TopologicalSpace E] [T2Space E] {X : Set E}
    (hc : IsCompact X) (hx : IsConnected X) {f : E → ℝ}
    (hcont : ContinuousOn f X) (hnn : ∀ x ∈ X, 0 ≤ f x)
    (loc : ∀ t : ℝ, 0 < t → ∀ x ∈ X, f x ≤ t →
      let L := {z | z ∈ X ∧ f z < t}
      x ∈ closure L ∧ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U ∩ L, ∀ z ∈ U ∩ L,
          ∃ K ⊆ L, IsCompact K ∧ IsPreconnected K ∧ y ∈ K ∧ z ∈ K) :
    IsConnected {x | x ∈ X ∧ f x = 0} := by
  classical
  constructor
  · obtain ⟨x,hx',hm⟩ := hc.exists_isMinOn hx.nonempty hcont
    refine ⟨x,hx',le_antisymm (le_of_not_gt ?_) (hnn x hx')⟩
    intro h
    obtain ⟨y,_,hy,hy'⟩ := _root_.mem_closure_iff.mp (loc (f x) h x hx' le_rfl).1
      univ isOpen_univ (mem_univ _)
    exact hy'.not_ge (hm hy)
  rintro U V hU hV cov ⟨a,⟨ha,fa⟩,au⟩ ⟨b,⟨hb,fb⟩,bv⟩
  by_contra sep
  let S := fun r : ℝ => {x ∈ X | f x ≤ r}
  have sc : ∀ r, IsCompact (S r) := fun r =>
    hc.of_isClosed_subset (hc.isClosed.isClosed_le hcont continuousOn_const) fun _ h => h.1
  let linked := fun (r : ℝ) (y : E) => ∀ A B : Set E, IsOpen A → IsOpen B →
    Disjoint A B → S r ⊆ A ∪ B → a ∈ A → y ∈ B → False
  let bad := {r : ℝ | 0 ≤ r ∧ linked r b}
  have ne : bad.Nonempty := by
    obtain ⟨p,hp,hm⟩ := hc.exists_isMaxOn hx.nonempty hcont
    refine ⟨f p,hnn p hp,?_⟩
    intro A B oA oB dis cover aA bB
    obtain ⟨z,_,za,zb⟩ := hx.2 A B oA oB
      (fun x h => cover ⟨h,hm h⟩) ⟨a,ha,aA⟩ ⟨b,hb,bB⟩
    exact disjoint_left.mp dis za zb
  let t := sInf bad
  have inf : ∀ r ∈ bad, t ≤ r := fun _ hr => csInf_le ⟨0,fun _ h => h.1⟩ hr
  have ht : 0 ≤ t := le_csInf ne fun _ h => h.1
  have join : linked t b := by
    intro A B oA oB dis cover aA bB
    by_cases hh : (X \ (A ∪ B)).Nonempty
    · obtain ⟨z,hz,hm⟩ := (hc.diff (oA.union oB)).exists_isMinOn hh
        (hcont.mono sdiff_subset)
      have hz' : t < f z := lt_of_not_ge fun h => hz.2 (cover ⟨hz.1,h⟩)
      obtain ⟨r,hbad,hr⟩ := exists_lt_of_csInf_lt ne hz'
      exact hbad.2 A B oA oB dis
        (fun y hy => by_contra fun h => hr.not_ge ((hm ⟨hy.1,h⟩).trans hy.2)) aA bB
    obtain ⟨z,_,za,zb⟩ := hx.2 A B oA oB
      (fun y hy => by_contra fun h => hh ⟨y,hy,h⟩) ⟨a,ha,aA⟩ ⟨b,hb,bB⟩
    exact disjoint_left.mp dis za zb
  rcases ht.eq_or_lt with h | h
  · have eq : S t = {x | x ∈ X ∧ f x = 0} := by
      ext x
      exact ⟨fun q => ⟨q.1, (q.2.trans h.ge).antisymm (hnn x q.1)⟩,
        fun q => ⟨q.1,q.2.le.trans ht⟩⟩
    have clU : S t ∩ U = S t \ V := by
      rw [eq]
      exact Set.ext fun z => ⟨fun hz => ⟨hz.1,fun hz' => sep ⟨z,hz.1,hz.2,hz'⟩⟩,
        fun hz => ⟨hz.1,(cov hz.1).resolve_right hz.2⟩⟩
    have clV : S t ∩ V = S t \ U := by
      rw [eq]
      exact Set.ext fun z => ⟨fun hz => ⟨hz.1,fun hz' => sep ⟨z,hz.1,hz',hz.2⟩⟩,
        fun hz => ⟨hz.1,(cov hz.1).resolve_left hz.2⟩⟩
    have dis : Disjoint (S t ∩ U) (S t ∩ V) := by
      rw [clU]
      exact disjoint_left.mpr fun _ hz hz' => hz.2 hz'.2
    obtain ⟨A,B,oA,oB,subA,subB,d⟩ := SeparatedNhds.of_isCompact_isCompact
      (clU.symm ▸ (sc t).diff hV) (clV.symm ▸ (sc t).diff hU) dis
    rw [eq] at subA subB
    apply join A B oA oB d _ (subA ⟨⟨ha,fa⟩,au⟩) (subB ⟨⟨hb,fb⟩,bv⟩)
    rw [eq]
    exact fun z hz => (cov hz).imp (fun h' => subA ⟨hz,h'⟩) (fun h' => subB ⟨hz,h'⟩)
  let L := {z | z ∈ X ∧ f z < t}
  let R := {z : E | ∃ r : ℝ, 0 ≤ r ∧ r < t ∧ linked r z}
  have aR : a ∈ L ∩ R := ⟨⟨ha,fa.trans_lt h⟩,0,le_rfl,h,
    fun _ _ _ _ d _ aA aB => disjoint_left.mp d aA aB⟩
  have bR : b ∈ L \ R := ⟨⟨hb,fb.trans_lt h⟩, by
    rintro ⟨r,hr,hr',hrb⟩
    exact hr'.not_ge (inf r ⟨hr,hrb⟩)⟩
  have sL : closure L ⊆ S t := closure_minimal (fun x hx' => ⟨hx'.1,hx'.2.le⟩) (sc _).isClosed
  have dis : Disjoint (closure (L ∩ R)) (closure (L \ R)) := by
    apply disjoint_left.mpr
    intro x hx1 hx2
    have xs := sL (closure_mono inter_subset_left hx1)
    obtain ⟨W,oW,xW,hw⟩ := (loc t h x xs.1 xs.2).2
    obtain ⟨y,yW,yL,r,hr,hr',hry⟩ := _root_.mem_closure_iff.mp hx1 W oW xW
    obtain ⟨z,zW,zL,zR⟩ := _root_.mem_closure_iff.mp hx2 W oW xW
    obtain ⟨K,kL,hK,cK,yk,zk⟩ := hw y ⟨yW,yL⟩ z ⟨zW,zL⟩
    obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn ⟨y,yk⟩ (hcont.mono fun w hw' => (kL hw').1)
    refine zR ⟨max r (f p),hr.trans (le_max_left _ _),max_lt hr' (kL hp).2,?_⟩
    intro A B oA oB d cover aA zB
    have ksub : K ⊆ A ∪ B := fun w kw => cover ⟨(kL kw).1,(hm kw).trans (le_max_right _ _)⟩
    have yA : y ∈ A := (ksub yk).resolve_right fun yB => hry A B oA oB d
      (fun w hw' => cover ⟨hw'.1,hw'.2.trans (le_max_left _ _)⟩) aA yB
    obtain ⟨w,_,wa,wb⟩ := cK A B oA oB ksub ⟨y,yk,yA⟩ ⟨z,zk,zB⟩
    exact disjoint_left.mp d wa wb
  obtain ⟨A,B,oA,oB,subA,subB,d⟩ := SeparatedNhds.of_isCompact_isCompact
    ((sc t).of_isClosed_subset isClosed_closure (closure_mono inter_subset_left |>.trans sL))
    ((sc t).of_isClosed_subset isClosed_closure (closure_mono sdiff_subset |>.trans sL)) dis
  apply join A B oA oB d _ (subA (subset_closure aR)) (subB (subset_closure bR))
  have eq : L = (L ∩ R) ∪ (L \ R) := by ext; simp
  intro x xS
  have xL : x ∈ closure L := (loc t h x xS.1 xS.2).1
  rw [eq,closure_union] at xL
  exact xL.imp (fun q => subA q) (fun q => subB q)
end
section
open Filter Topology Set OMA.S_wp_hodge_conjecture
open MvPolynomial (eval)

private lemma polynomial_v (n : ℕ) (Q : MvPolynomial (Fin (n+1)) ℂ)
    (z : Fin (n+1) → ℂ) : ContDiffAt ℂ 2 (fun v => eval v Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiffAt_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact a.mul ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) i).contDiff.contDiffAt)

private theorem norm_on_proj {n m : ℕ} {Q : MvPolynomial (Fin (n+1)) ℂ}
    (hq : Q.IsHomogeneous (m+1)) :
    ∃ f : HSpace n → ℝ, ∀ z, z ≠ 0 →
      f (projPt z) = ‖eval z Q‖^2 / (∑ i, ‖z i‖^2)^(m+1) := by
  classical
  let pick := fun x : HSpace n =>
    if h : ∃ z, z ≠ 0 ∧ projPt z = x then h.choose else 0
  refine ⟨fun x => ‖eval (pick x) Q‖^2 / (∑ i, ‖pick x i‖^2)^(m+1), ?_⟩
  intro z hz
  have h : ∃ w, w ≠ 0 ∧ projPt w = projPt z := ⟨z, hz, rfl⟩
  have hp : pick (projPt z) ≠ 0 ∧ projPt (pick (projPt z)) = projPt z := by
    unfold pick
    split
    · exact h.choose_spec
    · contradiction
  obtain ⟨c, hc, he⟩ := exists_smul_of_projPt_eq hp.1 hz hp.2
  have hv : (∑ i, ‖(c • z) i‖^2) = ‖c‖^2 * ∑ i, ‖z i‖^2 := by
    simp [mul_pow, Finset.mul_sum]
  dsimp only
  rw [he, eval_smul hq, hv, norm_mul, norm_pow, mul_pow, mul_pow, pow_right_comm ‖c‖,
    mul_div_mul_left _ _ (by positivity)]

theorem divisor_connected {n d : ℕ} {X : Set (HSpace n)}
    (hs : SmoothProj n (d+2) X) (hc : IsCompact X) (m : ℕ)
    (Q : MvPolynomial (Fin (n+1)) ℂ) (hq : Q.IsHomogeneous (m+1)) :
    IsConnected {x | x ∈ X ∧ ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z Q = 0} := by
  obtain ⟨f,hf⟩ := norm_on_proj hq
  have rep : ∀ x ∈ X, ∃ z, z ≠ 0 ∧ projPt z = x := by
    intro x hx
    obtain ⟨_,_,eq⟩ := hs.1
    obtain ⟨z,hz,he,_⟩ := (eq x).mp hx
    exact ⟨z,hz,he⟩
  have hv : ∀ z, z ≠ 0 → (f (projPt z) = 0 ↔ eval z Q = 0) := by
    intro z hz
    rw [hf z hz, div_eq_zero_iff]
    simp [pow_ne_zero (m+1) (projPt_denom_pos hz).ne']
  have target : {x | x ∈ X ∧ ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z Q = 0} =
      {x | x ∈ X ∧ f x = 0} := by
    ext x
    constructor
    · rintro ⟨hx,z,hz,rfl,he⟩
      exact ⟨hx, (hv z hz).mpr he⟩
    · rintro ⟨hx,he⟩
      obtain ⟨z,hz,rfl⟩ := rep x hx
      exact ⟨hx,z,hz,rfl,(hv z hz).mp he⟩
  rw [target]
  have aux : ∀ x ∈ X, ContinuousWithinAt f X x ∧
      ∀ t : ℝ, 0 < t → f x ≤ t → HasBridge x {z | z ∈ X ∧ f z < t} := by
    intro x hx
    obtain ⟨U,O,g,h,⟨hu,hg,hz⟩,ho,hxo,hi,hh,hl,hinj⟩ := hs.2.2 x hx
    let F := projPt ∘ g
    change F '' U = X ∩ O at hi
    have inv : ∀ y ∈ X ∩ O, h y ∈ U ∧ F (h y) = y := by
      intro y hy
      obtain ⟨v,hv',rfl⟩ : y ∈ F '' U := hi.symm ▸ hy
      rw [show h (F v) = v from hl v hv']
      exact ⟨hv',rfl⟩
    have hx' : x ∈ X ∩ O := ⟨hx,hxo⟩
    have ux := (inv x hx').1
    have ex := (inv x hx').2
    have dg : ContDiffAt ℂ 2 g (h x) := by
      simpa using (JetHol.differentiableOn_complex_contDiffOn_nat 2 hu hg).contDiffAt
        (hu.mem_nhds ux)
    have hd : ∀ u ∈ U, DifferentiableAt ℝ projPt (g u) := fun u hu' =>
      ((contDiffOn_projPt n).differentiableOn (by decide) _ (hz u hu').1).differentiableAt
        (isOpen_ne.mem_nhds (hz u hu').1)
    have hF : ContinuousOn F U := fun y hy =>
      (hd y hy).continuousAt.comp_continuousWithinAt (hg.continuousOn y hy)
    let a := fun u => eval (g u) Q
    have da : ContDiffAt ℂ 2 a (h x) := (polynomial_v n Q _).comp _ dg
    let q := fun y => ‖a y‖^2 / (∑ i, ‖g y i‖^2)^(m+1)
    have hq' : (f ∘ F) =ᶠ[𝓝 (h x)] q := by
      filter_upwards [hu.mem_nhds ux] with y hy using hf (g y) (hz y hy).1
    have hc' : ContinuousAt (f ∘ F) (h x) := by
      refine ContinuousAt.congr ?_ hq'.symm
      have cv : Continuous (fun z : Fin (n+1) → ℂ => (∑ i, ‖z i‖^2)^(m+1)) := by fun_prop
      exact (da.continuousAt.norm.pow 2).div (cv.continuousAt.comp dg.continuousAt)
        (pow_ne_zero _ (projPt_denom_pos (hz _ ux).1).ne')
    refine ⟨?_, ?_⟩
    · apply (continuousWithinAt_inter (ho.mem_nhds hxo)).mp
      refine (hc'.comp_continuousWithinAt (hh x hx')).congr ?_ ?_
      · intro y hy
        simp only [Function.comp_apply, (inv y hy).2]
      · simp only [Function.comp_apply, ex]
    intro t ht hle
    refine bridge_from_ratio hu ho hx' hF hi hh hl hc' ?_
      (fun _ _ hu' hu'' _ hG T hT => local_rise hu' hu'' hG T hT le_rfl) t ht hle
    intro hfx
    have ha : a (h x) ≠ 0 := by
      intro he
      have hh' : f (F (h x)) = 0 := (hv _ (hz _ ux).1).mpr he
      rw [ex] at hh'
      exact hfx.ne' hh'
    obtain ⟨G,hG,hT,he⟩ := ratioPlane (m:=m) (fun _ h => projPt_smul h)
      (hd _ ux) dg da (hz _ ux).1 ha (hinj _ ux)
    refine ⟨G,hG,hT,?_⟩
    have he' : f x = q (h x) := by rw [← hq'.eq_of_nhds, Function.comp_apply, ex]
    filter_upwards [he,hq'] with y h1 h2
    change f (F y) = q y at h2
    rw [h2,he']
    exact h1
  refine mountain hc hs.2.1 (fun x hx => (aux x hx).1) ?_
    (fun t ht x hx hle => (aux x hx).2 t ht hle)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep x hx
  rw [hf z hz]
  positivity
end
end
end PrescribedSection
end

open PrescribedSection OMA.S_wp_hodge_conjecture

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro n d X sm W hw r m F hf hb hj
  obtain ⟨Q,hQ,hW,good⟩ := jetGlobal n d X sm W hw r m F hf hb hj
  have hc := divisor_connected sm (isCompact_of_projAlg sm.1) m Q hQ
  exact ⟨_, fun _ h => h.1, smooth_section sm hQ hc good, fun x hx => ⟨hw hx,hW x hx⟩⟩

import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1_H2_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H3.R1.H2.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H3.R1.H2.R1
-- Credit: @vince-gonzalez

/-!
# Local conservation and approximate charges give the Ward identity

1. The difference of two windows around the same field is a test supported away from all fields. So local
   conservation and integration by parts make the flux independent of the window (`flux_eq`).
2. A window stays a window when the fields move a little (`window_near`), and the flux through its edge is
   continuous in the positions of the fields (`flux_cont`).
3. The derivative of the correlation is continuous too. So the error of the identity is continuous, and it
   is at most ε somewhere in each open set, for each ε. So it is zero (`ward`).
-/


section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section

namespace OMA.YMGap.Conservation


section calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of a derivative of a compactly supported function vanishes. -/
lemma integral_deriv_zero (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → ℂ}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (v : E) : ∫ x, fderiv ℝ F x v ∂μ = 0 := by
  have hd : Continuous fun x => fderiv ℝ F x v :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ F x v := hc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (𝕜 := ℂ)
    (f := fun _ : E => (1 : ℂ)) (g := F) (v := v) (by simp)
    (by simpa using hd.integrable_of_hasCompactSupport hdc)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
    (by fun_prop) (fun x _ => hF.differentiable (by simp) x)
  simpa using h

/-- A test function times a function which is smooth near its support. -/
lemma smooth_mul {G f : E → ℂ} {U : Set E} (hU : IsOpen U) (hG : ContDiff ℝ ∞ G)
    (hs : tsupport G ⊆ U) (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ fun x => G x * f x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hG.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have h0 : (fun x => G x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)] with y hy
      rw [hy]
      simp
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- Integration by parts against a function which is smooth near the support of the test. -/
lemma by_parts (μ : Measure E) [μ.IsAddHaarMeasure] {G f : E → ℂ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (hs : tsupport G ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (v : E) :
    Integrable (fun x => fderiv ℝ G x v * f x) μ ∧ Integrable (fun x => G x * fderiv ℝ f x v) μ ∧
    ∫ x, fderiv ℝ G x v * f x ∂μ = -∫ x, G x * fderiv ℝ f x v ∂μ := by
  have hG' : ContDiff ℝ ∞ fun x => fderiv ℝ G x v :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hc' : HasCompactSupport fun x => fderiv ℝ G x v := hc.fderiv_apply (𝕜 := ℝ) v
  have hs' : tsupport (fun x => fderiv ℝ G x v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hf' : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) U :=
    (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
  have i1 : Integrable (fun x => fderiv ℝ G x v * f x) μ :=
    (smooth_mul hU hG' hs' hf).continuous.integrable_of_hasCompactSupport hc'.mul_right
  have i2 : Integrable (fun x => G x * fderiv ℝ f x v) μ :=
    (smooth_mul hU hG hs hf').continuous.integrable_of_hasCompactSupport hc.mul_right
  refine ⟨i1, i2, ?_⟩
  have h := integral_deriv_zero μ (smooth_mul hU hG hs hf) hc.mul_right v
  have e : ∀ x, fderiv ℝ (fun x => G x * f x) x v =
      fderiv ℝ G x v * f x + G x * fderiv ℝ f x v := by
    intro x
    by_cases hx : x ∈ U
    · rw [fderiv_fun_mul (hG.differentiable (by simp) x)
        ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · have hn := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)
      have h0 : (fun x => G x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hn] with y hy
        rw [hy]
        simp
      rw [h0.fderiv_eq, hn.fderiv_eq, hn.eq_of_nhds]
      simp
  simp_rw [e] at h
  rw [integral_add i1 i2] at h
  exact eq_neg_of_add_eq_zero_left h

end calculus

lemma partial_sub {χ φ : Spacetime → ℝ} (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) (a : Axis)
    (y : Spacetime) : Maxwell.partialD a (fun y => χ y - φ y) y =
      Maxwell.partialD a χ y - Maxwell.partialD a φ y := by
  unfold Maxwell.partialD
  rw [fderiv_fun_sub (hχ.differentiable (by simp) y) (hφ.differentiable (by simp) y)]
  rfl

/-- A translation window exists around the first of finitely many distinct points. -/
lemma exists_window {n : ℕ} (x : Points (n + 1)) (hx : x ∈ WilsonFamily.separated (n + 1)) :
    ∃ χ, TranslationWindow x χ := by
  have hx : ∀ i : Fin n, x i.succ ≠ x 0 := fun i h => (Fin.succ_ne_zero i) (hx h)
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : Fin n, r < dist (x i.succ) (x 0) := by
    refine eventually_all.2 fun i => ?_
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (dist_pos.2 (hx i)))
  obtain ⟨r, hr, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr0
  let b : ContDiffBump (x 0) := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, b.eventuallyEq_one, fun i hi => ?_⟩
  rw [b.tsupport_eq] at hi
  exact absurd (mem_closedBall.1 hi) (not_le.2 (hr i))

section

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Points away from finitely many given ones. -/
def away {n : ℕ} (x : Points n) : Set Spacetime := {y | ∀ i, y ≠ x i}

lemma away_open {n : ℕ} (x : Points n) : IsOpen (away x) := by
  have : away x = ⋂ i, {y | y ≠ x i} := by ext; simp [away]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_ne

lemma cons_separated {n : ℕ} {x : Points n} (hx : x ∈ WilsonFamily.separated n) {y : Spacetime}
    (hy : y ∈ away x) :
    (WithLp.toLp 2 (Fin.cons y x.ofLp) : Points (n + 1)) ∈ WilsonFamily.separated (n + 1) := by
  change Function.Injective (Fin.cons y x.ofLp : Fin (n + 1) → Spacetime)
  refine Fin.cons_injective_iff.2 ⟨?_, hx⟩
  rintro ⟨i, hi⟩
  exact hy i hi.symm

end

end OMA.YMGap.Conservation

end
end

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace OMA.YMGap.LocalWard
open OMA.YMGap.Conservation (by_parts smooth_mul away away_open cons_separated partial_sub)
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The flux of a stress tensor through the edge of a window. -/
def flux (p : Option T.Character) (s : Axis → Axis → T.Field 4) {n : ℕ} (f : Fin (n + 1) → T.Tag) (b : Axis)
    (χ : Spacetime → ℝ) (x : Points (n + 1)) : ℂ :=
  ∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T p s f x a b y

lemma stress_smooth (hU : T.Reconstructed) (p : Option T.Character) (s : Axis → Axis → T.Field 4)
    {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)}
    (hx : x ∈ WilsonFamily.separated (n + 1)) (a b : Axis) :
    ContDiffOn ℝ ∞ (stressCorrelation T p s f x a b) (away x) := by
  refine (hU.smooth p (Fin.cons ⟨4, s a b⟩ f)).comp (ContDiff.contDiffOn ?_) fun y hy => cons_separated hx hy
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1 + 1) => Spacetime).symm.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]; exact contDiff_id
  · simpa using contDiff_const

lemma partial_smooth {χ : Spacetime → ℝ} (h : ContDiff ℝ ∞ χ) (a : Axis) :
    ContDiff ℝ ∞ fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

lemma partial_compact {χ : Spacetime → ℝ} (h : HasCompactSupport χ) (a : Axis) :
    HasCompactSupport fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) :=
  (h.fderiv_apply (𝕜 := ℝ) _).comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)

/-- Derivatives of windows are supported away from all points. -/
lemma edge_away {n : ℕ} {x : Points (n + 1)} {χ : Spacetime → ℝ} (hχ : TranslationWindow x χ) (a : Axis) :
    tsupport (fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ)) ⊆ away x := by
  intro y hy i hi
  subst hi
  revert hy
  refine Fin.cases ?_ (fun i => ?_) i
  · refine notMem_tsupport_iff_eventuallyEq.2 ?_
    filter_upwards [hχ.2.2.1.eventuallyEq_nhds] with y hy
    simp [Maxwell.partialD, hy.fderiv_eq]
  · refine notMem_tsupport_iff_eventuallyEq.2 ?_
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 (hχ.2.2.2 i)).eventuallyEq_nhds] with y hy
    simp [Maxwell.partialD, hy.fderiv_eq]

lemma edge_int (hU : T.Reconstructed) (p : Option T.Character) (s : Axis → Axis → T.Field 4)
    {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)} (hx : x ∈ WilsonFamily.separated (n + 1))
    {χ : Spacetime → ℝ} (hχ : TranslationWindow x χ) (a b : Axis) :
    Integrable fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T p s f x a b y :=
  (smooth_mul (away_open x) (partial_smooth hχ.1 a) (edge_away hχ a)
    (stress_smooth T hU p s f hx a b)).continuous.integrable_of_hasCompactSupport (partial_compact hχ.2.1 a).mul_right

/-- Local conservation makes the flux independent of the window. -/
lemma flux_eq (hU : T.Reconstructed) (p : Option T.Character) (s : Axis → Axis → T.Field 4)
    {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)} (hx : x ∈ WilsonFamily.separated (n + 1)) (b : Axis)
    (hc : ∀ y, (∀ i, y ≠ x i) → ∑ a, Maxwell.partialD a (stressCorrelation T p s f x a b) y = 0)
    {χ φ : Spacetime → ℝ} (hχ : TranslationWindow x χ) (hφ : TranslationWindow x φ) :
    flux T p s f b χ x = flux T p s f b φ x := by
  let η : Spacetime → ℝ := fun y => χ y - φ y
  have hη : ContDiff ℝ ∞ η := hχ.1.sub hφ.1
  have hηc : HasCompactSupport η := hχ.2.1.sub hφ.2.1
  have hηx : tsupport η ⊆ away x := fun y hy i hi => by
    subst hi
    revert hy
    refine Fin.cases ?_ (fun i => ?_) i
    · refine notMem_tsupport_iff_eventuallyEq.2 ?_
      filter_upwards [hχ.2.2.1, hφ.2.2.1] with y h1 h2
      simp [η, h1, h2]
    · refine notMem_tsupport_iff_eventuallyEq.2 ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (hχ.2.2.2 i), notMem_tsupport_iff_eventuallyEq.1 (hφ.2.2.2 i)] with y h1 h2
      simp [η, h1, h2]
  let G : Spacetime → ℂ := fun y => (η y : ℂ)
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hη
  have hG' : HasCompactSupport G := hηc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have hGx : tsupport G ⊆ away x := (tsupport_comp_subset (g := fun r : ℝ => (r : ℂ)) (by simp) η).trans hηx
  have hdG : ∀ a y, fderiv ℝ G y (EuclideanSpace.single a 1) = ((Maxwell.partialD a η y : ℝ) : ℂ) := fun a y => by
    have := (Complex.ofRealCLM.hasFDerivAt.comp y (hη.differentiable (by simp) y).hasFDerivAt).fderiv
    change fderiv ℝ G y = _ at this
    rw [this]; rfl
  have hb := fun a => by_parts volume (away_open x) hG hG' hGx (stress_smooth T hU p s f hx a b) (EuclideanSpace.single a 1)
  have h1 : ∑ a, ∫ y, ((Maxwell.partialD a η y : ℝ) : ℂ) * stressCorrelation T p s f x a b y = 0 := by
    have h2 : ∀ a, ∫ y, ((Maxwell.partialD a η y : ℝ) : ℂ) * stressCorrelation T p s f x a b y =
        -∫ y, G y * fderiv ℝ (stressCorrelation T p s f x a b) y (EuclideanSpace.single a 1) := fun a => by
      have := (hb a).2.2
      simp_rw [hdG] at this
      exact this
    simp_rw [h2]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun a _ => (hb a).2.1, neg_eq_zero]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    change ∑ a, G y * fderiv ℝ (stressCorrelation T p s f x a b) y (EuclideanSpace.single a 1) = 0
    rw [← Finset.mul_sum]
    by_cases hy : y ∈ tsupport G
    · have := hc y (hGx hy)
      simp only [Maxwell.partialD] at this
      rw [this, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have h3 : flux T p s f b χ x - flux T p s f b φ x = 0 := by
    rw [← h1]
    simp only [flux]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_sub (edge_int T hU p s f hx hχ a b) (edge_int T hU p s f hx hφ a b)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [partial_sub hχ.1 hφ.1]
    push_cast; ring
  exact sub_eq_zero.1 h3

/-- A window stays a window when the points move a little. -/
lemma window_near {n : ℕ} {x : Points (n + 1)} {χ : Spacetime → ℝ} (hχ : TranslationWindow x χ) :
    ∀ᶠ y in 𝓝 x, TranslationWindow y χ := by
  have hc : ∀ i, Continuous fun y : Points (n + 1) => y i := fun i => PiLp.continuous_apply _ _ i
  have h1 := (hc 0).continuousAt.eventually hχ.2.2.1.eventuallyEq_nhds
  have h2 : ∀ᶠ y : Points (n + 1) in 𝓝 x, ∀ i : Fin n, y i.succ ∉ tsupport χ := eventually_all.2 fun i =>
    (hc i.succ).continuousAt.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds (hχ.2.2.2 i))
  filter_upwards [h1, h2] with y a b using ⟨hχ.1, hχ.2.1, a, b⟩

/-- The flux through the edge of a fixed window is continuous in the points. -/
lemma flux_cont (hU : T.Reconstructed) (p : Option T.Character) (s : Axis → Axis → T.Field 4)
    {n : ℕ} (f : Fin (n + 1) → T.Tag) {x : Points (n + 1)} (hx : x ∈ WilsonFamily.separated (n + 1)) (b : Axis)
    {χ : Spacetime → ℝ} (hχ : TranslationWindow x χ) : ContinuousAt (flux T p s f b χ) x := by
  refine tendsto_finsetSum _ fun a _ => ?_
  let G : Spacetime → ℂ := fun y => ((Maxwell.partialD a χ y : ℝ) : ℂ)
  have hG : Continuous G := (partial_smooth hχ.1 a).continuous
  have hK : IsCompact (tsupport G) := partial_compact hχ.2.1 a
  let j : Points (n + 1) × Spacetime → Points (n + 1 + 1) := fun q => WithLp.toLp 2 (Fin.cons q.2 q.1.ofLp)
  have hj : Continuous j := by
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1 + 1) => Spacetime).symm.continuous.comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]; exact continuous_snd
    · simp only [Fin.cons_succ]; exact (PiLp.continuous_apply _ _ i).comp continuous_fst
  have hWo : IsOpen (j ⁻¹' (WilsonFamily.separated (n + 1 + 1) : Set (Points (n + 1 + 1)))) := (WilsonFamily.separated (n + 1 + 1)).isOpen.preimage hj
  obtain ⟨u, v, hu, hv, hxu, hKv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := x)) hK hWo (by
    rintro ⟨x', y⟩ ⟨h1, h2⟩
    obtain rfl : x' = x := h1
    exact cons_separated hx (edge_away hχ a h2))
  have hco : ContinuousOn (fun q : Points (n + 1) × Spacetime => G q.2 * stressCorrelation T p s f q.1 a b q.2) (u ×ˢ univ) := by
    rintro ⟨x', y⟩ ⟨h1, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hy : y ∈ tsupport G
    · have h2 : j (x', y) ∈ (WilsonFamily.separated (n + 1 + 1) : Set (Points (n + 1 + 1))) := huv ⟨h1, hKv hy⟩
      have h3 := (hU.smooth p (Fin.cons ⟨4, s a b⟩ f)).continuousOn.continuousAt ((WilsonFamily.separated (n + 1 + 1)).isOpen.mem_nhds h2)
      exact (hG.comp continuous_snd).continuousAt.mul (ContinuousAt.comp (g := T.correlation p (Fin.cons ⟨4, s a b⟩ f)) (f := j) h3 hj.continuousAt)
    · have h2 : ∀ᶠ q : Points (n + 1) × Spacetime in 𝓝 (x', y), (0 : ℂ) = G q.2 * stressCorrelation T p s f q.1 a b q.2 := by
        filter_upwards [continuous_snd.continuousAt.eventually ((isClosed_tsupport G).isOpen_compl.mem_nhds hy)] with q hq
        rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
      exact continuousAt_const.congr h2
  have h1 := continuousOn_integral_of_compact_support (μ := volume) (f := fun x' y => G y * stressCorrelation T p s f x' a b y) hK hco
    fun x' y _ hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  exact h1.continuousAt (hu.mem_nhds (hxu rfl))

/-- **Local conservation and an approximate charge on a dense set give the Ward identity.** -/
theorem ward (hU : T.Reconstructed) (p : Option T.Character) (s : Axis → Axis → T.Field 4)
    {n : ℕ} (f : Fin (n + 1) → T.Tag) (b : Axis)
    (hc : ∀ x : Points (n + 1), x ∈ WilsonFamily.separated (n + 1) → ∀ y, (∀ i, y ≠ x i) →
      ∑ a, Maxwell.partialD a (stressCorrelation T p s f x a b) y = 0)
    (hd : ∀ U : Set (Points (n + 1)), IsOpen U → U.Nonempty → ∀ ε : ℝ, 0 < ε →
      ∃ x ∈ U, x ∈ WilsonFamily.separated (n + 1) ∧ ∃ χ, TranslationWindow x χ ∧
        ‖-(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T p s f x a b y) -
          fderiv ℝ (T.correlation p f) x (PiLp.single 2 0 (EuclideanSpace.single b 1))‖ < ε)
    {x : Points (n + 1)} (hx : x ∈ WilsonFamily.separated (n + 1)) {χ : Spacetime → ℝ} (hχ : TranslationWindow x χ) :
    -(∑ a, ∫ y, ((Maxwell.partialD a χ y : ℝ) : ℂ) * stressCorrelation T p s f x a b y) =
      fderiv ℝ (T.correlation p f) x (PiLp.single 2 0 (EuclideanSpace.single b 1)) := by
  let Q : Points (n + 1) → ℂ := fun x => -flux T p s f b χ x - fderiv ℝ (T.correlation p f) x (PiLp.single 2 0 (EuclideanSpace.single b 1))
  have hso : IsOpen (WilsonFamily.separated (n + 1) : Set (Points (n + 1))) := (WilsonFamily.separated (n + 1)).isOpen
  have hQ : ContinuousAt Q x := by
    refine (flux_cont T hU p s f hx b hχ).neg.sub ?_
    exact (((hU.smooth p f).continuousOn_fderiv_of_isOpen hso (by simp)).clm_apply continuousOn_const).continuousAt (hso.mem_nhds hx)
  suffices h : Q x = 0 from sub_eq_zero.1 h
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 : ∀ᶠ y in 𝓝 x, ‖Q y - Q x‖ < ε / 2 := by
    have := (hQ.sub (continuousAt_const : ContinuousAt (fun _ => Q x) x)).norm
    exact this.eventually (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨U, hUs, hUo, hxU⟩ := _root_.mem_nhds_iff.1 (h1.and (window_near hχ))
  obtain ⟨y, hyU, hys, φ, hφ, hy⟩ := hd U hUo ⟨x, hxU⟩ (ε / 2) (half_pos hε)
  obtain ⟨h2, h3⟩ := hUs hyU
  have h4 : ‖Q y‖ < ε / 2 := by
    have e := flux_eq T hU p s f hys b (hc y hys) h3 hφ
    change ‖-flux T p s f b χ y - _‖ < _
    rw [e]; exact hy
  have h5 : ‖Q x‖ ≤ ‖Q y‖ + ‖Q y - Q x‖ := by
    have := norm_sub_le (Q y) (Q y - Q x)
    rwa [sub_sub_cancel] at this
  linarith

end OMA.YMGap.LocalWard
end
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H3_R1_H2_R1.H2 :=
  fun _ _ T hU s p _ f b hc hd _ hx _ hχ =>
  ⟨fun a => OMA.YMGap.LocalWard.edge_int T hU p s f hx hχ a b, OMA.YMGap.LocalWard.ward T hU p s f b hc hd hx hχ⟩

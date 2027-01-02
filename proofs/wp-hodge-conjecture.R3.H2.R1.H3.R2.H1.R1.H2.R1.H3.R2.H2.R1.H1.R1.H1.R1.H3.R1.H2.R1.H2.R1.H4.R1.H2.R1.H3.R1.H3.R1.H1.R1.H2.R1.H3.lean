import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
-- Credit: @drdedge. Rank condition proposed by @Zihanbubu in #421832.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421832
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.lean#L24638-L24703

/-!
# First jets of equations through smooth supports

We take regular equations with common degree and multiply each by every
linear coordinate. On the base, one nonzero coordinate preserves the
rank of the differential. The kernel on a chart, with the radial line
added back, embeds into the tangent space of the affine cone over the
support. Away from the base, one block of the new system is a nonzero
scalar times the entire lift, giving an injective augmented differential.
No algebraicity hypothesis on the ambient set is needed for this part.
-/

-- Credit: @matthewalbert-tech and @Baseball6438 for the projective lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.lean
namespace OMA.R_wp_hodge_conjecture_R2

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
open scoped BigOperators
section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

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
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_union {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push Not at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

end Projective
section TopCase

theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [h, ↓reduceIte]
    fun_prop

theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · simp [M, h]

/-- Port of @Baseball6438's theorem: d+1 generic hyperplanes miss a smooth d-dimensional X. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

end TopCase
end OMA.R_wp_hodge_conjecture_R2


-- Credit: @William7743 for the regular equations, analytic charts and tangent comparison.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400606
-- The following dependency slice follows the notation of the regular equations argument.

noncomputable section

namespace SupportDimension
open Set Filter
open scoped Topology
variable {𝕜 E F : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem inverse_patch {f : E → F} {x : E} {e : E ≃L[𝕜] F}
    (smooth : ContDiffAt 𝕜 1 f x) (diff : HasFDerivAt f (e : E →L[𝕜] F) x) :
    ∃ g : F → E, g (f x) = x ∧ ContDiffAt 𝕜 1 g (f x) ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ (∀ᶠ u in 𝓝 x, g (f u) = u) := by
  let : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have st := smooth.hasStrictFDerivAt' diff one_ne_zero
  let h := st.toOpenPartialHomeomorph f
  have pt : h.symm (f x) = x := st.localInverse_apply_image
  refine ⟨h.symm,pt,?_,st.eventually_right_inverse,st.eventually_left_inverse⟩
  apply h.contDiffAt_symm (f₀' := e) st.image_mem_toOpenPartialHomeomorph_target
  · rw [pt]
    exact diff
  · rw [pt]
    exact smooth
end SupportDimension

namespace SupportDimension
open OMA.S_wp_hodge_conjecture
open scoped Topology NNReal

lemma complex_derivative_lipschitz {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u₀ : HChartSpace d} (hu₀ : u₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall u₀ r ⊆ U ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ g) (Metric.closedBall u₀ r) := by
  obtain ⟨R, hRpos, hRsub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let r₀ : ℝ := R / 2
  have hr₀pos : 0 < r₀ := by positivity
  have hr₀sub : Metric.closedBall u₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp only [r₀]; linarith : r₀ < R)).trans hRsub
  have hcomp : IsCompact (Metric.closedBall u₀ r₀) := isCompact_closedBall u₀ r₀
  have hcont : ContinuousOn g (Metric.closedBall u₀ r₀) :=
    (hg.continuousOn).mono hr₀sub
  obtain ⟨M₀, hM₀⟩ := (hcomp.image_of_continuousOn hcont.norm).bddAbove
  let M : ℝ := max M₀ 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hM : ∀ w ∈ Metric.closedBall u₀ r₀, ‖g w‖ ≤ M := fun w hw =>
    le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  have hfd_bound : ∀ u ∈ Metric.closedBall u₀ (r₀ / 2), ‖fderiv ℂ g u‖ ≤ 2 * M / r₀ := by
    intro u hu
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let γ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v₁)
      have hmaps : ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 2), u + z • v₁ ∈ Metric.closedBall u₀ r₀ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 2 + r₀ / 2 := by linarith
          _ = r₀ := by ring
      have hγ_on : DifferentiableOn ℂ γ (Metric.closedBall 0 (r₀ / 2)) :=
        hg.comp ((differentiable_const u).add (differentiable_id.smul_const v₁)).differentiableOn
          (fun z hz => hr₀sub (hmaps z hz))
      have hγ_diff : DiffContOnCl ℂ γ (Metric.ball 0 (r₀ / 2)) := by
        refine ⟨hγ_on.mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact hγ_on.continuousOn
      have hderiv_γ : HasDerivAt γ ((fderiv ℂ g u) v₁) 0 := by
        have hgu : HasFDerivAt g (fderiv ℂ g u) (u + (0 : ℂ) • v₁) := by
          have h1 : HasFDerivAt g (fderiv ℂ g u) u :=
            (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall
              (by linarith : r₀ / 2 ≤ r₀) hu)))).hasFDerivAt
          have h0eq : u + (0 : ℂ) • v₁ = u := by simp
          rwa [h0eq]
        have hline : HasDerivAt (fun z : ℂ => u + z • v₁) v₁ 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u
        exact hgu.comp_hasDerivAt 0 hline
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 2)
        (C := M) (by positivity) hγ_diff (fun z hz => hM _ (hmaps z (Metric.sphere_subset_closedBall hz)))
      rw [hderiv_γ.deriv] at hca
      have hscale : (fderiv ℂ g u) v = (‖v‖ : ℂ) • (fderiv ℂ g u) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]
        simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hle : M / (r₀ / 2) = 2 * M / r₀ := by ring
      rw [hle] at hca
      nlinarith
  have hg_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 2), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 2),
      ‖g u₁ - g u₂‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    have hhf : ∀ w ∈ Metric.closedBall u₀ (r₀ / 2),
        HasFDerivWithinAt g (fderiv ℂ g w) (Metric.closedBall u₀ (r₀ / 2)) w := fun w hw =>
      ((hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hw)))).hasFDerivAt).hasFDerivWithinAt
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hfd_bound
      (convex_closedBall u₀ (r₀ / 2)) hu₂ hu₁
  have hfd_lip : ∀ u₁ ∈ Metric.closedBall u₀ (r₀ / 4), ∀ u₂ ∈ Metric.closedBall u₀ (r₀ / 4),
      ‖fderiv ℂ g u₁ - fderiv ℂ g u₂‖ ≤ (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : HChartSpace d := (‖v‖⁻¹ : ℝ) • v
      have hv₁ : ‖v₁‖ = 1 := by
        simp [v₁, norm_smul, inv_mul_cancel₀ hvpos.ne']
      let δ : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u₁ + z • v₁) - g (u₂ + z • v₁)
      have hmaps : ∀ u ∈ Metric.closedBall u₀ (r₀ / 4), ∀ z ∈ Metric.closedBall (0 : ℂ) (r₀ / 4),
          u + z • v₁ ∈ Metric.closedBall u₀ (r₀ / 2) := by
        intro u hu z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        calc ‖u + z • v₁ - u₀‖ = ‖(u - u₀) + z • v₁‖ := by abel_nf
          _ ≤ ‖u - u₀‖ + ‖z • v₁‖ := norm_add_le _ _
          _ = ‖u - u₀‖ + ‖z‖ * 1 := by rw [norm_smul, hv₁]
          _ ≤ r₀ / 4 + r₀ / 4 := by linarith
          _ = r₀ / 2 := by ring
      have hδ_diff : DiffContOnCl ℂ δ (Metric.ball 0 (r₀ / 4)) := by
        have h1 : DifferentiableOn ℂ (fun z : ℂ => g (u₁ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₁).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₁ hu₁ z hz)))
        have h2 : DifferentiableOn ℂ (fun z : ℂ => g (u₂ + z • v₁)) (Metric.closedBall 0 (r₀ / 4)) :=
          hg.comp ((differentiable_const u₂).add (differentiable_id.smul_const v₁)).differentiableOn
            (fun z hz => hr₀sub (Metric.closedBall_subset_closedBall (by linarith) (hmaps u₂ hu₂ z hz)))
        refine ⟨(h1.sub h2).mono Metric.ball_subset_closedBall, ?_⟩
        rw [closure_ball (0 : ℂ) (by positivity)]
        exact (h1.sub h2).continuousOn
      have hderiv_δ : HasDerivAt δ ((fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁) 0 := by
        have h1 : HasDerivAt (fun z : ℂ => g (u₁ + z • v₁)) ((fderiv ℂ g u₁) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₁) (u₁ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₁)))).hasFDerivAt
            have h0eq : u₁ + (0 : ℂ) • v₁ = u₁ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₁ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₁
          exact hgu.comp_hasDerivAt 0 hline
        have h2 : HasDerivAt (fun z : ℂ => g (u₂ + z • v₁)) ((fderiv ℂ g u₂) v₁) 0 := by
          have hgu : HasFDerivAt g (fderiv ℂ g u₂) (u₂ + (0 : ℂ) • v₁) := by
            have ht := (hg.differentiableAt (hU.mem_nhds (hr₀sub (Metric.closedBall_subset_closedBall (by linarith) hu₂)))).hasFDerivAt
            have h0eq : u₂ + (0 : ℂ) • v₁ = u₂ := by simp
            rwa [h0eq]
          have hline : HasDerivAt (fun z : ℂ => u₂ + z • v₁) v₁ 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₁).const_add u₂
          exact hgu.comp_hasDerivAt 0 hline
        exact h1.sub h2
      have hbd_sph : ∀ z ∈ Metric.sphere (0 : ℂ) (r₀ / 4), ‖δ z‖ ≤ (2 * M / r₀) * ‖u₁ - u₂‖ := by
        intro z hz
        have h1 := hg_lip (u₁ + z • v₁) (hmaps u₁ hu₁ z (Metric.sphere_subset_closedBall hz))
          (u₂ + z • v₁) (hmaps u₂ hu₂ z (Metric.sphere_subset_closedBall hz))
        have hsub : (u₁ + z • v₁) - (u₂ + z • v₁) = u₁ - u₂ := by abel
        simpa [δ, hsub] using h1
      have hca := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r₀ / 4)
        (C := (2 * M / r₀) * ‖u₁ - u₂‖) (by positivity) hδ_diff hbd_sph
      rw [hderiv_δ.deriv] at hca
      have hscale : (fderiv ℂ g u₁ - fderiv ℂ g u₂) v = (‖v‖ : ℂ) • (fderiv ℂ g u₁ - fderiv ℂ g u₂) v₁ := by
        rw [← map_smul]; congr 1
        rw [Complex.coe_smul]; simp [v₁, smul_smul, mul_inv_cancel₀ hvpos.ne']
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      have hEq : (2 * M / r₀) * ‖u₁ - u₂‖ / (r₀ / 4) = (8 * M / r₀ ^ 2) * ‖u₁ - u₂‖ := by field_simp; ring
      rw [hEq] at hca
      nlinarith
  refine ⟨r₀ / 4, by positivity,
    (Metric.closedBall_subset_closedBall (by linarith : r₀ / 4 ≤ r₀)).trans hr₀sub,
    ⟨8 * M / r₀ ^ 2,by positivity⟩,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  exact hfd_lip u hu v hv

theorem complex_c1 {d n : ℕ} {U : Set (HChartSpace d)} (hU : IsOpen U)
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hg : DifferentiableOn ℂ g U)
    {u : HChartSpace d} (hu : u ∈ U) : ContDiffAt ℂ 1 g u := by
  obtain ⟨r,hr,sub,K,lip⟩ := complex_derivative_lipschitz hU hg hu
  refine contDiffAt_one_iff.mpr ⟨fderiv ℂ g,_,Metric.closedBall_mem_nhds u hr,
    lip.continuousOn,?_⟩
  exact fun v hv => (hg.differentiableAt (hU.mem_nhds (sub hv))).hasFDerivAt
end SupportDimension

namespace SupportDimension
open Set Filter
open scoped Topology NNReal ENNReal

lemma pointwise_dim {E F : Type} [MetricSpace E] [MetricSpace F] [SecondCountableTopology E]
    {s : Set E} (h : E → F) (bound : ∀ x ∈ s, ∃ C : ℝ,
      ∀ᶠ y in 𝓝[s] x, dist (h y) (h x) ≤ C * dist y x) :
    dimH (h '' s) ≤ dimH s := by
  let A (i : ℕ × ℕ) := {x ∈ s | ∀ y ∈ s, dist y x < 1 / ((i.2 : ℝ)+1) →
    dist (h y) (h x) ≤ i.1 * dist y x}
  have cover : s ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨C,b⟩ := bound _ hx
    obtain ⟨k,hk⟩ := exists_nat_gt C
    obtain ⟨r,hr,near⟩ := Metric.mem_nhdsWithin_iff.mp b
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt hr
    apply mem_iUnion.mpr
    refine ⟨(k,j),hx,fun y hy dist_lt => ?_⟩
    exact (near ⟨Metric.mem_ball.mpr (dist_lt.trans hj),hy⟩).trans
      (mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  refine (dimH_mono (image_mono cover)).trans ?_
  rw [image_iUnion,dimH_iUnion]
  refine iSup_le fun i => le_trans ?_ (dimH_mono (show A i ⊆ s from fun _ h => h.1))
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  let r := 1 / ((i.2 : ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  let V := Metric.ball x (r/2) ∩ A i
  have near : V ∈ 𝓝[A i] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))) self_mem_nhdsWithin
  refine ⟨(i.1 : ℝ≥0),V,near,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro u ⟨hu,au⟩ v ⟨hv,av⟩
  have lut : dist u x < r/2 := Metric.mem_ball.mp hu
  have lvt : dist x v < r/2 := by rw [dist_comm]; exact Metric.mem_ball.mp hv
  have lt : dist u v < r := (dist_triangle _ x _).trans_lt (by linarith)
  simpa only [NNReal.coe_natCast] using av.2 u au.1 lt
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]

theorem chart_dim_le {U : Set E} {s : Set F} (f : E → F) (h : F → E)
    (image : f '' U = s) (continuous : ContinuousOn h s)
    (ret : ∀ x ∈ U, h (f x) = x)
    (diff : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (inj : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    dimH U ≤ dimH s := by
  have inv (z) (hz : z ∈ s) : f (h z) = z := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [ret x hx]
  have inc : U ⊆ h '' s := fun x hx => ⟨f x, by rw [← image]; exact mem_image_of_mem _ hx,ret x hx⟩
  refine (dimH_mono inc).trans (pointwise_dim h ?_)
  intro z hz
  have hu : h z ∈ U := by
    rw [← image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rwa [ret x hx]
  obtain ⟨K,_,hk⟩ :=
    (fderiv ℝ f (h z)).toLinearMap.injective_iff_antilipschitz.mp (inj _ hu)
  have ind : Topology.IsInducing (fderiv ℝ f (h z)) :=
    hk.isInducing (fderiv ℝ f (h z)).continuous
  obtain ⟨C,b⟩ := ((diff _ hu).hasFDerivAt.isTheta_sub ind).isBigO_symm.bound
  refine ⟨C,?_⟩
  filter_upwards [(continuous z hz).eventually b,self_mem_nhdsWithin] with y hy ys
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [inv _ ys,inv _ hz] using hy
end SupportDimension

namespace SupportDimension
open MvPolynomial Cardinal Set
variable {I J F K : Type} [Field F] [Field K] [Algebra F K]

lemma span_tuple (t : J → K) :
    let S := Algebra.adjoin F (range t)
    let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
    Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := by
  intro S v
  constructor
  intro x
  have mem : x ∈ Algebra.adjoin F (range v) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨q,hq⟩ := (Algebra.adjoin_range_eq_range_aeval F t).le x.property
    refine ⟨q, Subtype.ext ?_⟩
    change S.val (aeval v q) = x.val
    rw [comp_aeval_apply]
    exact hq
  exact isAlgebraic_algebraMap (⟨x,mem⟩ : Algebra.adjoin F (range v))

lemma algebraic_tuple [Finite J] (t : J → K) (ht : ¬ AlgebraicIndependent F t)
    (y : I → K) (hy : ∀ i, IsAlgebraic (Algebra.adjoin F (range t)) (y i))
    (u : J → MvPolynomial I F) :
    ¬ AlgebraicIndependent F ((aeval y) ∘ u) := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let B := Subalgebra.algebraicClosure S K
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    (fun a b h => Subtype.ext (congrArg (Subtype.val : B → K) h))
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) S := span_tuple t
  have inside (p : MvPolynomial I F) : aeval y p ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact (B.restrictScalars F).algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hy i)
  intro hi
  let w : J → B := fun j => ⟨aeval y (u j), inside (u j)⟩
  have hw : AlgebraicIndependent F w :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) hi
  have bound := hw.cardinalMk_le_trdeg
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero] at bound
  have indep := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v bound).1
  exact ht (indep.map (f := S.val) Subtype.val_injective.injOn)

lemma algebraic_from_scale (t : J → K) (p : MvPolynomial J F)
    (hp : aeval (0 : J → K) p = 1) (z : K) (h : aeval (fun i => t i / z) p = 0) :
    IsAlgebraic (Algebra.adjoin F (range t)) z := by
  let S := Algebra.adjoin F (range t)
  let v : J → S := fun j => ⟨t j, Algebra.subset_adjoin (mem_range_self _)⟩
  let w : J → Polynomial S := fun j => Polynomial.C (v j) * Polynomial.X
  let r : Polynomial S := aeval w p
  have eq (u : K) : Polynomial.aeval u r = aeval (fun j => t j * u) p := by
    let φ := (Polynomial.aeval u : Polynomial S →ₐ[S] K).restrictScalars F
    change φ (aeval w p) = _
    rw [comp_aeval_apply]
    have e : (fun j => φ (w j)) = fun j => t j * u := by
      funext j
      change Polynomial.aeval u (Polynomial.C (v j) * Polynomial.X) = _
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [e]
  have hr : r ≠ 0 := by
    intro hz
    have e := eq 0
    rw [hz, map_zero, show (fun j => t j * (0 : K)) = 0 from funext fun _ => mul_zero _, hp] at e
    exact zero_ne_one e
  apply IsAlgebraic.inv_iff.mp
  exact ⟨r,hr, by rw [eq]; simpa only [div_eq_mul_inv] using h⟩

lemma countable_equations [Finite I] (P : I → MvPolynomial J K) :
    ∃ F : Subfield K, Countable F ∧
      ∃ Q : I → MvPolynomial J F, ∀ i, ∀ y : J → K, aeval y (Q i) = aeval y (P i) := by
  classical
  let S : Set K := ⋃ i, ((P i).coeffs : Set K)
  have finite : S.Finite := finite_iUnion fun i => Finset.finite_toSet _
  let F := Subfield.closure S
  have ct : Countable F := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.le_aleph0_iff_set_countable.mpr finite.countable) le_rfl))
  have lift (i : I) : P i ∈ range (MvPolynomial.map (algebraMap F K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, Subfield.subset_closure (mem_iUnion.mpr ⟨i,hc⟩)⟩,rfl⟩
  choose Q hQ using show ∀ i, ∃ q : MvPolynomial J F,
      MvPolynomial.map (algebraMap F K) q = P i from lift
  refine ⟨F,ct,Q,?_⟩
  intro i y
  rw [← hQ i, aeval_map_algebraMap]
end SupportDimension

namespace SupportDimension
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
section Avoidance
open MvPolynomial
open scoped Pointwise
variable {σ τ : Type}

theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem row_certificate {n k : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (p : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ)
      (L : Fin (k+1) × Fin (n+1) → ℂ), eval L p = 1 ∧
      ∀ T : Fin (k+1) × Fin (n+1) → ℂ, eval T p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, T (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (k+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,L,hp,?_⟩
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩
end Avoidance
end SupportDimension

namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n k : ℕ}

lemma column_equations {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ (L : Fin (k+1) × Fin (n+1) → ℂ) (P : Fin (n+1) → MvPolynomial (Fin (k+1)) ℂ),
      (∀ b, aeval (0 : Fin (k+1) → ℂ) (P b) = 1) ∧
      ∀ y, y ≠ 0 → projPt y ∈ Y →
      ∀ b, y b ≠ 0 → aeval (fun r => (∑ i, L (r,i) * y i) / y b) (P b) = 0 := by
  obtain ⟨p,L,one,good⟩ := row_certificate hY
  let V (b : Fin (n+1)) (ij : Fin (k+1) × Fin (n+1)) : MvPolynomial (Fin (k+1)) ℂ :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let T (b : Fin (n+1)) (u : Fin (k+1) → ℂ) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P (b) := aeval (V b) p
  have e (b) (u : Fin (k+1) → ℂ) : aeval u (P b) = eval (T b u) p := by
    unfold P
    rw [comp_aeval_apply, aeval_eq_eval]
    have eq : (fun ij => aeval u (V b ij)) = T b u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,T,h,aeval_eq_eval]
    rw [eq]
  refine ⟨L,P,?_,?_⟩
  · intro b
    rw [e, show T b 0 = L by funext ij; simp [T]]
    exact one
  intro y hy hmem b hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz y hy hmem
  apply hr
  simp only [T, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hb, sub_self]
end SupportDimension

namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n k : ℕ}

theorem coordinates_of_small {Y : Set (HSpace n)} (hY : SmallSupport n k Y) :
    ∃ F : Subfield ℂ, Countable F ∧
      ∀ z, z ≠ 0 → projPt z ∈ Y →
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v) := by
  obtain ⟨L,P,one,eq⟩ := column_equations hY
  obtain ⟨F,ct,Q,hQ⟩ := countable_equations P
  have unit (i) : aeval (0 : Fin (k+1) → ℂ) (Q i) = 1 := by rw [hQ,one]
  refine ⟨F,ct,?_⟩
  intro z hz hy b hb
  let y := fun i => z i / z b
  let t := fun r => ∑ i, L (r,i) * y i
  have yb : y b = 1 := div_self hb
  have ny : y ≠ 0 := by
    intro h
    rw [h,Pi.zero_apply] at yb
    exact zero_ne_one yb
  have my : projPt y ∈ Y := by
    have e : y = (z b)⁻¹ • z := by funext i; simp [y,div_eq_mul_inv,mul_comm]
    rwa [e,projPt_smul _ (inv_ne_zero hb)]
  have rel (i) (hi : y i ≠ 0) : aeval (fun j => t j / y i) (Q i) = 0 := by
    rw [hQ]
    exact eq y ny my i hi
  have dep : ¬ AlgebraicIndependent F t := by
    intro ht
    have h := rel b (yb.symm ▸ one_ne_zero)
    rw [yb, show (fun j => t j / 1) = t by funext; simp] at h
    have zero := ht.eq_zero_of_aeval_eq_zero _ h
    have impossible := unit b
    rw [zero, map_zero] at impossible
    exact zero_ne_one impossible
  have alg (i) : IsAlgebraic (Algebra.adjoin F (range t)) (y i) := by
    by_cases zero : y i = 0
    · rw [zero]; exact isAlgebraic_zero
    exact algebraic_from_scale t (Q i) (unit i) _ (rel i zero)
  exact algebraic_tuple t dep y alg
end SupportDimension

namespace SupportDimension
open MvPolynomial
variable {F : Type} [Field F] {K : Type} [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma eval_derivative (x : Fin n → K) (i : Fin n) (p : MvPolynomial (Fin n) F) :
    ∃ L : (Fin n → K) →L[K] K,
      HasStrictFDerivAt (fun y => aeval y p) L x ∧
      L (Pi.single i 1) = aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_, ?_⟩
    · simp only [aeval_C]
      exact hasStrictFDerivAt_const _ _
    · simp
  | add p q hp hq =>
    obtain ⟨P, dP, eP⟩ := hp
    obtain ⟨Q, dQ, eQ⟩ := hq
    refine ⟨P + Q, ?_, ?_⟩
    · simp only [map_add]
      exact dP.add dQ
    · simp only [_root_.add_apply, eP, eQ, map_add]
  | mul_X p j hp =>
    obtain ⟨P, dP, eP⟩ := hp
    let J : (Fin n → K) →L[K] K := ContinuousLinearMap.proj j
    have dJ : HasStrictFDerivAt (fun y : Fin n → K => y j) J x := J.hasStrictFDerivAt
    refine ⟨aeval x p • J + x j • P, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact dP.mul dJ
    · rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, eP, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : j = i
      · subst j
        simp [J, mul_comm, add_comm]
      · simp [J, h, Pi.single_eq_of_ne, mul_comm]
end SupportDimension

namespace SupportDimension
open MvPolynomial
variable {F K : Type} [Field F] [NontriviallyNormedField K] [Algebra F K] {n : ℕ}

lemma replace_bijective (i : Fin (n+1)) (x : Fin (n+1) → K)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → K) →L[K] ((Fin n → K) × K),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p)) L x ∧ Function.Bijective L := by
  obtain ⟨P, dP, eP⟩ := eval_derivative x i p
  let D : (Fin (n+1) → K) →L[K] (Fin n → K) :=
    ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))
  let T := (D.prod P).toLinearMap
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro u hu
    have h₁ : D u = 0 := congrArg Prod.fst hu
    have h₂ : P u = 0 := congrArg Prod.snd hu
    have he : u = u i • (Pi.single i 1 : Fin (n+1) → K) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hj
        exact congrFun h₁ a
    have hui : u i = 0 := by
      have hzero : P (u i • (Pi.single i 1 : Fin (n+1) → K)) = 0 :=
        (congrArg P he.symm).trans h₂
      rw [map_smul, eP, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_right hi
    exact he.trans (by rw [hui, zero_smul])
  have eqdim : Module.finrank K (Fin (n+1) → K) =
      Module.finrank K ((Fin n → K) × K) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  have sur : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim (f := T)).mp inj
  exact ⟨D.prod P,D.hasStrictFDerivAt.prodMk dP,inj,sur⟩
end SupportDimension

section
open MvPolynomial

namespace SupportDimension
variable {F : Type} [Field F] [CharZero F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
omit [CharZero F] in
lemma partial_lower {p : MvPolynomial (Fin n) F} {i : Fin n}
    (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _
    (MvPolynomial.support_nonempty.mpr hp) (fun u => u.sum fun _ a => a)
  have hc := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_pderiv] at hc
  have h := MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at h
  change (pderiv i p).support.sup (fun u => u.sum fun _ a => a) < _
  rw [he]
  exact h

lemma nonzero_partial (x : Fin n → K) (p : MvPolynomial (Fin n) F)
    (hp : p ≠ 0) (hz : aeval x p = 0) :
    ∃ i, pderiv i p ≠ 0 := by
  classical
  have h : ∃ m ∈ p.support, m ≠ 0 := by
    by_contra h
    have hmono : p = C (coeff 0 p) :=
      MvPolynomial.eq_monomial_of_support_subset_singleton
        (fun m hm => Classical.byContradiction fun hn => h ⟨m, hm, hn⟩)
    rw [hmono, aeval_C] at hz
    have hz' := (map_eq_zero_iff (algebraMap F K) (algebraMap F K).injective).mp hz
    exact hp (hmono.trans (by rw [hz', map_zero]))
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let u := m - Finsupp.single i 1
  have hu : u + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi'
  have hnat : (u i : F) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hnz : coeff u (pderiv i p) ≠ 0 := by
    rw [coeff_pderiv, hu]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hnat
  exact ⟨i, fun he => hnz (by rw [he, coeff_zero])⟩

lemma regular_relation (x : Fin n → K) (hx : ¬ AlgebraicIndependent F x) :
    ∃ p : MvPolynomial (Fin n) F, ∃ i : Fin n,
      aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0 := by
  classical
  have hex : ∃ d : ℕ, ∃ p : MvPolynomial (Fin n) F,
      p.totalDegree = d ∧ p ≠ 0 ∧ aeval x p = 0 := by
    by_contra h
    apply hx
    rw [algebraicIndependent_iff]
    intro p hp
    exact Classical.byContradiction fun hne => h ⟨_, p, rfl, hne, hp⟩
  obtain ⟨p, hd, hp, hz⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ := nonzero_partial x p hp hz
  refine ⟨p, i, hz, fun he => ?_⟩
  have lower := partial_lower hi
  rw [hd] at lower
  exact Nat.find_min hex lower ⟨_, rfl, hi, he⟩
end SupportDimension
end

section
open Set MvPolynomial Filter
open scoped Topology NNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma local_lipschitz_cover {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    ∀ x ∈ s, ∃ (K : ℝ≥0) (g : V → U) (v : Set V), v ⊆ t ∧
      LipschitzOnWith K g v ∧ g '' v ∈ 𝓝[s] x := by
  intro x hx
  obtain ⟨L, hL⟩ := regular x hx
  let g := hL.localInverse f L x
  obtain ⟨K, v, hv, hvL⟩ := hL.to_localInverse.exists_lipschitzOnWith
  have hvf : ∀ᶠ y in 𝓝 x, f y ∈ v := hL.continuousAt.preimage_mem_nhds hv
  have hm : g '' (v ∩ t) ∈ 𝓝[s] x := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{y | f y ∈ v ∧ g (f y) = y}, hvf.and hL.eventually_left_inverse, ?_⟩
    rintro y ⟨⟨hy, e⟩, hys⟩
    exact ⟨f y, ⟨hy, maps hys⟩, e⟩
  exact ⟨K,g,v ∩ t,inter_subset_right,hvL.mono inter_subset_left,hm⟩

lemma replace_regular (i : Fin (n+1)) (x : Fin (n+1) → ℂ)
    (p : MvPolynomial (Fin (n+1)) F) (hi : aeval x (pderiv i p) ≠ 0) :
    ∃ L : (Fin (n+1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ),
      HasStrictFDerivAt (fun y => (y ∘ i.succAbove, aeval y p))
        (L : (Fin (n+1) → ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) x := by
  obtain ⟨L,hL,bij⟩ := replace_bijective i x p hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquivOfContinuous L.continuous,hL⟩
end SupportDimension
end

section
open Set MvPolynomial Filter
open scoped Topology ENNReal

namespace SupportDimension
variable {F : Type} [Field F] [Algebra F ℂ] {n : ℕ}

lemma dim_le_of_regular {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace U]
    [SecondCountableTopology U] (s : Set U) (t : Set V) (f : U → V)
    (maps : MapsTo f s t)
    (regular : ∀ x ∈ s, ∃ L : U ≃L[ℂ] V, HasStrictFDerivAt f (L : U →L[ℂ] V) x) :
    dimH s ≤ dimH t := by
  by_contra! h
  obtain ⟨x, hx, hd⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  obtain ⟨_, _, _, sub, lip, mem⟩ := local_lipschitz_cover s t f maps regular x hx
  exact (hd _ mem).not_ge (lip.dimH_image_le.trans (dimH_mono sub))

lemma dim_regular_piece (s : Set (Fin (n+1) → ℂ)) (i : Fin (n+1))
    (p : MvPolynomial (Fin (n+1)) F) :
    dimH {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0} ≤
      dimH ((fun x : Fin (n+1) → ℂ => x ∘ i.succAbove) '' s) := by
  refine le_trans ?_ ((LipschitzWith.prodMk_right (0 : ℂ)).dimH_image_le _)
  apply dim_le_of_regular _ _ (fun y => (y ∘ i.succAbove, aeval y p))
  · rintro y ⟨hy, he, _⟩
    exact ⟨y ∘ i.succAbove, ⟨y, hy, rfl⟩, by simp [he]⟩
  · rintro y ⟨_, _, hn⟩
    exact replace_regular i y p hn

lemma affine_bound (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Countable F] (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (s : Set (Fin n → ℂ))
    (h : ∀ x ∈ s, ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (x ∘ e)) :
    dimH s ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero =>
    rw [dimH_subsingleton (show s.Subsingleton from fun _ _ _ _ => Subsingleton.elim _ _)]
    exact bot_le
  | succ n ih =>
    by_cases hnk : n + 1 ≤ k
    · apply le_trans (dimH_mono (subset_univ s))
      rw [Real.dimH_univ_eq_finrank, finrank_real_of_complex, Module.finrank_pi,
        Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hnk)
    have hk : k + 1 ≤ n + 1 := lt_of_not_ge hnk
    let := polys (n+1)
    let U (p : MvPolynomial (Fin (n+1)) F) (i : Fin (n+1)) :=
      {x ∈ s | aeval x p = 0 ∧ aeval x (pderiv i p) ≠ 0}
    have cover : s ⊆ ⋃ p, ⋃ i, U p i := by
      intro x hx
      have dep : ¬ AlgebraicIndependent F x :=
        fun hxi => h x hx (Fin.castLE hk) (hxi.comp _ (Fin.castLE_injective hk))
      obtain ⟨p, i, hp⟩ := regular_relation x dep
      exact mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨i, hx, hp⟩⟩
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro p
    rw [dimH_iUnion]
    apply iSup_le
    intro i
    refine (dim_regular_piece s i p).trans (ih _ ?_)
    rintro _ ⟨x, hx, rfl⟩ e
    exact h x hx (i.succAbove ∘ e)
end SupportDimension
end

section
open Set MvPolynomial
open scoped Topology ENNReal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2

namespace SupportDimension

lemma proj_smooth {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 projPt z := by
  have ev (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => w i) :=
    (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℝ] ℂ).contDiff
  have cv (i : Fin (n+1)) : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => star (w i)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (ev i)
  have den : ContDiff ℝ 1 (fun w : Fin (n+1) → ℂ => ∑ j, w j * star (w j)) :=
    ContDiff.sum fun j _ => (ev j).mul (cv j)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((ev ij.1).mul (cv ij.2)).contDiffAt.mul
    (den.contDiffAt.inv (normSum_ne_zero' hz))

lemma projective_bound (F : Subfield ℂ) [Countable F]
    (polys : ∀ r : ℕ, Countable (MvPolynomial (Fin r) F))
    (k n : ℕ) (S : Set (HSpace n))
    (h : ∀ x ∈ S, ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = x ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)) :
    dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  let s := {y : Fin (n+1) → ℂ | y ≠ 0 ∧
    ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e)}
  have hsub : S ⊆ projPt '' s := by
    intro x hx
    obtain ⟨y, hy, he, hdep⟩ := h x hx
    exact ⟨y, ⟨hy, hdep⟩, he⟩
  refine (dimH_mono hsub).trans (le_trans ?_ (affine_bound F polys k (n+1)
    s (fun _ hy => hy.2)))
  apply dimH_image_le_of_locally_lipschitzOn
  intro y hy
  obtain ⟨K, V, hV, lip⟩ := (proj_smooth hy.1).exists_lipschitzOnWith
  exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, lip⟩

lemma normalized_lift {n k : ℕ} {F : Subfield ℂ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0)
    (h : ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)) :
    ∃ y : Fin (n+1) → ℂ, y ≠ 0 ∧ projPt y = projPt z ∧
      ∀ e : Fin (k+1) → Fin (n+1), ¬ AlgebraicIndependent F (y ∘ e) := by
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  let y := fun i => z i / z b
  have hy : y = (z b)⁻¹ • z := by
    funext i
    simp [y, div_eq_mul_inv, mul_comm]
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · rw [hy, projPt_smul z (inv_ne_zero hb)]
  · intro e he
    apply h b hb (fun j => X (e j))
    simpa only [Function.comp_def, aeval_X, y] using he
end SupportDimension
end

namespace SupportDimension
open Set Filter MvPolynomial
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma line_identity {U : Set E} {f : E → ℂ} {x : E}
    (op : IsOpen U) (cv : Convex ℝ U) (hd : DifferentiableOn ℂ f U)
    (hx : x ∈ U) (hz : f =ᶠ[𝓝 x] 0) :
    EqOn f 0 U := by
  intro y hy
  let path (t : ℂ) := (1-t) • x + t • y
  have der : Differentiable ℂ path :=
    ((differentiable_const _).sub differentiable_id).smul_const x |>.add
      (differentiable_id.smul_const y)
  have op' : IsOpen (path ⁻¹' U) := op.preimage der.continuous
  have ds : DifferentiableOn ℂ (f ∘ path) (path ⁻¹' U) :=
    hd.comp der.differentiableOn (fun _ h => h)
  have sub : segment ℝ (0 : ℂ) 1 ⊆ path ⁻¹' U := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have e : (1 : ℂ) - b • (1 : ℂ) = a • (1 : ℂ) := by
      rw [sub_eq_iff_eq_add,← add_smul,hab,one_smul]
    simp only [Set.mem_preimage,path,smul_zero,zero_add,e,smul_assoc,one_smul]
    exact cv hx hy ha hb hab
  have ha := (ds.analyticOnNhd op').mono sub
  have start : Tendsto path (𝓝 0) (𝓝 x) := by
    simpa [path] using (der.continuous.tendsto (0 : ℂ))
  have hz' : (f ∘ path) =ᶠ[𝓝 (0 : ℂ)] 0 := hz.comp_tendsto start
  have eq := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_segment (0 : ℂ) 1).isPreconnected (left_mem_segment ℝ _ _) hz'
  simpa [path] using eq (right_mem_segment ℝ (0 : ℂ) 1)

lemma differentiable_eval {I : Type} [Fintype I] {U : Set E} {g : E → I → ℂ}
    (hg : DifferentiableOn ℂ g U) (p : MvPolynomial I ℂ) :
    DifferentiableOn ℂ (fun u => eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact differentiableOn_const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (differentiableOn_pi.mp hg i)
end SupportDimension

namespace SupportDimension
open Set
variable {E : Type} [TopologicalSpace E]

theorem propagate (S : Set E) (conn : IsPreconnected S) (P : E → Prop)
    (seed : ∃ U, IsOpen U ∧ (S ∩ U).Nonempty ∧ ∀ x ∈ S ∩ U, P x)
    (step : ∀ x ∈ S, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ U, IsOpen U → (S ∩ (V ∩ U)).Nonempty →
        (∀ z ∈ S ∩ U, P z) → ∀ z ∈ S ∩ V, P z) :
    ∀ x ∈ S, P x := by
  let A := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, P z}
  let B := {x | ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ z ∈ S ∩ U, z ∉ A}
  have oa : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have ob : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨U,op,hx,h⟩
    exact ⟨U,fun y hy => ⟨U,op,hy,h⟩,op,hx⟩
  have cover : S ⊆ A ∪ B := by
    intro x hx
    by_cases a : x ∈ A
    · exact .inl a
    obtain ⟨V,ov,vx,reach⟩ := step x hx
    refine .inr ⟨V,ov,vx,?_⟩
    rintro z ⟨sz,vz⟩ ⟨U,ou,uz,p⟩
    exact a ⟨V,ov,vx,reach U ou ⟨z,sz,vz,uz⟩ p⟩
  obtain ⟨U,ou,⟨y,sy,uy⟩,hy⟩ := seed
  have sa : (S ∩ A).Nonempty := ⟨y,sy,U,ou,uy,hy⟩
  intro x hx
  rcases cover hx with ⟨V,_,vx,p⟩|b
  · exact p x ⟨hx,vx⟩
  obtain ⟨z,sz,az,V,_,vz,p⟩ := conn A B oa ob cover sa ⟨x,hx,b⟩
  exact (p z ⟨sz,vz⟩ az).elim
end SupportDimension

namespace SupportDimension
open Set
variable {E H : Type} [TopologicalSpace E] [TopologicalSpace H]

lemma relative_open_image {S V : Set H} {U B : Set E}
    {f : E → H} {h : H → E} (op : IsOpen V) (ran : f '' U = S ∩ V)
    (cont : ContinuousOn h (S ∩ V)) (ret : ∀ u ∈ U, h (f u) = u)
    (ob : IsOpen B) (sub : B ⊆ U) :
    ∃ W, IsOpen W ∧ f '' B = S ∩ W := by
  obtain ⟨T,ot,eq⟩ := continuousOn_iff'.mp cont B ob
  refine ⟨V ∩ T,op.inter ot,?_⟩
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have mem : f u ∈ S ∩ V := ran ▸ Set.mem_image_of_mem f (sub hu)
    have pre : f u ∈ h ⁻¹' B := by rw [Set.mem_preimage,ret u (sub hu)]; exact hu
    have hT : f u ∈ T ∩ (S ∩ V) := eq ▸ (show f u ∈ h ⁻¹' B ∩ (S ∩ V) from ⟨pre,mem⟩)
    exact ⟨mem.1,mem.2,hT.1⟩
  · rintro ⟨sx,vx,tx⟩
    have mem : x ∈ S ∩ V := ⟨sx,vx⟩
    have pre : x ∈ h ⁻¹' B ∩ (S ∩ V) := by rw [eq]; exact ⟨tx,mem⟩
    obtain ⟨u,hu,rfl⟩ := (show x ∈ f '' U from ran.symm ▸ mem)
    refine ⟨u,?_,rfl⟩
    rw [← ret u hu]
    exact pre.1
end SupportDimension

namespace SupportDimension
open MvPolynomial
variable {K J : Type} [Field K]

def radial : MvPolynomial J K →+* Polynomial (MvPolynomial J K) :=
  eval₂Hom (Polynomial.C.comp C) (fun j => Polynomial.C (X j) * Polynomial.X)

lemma radial_zero (p : MvPolynomial J K) :
    (radial p).coeff 0 = C (eval (0 : J → K) p) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul,eval_X]
    simp [radial]

lemma radial_eval (p : MvPolynomial J K) (t : J → K) (x : K) :
    Polynomial.eval₂ (eval t) x (radial p) = eval (fun j => t j * x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [radial]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    simp [radial,Polynomial.eval₂_mul]

def reciprocal (p : MvPolynomial J K) : Polynomial (MvPolynomial J K) :=
  Polynomial.X * (radial p).reverse

theorem reciprocal_monic (p : MvPolynomial J K) (h : eval (0 : J → K) p = 1) :
    (reciprocal p).Monic := by
  have hc : (radial p).coeff 0 = 1 := by rw [radial_zero,h,map_one]
  apply Polynomial.monic_X.mul
  rw [Polynomial.Monic,Polynomial.reverse_leadingCoeff,
    Polynomial.trailingCoeff_eq_coeff_zero (by rw [hc]; exact one_ne_zero),hc]

theorem reciprocal_root (p : MvPolynomial J K) (t : J → K) (y : K)
    (root : y ≠ 0 → eval (fun j => t j / y) p = 0) :
    Polynomial.eval₂ (eval t) y (reciprocal p) = 0 := by
  rw [reciprocal,Polynomial.eval₂_mul,Polynomial.eval₂_X]
  by_cases hy : y = 0
  · rw [hy,zero_mul]
  have : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy)
  have he := (Polynomial.eval₂_reverse_eq_zero_iff (eval t) y⁻¹ (radial p)).mpr
    (by rw [radial_eval]; simpa only [div_eq_mul_inv] using root hy)
  rw [invOf_eq_inv,inv_inv] at he
  rw [he,mul_zero]
end SupportDimension

namespace SupportDimension
open MvPolynomial
variable {K I J : Type} [Field K]

def rowValues (g : J → MvPolynomial I K) (x : I → K) (j : J) := eval x (g j)

end SupportDimension

namespace SupportDimension.Facts
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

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
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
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
variable {I J F : Type} [Field F] [Algebra F ℂ]

end SupportDimension.Facts

namespace SupportDimension
open MvPolynomial
variable {K I L M : Type} [Field K]

def RowOpens [Fintype M] (J : Type) (G : Set (M → K)) : Prop :=
  ∀ R : J × M → K, (∀ z ∈ G, ∃ j, (∑ i, R (j,i) * z i) ≠ 0) →
    ∃ p : MvPolynomial (J × M) K, eval R p = 1 ∧
      ∀ T : J × M → K, eval T p ≠ 0 → ∀ z ∈ G, ∃ j, (∑ i, T (j,i) * z i) ≠ 0

end SupportDimension

namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
variable {L : Type} {m n k : ℕ}

def coneOf (G : Set (HSpace m)) : Set (Fin (m+1) → ℂ) :=
  {z | z ≠ 0 ∧ projPt z ∈ G}

lemma cone_row_opens {G : Set (HSpace m)} (alg : ProjAlg m G) (J : Type) :
    RowOpens J (coneOf G) := by
  obtain ⟨A,hom,eq⟩ := alg
  intro R hr
  obtain ⟨p,hp,hgood⟩ := cone_certificate A hom R
    (fun z hz hs => hr z ⟨hz,(eq _).mpr ⟨z,hz,rfl,hs⟩⟩)
  refine ⟨p,hp,?_⟩
  intro T hT z hz
  obtain ⟨w,hw,hwe,hA⟩ := (eq _).mp hz.2
  obtain ⟨i,hi⟩ := hgood T hT w hw hA
  exact ⟨i,fun h => hi (dot_eq_zero_of_projPt_eq hw hwe.symm (fun j => T (i,j)) h)⟩

lemma intersection_alg {Y Z : Set (HSpace n)} (hY : ProjAlg n Y) (hZ : ProjAlg n Z) :
    ProjAlg n (Y ∩ Z) := by
  obtain ⟨A,hA,eA⟩ := hY
  obtain ⟨B,hB,eB⟩ := hZ
  refine ⟨A ∪ B,fun p h => h.elim (hA p) (hB p),?_⟩
  intro x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨z,hz,ez,hzA⟩ := (eA x).mp a
    obtain ⟨w,hw,ew,hwB⟩ := (eB x).mp b
    obtain ⟨c,_,eq⟩ := exists_smul_of_projPt_eq hz hw (ez.trans ew.symm)
    refine ⟨z,hz,ez,?_⟩
    intro p hp
    rcases hp with hp|hp
    · exact hzA p hp
    obtain ⟨d,hd⟩ := hB p hp
    rw [eq,eval_smul hd,hwB p hp,mul_zero]
  rintro ⟨z,hz,ez,van⟩
  exact ⟨(eA x).mpr ⟨z,hz,ez,fun p hp => van p (.inl hp)⟩,
    (eB x).mpr ⟨z,hz,ez,fun p hp => van p (.inr hp)⟩⟩
end SupportDimension

namespace SupportDimension
variable {K I : Type} [Field K] [Fintype I]

def rows {J : Type} (L : J → I → K) (x : I → K) (j : J) := ∑ i, L j i * x i

theorem avoid_direction {r : ℕ} (S : Set (I → K))
    (stable : ∀ x ∈ S, ∀ t : K, t ≠ 0 → t • x ∈ S)
    (L : Fin (r+1) → I → K) (avoid : ∀ x ∈ S, ∃ j, rows L x j ≠ 0)
    (a : Fin (r+1) → K) (ha : a 0 ≠ 0) (miss : ∀ x ∈ S, rows L x ≠ a) :
    ∃ M : Fin r → I → K, ∀ x ∈ S, ∃ j, rows M x j ≠ 0 := by
  let M : Fin r → I → K := fun j i => L j.succ i - (a j.succ / a 0) * L 0 i
  refine ⟨M,?_⟩
  intro x hx
  by_contra bad
  let c := rows L x 0 / a 0
  have eq (j : Fin (r+1)) : rows L x j = c * a j := by
    cases j using Fin.cases with
    | zero => exact (div_mul_cancel₀ _ ha).symm
    | succ i =>
      have h : rows M x i = 0 := not_ne_iff.mp (fun ne => bad ⟨i,ne⟩)
      have em : rows L x i.succ - (a i.succ / a 0) * rows L x 0 = 0 := by
        simpa only [rows,M,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] using h
      rw [sub_eq_zero.mp em]
      unfold c
      ring
  have hc : c ≠ 0 := by
    intro zero
    obtain ⟨j,hj⟩ := avoid x hx
    exact hj (by rw [eq,zero,zero_mul])
  apply miss (c⁻¹ • x) (stable x hx _ (inv_ne_zero hc))
  funext j
  have e : rows L (c⁻¹ • x) j = c⁻¹ * rows L x j := by
    unfold rows
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [e,eq,inv_mul_cancel_left₀ hc]
end SupportDimension

namespace SupportDimension
open MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
variable {m r : ℕ} {S D : Set (HSpace m)}

lemma direction_ne (R : MvPolynomial (Fin (r+1)) ℂ) (h : R ≠ 0) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ eval a R ≠ 0 := by
  by_contra bad
  have ne : X 0 * R ≠ 0 := mul_ne_zero (X_ne_zero _) h
  apply ne
  apply MvPolynomial.funext
  intro a
  rw [map_mul,eval_X,map_zero]
  by_cases az : a 0 = 0
  · rw [az,zero_mul]
  have v : eval a R = 0 := not_ne_iff.mp (fun hv => bad ⟨a,az,hv⟩)
  rw [v,mul_zero]

def linearRow {I : Type} [Fintype I] (r : I → ℂ) : MvPolynomial I ℂ :=
  ∑ i, C (r i) * X i

lemma eval_linearRow {I : Type} [Fintype I] (r z : I → ℂ) :
    eval z (linearRow r) = ∑ i, r i * z i := by
  simp only [linearRow,map_sum,map_mul,eval_X,eval_C]

end SupportDimension

namespace SupportDimension
open Set Filter MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open SupportDimension.Facts
open scoped Topology
variable {m d k : ℕ} {S D : Set (HSpace m)}

def everyLift (q : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z q = 0

lemma lift_continuous {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)} (h : HolLiftInto S U g) :
    ContinuousOn (fun u => projPt (g u)) U := by
  have c := h.2.1.continuousOn
  rw [continuousOn_pi]
  intro ij
  have ci (i : Fin (m+1)) : ContinuousOn (fun u => g u i) U :=
    (continuous_apply i).comp_continuousOn c
  refine ((ci ij.1).mul (ci ij.2).star).div ?_ (fun u hu => normSum_ne_zero' (h.2.2 u hu).1)
  exact continuousOn_finsetSum _ (fun i _ => (ci i).mul (ci i).star)

lemma lift_propagate (sm : SmoothProj m d S) (q : MvPolynomial (Fin (m+1)) ℂ)
    (seed : ∃ W, IsOpen W ∧ (S ∩ W).Nonempty ∧ ∀ x ∈ S ∩ W, everyLift q x) :
    ∀ z ∈ coneOf S, eval z q = 0 := by
  have step (x) (sx : x ∈ S) :
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ W, IsOpen W → (S ∩ (V ∩ W)).Nonempty →
        (∀ z ∈ S ∩ W, everyLift q z) → ∀ z ∈ S ∩ V, everyLift q z := by
    obtain ⟨U,V,g,h,hg,ov,vx,ran,hc,ret,_⟩ := sm.2.2 x sx
    obtain ⟨u,hu,eu⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [ran]; exact ⟨sx,vx⟩)
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hg.1 u hu
    let B := Metric.ball u r
    have op : IsOpen B := Metric.isOpen_ball
    obtain ⟨V',op',img⟩ := relative_open_image ov ran hc ret op sub
    have hx : x ∈ S ∩ V' := by rw [← img]; exact ⟨u,Metric.mem_ball_self hr,eu⟩
    refine ⟨V',op',hx.2,?_⟩
    rintro W ow ⟨y,sy,vy,wy⟩ van t ht z hz ez
    obtain ⟨v,hv,ev⟩ := (show y ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ⟨sy,vy⟩)
    obtain ⟨w,hw,ew⟩ := (show t ∈ (fun t => projPt (g t)) '' B by rw [img]; exact ht)
    obtain ⟨a,ha,rep⟩ := exists_smul_of_projPt_eq hz (hg.2.2 w (sub hw)).1 (ez.trans ew.symm)
    let f (t : HChartSpace d) := eval (a • g t) q
    have df : DifferentiableOn ℂ f B :=
      differentiable_eval ((differentiableOn_const a).smul (hg.2.1.mono sub)) q
    have nh : B ∩ (fun t => projPt (g t)) ⁻¹' W ∈ 𝓝 v :=
      ((lift_continuous hg |>.mono sub).isOpen_inter_preimage op ow).mem_nhds
        ⟨hv,(congrArg (fun t => t ∈ W) ev).mpr wy⟩
    have locally : f =ᶠ[𝓝 v] 0 := by
      filter_upwards [nh] with t ht
      obtain ⟨nt,st⟩ := hg.2.2 t (sub ht.1)
      exact van _ ⟨st,ht.2⟩ (a • g t) (smul_ne_zero ha nt) (projPt_smul _ ha)
    rw [rep]
    exact line_identity op (convex_ball _ _) df hv locally hw
  intro z hz
  exact propagate S sm.2.1.isPreconnected (everyLift q) seed step _ hz.2 z hz.1 rfl
end SupportDimension

namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {m d k : ℕ} {S D C : Set (HSpace m)}

lemma small_union (hc : SmallSupport m k C) (hd : SmallSupport m k D) :
    SmallSupport m k (C ∪ D) := by
  obtain ⟨p,L,hL,cp⟩ := row_certificate hc
  obtain ⟨q,M,hM,dq⟩ := row_certificate hd
  have hp : p ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hL; exact hL)
  have hq : q ≠ 0 := fun h => zero_ne_one (by rw [h,map_zero] at hM; exact hM)
  have ex : ∃ R, eval R (p*q) ≠ 0 := by
    by_contra hn
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro R
    rw [map_zero]
    exact not_ne_iff.mp (fun h => hn ⟨R,h⟩)
  obtain ⟨R,hr⟩ := ex
  rw [map_mul] at hr
  refine ⟨projAlg_union hc.1 hd.1,fun j i => R (j,i),?_⟩
  rintro z hz (c | d)
  · exact cp R (left_ne_zero_of_mul hr) z hz c
  · exact dq R (right_ne_zero_of_mul hr) z hz d
end SupportDimension

namespace SupportDimension
open Set MvPolynomial OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped ENNReal
variable {m d k : ℕ} {C : Set (HSpace m)}

lemma poly_count (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

theorem dim_of_small (small : SmallSupport m k C) : dimH C ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  obtain ⟨F,ct,dep⟩ := coordinates_of_small small
  have : Countable F := ct
  refine projective_bound F (fun r => poly_count (Fin r) F) k m C ?_
  intro x hx
  obtain ⟨_,_,test⟩ := small.1
  obtain ⟨z,hz,rfl,_⟩ := (test x).mp hx
  exact normalized_lift hz (dep z hz hx)

end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology ENNReal

lemma diff_dim_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} {f : E → F} (h : DifferentiableOn ℝ f s) :
    dimH (f '' s) ≤ dimH s := by
  apply pointwise_dim
  intro x hx
  obtain ⟨C,b⟩ := (h x hx).isBigO_sub.bound
  refine ⟨C,?_⟩
  filter_upwards [b] with y hy
  simpa only [dist_eq_norm] using hy
variable {n r k : ℕ} {Y : Set (HSpace n)}

def onColumn (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (x : HSpace n) (j : Fin (r+1)) : ℂ := rows L (fun l => x (l,i)) j

lemma column_formula (L : Fin (r+1) → Fin (n+1) → ℂ) (i : Fin (n+1))
    (z : Fin (n+1) → ℂ) (j : Fin (r+1)) :
    onColumn L i (projPt z) j =
      rows L z j * (star (z i) / (∑ l, z l * star (z l))) := by
  simp only [onColumn,projPt,rows,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun l _ => by ring)

lemma miss_ratio (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞))
    (L : Fin (r+1) → Fin (n+1) → ℂ) :
    ∃ a : Fin (r+1) → ℂ, a 0 ≠ 0 ∧ ∀ z ∈ coneOf Y, rows L z ≠ a := by
  let U (i : Fin (n+1)) := {x ∈ Y | onColumn L i x 0 ≠ 0}
  let f (i : Fin (n+1)) (x : HSpace n) (j : Fin r) :=
    onColumn L i x j.succ / onColumn L i x 0
  have ub (i : Fin (n+1)) : dimH (f i '' U i) ≤ dimH Y := by
    refine le_trans (diff_dim_le ?_) (dimH_mono (show U i ⊆ Y from fun _ h => h.1))
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro j
    have diff (b : Fin (r+1)) :
        DifferentiableAt ℝ (fun u => onColumn L i u b) x := by
      unfold onColumn rows
      apply DifferentiableAt.fun_sum
      intro l _
      fun_prop
    change DifferentiableAt ℝ (fun u => onColumn L i u j.succ / onColumn L i u 0) x
    simp only [div_eq_mul_inv]
    exact (diff j.succ).fun_mul ((diff 0).inv hx.2)
  obtain ⟨b,hb⟩ : ∃ b, b ∉ ⋃ i, f i '' U i := by
    by_contra! bad
    have le := dimH_mono (show (univ : Set (Fin r → ℂ)) ⊆ ⋃ i, f i '' U i from
      fun x _ => bad x)
    rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,
      Fintype.card_fin,dimH_iUnion] at le
    exact hY.not_ge (le.trans (iSup_le ub))
  refine ⟨Fin.cons 1 b,by simp,?_⟩
  intro z hz eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
  have den : onColumn L i (projPt z) 0 ≠ 0 := by
    rw [column_formula,eq,Fin.cons_zero,one_mul]
    exact div_ne_zero (star_ne_zero.mpr hi) (normSum_ne_zero' hz.1)
  apply hb
  refine mem_iUnion.mpr ⟨i,projPt z,⟨hz.2,den⟩,?_⟩
  funext j
  apply (div_eq_iff den).mpr
  rw [column_formula,column_formula,eq,Fin.cons_zero,Fin.cons_succ,one_mul]

theorem avoid_of_dim (hY : dimH Y < ((2*r : ℕ) : ℝ≥0∞)) :
    ∃ L : Fin r → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0 := by
  have stable (z) (hz : z ∈ coneOf Y) (a : ℂ) (ha : a ≠ 0) : a • z ∈ coneOf Y :=
    ⟨smul_ne_zero ha hz.1,by rw [projPt_smul z ha]; exact hz.2⟩
  let Good (m : ℕ) := ∃ L : Fin m → Fin (n+1) → ℂ, ∀ z ∈ coneOf Y, ∃ j, rows L z j ≠ 0
  have start : Good (r+(n+1)) := by
    let A : Fin (r+(n+1)) → Fin (n+1) → ℂ := fun j i => if i.val = j.val then 1 else 0
    refine ⟨A,?_⟩
    intro z hz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hz.1
    let b : Fin (r+(n+1)) := Fin.castLE (Nat.le_add_left _ _) j
    have e : rows A z b = z j := by
      unfold rows
      rw [Finset.sum_eq_single j]
      · simp [A,b]
      · intro i _ ne
        have h : i.val ≠ j.val := fun hi => ne (Fin.ext hi)
        simp [A,b,h]
      · simp
    exact ⟨b,by rw [e]; exact hj⟩
  have shrink (s : ℕ) : Good (r+s) → Good r := by
    induction s with
    | zero => exact fun h => h
    | succ s ih =>
      rintro ⟨L,avoid⟩
      have lt : dimH Y < ((2*(r+s) : ℕ) : ℝ≥0∞) :=
        hY.trans_le (Nat.cast_le.mpr (by omega))
      obtain ⟨a,ha,miss⟩ := miss_ratio lt L
      exact ih (avoid_direction _ stable L avoid a ha miss)
  exact shrink _ start

theorem small_of_dim_lt (alg : ProjAlg n Y) (hY : dimH Y < ((2*(k+1) : ℕ) : ℝ≥0∞)) :
    SmallSupport n k Y := by
  obtain ⟨L,avoid⟩ := avoid_of_dim hY
  exact ⟨alg,L,fun z hz hy => avoid z ⟨hz,hy⟩⟩

theorem small_iff_dim (alg : ProjAlg n Y) :
    SmallSupport n k Y ↔ dimH Y ≤ ((2*k : ℕ) : ℝ≥0∞) :=
  ⟨dim_of_small,fun h => small_of_dim_lt alg (h.trans_lt (Nat.cast_lt.mpr (by omega)))⟩
end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology ENNReal
variable {m n k d l : ℕ} {Y : Set (HSpace n)} {C D : Set (HSpace m)}

theorem lift_c1 {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (m+1) → ℂ)}
    (lift : HolLiftInto C U g) {u} (hu : u ∈ U) :
    ContDiffAt ℝ 1 (fun v => projPt (g v)) u :=
  (proj_smooth (lift.2.2 u hu).1).comp u
    ((complex_c1 lift.1 lift.2.1 hu).restrict_scalars ℝ)

variable {b : ℝ≥0∞}
end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture
variable {n d : ℕ} {C : Set (HSpace n)}

structure LiftChart (C : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  h : HSpace n → HChartSpace d
  lift : HolLiftInto C U g
  op : IsOpen V
  image : (fun u => projPt (g u)) '' U = C ∩ V
  cont : ContinuousOn h (C ∩ V)
  ret : ∀ u ∈ U, h (projPt (g u)) = u
  inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

def HasCharts (C : Set (HSpace n)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∃ A : LiftChart C d, x ∈ A.V

theorem smooth_charts (sm : SmoothProj n d C) : HasCharts C d := by
  intro x hx
  obtain ⟨U,V,g,h,lift,op,vx,img,cont,ret,inj⟩ := sm.2.2 x hx
  exact ⟨⟨U,V,g,h,lift,op,img,cont,ret,inj⟩,vx⟩

theorem LiftChart.coordinate (A : LiftChart C d) {x} (hx : x ∈ C ∩ A.V) :
    A.h x ∈ A.U ∧ projPt (A.g (A.h x)) = x := by
  obtain ⟨u,hu,rfl⟩ := (show x ∈ (fun u => projPt (A.g u)) '' A.U by rw [A.image]; exact hx)
  rw [A.ret _ hu]
  exact ⟨hu,rfl⟩

theorem HasCharts.dim_upper (atlas : HasCharts C d) :
    dimH C ≤ ((2*d : ℕ) : ENNReal) := by
  by_contra! lt
  obtain ⟨x,hx,large⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH lt
  obtain ⟨A,mem⟩ := atlas _ hx
  have high := large (C ∩ A.V)
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (A.op.mem_nhds mem)))
  rw [← A.image] at high
  have bound : DifferentiableOn ℝ (fun u => projPt (A.g u)) A.U :=
    fun _ hu => ((lift_c1 A.lift hu).differentiableAt one_ne_zero).differentiableWithinAt
  apply high.not_ge
  refine (diff_dim_le bound).trans ((dimH_mono (subset_univ A.U)).trans ?_)
  rw [Real.dimH_univ_eq_finrank,finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin]

theorem HasCharts.small (atlas : HasCharts C d) (alg : ProjAlg n C) :
    SmallSupport n d C :=
  (small_iff_dim alg).mpr atlas.dim_upper

theorem HasCharts.dim_lower (atlas : HasCharts C d) (ne : C.Nonempty) :
    ((2*d : ℕ) : ENNReal) ≤ dimH C := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨A,mem⟩ := atlas _ hx
  have diff (u) (hu : u ∈ A.U) := (lift_c1 A.lift hu).differentiableAt one_ne_zero
  have le := (chart_dim_le _ A.h A.image A.cont A.ret diff A.inj).trans (dimH_mono inter_subset_left)
  rw [Real.dimH_of_mem_nhds (A.lift.1.mem_nhds (A.coordinate ⟨hx,mem⟩).1),
    finrank_real_of_complex,Module.finrank_pi,Fintype.card_fin] at le
  exact le
end SupportDimension

namespace SmallHodge
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
variable {n : ℕ}

abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ

end SmallHodge

namespace SmallNerve
open OMA.S_wp_hodge_conjecture
open scoped BigOperators RealInnerProductSpace
section

private lemma sum_mul_star_eq_sum_norm_sq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

private lemma sum_norm_sq_pos_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hpos : 0 < ‖z j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀))

private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [sum_mul_star_eq_sum_norm_sq]
  exact_mod_cast (sum_norm_sq_pos_of_ne_zero hz).ne'

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

private lemma continuousOn_projPt (n : ℕ) :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  refine continuousOn_pi.mpr fun ij => ?_
  refine ContinuousOn.div
    (((continuous_apply ij.1).continuousOn).mul
      (continuous_star.comp (continuous_apply ij.2)).continuousOn)
    (continuousOn_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).continuousOn).mul
        (continuous_star.comp (continuous_apply j)).continuousOn)
    (fun z hz => sum_mul_star_ne_zero hz)

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := {z | ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1}
  let SX : Set (Fin (n + 1) → ℂ) := S ∩ {z | ∀ f ∈ eqs, MvPolynomial.eval z f = 0}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum Finset.univ fun j _ =>
      ((continuous_apply j).norm.pow 2)) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin (n + 1) → ℂ)]
    refine ⟨1, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hle : ‖z j‖ ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      have h1 : ∑ i : Fin (n + 1), ‖z i‖ ^ 2 = 1 := hz
      linarith
    nlinarith [norm_nonneg (z j)]
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hSX_closed : IsClosed {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} := by
    have heq : {z : Fin (n + 1) → ℂ | ∀ f ∈ eqs, MvPolynomial.eval z f = 0} =
        ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0} := by
      ext z; simp
    rw [heq]
    refine isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval f) continuous_const
  have hSX_comp : IsCompact SX := hS_comp.inter_right hSX_closed
  have hSX_ne0 : SX ⊆ {z : Fin (n + 1) → ℂ | z ≠ 0} := by
    intro z hz h0
    have h1 : ∑ j : Fin (n + 1), ‖z j‖ ^ 2 = 1 := hz.1
    rw [h0] at h1
    simp at h1
  have himg : projPt '' SX = X := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem _).mpr ⟨z, hSX_ne0 hz, rfl, hz.2⟩
    · intro hx
      obtain ⟨z, hz0, rfl, hzeq⟩ := (hmem x).mp hx
      have hpos : 0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := sum_norm_sq_pos_of_ne_zero hz0
      let r : ℝ := Real.sqrt (∑ j : Fin (n + 1), ‖z j‖ ^ 2)
      have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
      let c : ℂ := ((r⁻¹ : ℝ) : ℂ)
      have hc0 : c ≠ 0 := by dsimp only [c]; exact_mod_cast (inv_pos.mpr hrpos).ne'
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc0 z⟩
      · change ∑ j : Fin (n + 1), ‖c * z j‖ ^ 2 = 1
        have hsq : ∀ j, ‖c * z j‖ ^ 2 = r⁻¹ ^ 2 * ‖z j‖ ^ 2 := fun j => by
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hrpos).le]
        simp_rw [hsq, ← Finset.mul_sum]
        have hr2 : r ^ 2 = ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := Real.sq_sqrt hpos.le
        rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hrpos.ne')]
      · intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        have hsc : MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
          rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdeg : ∑ i : Fin (n + 1), d i = e := by
            have := he (MvPolynomial.mem_support_iff.mp hd)
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
          have hprod : ∏ i : Fin (n + 1), (c • z) i ^ d i = c ^ e * ∏ i : Fin (n + 1), z i ^ d i := by
            simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, hdeg]
          rw [hprod]; ring
        rw [hsc, hzeq f hf, mul_zero]
  rw [← himg]
  exact hSX_comp.image_of_continuousOn ((continuousOn_projPt n).mono hSX_ne0)
end
end SmallNerve

namespace SmallHodge
open MvPolynomial OMA.S_wp_hodge_conjecture SupportDimension
abbrev ConePoly (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

namespace Padding
variable {n : ℕ} {Y : Set (HSpace n)}
lemma rep_of_mem (alg : ProjAlg n Y) {P} (h : P ∈ Y) :
    ∃ z : HomVec n, z ≠ 0 ∧ projPt z = P := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨z,hz,he,_⟩ := (eq _).mp h
  exact ⟨z,hz,he⟩
end Padding
end SmallHodge

namespace SupportDimension
variable {H F : Type}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

def augmented (y : F) (A : H →L[ℂ] F) : ℂ × H →L[ℂ] F :=
  (ContinuousLinearMap.toSpanSingleton ℂ y).coprod A

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ F] in
theorem augmented_apply (y : F) (A : H →L[ℂ] F) (v : ℂ × H) :
    augmented y A v = v.1 • y + A v.2 := rfl

end SupportDimension

namespace SupportDimension
open Set Filter OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped Topology
variable {d n : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {u : HChartSpace d}

theorem radial_derivative_zero {z : Fin (n+1) → ℂ} (nz : z ≠ 0) (a : ℂ) :
    fderiv ℝ projPt z (a • z) = 0 := by
  let f (t : ℝ) := z + t • (a • z)
  have der : HasDerivAt f (a • z) 0 := by
    simpa only [f,id_eq,one_smul] using! ((hasDerivAt_id (0 : ℝ)).smul_const (a • z)).const_add z
  have zero : f 0 = z := by simp [f]
  have eq : (fun t => projPt (f t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => projPt z := by
    have near : ∀ᶠ t : ℝ in 𝓝 0, 1 + (t : ℂ) * a ≠ 0 :=
      (show ContinuousAt (fun t : ℝ => 1 + (t : ℂ) * a) 0 by fun_prop).eventually_ne
        (by simp)
    filter_upwards [near] with t ht
    have h : f t = (1 + (t : ℂ) * a) • z := by
      unfold f
      rw [add_smul,one_smul,mul_smul,Complex.coe_smul]
    rw [h,projPt_smul z ht]
  have d : HasFDerivAt projPt (fderiv ℝ projPt z) (f 0) := by
    rw [zero]
    exact ((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt
  have chain : HasDerivAt (fun t => projPt (f t)) (fderiv ℝ projPt z (a • z)) 0 :=
    d.comp_hasDerivAt 0 der
  exact chain.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)

theorem augmented_injective (nz : g u ≠ 0) (diff : DifferentiableAt ℂ g u)
    (inj : Function.Injective (fderiv ℝ (fun v => projPt (g v)) u)) :
    Function.Injective (augmented (g u) (fderiv ℂ g u)) := by
  let A := fderiv ℂ g u
  let B := fderiv ℝ projPt (g u)
  have chain : fderiv ℝ (fun v => projPt (g v)) u = B.comp (A.restrictScalars ℝ) :=
    (((proj_smooth nz).differentiableAt one_ne_zero).hasFDerivAt.comp u
      (diff.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [chain] at inj
  apply (LinearMap.ker_eq_bot (f := (augmented (g u) A).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a,v⟩ h
  change a • g u + A v = 0 at h
  have hv : v = 0 := by
    apply inj
    rw [map_zero]
    change B (A v) = 0
    rw [eq_neg_of_add_eq_zero_right h,map_neg]
    exact neg_eq_zero.mpr (radial_derivative_zero nz a)
  rw [hv,map_zero,add_zero] at h
  exact Prod.ext ((smul_eq_zero.mp h).resolve_right nz) hv
end SupportDimension

namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}

structure Obj where
  n : ℕ
  S : Set (HSpace n)
  alg : ProjAlg n S

end SmallHodge.Descent

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture SmallHodge.Descent
def ambient (n : ℕ) : Obj where
  n := n
  S := {p | ∃ z : HomVec n, z ≠ 0 ∧ projPt z = p}
  alg := by
    refine ⟨∅,fun f hf => by simp at hf,?_⟩
    intro x
    simp
end SmallHodge.Branch

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open Matrix

abbrev Frame (n d : ℕ) := Matrix (Fin (n+1)) (Fin (d+1)) ℂ
end SmallHodge.Branch

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
variable {b : HChartSpace d → HomVec n} {h g : HChartSpace d → HomVec m}
open Matrix

def decompose (d : ℕ) : HomVec d →ₗ[ℂ] ℂ × HChartSpace d where
  toFun v := (v 0,fun j => v j.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma decompose_injective (d : ℕ) : Function.Injective (decompose d) := by
  intro u v e
  have a := congrArg Prod.fst e
  have c := congrArg Prod.snd e
  funext i
  cases i using Fin.cases with
  | zero => exact a
  | succ j => exact congrFun c j

def frame (b : HChartSpace d → HomVec n) (x : HChartSpace d) : Frame n d :=
  LinearMap.toMatrix' ((augmented (b x) (fderiv ℂ b x)).toLinearMap.comp (decompose d))

lemma frame_mul (b : HChartSpace d → HomVec n) (x : HChartSpace d) (v : HomVec d) :
    frame b x *ᵥ v = v 0 • b x + fderiv ℂ b x (fun j => v j.succ) := by
  rw [frame,LinearMap.toMatrix'_mulVec]
  rfl

lemma frame_inj (P : LiftChart Y d) (hx : x ∈ P.U) :
    Function.Injective (frame P.g x).mulVec := by
  have inj := augmented_injective (P.lift.2.2 x hx).1
    (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)) (P.inj x hx)
  intro u v e
  apply decompose_injective d
  apply inj
  rwa [frame_mul,frame_mul] at e
end SmallHodge.Branch

namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
open MvPolynomial
variable {X Y : Set (HSpace n)}

def vanish (Y : Set (HSpace n)) : Ideal (ConePoly n) :=
  ⨅ z : coneOf Y, RingHom.ker (eval z.val)

lemma vanish_iff {P : ConePoly n} :
    P ∈ vanish Y ↔ ∀ z ∈ coneOf Y, eval z P = 0 := by
  simp only [vanish,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]

lemma vanish_sub (ax : ProjAlg n X) (ay : ProjAlg n Y)
    (inc : vanish Y ≤ vanish X) : X ⊆ Y := by
  obtain ⟨F,hom,eq⟩ := ay
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem ax hx
  refine (eq _).mpr ⟨z,hz,rfl,?_⟩
  intro p hp
  suffices p ∈ vanish Y from vanish_iff.mp (inc this) z ⟨hz,hx⟩
  apply vanish_iff.mpr
  intro w hw
  obtain ⟨v,hv,e,h⟩ := (eq _).mp hw.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 hv e.symm
  obtain ⟨d,hd⟩ := hom p hp
  rw [Facts.eval_smul hd,h p hp,mul_zero]

def Irred (Y : Set (HSpace n)) : Prop :=
  Y.Nonempty ∧ ¬ ∃ U V, ProjAlg n U ∧ ProjAlg n V ∧ U ⊂ Y ∧ V ⊂ Y ∧ U ∪ V = Y

end SmallHodge.Descent

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {z : HomVec n} {p q : ConePoly n}

def line (z : HomVec n) (p : ConePoly n) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (p.totalDegree+1),
    Polynomial.monomial i (eval z (homogeneousComponent i p))

lemma line_eval (z : HomVec n) (p : ConePoly n) (c : ℂ) :
    (line z p).eval c = eval (c • z) p := by
  rw [line,Polynomial.eval_finsetSum]
  refine Eq.trans ?_ (congrArg (eval (c • z)) (sum_homogeneousComponent p))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_monomial,Facts.eval_smul (homogeneousComponent_isHomogeneous _ _),mul_comm]

lemma line_coeff (z : HomVec n) (p : ConePoly n) (i : ℕ) :
    (line z p).coeff i = eval z (homogeneousComponent i p) := by
  rw [line,Polynomial.finsetSum_coeff]
  by_cases h : i < p.totalDegree+1
  · simp [Polynomial.coeff_monomial,h]
  have lt : p.totalDegree < i := by omega
  simp [Polynomial.coeff_monomial,h,homogeneousComponent_eq_zero i p lt]

lemma punctured_eq {u v : Polynomial ℂ}
    (e : ∀ c : ℂ, c ≠ 0 → u.eval c = v.eval c) : u = v := by
  apply mul_right_cancel₀ (Polynomial.X_ne_zero (R := ℂ))
  apply Polynomial.funext
  intro c
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X]
  by_cases ne : c = 0
  · rw [ne,mul_zero,mul_zero]
  rw [e c ne]

lemma line_zero (z : HomVec n) (p : ConePoly n) :
    line z p = 0 ↔ ∀ c : ℂ, c ≠ 0 → eval (c • z) p = 0 := by
  constructor
  · intro e c _
    rw [← line_eval,e,Polynomial.eval_zero]
  intro h
  exact punctured_eq (fun c hc => by rw [line_eval,h c hc,Polynomial.eval_zero])

lemma line_product (z : HomVec n) (p q : ConePoly n) :
    line z (p*q) = line z p * line z q := by
  apply Polynomial.funext
  intro c
  rw [Polynomial.eval_mul,line_eval,line_eval,line_eval,map_mul]

lemma line_ne {c : ℂ} (h : eval (c • z) p ≠ 0) :
    ∃ i, eval z (homogeneousComponent i p) ≠ 0 := by
  by_contra! no
  have eq : line z p = 0 := Polynomial.ext fun i => by
    rw [line_coeff,no i,Polynomial.coeff_zero]
  exact h (by rw [← line_eval,eq,Polynomial.eval_zero])

lemma zero_components (h : p ∈ vanish Y) (i : ℕ) : homogeneousComponent i p ∈ vanish Y := by
  apply vanish_iff.mpr
  intro z hz
  have eq := (line_zero z p).mpr (fun c hc => vanish_iff.mp h _ ⟨smul_ne_zero hc hz.1,
    by rw [projPt_smul _ hc]; exact hz.2⟩)
  rw [← line_coeff,eq,Polynomial.coeff_zero]
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {z : HomVec n} {p q : ConePoly n} {U V : Set (HSpace n)}

lemma irred_union (alg : ProjAlg n Y) (irr : Irred Y)
    (au : ProjAlg n U) (av : ProjAlg n V) (cover : Y ⊆ U ∪ V) :
    Y ⊆ U ∨ Y ⊆ V := by
  by_contra! no
  apply irr.2
  refine ⟨Y ∩ U,Y ∩ V,intersection_alg alg au,intersection_alg alg av,
    ⟨inter_subset_left,fun h => no.1 (fun x hx => (h hx).2)⟩,
    ⟨inter_subset_left,fun h => no.2 (fun x hx => (h hx).2)⟩,?_⟩
  rw [← inter_union_distrib_left,inter_eq_left.mpr cover]

def lineLocus (p : ConePoly n) : Set (HSpace n) :=
  {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ line z p = 0}

lemma lineLocus_alg (p : ConePoly n) : ProjAlg n (lineLocus p) := by
  refine ⟨range (fun i => homogeneousComponent i p),?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i,homogeneousComponent_isHomogeneous _ _⟩
  intro x
  constructor
  · rintro ⟨z,hz,e,h⟩
    refine ⟨z,hz,e,?_⟩
    rintro _ ⟨i,rfl⟩
    rw [← line_coeff,h,Polynomial.coeff_zero]
  rintro ⟨z,hz,e,h⟩
  refine ⟨z,hz,e,Polynomial.ext ?_⟩
  intro i
  rw [line_coeff,h _ ⟨i,rfl⟩,Polynomial.coeff_zero]

lemma vanish_of_line (sub : Y ⊆ lineLocus p) : p ∈ vanish Y := by
  apply vanish_iff.mpr
  intro z hz
  obtain ⟨w,hw,e,h⟩ := sub hz.2
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq hz.1 hw e.symm
  exact (line_zero _ _).mp h c hc

lemma prime_vanish (alg : ProjAlg n Y) (irr : Irred Y) : (vanish Y).IsPrime := by
  constructor
  · obtain ⟨x,hx⟩ := irr.1
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    intro e
    have h : 1 ∈ vanish Y := e.symm ▸ Submodule.mem_top
    exact one_ne_zero ((map_one (eval z)).symm.trans (vanish_iff.mp h z ⟨hz,hx⟩))
  intro p q h
  apply Or.imp vanish_of_line vanish_of_line
  apply irred_union alg irr (lineLocus_alg p) (lineLocus_alg q)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
  have e := (line_zero z (p*q)).mpr (fun c hc => vanish_iff.mp h _ ⟨smul_ne_zero hc hz,
    by rw [projPt_smul _ hc]; exact hx⟩)
  rw [line_product,mul_eq_zero] at e
  exact e.imp (fun a => ⟨z,hz,rfl,a⟩) (fun a => ⟨z,hz,rfl,a⟩)
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}

abbrev MatrixRows (n k : ℕ) := Fin (k+1) → HomVec n
variable {K : Type} [Field K] [Algebra ℂ K]

lemma coordinate_field (alg : ProjAlg n Y) (irr : Irred Y) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra ℂ E) (φ : ConePoly n →ₐ[ℂ] E),
      ∀ p, φ p = 0 ↔ p ∈ vanish Y := by
  let _ := prime_vanish alg irr
  let Q := (ConePoly n) ⧸ vanish Y
  let E := FractionRing Q
  let φ : ConePoly n →ₐ[ℂ] E :=
    (IsScalarTower.toAlgHom ℂ Q E).comp (Ideal.Quotient.mkₐ ℂ (vanish Y))
  refine ⟨E,inferInstance,inferInstance,φ,?_⟩
  intro p
  change algebraMap Q E (Ideal.Quotient.mk (vanish Y) p) = 0 ↔ _
  rw [← map_zero (algebraMap Q E),(IsFractionRing.injective Q E).eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

def Avoids (Y : Set (HSpace n)) (T : MatrixRows n k) : Prop :=
  ∀ z ∈ coneOf Y, rows T z ≠ 0

lemma eval_rows (T : MatrixRows n k) (z : HomVec n) :
    rowValues (fun j => linearRow (T j)) z = rows T z := by
  funext j
  exact eval_linearRow _ _

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {K I : Type} [Field K] [Algebra ℂ K]

def prepend (T : MatrixRows n k) (u : HomVec n) : MatrixRows n (k+1) :=
  Fin.cons u T

lemma prepend_zero (T : MatrixRows n k) (u : HomVec n) :
    prepend T u 0 = u := by simp [prepend]

lemma prepend_succ (T : MatrixRows n k) (u : HomVec n) (j : Fin (k+1)) :
    prepend T u j.succ = T j := by simp [prepend]

lemma avoid_prepend {T : MatrixRows n k} (a : Avoids Y T) (u : HomVec n) :
    Avoids Y (prepend T u) := by
  intro z hz e
  apply a z hz
  funext j
  have h := congrFun e j.succ
  simpa only [SupportDimension.rows,prepend_succ,Pi.zero_apply] using h

def trunc (T : MatrixRows n (k+1)) : MatrixRows n k := fun j => T j.succ

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {K I : Type} [Field K] [Algebra ℂ K]

def pull (T : MatrixRows n m) : ConePoly m →ₐ[ℂ] ConePoly n :=
  bind₁ (fun j => linearRow (T j))

lemma pull_eval (T : MatrixRows n m) (z : HomVec n) (p : ConePoly m) :
    eval z (pull T p) = eval (rows T z) p := by
  rw [← eval_rows T z]
  exact eval₂Hom_bind₁ (RingHom.id ℂ) z (fun j => linearRow (T j)) p

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n}

lemma rows_smul (T : MatrixRows n m) (z : HomVec n) (c : ℂ) :
    rows T (c • z) = c • rows T z := by
  funext j
  simp only [SupportDimension.rows,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma cone_scale (h : z ∈ coneOf Y) {c : ℂ} (hc : c ≠ 0) : c • z ∈ coneOf Y :=
  ⟨smul_ne_zero hc h.1,by rw [projPt_smul _ hc]; exact h.2⟩

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding
open scoped ContDiff Topology
variable {n m r k p q t : ℕ}
open MvPolynomial
variable {A B : Obj}

lemma diagonal {x y : HomVec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    projPt x = projPt y ↔ ∀ i j, x i * y j = x j * y i := by
  constructor
  · intro eq
    obtain ⟨a,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hx hy eq
    intro i j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  intro h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  have nj : y j ≠ 0 := hj
  have e : y j • x = x j • y := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_comm,h]
  have nx : x j ≠ 0 := fun z => smul_ne_zero nj hx (by rw [e,z,zero_smul])
  rw [← projPt_smul x nj,e,projPt_smul y nx]
end SmallHodge.Descent

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n} {w : HomVec m}

def target (Y : Set (HSpace n)) (T : MatrixRows n m) : Set (HSpace m) :=
  (fun z => projPt (rows T z)) '' coneOf Y

lemma target_rep (a : Avoids Y T) (hz : z ∈ coneOf Y) :
    rows T z ∈ coneOf (target Y T) :=
  ⟨a z hz,z,hz,rfl⟩

lemma target_cone (a : Avoids Y T) (hw : w ∈ coneOf (target Y T)) :
    ∃ z ∈ coneOf Y, rows T z = w := by
  obtain ⟨z,hz,e⟩ := hw.2
  have nw := a z hz
  obtain ⟨c,hc,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 nw e.symm
  exact ⟨_,cone_scale hz hc,rows_smul _ _ _⟩

abbrev MatrixIndex (m : ℕ) := Fin (m+1) × Fin (m+1)

def minorRows (T : MatrixRows n m) (w : HomVec m)
    (a : MatrixIndex m × Fin (n+1)) : ℂ :=
  w a.1.1 * T a.1.2 a.2 - w a.1.2 * T a.1.1 a.2

def minors (T : MatrixRows n m)
    (a : MatrixIndex m × Fin (n+1)) : ConePoly m :=
  X a.1.1 * C (T a.1.2 a.2) - X a.1.2 * C (T a.1.1 a.2)

lemma minor_eq (T : MatrixRows n m) (w : HomVec m) (z : HomVec n)
    (i j : Fin (m+1)) :
    (∑ s, minorRows T w ((i,j),s) * z s) = w i * rows T z j - w j * rows T z i := by
  simp only [minorRows,SupportDimension.rows,sub_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.mul_sum]

lemma minor_eval (T : MatrixRows n m) (w : HomVec m)
    (p : MvPolynomial (MatrixIndex m × Fin (n+1)) ℂ) :
    eval w (aeval (minors T) p) = eval (minorRows T w) p := by
  rw [← aeval_eq_eval,comp_aeval_apply]
  have h : (fun i => aeval w (minors T i)) = minorRows T w := by
    funext i
    simp [minors,minorRows]
  rw [h,aeval_eq_eval]

lemma separate_target (alg : ProjAlg n Y) (a : Avoids Y T)
    (nz : w ≠ 0) (miss : projPt w ∉ target Y T) :
    ∃ p ∈ vanish (target Y T), eval w p = 1 := by
  have good : ∀ z ∈ coneOf Y, ∃ l, (∑ s, minorRows T w (l,s) * z s) ≠ 0 := by
    intro z hz
    by_contra! no
    apply miss
    refine ⟨z,hz,((diagonal nz (a z hz)).mpr ?_).symm⟩
    intro i j
    exact sub_eq_zero.mp ((minor_eq T w z i j).symm.trans (no (i,j)))
  obtain ⟨p,hp,exc⟩ := cone_row_opens alg _ (minorRows T w) good
  refine ⟨aeval (minors T) p,?_,by rw [minor_eval,hp]⟩
  apply vanish_iff.mpr
  intro v hv
  obtain ⟨z,hz,rfl⟩ := target_cone a hv
  rw [minor_eval]
  by_contra h
  obtain ⟨⟨i,j⟩,bad⟩ := exc _ h z hz
  exact bad (by rw [minor_eq,mul_comm,sub_self])

lemma target_alg (alg : ProjAlg n Y) (a : Avoids Y T) : ProjAlg m (target Y T) := by
  let P := {p : ConePoly m | (∃ j, p.IsHomogeneous j) ∧ p ∈ vanish (target Y T)}
  refine ⟨P,fun _ h => h.1,?_⟩
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,a z hz,rfl,fun _ h => vanish_iff.mp h.2 _ (target_rep a hz)⟩
  rintro ⟨w,nz,rfl,h⟩
  by_contra miss
  obtain ⟨p,hp,e⟩ := separate_target alg a nz miss
  obtain ⟨i,ne⟩ := line_ne (z := w) (p := p) (c := 1) (by rw [one_smul,e]; exact one_ne_zero)
  exact ne (h _ ⟨⟨i,homogeneousComponent_isHomogeneous _ _⟩,zero_components hp i⟩)
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {Z : Set (HSpace n)}

lemma outside_ideal (alg : ProjAlg n Y) (az : ProjAlg n Z) (miss : ¬ Y ⊆ Z) :
    ∃ p ∈ vanish Z, p ∉ vanish Y := by
  by_contra! no
  exact miss (vanish_sub alg az (fun _ h => no _ h))

lemma irred_of_prime (alg : ProjAlg n Y) (ne : Y.Nonempty) (pr : (vanish Y).IsPrime) :
    Irred Y := by
  refine ⟨ne,?_⟩
  rintro ⟨U,V,au,av,us,vs,e⟩
  obtain ⟨p,hp,np⟩ := outside_ideal alg au us.2
  obtain ⟨q,hq,nq⟩ := outside_ideal alg av vs.2
  have h : p*q ∈ vanish Y := by
    apply vanish_iff.mpr
    intro z hz
    rw [map_mul]
    rcases show projPt z ∈ U ∪ V from e.symm ▸ hz.2 with hu|hv
    · rw [vanish_iff.mp hp z ⟨hz.1,hu⟩,zero_mul]
    · rw [vanish_iff.mp hq z ⟨hz.1,hv⟩,mul_zero]
  exact (pr.mem_or_mem h).elim np nq

lemma pull_vanish (a : Avoids Y T) (p : ConePoly m) :
    pull T p ∈ vanish Y ↔ p ∈ vanish (target Y T) := by
  rw [vanish_iff,vanish_iff]
  constructor
  · intro h w hw
    obtain ⟨z,hz,rfl⟩ := target_cone a hw
    rw [← pull_eval,h _ hz]
  intro h z hz
  rw [pull_eval,h _ (target_rep a hz)]

lemma target_irred (alg : ProjAlg n Y) (irr : Irred Y) (a : Avoids Y T) :
    Irred (target Y T) := by
  apply irred_of_prime (target_alg alg a)
  · obtain ⟨x,hx⟩ := irr.1
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    exact ⟨_,(target_rep a (z := z) ⟨hz,hx⟩).2⟩
  have e : vanish (target Y T) = Ideal.comap (pull T) (vanish Y) :=
    Ideal.ext fun p => (pull_vanish a p).symm
  rw [e]
  let _ := prime_vanish alg irr
  exact Ideal.IsPrime.comap _

def composeRows (D : MatrixRows m k) (T : MatrixRows n m) : MatrixRows n k :=
  fun j i => ∑ b, D j b * T b i

lemma rows_comp (D : MatrixRows m k) (T : MatrixRows n m) (z : HomVec n) :
    rows (composeRows D T) z = rows D (rows T z) := by
  funext j
  simp only [SupportDimension.rows,composeRows,Finset.sum_mul,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma small_back (alg : ProjAlg n Y) (a : Avoids Y T) (sm : SmallSupport m k (target Y T)) :
    SmallSupport n k Y := by
  obtain ⟨_,D,avoids⟩ := sm
  refine ⟨alg,composeRows D T,?_⟩
  intro z nz hz
  have h := target_rep a (z := z) ⟨nz,hz⟩
  change ∃ j, rows (composeRows D T) z j ≠ 0
  rw [rows_comp]
  exact avoids _ h.1 h.2
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {Z : Set (HSpace (k+1))} {T : MatrixRows n (k+1)}

def MinimumRows (Y : Set (HSpace n)) (k : ℕ) : Prop :=
  ∀ M : Fin k → HomVec n, ∃ z ∈ coneOf Y, rows M z = 0

lemma minimum_rows (alg : ProjAlg n Y) (ne : Y.Nonempty)
    (min : ∀ j < k, ¬ SmallSupport n j Y) : MinimumRows Y k := by
  intro M
  cases k with
  | zero =>
    obtain ⟨x,hx⟩ := ne
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    exact ⟨z,⟨hz,hx⟩,funext fun i => Fin.elim0 i⟩
  | succ k =>
    by_contra! no
    refine min k (Nat.lt_succ_self _) ⟨alg,M,?_⟩
    intro z hz hy
    exact Function.ne_iff.mp (no z ⟨hz,hy⟩)

def tails (k : ℕ) : MatrixRows (k+1) k :=
  fun j i => if i = j.succ then 1 else 0

lemma rows_tails (w : HomVec (k+1)) :
    rows (tails k) w = (fun j => w j.succ) := by
  funext j
  simp [SupportDimension.rows,tails]

lemma target_tails (a : Avoids Y T) (at' : Avoids Y (trunc T)) :
    Avoids (target Y T) (tails k) := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := target_cone a hw
  rw [rows_tails]
  exact at' z hz

lemma independent {D : MatrixRows n k} (a : Avoids Y D) (min : MinimumRows Y k)
    {p : ConePoly k} (v : ∀ z ∈ coneOf Y, eval (rows D z) p = 0) : p = 0 := by
  by_contra bad
  obtain ⟨x,hx,nz⟩ := direction_ne p bad
  obtain ⟨M,hm⟩ := avoid_direction (coneOf Y) (fun _ hz _ hc => cone_scale hz hc)
    D (fun z hz => Function.ne_iff.mp (a z hz)) x hx (fun z hz e => nz (e ▸ v z hz))
  obtain ⟨z,hz,zero⟩ := min M
  obtain ⟨j,nj⟩ := hm z hz
  exact nj (by rw [zero]; rfl)

end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {K : Type} [Field K]

lemma as_eval (f : Polynomial (ConePoly k) →+* K)
    (p : Polynomial (ConePoly k)) :
    f p = Polynomial.eval₂ (f.comp Polynomial.C) (f Polynomial.X) p := by
  have e : f = Polynomial.eval₂RingHom (f.comp Polynomial.C) (f Polynomial.X) := by
    ext a
    all_goals simp
  exact DFunLike.congr_fun e p

lemma principal_kernel (f : Polynomial (ConePoly k) →+* K)
    (inj : Function.Injective (f.comp Polynomial.C))
    (int : ∃ p, p.Monic ∧ f p = 0) :
    ∃ q : Polynomial (ConePoly k), q.Monic ∧ ∀ p, f p = 0 ↔ q ∣ p := by
  let _ : Algebra (ConePoly k) K := (f.comp Polynomial.C).toAlgebra
  have tf : Module.IsTorsionFree (ConePoly k) K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have h : IsIntegral (ConePoly k) (f Polynomial.X) := by
    obtain ⟨p,mp,hp⟩ := int
    refine ⟨p,mp,?_⟩
    exact (as_eval f p).symm.trans hp
  refine ⟨minpoly (ConePoly k) (f Polynomial.X),minpoly.monic h,?_⟩
  intro p
  rw [as_eval f p]
  exact minpoly.isIntegrallyClosed_dvd_iff h p

def splitVar (k : ℕ) : ConePoly (k+1) ≃ₐ[ℂ] Polynomial (ConePoly k) :=
  MvPolynomial.finSuccEquiv ℂ (k+1)

lemma split_eval (z : HomVec (k+1)) (p : ConePoly (k+1)) :
    Polynomial.eval₂ (eval (fun j => z j.succ)) (z 0) (splitVar k p) = eval z p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [splitVar,MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => rw [map_add,Polynomial.eval₂_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval₂_mul,hp,map_mul,eval_X]
    cases i using Fin.cases with
    | zero => rw [splitVar,MvPolynomial.finSuccEquiv_X_zero,Polynomial.eval₂_X]
    | succ i => rw [splitVar,MvPolynomial.finSuccEquiv_X_succ,Polynomial.eval₂_C,eval_X]

lemma unsplit_eval (z : HomVec (k+1)) (p : Polynomial (ConePoly k)) :
    eval z ((splitVar k).symm p) =
      Polynomial.eval₂ (eval (fun j => z j.succ)) (z 0) p := by
  rw [← split_eval,AlgEquiv.apply_symm_apply]
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {Z : Set (HSpace (k+1))} {T : MatrixRows n k}

theorem integral_given_rows (alg : ProjAlg n Y) (a : Avoids Y T) (b : Fin (n+1)) :
    ∃ q : Polynomial (ConePoly k), q.Monic ∧ ∀ z ∈ coneOf Y,
      Polynomial.eval₂ (eval (rows T z)) (z b) q = 0 := by
  let L (ij : Fin (k+1) × Fin (n+1)) := T ij.1 ij.2
  obtain ⟨p,one,good⟩ := cone_row_opens alg _ L
    (fun z hz => Function.ne_iff.mp (a z hz))
  let V (ij : Fin (k+1) × Fin (n+1)) : ConePoly k :=
    C (L ij) - if ij.2 = b then X ij.1 else 0
  let D (u : HomVec k) (ij : Fin (k+1) × Fin (n+1)) :=
    L ij - if ij.2 = b then u ij.1 else 0
  let P := aeval V p
  have e (u : HomVec k) : eval u P = eval (D u) p := by
    unfold P
    rw [← aeval_eq_eval,comp_aeval_apply,aeval_eq_eval]
    have eq : (fun ij => aeval u (V ij)) = D u := by
      funext ij
      by_cases h : ij.2 = b <;> simp [V,D,h,aeval_eq_eval]
    rw [eq]
  refine ⟨reciprocal P,reciprocal_monic _ ?_,?_⟩
  · rw [e,show D 0 = L by funext ij; simp [D]]
    exact one
  intro z hz
  apply reciprocal_root
  intro hb
  rw [e]
  by_contra nz
  obtain ⟨r,hr⟩ := good _ nz z hz
  apply hr
  simp only [D,L,SupportDimension.rows,sub_mul,Finset.sum_sub_distrib,ite_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,div_mul_cancel₀ _ hb,sub_self]

lemma integral_head (alg : ProjAlg (k+1) Z) (a : Avoids Z (tails k)) :
    ∃ q : Polynomial (ConePoly k), q.Monic ∧ (splitVar k).symm q ∈ vanish Z := by
  obtain ⟨q,hq,root⟩ := integral_given_rows alg a 0
  refine ⟨q,hq,vanish_iff.mpr ?_⟩
  intro z hz
  rw [unsplit_eval,← rows_tails,root z hz]

lemma principal_cone (alg : ProjAlg (k+1) Z) (irr : Irred Z) (a : Avoids Z (tails k))
    (min : MinimumRows Z k) :
    ∃ p : ConePoly (k+1), (splitVar k p).Monic ∧ ∀ g, g ∈ vanish Z ↔ p ∣ g := by
  obtain ⟨K,_,_,φ,ker⟩ := coordinate_field alg irr
  let e := splitVar k
  let f : Polynomial (ConePoly k) →+* K := φ.toRingHom.comp e.symm.toRingEquiv.toRingHom
  have exactF (q) : f q = 0 ↔ e.symm q ∈ vanish Z := ker _
  have inj : Function.Injective (f.comp Polynomial.C) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have h := (exactF (Polynomial.C p)).mp hp
    apply independent a min
    intro z hz
    have v := vanish_iff.mp h z hz
    rw [rows_tails]
    unfold e at v
    rwa [unsplit_eval,Polynomial.eval₂_C] at v
  obtain ⟨g,monic,root⟩ := integral_head alg a
  obtain ⟨q,hq,eq⟩ := principal_kernel f inj ⟨g,monic,(exactF g).mpr root⟩
  refine ⟨e.symm q,by change (e _).Monic; rw [AlgEquiv.apply_symm_apply]; exact hq,?_⟩
  intro p
  have r := (exactF (e p)).symm.trans (eq (e p))
  rw [AlgEquiv.symm_apply_apply] at r
  rw [r]
  constructor
  · intro h
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm h
  intro h
  simpa only [AlgEquiv.apply_symm_apply] using map_dvd e h
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {p : ConePoly n}

lemma principal_homogeneous (gen : ∀ g, g ∈ vanish Y ↔ p ∣ g) :
    p.IsHomogeneous p.totalDegree := by
  have hp := (gen p).mpr dvd_rfl
  have eq : p = homogeneousComponent p.totalDegree p := by
    calc
      p = ∑ i ∈ Finset.range (p.totalDegree+1), homogeneousComponent i p :=
        (sum_homogeneousComponent p).symm
      _ = homogeneousComponent p.totalDegree p := by
        apply Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self _))
        intro i hi ne
        by_contra nz
        have le := totalDegree_le_of_dvd_of_isDomain ((gen _).mp (zero_components hp i)) nz
        have bound := (homogeneousComponent_isHomogeneous i p).totalDegree_le
        rw [Finset.mem_range] at hi
        omega
  have h := homogeneousComponent_isHomogeneous p.totalDegree p
  rwa [← eq] at h

def locus (p : ConePoly n) : Set (HSpace n) :=
  {x | ∃ z, z ≠ 0 ∧ projPt z = x ∧ eval z p = 0}

lemma principal_locus (alg : ProjAlg n Y) (gen : ∀ g, g ∈ vanish Y ↔ p ∣ g) :
    Y = locus p := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := rep_of_mem alg hx
    exact ⟨z,hz,rfl,vanish_iff.mp ((gen _).mpr dvd_rfl) z ⟨hz,hx⟩⟩
  have al : ProjAlg n (locus p) := by
    refine ⟨{p},?_,?_⟩
    · rintro g (rfl : g = p)
      exact ⟨_,principal_homogeneous gen⟩
    intro x
    simp [locus]
  apply vanish_sub al alg
  intro q hq
  obtain ⟨u,rfl⟩ := (gen q).mp hq
  apply vanish_iff.mpr
  rintro z ⟨nz,w,nw,e,h⟩
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq nz nw e.symm
  rw [map_mul,Facts.eval_smul (principal_homogeneous gen),h,mul_zero,zero_mul]

lemma principal_prime (pr : (vanish Y).IsPrime) (gen : ∀ g, g ∈ vanish Y ↔ p ∣ g)
    (ne : p ≠ 0) : Prime p := by
  refine ⟨ne,fun h => pr.ne_top ((vanish Y).eq_top_of_isUnit_mem ((gen _).mpr dvd_rfl) h),?_⟩
  intro a b h
  exact (pr.mem_or_mem ((gen _).mpr h)).imp (gen a).mp (gen b).mp

def Standard (p : ConePoly (k+1)) : Prop :=
  Prime p ∧ p.IsHomogeneous p.totalDegree ∧ (splitVar k p).Monic
end SmallHodge.Descent.Projection

namespace SmallHodge.Descent.Projection
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter Padding MvPolynomial
open scoped ContDiff Topology
variable {m n k r d j : ℕ} {Y : Set (HSpace n)} {A B : Obj}
variable {T : MatrixRows n m} {z : HomVec n} {w : HomVec m}

def affine (Y : Set (HSpace n)) : Set (HomVec n) :=
  ⋂ p ∈ vanish Y, {z | eval z p = 0}

lemma closed_affine (Y : Set (HSpace n)) : IsClosed (affine Y) :=
  isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

lemma affine_of_cone (hz : z ∈ coneOf Y) : z ∈ affine Y :=
  mem_iInter₂.mpr fun _ h => vanish_iff.mp h z hz

lemma cone_of_affine (alg : ProjAlg n Y) (nz : z ≠ 0) (hz : z ∈ affine Y) :
    z ∈ coneOf Y := by
  obtain ⟨F,hf,eq⟩ := alg
  refine ⟨nz,(eq _).mpr ⟨z,nz,rfl,?_⟩⟩
  intro p hp
  apply mem_iInter₂.mp hz p
  apply vanish_iff.mpr
  intro w hw
  obtain ⟨v,hv,e,zero⟩ := (eq _).mp hw.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hw.1 hv e.symm
  obtain ⟨d,hd⟩ := hf p hp
  rw [Facts.eval_smul hd,zero _ hp,mul_zero]

lemma rows_continuous (T : MatrixRows n m) :
    Continuous (fun z : HomVec n => rows T z) := by
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

lemma projection_bound (alg : ProjAlg n Y) (a : Avoids Y T) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ coneOf Y, ‖z‖ ≤ M * ‖rows T z‖ := by
  let S := Metric.sphere (0 : HomVec n) 1 ∩ affine Y
  have cp : IsCompact S := (isCompact_sphere _ _).inter_right (closed_affine _)
  have nz (w) (hw : w ∈ S) : ‖rows T w‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    apply a w
    exact cone_of_affine alg (fun h => by simpa [h] using Metric.mem_sphere.mp hw.1) hw.2
  have co : ContinuousOn (fun w => ‖rows T w‖⁻¹) S :=
    (rows_continuous T).norm.continuousOn.inv₀ nz
  obtain ⟨K,hk⟩ := cp.exists_bound_of_continuousOn co
  refine ⟨max K 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro z hz
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  have cn : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz.1))
  have hc : ‖c‖ = ‖z‖⁻¹ := by simp [c]
  have h : c • z ∈ S := by
    refine ⟨Metric.mem_sphere.mpr ?_,affine_of_cone (cone_scale hz cn)⟩
    rw [dist_zero_right,norm_smul,hc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
  have le := (hk _ h).trans (le_max_left K 1)
  rw [rows_smul,norm_smul,hc,mul_inv_rev,inv_inv,Real.norm_of_nonneg
    (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),mul_comm,← div_eq_mul_inv] at le
  exact (div_le_iff₀ (norm_pos_iff.mpr (a _ hz))).mp le

end SmallHodge.Descent.Projection

namespace SmallHodge.Branch
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

def front (t : ℂ) (z : HomVec k) : HomVec (k+1) := Fin.cons t z

lemma front_tails (t : ℂ) (z : HomVec k) : rows (tails k) (front t z) = z := by
  rw [rows_tails]
  exact funext fun j => Fin.cons_succ _ _ j

lemma front_ne (t : ℂ) {z : HomVec k} (nz : z ≠ 0) : front t z ≠ 0 := by
  intro eq
  apply nz
  funext j
  simpa [front] using congrFun eq j.succ

lemma front_scale (t c : ℂ) (z : HomVec k) :
    front (c*t) (c • z) = c • front t z := by
  funext i
  cases i using Fin.cases <;> simp [front]

def specialized (p : ConePoly (k+1)) (z : HomVec k) :=
  (splitVar k p).map (eval z)

lemma front_eval (t : ℂ) (z : HomVec k) (p : ConePoly (k+1)) :
    eval (front t z) p = (specialized p z).eval t := by
  rw [← split_eval,specialized,Polynomial.eval_map]
  simp [front]

end SmallHodge.Branch

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
open Matrix

def action (T : MatrixRows n d) : HomVec n →L[ℂ] HomVec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin T)

lemma linear_small (F : MatrixRows d n) (inj : Function.Injective (action F)) :
    SmallSupport n d (target (Branch.ambient d).S F) := by
  have a : Avoids (Branch.ambient d).S F :=
    fun u hu eq => hu.1 (inj (eq.trans (map_zero _).symm))
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective (action F).toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨target_alg (Branch.ambient d).alg a,LinearMap.toMatrix' L,?_⟩
  intro z hz mem
  obtain ⟨u,hu,rfl⟩ := target_cone a (show z ∈ coneOf _ from ⟨hz,mem⟩)
  have eq : L (rows F u) = u := DFunLike.congr_fun hL u
  change ∃ i, (LinearMap.toMatrix' L *ᵥ rows F u) i ≠ 0
  rw [LinearMap.toMatrix'_mulVec,eq]
  exact Function.ne_iff.mp hu.1

def tangent (P : LiftChart Y d) (x : HChartSpace d) :=
  augmented (P.g x) (fderiv ℂ P.g x)

def transverseAt (T : MatrixRows n d) (P : LiftChart Y d) (x : HChartSpace d) :=
  Function.Injective ((action T).comp (tangent P x))

lemma choose_rows (sm : SmallSupport n d Y) (P : LiftChart Y d) (hx : x ∈ P.U) :
    ∃ T : MatrixRows n d, Avoids Y T ∧ transverseAt T P x := by
  let F : MatrixRows d n := frame P.g x
  have inj : Function.Injective (action F) := frame_inj P hx
  obtain ⟨_,T,hT⟩ := small_union sm (linear_small F inj)
  have a : Avoids (Y ∪ target (Branch.ambient d).S F) T :=
    fun z hz => Function.ne_iff.mpr (hT z hz.1 hz.2)
  refine ⟨T,fun _ h => a _ ⟨h.1,Or.inl h.2⟩,?_⟩
  apply (LinearMap.ker_eq_bot (f := ((action T).comp (tangent P x)).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u h
  by_contra ne
  have nt : tangent P x u ≠ 0 := by
    have it : Function.Injective (tangent P x) := augmented_injective (P.lift.2.2 _ hx).1
      (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)) (P.inj _ hx)
    exact fun e => ne (it (e.trans (map_zero _).symm))
  let y : HomVec d := Fin.cons u.1 u.2
  have ey : rows F y = tangent P x u := by
    change frame P.g x *ᵥ y = _
    rw [frame_mul]
    simp only [y,Fin.cons_zero,Fin.cons_succ,tangent,augmented_apply]
  have ny : y ≠ 0 := fun e => nt (ey.symm.trans
    ((congrArg (action F) e).trans (map_zero _)))
  exact a (tangent P x u) ⟨nt,Or.inr ⟨y,⟨ny,_,ny,rfl⟩,congrArg projPt ey⟩⟩ h

lemma transverseAt.surj {P : LiftChart Y d} (h : transverseAt T P x) :
    Function.Surjective ((action T).comp (tangent P x)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((action T).comp (tangent P x)).toLinearMap) ?_).mp h
  simp [Module.finrank_prod,HChartSpace,HomVec,add_comm]
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)

def radial (w : ℂ × HChartSpace d) : HomVec n := w.1 • P.g w.2

lemma radial_base (x : HChartSpace d) : radial P (1,x) = P.g x := one_smul _ _

lemma radial_der (hx : x ∈ P.U) : HasFDerivAt (radial P) (tangent P x) (1,x) := by
  have df := (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)).hasFDerivAt
  have a := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).hasFDerivAt (x := ((1 : ℂ),x))
  have b := (ContinuousLinearMap.snd ℂ ℂ (HChartSpace d)).hasFDerivAt (x := ((1 : ℂ),x))
  have h := a.smul (df.comp ((1 : ℂ),x) b)
  have e : tangent P x = (((1 : ℂ) • ((fderiv ℂ P.g x).comp (ContinuousLinearMap.snd ℂ ℂ _))) + (ContinuousLinearMap.fst ℂ ℂ (HChartSpace d)).smulRight (P.g x)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [tangent,augmented_apply,add_comm]
  rw [e]
  exact h

lemma radial_inverse (hx : x ∈ P.U) (tr : transverseAt T P x) :
    ∃ f : HomVec d → HomVec n, ∀ᶠ w in 𝓝 ((1 : ℂ),x),
      f (rows T (radial P w)) = radial P w := by
  let L := (action T).comp (tangent P x)
  let e := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr tr) (LinearMap.range_eq_top.mpr tr.surj)
  have sm : ContDiffAt ℂ 1 (radial P) ((1 : ℂ),x) :=
    contDiffAt_fst.smul ((complex_c1 P.lift.1 P.lift.2.1 hx).comp _ contDiffAt_snd)
  obtain ⟨f,_,_,_,h⟩ := inverse_patch (e := e) ((action T).contDiff.contDiffAt.comp _ sm)
    ((action T).hasFDerivAt.comp _ (radial_der P hx))
  exact ⟨radial P ∘ f,h.mono fun _ eq => congrArg (radial P) eq⟩

def parameters (i : Fin (n+1)) (w : HomVec n) : ℂ × HChartSpace d :=
  (w i / P.g (P.h (projPt w)) i,P.h (projPt w))

lemma param_at (hx : x ∈ P.U) {i} (hi : P.g x i ≠ 0) :
    Tendsto (parameters P i) (𝓝[coneOf Y] (P.g x)) (𝓝 ((1 : ℂ),x)) ∧
    ∀ᶠ w in 𝓝[coneOf Y] (P.g x), radial P (parameters P i w) = w := by
  let F := 𝓝[coneOf Y] (P.g x)
  have mem := P.image.subset (mem_image_of_mem _ hx)
  have lim : Tendsto projPt F (𝓝 (projPt (P.g x))) :=
    (proj_smooth (P.lift.2.2 _ hx).1).continuousAt.continuousWithinAt
  have ev : ∀ᶠ w in F, projPt w ∈ Y ∩ P.V := by
    filter_upwards [self_mem_nhdsWithin,lim.eventually (P.op.eventually_mem mem.2)] with w hw hv
    exact ⟨hw.2,hv⟩
  have cu : Tendsto (P.h ∘ projPt) F (𝓝 x) := by
    have h := (P.cont _ mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,ev⟩)
    rwa [P.ret _ hx] at h
  have cg := (P.lift.2.1.continuousOn.continuousAt (P.lift.1.mem_nhds hx)).tendsto.comp cu
  have ci := ((continuous_apply i).tendsto (P.g x)).comp cg
  constructor
  · have num : Tendsto (fun w : HomVec n => w i) F (𝓝 (P.g x i)) :=
      (continuous_apply i).continuousWithinAt
    have fr := num.div ci hi
    rw [div_self hi] at fr
    exact fr.prodMk_nhds cu
  filter_upwards [ev,self_mem_nhdsWithin,ci.eventually_ne hi] with w hw hy nw
  obtain ⟨hu,eq⟩ := P.coordinate hw
  obtain ⟨c,_,e⟩ := Facts.exists_smul_of_projPt_eq hy.1 (P.lift.2.2 _ hu).1 eq.symm
  have l : w i / P.g (P.h (projPt w)) i = c :=
    (div_eq_iff nw).mpr (congrFun e i)
  rw [radial,parameters]
  exact (congrArg (· • P.g (P.h (projPt w))) l).trans e.symm

lemma local_linear (hx : x ∈ P.U) (tr : transverseAt T P x) :
    ∃ f : HomVec d → HomVec n, ∀ᶠ z in 𝓝[coneOf Y] (P.g x), f (rows T z) = z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (P.lift.2.2 _ hx).1
  obtain ⟨lim,eq⟩ := param_at P hx (i := i) hi
  obtain ⟨f,hf⟩ := radial_inverse P hx tr
  refine ⟨f,?_⟩
  filter_upwards [lim.eventually hf,eq] with w hw ew
  rwa [ew] at hw
end SmallHodge.Normal

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

def discriminant (p : ConePoly (k+1)) : ConePoly k :=
  (splitVar k p).resultant (splitVar k p).derivative

def Good (p : ConePoly (k+1)) : Prop :=
  p.IsHomogeneous p.totalDegree ∧ (splitVar k p).Monic ∧ discriminant p ≠ 0

lemma resultant_map {K : Type} [Field K] [CharZero K] (f : ConePoly k →+* K)
    (h : (splitVar k p).Monic) :
    f (discriminant p) = ((splitVar k p).map f).resultant ((splitVar k p).map f).derivative := by
  rw [discriminant,← Polynomial.resultant_map_map,
    Polynomial.natDegree_derivative,Polynomial.natDegree_derivative,h.natDegree_map,
    Polynomial.derivative_map]

lemma good (hp : Standard p) : Good p := by
  let K := FractionRing (ConePoly k)
  let f := algebraMap (ConePoly k) K
  have irr : Irreducible (splitVar k p) := hp.1.irreducible.map (splitVar k)
  have ir : Irreducible ((splitVar k p).map f) :=
    (hp.2.2.irreducible_iff_irreducible_map_fraction_map (K := K)).mp irr
  have u := (Polynomial.isUnit_resultant_iff_isCoprime (hp.2.2.map f)).mpr ir.separable
  refine ⟨hp.2.1,hp.2.2,?_⟩
  intro e
  exact u.ne_zero (by rw [← resultant_map f hp.2.2,e,map_zero])

lemma Good.separable (hp : Good p) (z : HomVec k) :
    (specialized p z).Separable ↔ eval z (discriminant p) ≠ 0 := by
  rw [resultant_map _ hp.2.1,← isUnit_iff_ne_zero,
    Polynomial.isUnit_resultant_iff_isCoprime (hp.2.1.map _)]
  rfl

lemma Good.monic (hp : Good p) (z : HomVec k) : (specialized p z).Monic := hp.2.1.map _

lemma Good.degree (hp : Good p) (z : HomVec k) :
    (specialized p z).natDegree = (splitVar k p).natDegree :=
  hp.2.1.natDegree_map _
end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

lemma same_monic {f g : Polynomial ℂ} (mf : f.Monic) (mg : g.Monic) {a b : ℂ}
    (ne : a ≠ 0) (eq : Polynomial.C a * f = Polynomial.C b * g) : a = b ∧ f = g := by
  have h : a = b := by
    have e := congrArg Polynomial.leadingCoeff eq
    simpa only [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,
      mf.leadingCoeff,mg.leadingCoeff,mul_one] using e
  exact ⟨h,mul_left_cancel₀ (Polynomial.C_ne_zero.mpr ne) (h.symm ▸ eq)⟩

lemma Good.scale (hp : Good p) (z : HomVec k) {c : ℂ} (hc : c ≠ 0) :
    c ^ (splitVar k p).natDegree = c ^ p.totalDegree ∧
    specialized p (c • z) = (specialized p z).scaleRoots c := by
  have h : ((specialized p z).scaleRoots c).Monic := by
    rw [Polynomial.Monic,Polynomial.leadingCoeff_scaleRoots,(hp.monic z).leadingCoeff]
  apply same_monic (hp.monic _) h (pow_ne_zero _ hc)
  apply Polynomial.funext
  intro u
  obtain ⟨t,rfl⟩ : ∃ t : ℂ, u = c*t := ⟨u/c,(mul_div_cancel₀ u hc).symm⟩
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,
    Polynomial.scaleRoots_eval_mul,hp.degree,← front_eval,← front_eval,front_scale,
    Facts.eval_smul hp.1]
  ring

lemma Good.degree_eq (hp : Good p) : (splitVar k p).natDegree = p.totalDegree := by
  have e : (Polynomial.X : Polynomial ℂ) ^ (splitVar k p).natDegree =
      Polynomial.X ^ p.totalDegree := by
    apply punctured_eq
    intro c nc
    rw [Polynomial.eval_pow,Polynomial.eval_pow,Polynomial.eval_X]
    exact (hp.scale 0 nc).1
  simpa using congrArg Polynomial.natDegree e

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}

lemma homogeneous_eval {q : ConePoly k} {j : ℕ}
    (h : ∀ (z : HomVec k) (c : ℂ), c ≠ 0 → eval (c • z) q = c^j * eval z q) :
    q.IsHomogeneous j := by
  have eq : homogeneousComponent j q = q := by
    apply MvPolynomial.funext
    intro z
    have line_eq : SmallHodge.Descent.Projection.line z q = Polynomial.monomial j (eval z q) := by
      apply punctured_eq
      intro c nc
      rw [line_eval,h z c nc,Polynomial.eval_monomial,mul_comm]
    rw [← line_coeff,line_eq,Polynomial.coeff_monomial]
    simp
  exact eq ▸ homogeneousComponent_isHomogeneous j q

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
open scoped NNReal

lemma Good.bound_cont (hp : Good p) :
    Continuous (fun z : HomVec k => (specialized p z).cauchyBound) := by
  simp only [Polynomial.cauchyBound,hp.degree,fun x => (hp.monic x).leadingCoeff,
    nnnorm_one,div_one]
  simp only [specialized,Polynomial.coeff_map]
  apply Continuous.add _ continuous_const
  exact Continuous.finset_sup_apply (f := fun i z => ‖eval z ((splitVar k p).coeff i)‖₊)
    (fun i _ => (MvPolynomial.continuous_eval _).nnnorm)

lemma Good.bound (hp : Good p) (cp : IsCompact K) :
    ∃ M : ℝ, ∀ z ∈ K, ∀ t, eval (front t z) p = 0 → ‖t‖ ≤ M := by
  obtain ⟨M,hM⟩ := cp.exists_bound_of_continuousOn
    (NNReal.continuous_coe.comp hp.bound_cont).continuousOn
  refine ⟨M,?_⟩
  intro z hz t ht
  rw [front_eval] at ht
  have h : ‖t‖₊ < (specialized p z).cauchyBound :=
    Polynomial.IsRoot.norm_lt_cauchyBound (hp.monic z).ne_zero ht
  exact (show ‖t‖ < ((specialized p z).cauchyBound : ℝ) from h).le.trans
    ((le_abs_self _).trans (hM z hz))

def equation (p : ConePoly (k+1)) (v : HomVec k × ℂ) : ℂ := eval (front v.2 v.1) p

lemma equation_smooth (p : ConePoly (k+1)) (v : HomVec k × ℂ) :
    ContDiffAt ℂ 1 (equation p) v := by
  unfold equation
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact contDiffAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    apply hp.mul
    cases i using Fin.cases <;> simp only [front,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma vertical (p : ConePoly (k+1)) (z : HomVec k) (t : ℂ) :
    fderiv ℂ (equation p) (z,t) (0,1) = (specialized p z).derivative.eval t := by
  have d := (equation_smooth p (z,t)).differentiableAt one_ne_zero
  have a := d.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))
  have b : HasDerivAt (equation p ∘ (fun u : ℂ => (z,u)))
      ((specialized p z).derivative.eval t) t := by
    simpa only [Function.comp_def,equation,front_eval] using (specialized p z).hasDerivAt t
  exact a.unique b

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma Good.card (hp : Good p) (ne : eval z (discriminant p) ≠ 0) :
    (specialized p z).roots.toFinset.card = p.totalDegree := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots ((hp.separable z).mpr ne)),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,hp.degree,hp.degree_eq]

lemma Good.enumerate (hp : Good p) (ne : eval z (discriminant p) ≠ 0) :
    ∃ u : Fin p.totalDegree → ℂ, Function.Injective u ∧
      ∀ i, equation p (z,u i) = 0 := by
  let e := (Finset.equivFinOfCardEq (hp.card ne)).symm
  refine ⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h),?_⟩
  intro i
  have q := (Polynomial.mem_roots (hp.monic z).ne_zero).mp
    (Multiset.mem_toFinset.mp (e i).property)
  rw [equation,front_eval]
  exact q

lemma Good.factor (hp : Good p) (ne : eval z (discriminant p) ≠ 0)
    {u : Fin p.totalDegree → ℂ} (inj : Function.Injective u)
    (roots : ∀ i, equation p (z,u i) = 0) (t : ℂ) :
    equation p (z,t) = ∏ i, (t - u i) := by
  let S := (specialized p z).roots.toFinset
  have hit (i) : u i ∈ S := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots (hp.monic z).ne_zero).mpr
    simpa only [equation,front_eval,Polynomial.IsRoot] using roots i
  let e : Fin p.totalDegree ≃ ↥S := Equiv.ofBijective (fun i => ⟨u i,hit i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => inj (congrArg Subtype.val h),by rw [Fintype.card_fin,Fintype.card_coe]; exact (hp.card ne).symm⟩)
  have eq : S.val = (specialized p z).roots :=
    (Multiset.toFinset_val _).trans
      (Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots ((hp.separable z).mpr ne)))
  rw [equation,front_eval,(IsAlgClosed.splits _).eval_eq_prod_roots,
    (hp.monic z).leadingCoeff,one_mul,← eq,← Finset.prod_eq_multiset_prod,
    ← Finset.prod_attach]
  exact (Fintype.prod_equiv e _ (fun j => t - j.val) (fun i => rfl)).symm
variable {g : HChartSpace d → HomVec k}

end SmallHodge.Splitting

namespace SmallHodge.Splitting
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}
variable {g : HChartSpace d → HomVec k} {T : HChartSpace d → HChartSpace d}

lemma roots_of_product {j : ℕ} {f : ℂ → ℂ} {h : Fin j → ℂ}
    (factor : ∀ t, f t = ∏ i, (t - h i)) (t : ℂ) :
    f t = 0 ↔ ∃ i, h i = t := by
  rw [factor,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,sub_eq_zero,eq_comm]

end SmallHodge.Splitting

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Splitting SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj} {p : ConePoly (k+1)}
open Metric
variable {K V : Set (HomVec k)} {z : HomVec k} {t : ℂ}

lemma one_factor (f : Polynomial ℂ) {w : Fin d → ℂ}
    (fac : ∀ t, f.eval t = ∏ i, (t - w i))
    (root : f.eval t = 0) (single : ∀ i j, w i = t → w j = t → i = j) :
    f.derivative.eval t ≠ 0 := by
  obtain ⟨i,hi⟩ := (roots_of_product (f := fun t => f.eval t) fac _).mp root
  let P := fun i => Polynomial.X - Polynomial.C (w i)
  have e : f = ∏ i, P i := by
    apply Polynomial.funext
    intro u
    simp only [Polynomial.eval_prod,P,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,fac]
  rw [e,← Finset.mul_prod_erase _ P (Finset.mem_univ i),Polynomial.derivative_mul]
  simp only [P,Polynomial.derivative_X_sub_C,one_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,hi,sub_self,zero_mul,add_zero,
    Polynomial.eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun e =>
    (Finset.mem_erase.mp hj).1 (single j i e.symm hi)

lemma dense_regular (hp : Good p) (z : HomVec k) :
    z ∈ closure {w | eval w (discriminant p) ≠ 0} := by
  by_contra no
  have ev : (fun x => eval x (discriminant p)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds no] with x hx
    exact not_ne_iff.mp (fun ne => hx (subset_closure ne))
  have h := line_identity isOpen_univ convex_univ
    (differentiable_eval (g := id) differentiableOn_id (discriminant p)) (mem_univ z) ev
  exact hp.2.2 (MvPolynomial.funext fun w => (h (mem_univ w)).trans (map_zero _).symm)

lemma simple_limit (hp : Good p) (root : equation p (z,t) = 0)
    {W : Set ℂ} (tw : W ∈ 𝓝 t)
    (unique : ∀ᶠ y in 𝓝 z, ∀ a ∈ W, ∀ b ∈ W, equation p (y,a) = 0 →
      equation p (y,b) = 0 → a = b) :
    (specialized p z).derivative.eval t ≠ 0 := by
  obtain ⟨y,ne,lim⟩ := mem_closure_iff_seq_limit.mp (dense_regular hp z)
  choose w inj roots using fun j => hp.enumerate (ne j)
  obtain ⟨M,hM⟩ := hp.bound (isCompact_closedBall z 1)
  let B := {v : Fin p.totalDegree → ℂ | ∀ i, v i ∈ closedBall (0 : ℂ) M}
  have cp : IsCompact B := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have ev : ∀ᶠ j in atTop, w j ∈ B := by
    filter_upwards [lim.eventually (closedBall_mem_nhds z one_pos)] with j hj i
    rw [mem_closedBall,dist_zero_right]
    exact hM _ hj _ (roots j i)
  obtain ⟨l,_,φ,hφ,cv⟩ := cp.tendsto_subseq' ev.frequently
  have ly := lim.comp hφ.tendsto_atTop
  refine one_factor _ (w := l) ?_ (by simpa only [SmallHodge.Splitting.equation,front_eval] using root) ?_
  · intro u
    have hg : Tendsto (fun j => (y (φ j),u)) atTop (𝓝 (z,u)) := ly.prodMk_nhds tendsto_const_nhds
    have eq := (equation_smooth p (z,u)).continuousAt.tendsto.comp hg
    rw [← front_eval]
    apply tendsto_nhds_unique eq
    have c : Continuous (fun v : Fin p.totalDegree → ℂ => ∏ i, (u - v i)) :=
      continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply _)
    apply (c.continuousAt.tendsto.comp cv).congr'
    exact Eventually.of_forall fun j => (hp.factor (ne (φ j)) (inj _) (roots _) u).symm
  intro i j hi hj
  have mi := (tendsto_pi_nhds.mp cv i) (hi.symm ▸ tw)
  have mj := (tendsto_pi_nhds.mp cv j) (hj.symm ▸ tw)
  obtain ⟨a,ha,ai,aj⟩ := ((ly.eventually unique).and (Eventually.and mi mj)).exists
  exact inj (φ a) (ha _ ai _ aj (roots _ i) (roots _ j))
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Splitting SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}

lemma irred (sm : SmoothProj n d Y) : Irred Y := by
  refine ⟨sm.2.1.nonempty,?_⟩
  rintro ⟨E,F,ae,af,se,sf,eq⟩
  obtain ⟨p,hp,np⟩ := outside_ideal sm.1 af sf.2
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp se.2
  have op := (SmallNerve.isCompact_of_projAlg ae).isClosed.isOpen_compl
  apply np
  apply vanish_iff.mpr
  apply lift_propagate sm p
  refine ⟨Eᶜ,op,⟨y,hy,ny⟩,?_⟩
  intro w hw z hz ez
  have f := (show w ∈ E ∪ F from eq.symm ▸ hw.1).resolve_left hw.2
  exact vanish_iff.mp hp z ⟨hz,ez.symm ▸ f⟩

lemma image_prime (sm : SmoothProj n d Y) (a : Avoids Y T) (L : HomVec n) :
    ∃ p : ConePoly (d+1), Standard p ∧ target Y (prepend T L) = locus p ∧
      p ∈ vanish (target Y (prepend T L)) := by
  have at' := avoid_prepend a L
  have it := target_irred sm.1 (irred sm) at'
  have al := target_alg sm.1 at'
  have mn : MinimumRows (target Y (prepend T L)) d := by
    apply minimum_rows al it.1
    intro j hj sub
    have le : 2*d ≤ 2*j := Nat.cast_le.mp (((smooth_charts sm).dim_lower sm.2.1.nonempty).trans
      (dim_of_small (small_back sm.1 at' sub)))
    omega
  have ag : Avoids Y (trunc (prepend T L)) := by
    rw [show trunc (prepend T L) = T from funext (prepend_succ T L)]
    exact a
  obtain ⟨p,m,gen⟩ := principal_cone al it (target_tails at' ag) mn
  have np : p ≠ 0 := fun h => m.ne_zero (by rw [h,map_zero])
  exact ⟨p,⟨principal_prime (prime_vanish al it) gen np,principal_homogeneous gen,m⟩,
    principal_locus al gen,(gen p).mpr dvd_rfl⟩
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}

lemma finite_fiber (alg : ProjAlg n Y) (a : Avoids Y T) (w : HomVec d) :
    {u ∈ coneOf Y | rows T u = w}.Finite := by
  classical
  choose p mon root using integral_given_rows alg a
  let S (i) := ((p i).map (eval w)).roots.toFinset
  apply Set.Finite.subset (Set.Finite.pi (t := fun i => (S i : Set ℂ)) (fun i => (S i).finite_toSet))
  intro u h i _
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots ((mon i).map (eval w)).ne_zero).mpr
  rw [Polynomial.IsRoot,Polynomial.eval_map,← h.2]
  exact root i u h.1

def scalar (v : HomVec n) : HomVec n →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj 0).comp (action (d := 0) (fun _ => v))

lemma scalar_swap (v z : HomVec n) : scalar v z = eval v (linearRow z) := by
  rw [eval_linearRow]
  change ∑ i, v i * z i = ∑ i, z i * v i
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

lemma scalar_separate {S : Set (HomVec n)} (fin : S.Finite) (nz : ∀ z ∈ S, z ≠ 0) :
    ∃ L : HomVec n, ∀ z ∈ S, scalar L z ≠ 0 := by
  classical
  have non (z) (hz : z ∈ S) : linearRow z ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (nz z hz)
    intro eq
    have e := congrArg (eval (Pi.single i 1)) eq
    exact hi (by simpa [eval_linearRow,Pi.single_apply] using e)
  let F : ConePoly n := ∏ z ∈ fin.toFinset, linearRow z
  have nF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => non _ (fin.mem_toFinset.mp h)
  obtain ⟨v,_,ne⟩ := direction_ne F nF
  refine ⟨v,?_⟩
  intro z hz
  rw [scalar_swap]
  unfold F at ne
  rw [map_prod] at ne
  exact Finset.prod_ne_zero_iff.mp ne _ (fin.mem_toFinset.mpr hz)

lemma extra_row (alg : ProjAlg n Y) (a : Avoids Y T) (z : HomVec n) (nv : v ≠ 0) :
    ∃ L : HomVec n, scalar L v ≠ 0 ∧
      ∀ u ∈ coneOf Y, rows T u = rows T z → scalar L u = scalar L z → u = z := by
  let S := {u ∈ coneOf Y | rows T u = rows T z} \ {z}
  have fin : S.Finite := (finite_fiber alg a _).sdiff
  obtain ⟨L,hL⟩ := scalar_separate ((fin.image (fun u => u - z)).insert v)
    (by rintro w (rfl|⟨u,h,rfl⟩); exact nv; exact sub_ne_zero.mpr h.2)
  refine ⟨L,hL _ (mem_insert _ _),?_⟩
  intro u hu eu e
  by_contra ne
  exact hL (u-z) (Or.inr ⟨u,⟨⟨hu,eu⟩,ne⟩,rfl⟩) (by rw [map_sub,e,sub_self])

lemma prepend_apply (T : MatrixRows n d) (L z : HomVec n) :
    rows (prepend T L) z = front (scalar L z) (rows T z) := by
  funext j
  cases j using Fin.cases with
  | zero => simp only [SupportDimension.rows,prepend_zero,front,Fin.cons_zero]; rfl
  | succ i => simp only [SupportDimension.rows,prepend_succ,front,Fin.cons_succ]
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)
open Metric

lemma proper_rows (alg : ProjAlg n Y) (a : Avoids Y T) (hz : z ∈ coneOf Y)
    (unique : ∀ u ∈ coneOf Y, rows T u = rows T z → u = z)
    {W : Set (HomVec n)} (hW : W ∈ 𝓝[coneOf Y] z) :
    ∀ᶠ y in 𝓝 (rows T z), ∀ u ∈ coneOf Y, rows T u = y → u ∈ W := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hW
  obtain ⟨M,hM,bd⟩ := projection_bound alg a
  let R := ‖rows T z‖ + 1
  let K := (closedBall (0 : HomVec n) (M * R) ∩ affine Y) ∩ (ball z ε)ᶜ
  have cp : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (closed_affine _)).inter_right isOpen_ball.isClosed_compl
  have miss : rows T z ∉ rows T '' K := by
    rintro ⟨u,hu,eq⟩
    have ne : u ≠ 0 := fun h => a _ hz (eq.symm.trans (by rw [h]; exact map_zero (action T)))
    have e := unique _ (cone_of_affine alg ne hu.1.2) eq
    exact hu.2 (e.symm ▸ mem_ball_self hε)
  have ev : ∀ᶠ y in 𝓝 (rows T z), ‖y‖ < R :=
    (isOpen_lt continuous_norm continuous_const).eventually_mem
      (show rows T z ∈ {y | ‖y‖ < R} from lt_add_one ‖rows T z‖)
  have nc : ∀ᶠ y in 𝓝 (rows T z), y ∉ rows T '' K :=
    (cp.image (rows_continuous T)).isClosed.isOpen_compl.eventually_mem miss
  filter_upwards [ev,nc] with y hy ny u hu eq
  apply hsub
  refine ⟨?_,hu⟩
  by_contra bad
  refine ny ⟨u,⟨⟨?_,affine_of_cone hu⟩,bad⟩,eq⟩
  rw [mem_closedBall,dist_zero_right]
  exact (bd u hu).trans (mul_le_mul_of_nonneg_left (eq.symm ▸ hy.le) hM.le)
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)
open SmallHodge.Splitting
variable {L : HomVec n} {p : ConePoly (d+1)} {y : HomVec d} {t : ℂ}

lemma front_inj {u v : ℂ} {s b : HomVec d} (e : front u s = front v b) :
    u = v ∧ s = b := by
  constructor
  · simpa [front] using congrFun e 0
  · simpa only [front_tails] using congrArg (rows (tails d)) e

lemma row_lift (a : Avoids Y T) (h : target Y (prepend T L) = locus p)
    (ne : y ≠ 0) (e : equation p (y,t) = 0) :
    ∃ u ∈ coneOf Y, rows T u = y ∧ scalar L u = t := by
  have c : front t y ∈ coneOf (target Y (prepend T L)) := by
    rw [h]
    exact ⟨front_ne _ ne,_,front_ne _ ne,rfl,e⟩
  obtain ⟨u,hu,q⟩ := target_cone (avoid_prepend a L) c
  rw [prepend_apply] at q
  exact ⟨u,hu,(front_inj q).2,(front_inj q).1⟩

lemma row_unique (sep : ∀ u ∈ coneOf Y, rows T u = rows T z →
    scalar L u = scalar L z → u = z) :
    ∀ u ∈ coneOf Y, rows (prepend T L) u = rows (prepend T L) z → u = z := by
  intro u hu eq
  rw [prepend_apply,prepend_apply] at eq
  exact sep u hu (front_inj eq).2 (front_inj eq).1

lemma front_cont : Continuous (fun u : HomVec d × ℂ => front u.2 u.1) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa [front] using (continuous_snd : Continuous (fun u : HomVec d × ℂ => u.2))
  | succ i => simpa [front,Function.comp_def] using! ((continuous_apply i).comp
      (continuous_fst : Continuous (fun u : HomVec d × ℂ => u.1)))

lemma simple_from_point (sm : SmoothProj n d Y) (a : Avoids Y T)
    (hx : x ∈ P.U) (tr : transverseAt T P x)
    (sep : ∀ u ∈ coneOf Y, rows T u = rows T (P.g x) →
      scalar L u = scalar L (P.g x) → u = P.g x)
    (hp : Standard p) (h : target Y (prepend T L) = locus p)
    (vp : p ∈ vanish (target Y (prepend T L))) :
    (specialized p (rows T (P.g x))).derivative.eval (scalar L (P.g x)) ≠ 0 := by
  have hz : P.g x ∈ coneOf Y := P.lift.2.2 _ hx
  have av := avoid_prepend a L
  have root := vanish_iff.mp vp _ (target_rep av hz)
  rw [prepend_apply] at root
  obtain ⟨f,ef⟩ := local_linear P hx tr
  let W := {u | f (rows T u) = u}
  have proper := proper_rows sm.1 av hz (row_unique sep) (W := W) ef
  rw [prepend_apply] at proper
  let B := {b : HomVec d × ℂ | ∀ u ∈ coneOf Y, rows (prepend T L) u = front b.2 b.1 → u ∈ W}
  have lim : Tendsto (fun u : HomVec d × ℂ => front u.2 u.1)
      (𝓝 (rows T (P.g x),scalar L (P.g x))) (𝓝 (front (scalar L (P.g x)) (rows T (P.g x)))) :=
    (front_cont (d := d)).continuousAt
  have nb : B ∈ 𝓝 (rows T (P.g x),scalar L (P.g x)) := lim.eventually proper
  obtain ⟨U,hu,V,hv,uv⟩ := mem_nhds_prod_iff.mp nb
  apply simple_limit (good hp) (show equation p (rows T (P.g x), scalar L (P.g x)) = 0 from root) hv
  filter_upwards [hu,eventually_ne_nhds (a _ hz)] with y hy ne
  have eq (t : ℂ) (ht : t ∈ V) (e : equation p (y,t) = 0) : scalar L (f y) = t := by
    obtain ⟨u,wu,eu,tu⟩ := row_lift a h ne e
    have k : f (rows T u) = u :=
      uv (show (y,t) ∈ U ×ˢ V from ⟨hy,ht⟩) u wu (by rw [prepend_apply,eu,tu])
    rw [eu] at k
    rw [k,tu]
  intro r hr s hs er es
  exact (eq r hr er).symm.trans (eq s hs es)
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
variable {n m d k r s : ℕ} {Y : Set (HSpace n)} {U : Set (HChartSpace d)} {x : HChartSpace d}
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {A B : Obj}
variable {T : MatrixRows n d} {z v : HomVec n}
variable (P : LiftChart Y d)
open SmallHodge.Splitting
variable {L : HomVec n} {p : ConePoly (d+1)} {q : ConePoly n}

def value (p : ConePoly n) (u : HomVec n) := eval u p

lemma pull_hom (T : MatrixRows n d) {q : ConePoly d} (hom : q.IsHomogeneous k) :
    (pull T q).IsHomogeneous k := by
  apply homogeneous_eval
  intro z c _
  rw [pull_eval,pull_eval,rows_smul,Facts.eval_smul hom]

lemma pull_der (p : ConePoly (d+1)) (T : MatrixRows n d) (L z : HomVec n) :
    HasFDerivAt (value (pull (prepend T L) p))
      ((fderiv ℂ (equation p) (rows T z, scalar L z)).comp ((action T).prod (scalar L))) z := by
  let D := (action T).prod (scalar L)
  have eq : value (pull (prepend T L) p) = equation p ∘ D := by
    funext u
    rw [value,pull_eval,prepend_apply]
    rfl
  rw [eq]
  exact ((equation_smooth p (D z)).differentiableAt one_ne_zero).hasFDerivAt.comp _ D.hasFDerivAt

lemma radial_vanish (hx : x ∈ P.U) (h : q ∈ vanish Y)
    {D : HomVec n →L[ℂ] ℂ} (der : HasFDerivAt (value q) D (P.g x))
    (u : ℂ × HChartSpace d) : D (tangent P x u) = 0 := by
  have eq : (fun _ : ℂ × HChartSpace d => (0 : ℂ)) =ᶠ[𝓝 (1,x)] (value q ∘ radial P) := by
    have ev : ∀ᶠ v in 𝓝 ((1:ℂ),x), v.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually (eventually_ne_nhds one_ne_zero)
    filter_upwards [ev,continuous_snd.continuousAt.preimage_mem_nhds (P.lift.1.mem_nhds hx)] with v hv hu
    exact (vanish_iff.mp h _ (cone_scale (P.lift.2.2 _ hu) hv)).symm
  have d : HasFDerivAt (value q) D (radial P (1,x)) := by rwa [radial_base]
  have zero := ((d.comp _ (radial_der P hx)).congr_of_eventuallyEq eq).unique
    (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) ((1 : ℂ),x))
  exact DFunLike.congr_fun zero u

theorem detects (sm : SmoothProj n d Y) (sx : SmallSupport n d Y)
    (hx : x ∈ P.U) (non : ∀ u, tangent P x u ≠ v) :
    ∃ (j : ℕ) (q : ConePoly n), q.IsHomogeneous j ∧ q ∈ vanish Y ∧
      fderiv ℂ (value q) (P.g x) v ≠ 0 := by
  obtain ⟨T,a,tr⟩ := choose_rows sx P hx
  obtain ⟨u,hu⟩ := tr.surj (action T v)
  let w := v - tangent P x u
  have nw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm (non u))
  have ew : action T w = 0 := by
    change action T (tangent P x u) = action T v at hu
    rw [show w = v - tangent P x u from rfl,map_sub,hu,sub_self]
  obtain ⟨L,ne,sep⟩ := extra_row sm.1 a (P.g x) nw
  obtain ⟨p,hp,im,pv⟩ := image_prime sm a L
  have simple := simple_from_point P sm a hx tr sep hp im pv
  have mem := (pull_vanish (avoid_prepend a L) p).mpr pv
  have der := pull_der p T L (P.g x)
  refine ⟨p.totalDegree,_,pull_hom _ hp.2.1,mem,?_⟩
  let D := (fderiv ℂ (equation p) (rows T (P.g x),scalar L (P.g x))).comp
    ((action T).prod (scalar L))
  have dz : D (tangent P x u) = 0 := radial_vanish P hx mem der u
  have diff : D v = D w := by change _ = D (v - tangent P x u); rw [map_sub,dz,sub_zero]
  rw [der.fderiv]
  change D v ≠ 0
  rw [diff]
  have pair : ((action T).prod (scalar L)) w = (scalar L w) • ((0 : HomVec d),(1 : ℂ)) := by
    change (action T w,scalar L w) = _
    simp [ew]
  unfold D
  rw [ContinuousLinearMap.comp_apply,pair,map_smul,vertical]
  exact mul_ne_zero ne simple
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
open SmallHodge.Splitting
variable {n d j : ℕ} {Y : Set (HSpace n)} {z v : HomVec n} {p q : ConePoly n}

lemma diff_value (p : ConePoly n) (z : HomVec n) : DifferentiableAt ℂ (value p) z :=
  (differentiable_eval (g := id) (U := Set.univ) differentiableOn_id p).differentiableAt
    (Filter.univ_mem)

lemma der_prod (p q : ConePoly n) (z v : HomVec n) :
    fderiv ℂ (value (p*q)) z v = value p z * fderiv ℂ (value q) z v +
      value q z * fderiv ℂ (value p) z v := by
  rw [show value (p*q) = fun y => value p y * value q y from funext fun y => map_mul (eval y) p q,
    fderiv_fun_mul (diff_value p z) (diff_value q z)]
  simp

lemma der_sum (p q : ConePoly n) (z v : HomVec n) :
    fderiv ℂ (value (p+q)) z v = fderiv ℂ (value p) z v + fderiv ℂ (value q) z v := by
  rw [show value (p+q) = fun y => value p y + value q y from funext fun y => map_add (eval y) p q,
    fderiv_fun_add (diff_value p z) (diff_value q z)]
  rfl

def zeroJet (z v : HomVec n) : Ideal (ConePoly n) where
  carrier := {p | value p z = 0 ∧ fderiv ℂ (value p) z v = 0}
  zero_mem' := by
    change value (0 : ConePoly n) z = 0 ∧ fderiv ℂ (value (0 : ConePoly n)) z v = 0
    rw [show value (0 : ConePoly n) = fun _ => 0 from funext fun y => map_zero (eval y)]
    simp
  add_mem' := by
    rintro a b ⟨h,e⟩ ⟨k,w⟩
    change value (a+b) z = 0 ∧ fderiv ℂ (value (a+b)) z v = 0
    exact ⟨(map_add (eval z) a b).trans (by rw [show eval z a = 0 from h,show eval z b = 0 from k,zero_add]),
      (der_sum a b z v).trans (by rw [e,w,zero_add])⟩
  smul_mem' := by
    rintro a b ⟨h,e⟩
    change value (a*b) z = 0 ∧ fderiv ℂ (value (a*b)) z v = 0
    exact ⟨(map_mul (eval z) a b).trans (by rw [show eval z b = 0 from h,mul_zero]),
      (der_prod a b z v).trans (by rw [h,e,mul_zero,zero_mul,zero_add])⟩

def homogeneousEq (Y : Set (HSpace n)) : Set (ConePoly n) :=
  {q | q ∈ vanish Y ∧ ∃ j, q.IsHomogeneous j}

lemma cuts (al : ProjAlg n Y) (nz : z ≠ 0)
    (h : ∀ q ∈ homogeneousEq Y, value q z = 0) : projPt z ∈ Y := by
  obtain ⟨F,hom,eq⟩ := al
  refine (eq _).mpr ⟨z,nz,rfl,?_⟩
  intro q hq
  apply h q
  refine ⟨vanish_iff.mpr ?_, hom _ hq⟩
  intro u hu
  obtain ⟨a,ha,e,m⟩ := (eq _).mp hu.2
  obtain ⟨c,_,rfl⟩ := Facts.exists_smul_of_projPt_eq hu.1 ha e.symm
  obtain ⟨j,w⟩ := hom q hq
  rw [Facts.eval_smul w,m q hq,mul_zero]

def FullEquations (Y : Set (HSpace n)) (F : Set (ConePoly n)) : Prop :=
  F ⊆ homogeneousEq Y ∧
  (∀ z : HomVec n, z ≠ 0 → (∀ q ∈ F, value q z = 0) → projPt z ∈ Y) ∧
  (∀ z ∈ coneOf Y, ∀ v, (∃ q ∈ homogeneousEq Y, fderiv ℂ (value q) z v ≠ 0) →
    ∃ q ∈ F, fderiv ℂ (value q) z v ≠ 0)

theorem finite_equations (al : ProjAlg n Y) :
    ∃ F : Finset (ConePoly n), FullEquations Y F := by
  have fg : (Ideal.span (homogeneousEq Y)).FG := IsNoetherian.noetherian _
  obtain ⟨F,sub,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (homogeneousEq Y)).mp fg
  have inc (J : Ideal (ConePoly n)) (h : (F : Set (ConePoly n)) ⊆ J) :
      homogeneousEq Y ⊆ J := by
    have le : Ideal.span (homogeneousEq Y) ≤ J := by
      rw [show Ideal.span (homogeneousEq Y) = Ideal.span (F : Set (ConePoly n)) from e]
      exact Ideal.span_le.mpr h
    exact fun _ a => le (Ideal.subset_span a)
  refine ⟨F,sub,?_,?_⟩
  · intro a na h
    have t := inc (RingHom.ker (eval a)) (fun p hp => RingHom.mem_ker.mpr (h p hp))
    exact cuts al na fun p hp => RingHom.mem_ker.mp (t hp)
  rintro a ha b ⟨p,hp,ne⟩
  by_contra! h
  have vanish_at : (F : Set (ConePoly n)) ⊆ zeroJet a b := fun q hq =>
    ⟨vanish_iff.mp (sub hq).1 a ha,h q hq⟩
  have both : value p a = 0 ∧ fderiv ℂ (value p) a b = 0 := inc _ vanish_at hp
  exact ne both.2
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
open SmallHodge.Splitting
variable {n t r M e : ℕ} {Y : Set (HSpace n)} {p q : ConePoly n} {z v : HomVec n}

def enlarge (p : ConePoly n) (i : Fin (n+1)) (r : ℕ) : ConePoly n := X i ^ r * p

lemma enlarge_eval (p : ConePoly n) (i : Fin (n+1)) (r : ℕ) (z : HomVec n) :
    value (enlarge p i r) z = z i ^ r * value p z := by
  simp only [enlarge,value,map_pow,map_mul,eval_X]

lemma enlarge_hom (h : p.IsHomogeneous t) (i : Fin (n+1)) (r : ℕ) :
    (enlarge p i r).IsHomogeneous (r+t) := by
  simpa only [enlarge,one_mul] using ((isHomogeneous_X ℂ i).pow r).mul h

lemma enlarge_detect (i : Fin (n+1)) (r : ℕ) (h : p ∈ vanish Y) (hz : z ∈ coneOf Y)
    (hi : z i ≠ 0) (ne : fderiv ℂ (value p) z v ≠ 0) :
    fderiv ℂ (value (enlarge p i r)) z v ≠ 0 := by
  rw [enlarge,der_prod,show value p z = 0 from vanish_iff.mp h z hz,zero_mul,add_zero]
  exact mul_ne_zero (by simpa only [value,map_pow,eval_X] using pow_ne_zero r hi) ne

theorem degree_equations (al : ProjAlg n Y) (he : 0 < e) :
    ∃ (m c : ℕ) (F : Fin c → ConePoly n), 0 < m ∧ (∀ i, (F i).IsHomogeneous (e*m)) ∧
      FullEquations Y (Set.range F) := by
  classical
  obtain ⟨S,hs⟩ := finite_equations al
  choose j hj using fun i : S => (hs.1 i.property).2
  let m := Finset.univ.sup j + 1
  have hm : 0 < m := Nat.succ_pos _
  have bound (i : S) : j i ≤ e*m :=
    le_trans (le_trans (Finset.le_sup (f := j) (Finset.mem_univ i)) (Nat.le_succ _))
      (Nat.le_mul_of_pos_left _ he)
  let r (i : S) := e*m - j i
  let I := (↥S) × Fin (n+1)
  let h := (Fintype.equivFin I).symm
  let f (i : I) := enlarge i.1.val i.2 (r i.1)
  have hom (i : I) : (f i).IsHomogeneous (e*m) := by
    have a := enlarge_hom (hj i.1) i.2 (r i.1)
    rwa [show r i.1 + j i.1 = e*m from Nat.sub_add_cancel (bound _)] at a
  refine ⟨m,_,f ∘ h,hm,fun i => hom (h i),?_⟩
  have present (a : S) (b : Fin (n+1)) : enlarge a.val b (r a) ∈ range (f ∘ h) :=
    ⟨h.symm (a,b),by rw [Function.comp_apply,h.apply_symm_apply]⟩
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨vanish_iff.mpr ?_,_,hom (h i)⟩
    intro u hu
    have w := vanish_iff.mp (hs.1 (h i).1.property).1 u hu
    change value (f (h i)) u = 0
    rw [show f (h i) = enlarge (h i).1.val (h i).2 (r (h i).1) from rfl,
      enlarge_eval,show value (h i).1.val u = 0 from w,mul_zero]
  · intro a na test
    obtain ⟨b,hb⟩ := Function.ne_iff.mp na
    apply hs.2.1 a na
    intro p hp
    let i : S := ⟨p,hp⟩
    have eq := test _ (present i b)
    rw [enlarge_eval] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hb)
  intro a ha w test
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ha.1
  obtain ⟨p,hp,ne⟩ := hs.2.2 a ha w test
  let i : S := ⟨p,hp⟩
  exact ⟨_,present i b,enlarge_detect b (r i) (hs.1 hp).1 ha hb ne⟩
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter SmallHodge.Descent SmallHodge.Padding
open scoped ContDiff Topology Matrix
open SmallHodge.Branch SmallHodge.Descent.Projection MvPolynomial
variable {n d e : ℕ} {Y : Set (HSpace n)}

theorem regular_equations (sm : SmoothProj n d Y) (he : 0 < e) :
    ∃ (m c : ℕ) (F : Fin c → ConePoly n), 0 < m ∧
      (∀ i, (F i).IsHomogeneous (e*m)) ∧
      (∀ z : HomVec n, z ≠ 0 → (projPt z ∈ Y ↔ ∀ i, value (F i) z = 0)) ∧
      (∀ (P : LiftChart Y d) (x), x ∈ P.U → ∀ v : HomVec n,
        (∀ i, fderiv ℂ (value (F i)) (P.g x) v = 0) ↔
          ∃ w : ℂ × HChartSpace d, tangent P x w = v) := by
  obtain ⟨m,c,F,pos,hom,h⟩ := degree_equations sm.1 he
  have van (i : Fin c) : F i ∈ vanish Y := (h.1 (mem_range_self i)).1
  refine ⟨m,c,F,pos,hom,?_,?_⟩
  · intro z hz
    constructor
    · intro hy i
      exact vanish_iff.mp (van i) z ⟨hz,hy⟩
    · intro test
      apply h.2.1 z hz
      rintro _ ⟨i,rfl⟩
      exact test i
  intro P x hx v
  constructor
  · intro allzero
    by_contra! non
    obtain ⟨j,q,hq,mem,ne⟩ :=
      detects P sm ((smooth_charts sm).small sm.1) hx non
    obtain ⟨_,⟨i,rfl⟩,bad⟩ := h.2.2 (P.g x) (P.lift.2.2 _ hx) v
      ⟨q,⟨mem,j,hq⟩,ne⟩
    exact bad (allzero i)
  · rintro ⟨w,rfl⟩ i
    exact radial_vanish P hx (van i) (diff_value (F i) _).hasFDerivAt w
end SmallHodge.Normal

namespace SmallHodge.Normal
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 SupportDimension Set Filter
open scoped ContDiff Topology
variable {n d r e c : ℕ} {Y B : Set (HSpace n)} {z : HomVec n}

lemma pointed (sm : SmoothProj n d Y) (hz : z ∈ coneOf Y) :
    ∃ (Q : LiftChart Y d) (w : HChartSpace d), w ∈ Q.U ∧ Q.g w = z := by
  obtain ⟨P,m⟩ := smooth_charts sm _ hz.2
  obtain ⟨hw,eq⟩ := P.coordinate ⟨hz.2,m⟩
  obtain ⟨a,na,ea⟩ := Facts.exists_smul_of_projPt_eq hz.1 (P.lift.2.2 _ hw).1 eq.symm
  let g := fun y => a • P.g y
  have ep : (fun t => projPt (g t)) = fun t => projPt (P.g t) :=
    funext fun t => projPt_smul _ na
  have lift : HolLiftInto Y P.U g := by
    refine ⟨P.lift.1,(differentiableOn_const a).smul P.lift.2.1,?_⟩
    intro y hy
    exact ⟨smul_ne_zero na (P.lift.2.2 _ hy).1,
      (congrFun ep y).symm ▸ (P.lift.2.2 _ hy).2⟩
  let Q : LiftChart Y d :=
    ⟨P.U,P.V,g,P.h,lift,P.op,by rw [ep]; exact P.image,P.cont,
      fun y hy => (congrArg P.h (congrFun ep y)).trans (P.ret y hy),
      fun y hy => by rw [ep]; exact P.inj y hy⟩
  exact ⟨Q,_,hw,ea.symm⟩

lemma tangent_rank {P : LiftChart Y d} {x : HChartSpace d} (hx : x ∈ P.U) :
    Module.finrank ℂ (tangent P x).toLinearMap.range = d + 1 := by
  have inj : Function.Injective (tangent P x) := augmented_injective (P.lift.2.2 _ hx).1
    (P.lift.2.1.differentiableAt (P.lift.1.mem_nhds hx)) (P.inj _ hx)
  rw [LinearMap.finrank_range_of_inj (f := (tangent P x).toLinearMap) inj]
  simp [Module.finrank_prod,HChartSpace,add_comm]

def RegularOn (Y : Set (HSpace n)) (d : ℕ) (F : Fin c → ConePoly n) : Prop :=
  ∀ (P : LiftChart Y d) (x), x ∈ P.U → ∀ v : HomVec n,
    (∀ i, fderiv ℂ (value (F i)) (P.g x) v = 0) ↔
      ∃ w : ℂ × HChartSpace d, tangent P x w = v

end SmallHodge.Normal
end

section Conormal
open OMA.S_wp_hodge_conjecture Filter Topology Set

variable {n d k r m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open OMA.R_wp_hodge_conjecture_R2 SupportDimension SmallHodge.Normal Module
lemma cnSliced {g : HChartSpace d → HChartSpace (n+1)} {u : HChartSpace d}
    (nz : g u ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) u))
    {a : HChartSpace d → ℂ} (da : DifferentiableAt ℂ a u) (na : a u ≠ 0)
    {q : HChartSpace d → HChartSpace k} (dq : DifferentiableAt ℂ q u)
    (T : HChartSpace k →L[ℂ] HChartSpace (n+1)) (he : T ∘ q = a • g) :
    Function.Injective (fun w : ℂ × HChartSpace d => w.1 • q u + fderiv ℂ q u w.2) := by
  have hz : (T ∘ q) u ≠ 0 := by rw [he]; exact smul_ne_zero na nz
  have hs : projPt ∘ (T ∘ q) =ᶠ[𝓝 u] projPt ∘ g := by
    rw [he]
    filter_upwards [da.continuousAt.eventually_ne na] with t ht
    exact projPt_smul _ ht
  have hi : Function.Injective (fderiv ℝ (projPt ∘ (T ∘ q)) u) := by
    rwa [hs.fderiv_eq]
  intro x y h
  apply augmented_injective hz (T.differentiableAt.comp u dq) hi
  rw [augmented_apply,augmented_apply]
  rw [(T.hasFDerivAt.comp u dq.hasFDerivAt).fderiv]
  simpa only [map_add, map_smul, Function.comp_apply, ContinuousLinearMap.comp_apply] using congrArg T h

lemma cnSliceRank {u : HChartSpace d}
    {q : HChartSpace d → HChartSpace k} (dq : DifferentiableAt ℂ q u)
    {a : HChartSpace d → ℂ} (da : DifferentiableAt ℂ a u) (na : a u ≠ 0)
    {p : HChartSpace d → HChartSpace r} (dp : DifferentiableAt ℂ p u)
    (T : HChartSpace k →L[ℂ] HChartSpace r) (he : T ∘ q = a • p)
    (hz : q u = 0) (hr : p u = 0 → ∃ c : ℕ, d < 2*c ∧
      ∃ L : HChartSpace r →L[ℂ] HChartSpace c, Function.Surjective (L.comp (fderiv ℂ p u))) :
    ∃ c : ℕ, d < 2*c ∧ ∃ L : HChartSpace k →L[ℂ] HChartSpace c,
      Function.Surjective (L.comp (fderiv ℂ q u)) := by
  have hu : a u • p u = 0 := (congrFun he u).symm.trans (by simp [hz])
  have hp := (smul_eq_zero.mp hu).resolve_left na
  obtain ⟨c,hc,L,hL⟩ := hr hp
  have hd := (T.hasFDerivAt.comp u dq.hasFDerivAt).fderiv.symm
  rw [he, fderiv_smul da dp, hp] at hd
  refine ⟨c,hc,L.comp T,?_⟩
  intro y
  obtain ⟨v,hv⟩ := hL ((a u)⁻¹ • y)
  refine ⟨v,?_⟩
  change L ((T.comp (fderiv ℂ q u)) v) = y
  change L (fderiv ℂ p u v) = _ at hv
  simp [hd,hv,smul_inv_smul₀ na]

lemma cnMultiplication {u : HChartSpace d}
    {g : HChartSpace d → HChartSpace (n+1)} (dg : DifferentiableAt ℂ g u)
    (ng : g u ≠ 0) (inj : Function.Injective (fderiv ℝ (projPt ∘ g) u))
    {p : HChartSpace d → HChartSpace r} (dp : DifferentiableAt ℂ p u)
    (hr : p u = 0 → ∃ c : ℕ, d < 2*c ∧ ∃ L : HChartSpace r →L[ℂ] HChartSpace c,
      Function.Surjective (L.comp (fderiv ℂ p u)))
    {q : HChartSpace d → HChartSpace k}
    (e : Fin k ≃ (Fin r × Fin (n+1)))
    (he : ∀ v i, q v i = p v (e i).1 * g v (e i).2) :
    (q u ≠ 0 → Function.Injective (fun w : ℂ × HChartSpace d => w.1 • q u + fderiv ℂ q u w.2)) ∧
    (q u = 0 → ∃ c : ℕ, d < 2*c ∧ ∃ L : HChartSpace k →L[ℂ] HChartSpace c,
      Function.Surjective (L.comp (fderiv ℂ q u))) := by
  have dq : DifferentiableAt ℂ q u := by
    apply differentiableAt_pi.mpr
    intro i
    simp only [he]
    exact (differentiableAt_pi.mp dp _).mul (differentiableAt_pi.mp dg _)
  constructor
  · intro hq
    obtain ⟨i,hi⟩ : ∃ i, p u i ≠ 0 := by
      by_contra! h
      exact hq (funext fun j => by simp [he,h])
    let T : HChartSpace k →L[ℂ] HChartSpace (n+1) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e.symm (i,j))
    refine cnSliced ng inj (differentiableAt_pi.mp dp i) hi dq T ?_
    ext v j
    simp [T,he]
  · intro hq
    obtain ⟨j,hj⟩ : ∃ j, g u j ≠ 0 := by
      by_contra! h
      exact ng (funext h)
    let T : HChartSpace k →L[ℂ] HChartSpace r :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e.symm (i,j))
    refine cnSliceRank dq (differentiableAt_pi.mp dg j) hj dp T ?_ hq hr
    ext v i
    simp [T,he,mul_comm]

theorem cnEval {d n : ℕ} {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    (hg : DifferentiableOn ℂ g U) (p : MvPolynomial (Fin (n+1)) ℂ) :
    DifferentiableOn ℂ (fun u => MvPolynomial.eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact differentiableOn_const c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiableOn_pi.mp hg i)

theorem conormalGood {X W : Set (HSpace n)}
    (F : Fin (r+1) → MvPolynomial (Fin (n+1)) ℂ)
    (hF : ∀ i, (F i).IsHomogeneous (m+1))
    (hW : ∀ x ∈ W, ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ i, MvPolynomial.eval z (F i) = 0)
    (hR : ∀ (U : Set (HChartSpace (d+2))) (g : HChartSpace (d+2) → HChartSpace (n+1)),
      HolLiftInto X U g → ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u) →
      let p := fun t i => MvPolynomial.eval (g t) (F i)
      p u = 0 → ∃ c : ℕ, d+2 < 2*c ∧ ∃ L : HChartSpace (r+1) →L[ℂ] HChartSpace c,
        Function.Surjective (L.comp (fderiv ℂ p u))) :
    ∃ (r m : ℕ) (F : Fin (r+1) → MvPolynomial (Fin (n+1)) ℂ),
    (∀ i, (F i).IsHomogeneous (m+1)) ∧
    (∀ x ∈ W, ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ i, MvPolynomial.eval z (F i) = 0) ∧
    (∀ (U : Set (HChartSpace (d+2))) (g : HChartSpace (d+2) → HChartSpace (n+1)),
      HolLiftInto X U g → ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u) →
      let p := fun t i => MvPolynomial.eval (g t) (F i)
      let D := fderiv ℂ p u
      (p u ≠ 0 → Function.Injective (fun w : ℂ × HChartSpace (d+2) => w.1 • p u + D w.2)) ∧
      (p u = 0 → ∃ c : ℕ, d+2 < 2*c ∧ ∃ L : HChartSpace (r+1) →L[ℂ] HChartSpace c,
        Function.Surjective (L.comp D))) := by
  classical
  let k := r*n + r + n
  let e : Fin (k+1) ≃ (Fin (r+1) × Fin (n+1)) :=
    (Fintype.equivFinOfCardEq (by simp [k]; ring)).symm
  let Q := fun i => (F (e i).1) * MvPolynomial.X (e i).2
  refine ⟨k,m+1,Q,fun i => (hF _).mul (MvPolynomial.isHomogeneous_X _ _), ?_, ?_⟩
  · intro x hx
    obtain ⟨z,hz,he,h⟩ := hW x hx
    exact ⟨z,hz,he,fun i => by simp [Q,h]⟩
  · intro U g hg u hu hi
    have dg := hg.2.1.differentiableAt (hg.1.mem_nhds hu)
    have dp : DifferentiableAt ℂ (fun t i => MvPolynomial.eval (g t) (F i)) u :=
      differentiableAt_pi.mpr fun i =>
        (cnEval hg.2.1 (F i)).differentiableAt (hg.1.mem_nhds hu)
    exact cnMultiplication dg (hg.2.2 u hu).1 hi dp (hR _ _ hg u hu hi) e
      (q := fun t i => MvPolynomial.eval (g t) (Q i)) (fun v i => by simp [Q])

lemma cnCoordinates (D : HChartSpace d →L[ℂ] HChartSpace r) :
    ∃ L : HChartSpace r →L[ℂ] HChartSpace (finrank ℂ D.toLinearMap.range),
      Function.Surjective (L.comp D) := by
  let R := D.toLinearMap.range
  obtain ⟨B,hB⟩ := R.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr R.subtype_injective)
  let e : R ≃ₗ[ℂ] HChartSpace (finrank ℂ R) :=
    LinearEquiv.ofFinrankEq _ _ (finrank_fin_fun ℂ).symm
  refine ⟨LinearMap.toContinuousLinearMap (e.toLinearMap.comp B), ?_⟩
  intro y
  let z := e.symm y
  obtain ⟨v, hv⟩ := z.property
  refine ⟨v,?_⟩
  change e (B (D.toLinearMap v)) = y
  rw [hv]
  change e ((B.comp R.subtype) z) = y
  rw [hB, LinearMap.id_apply]
  exact e.apply_symm_apply y

lemma cnRank {W : Set (HSpace n)} (sm : SmoothProj n k W) (lt : 2*k ≤ d)
    {F : Fin r → SmallHodge.ConePoly n} (reg : RegularOn W k F)
    {u : HChartSpace (d+2)} {g : HChartSpace (d+2) → HChartSpace (n+1)}
    (dg : DifferentiableAt ℂ g u) (nz : g u ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) u))
    (mem : projPt (g u) ∈ W) :
    let p := fun t i => value (F i) (g t)
    ∃ c : ℕ, d+2 < 2*c ∧ ∃ L : HChartSpace r →L[ℂ] HChartSpace c,
      Function.Surjective (L.comp (fderiv ℂ p u)) := by
  intro p
  let D := fderiv ℂ p u
  let K := D.toLinearMap.ker
  let S : ℂ × K →ₗ[ℂ] ℂ × HChartSpace (d+2) :=
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ).prodMap K.subtype
  let J := (augmented (g u) (fderiv ℂ g u)).toLinearMap.comp S
  have hS : Function.Injective S := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (Subtype.ext h2)
  have hJ : Function.Injective J := (augmented_injective nz dg inj).comp hS
  obtain ⟨Q,w,hw,eq⟩ := pointed sm (z := g u) ⟨nz,mem⟩
  have ht := reg Q w hw
  rw [eq] at ht
  have rad : ∀ i, fderiv ℂ (value (F i)) (g u) (g u) = 0 := by
    apply (ht _).mpr
    exact ⟨(1,0),by simp [tangent,augmented_apply,eq]⟩
  have dp : DifferentiableAt ℂ p u :=
    differentiableAt_pi.mpr fun i => (diff_value (F i) _).comp u dg
  have sub : J.range ≤ (tangent Q w).toLinearMap.range := by
    rintro _ ⟨v,rfl⟩
    apply (ht _).mp
    intro i
    have hz : D v.2.val = 0 := v.2.property
    have he : fderiv ℂ (value (F i) ∘ g) u v.2.val = 0 := by
      rw [show fderiv ℂ (value (F i) ∘ g) u =
        (ContinuousLinearMap.proj i).comp D from fderiv_apply dp i,
        ContinuousLinearMap.comp_apply, hz, map_zero]
    rw [((diff_value (F i) _).hasFDerivAt.comp u dg.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply] at he
    change fderiv ℂ (value (F i)) (g u) (v.1 • g u + fderiv ℂ g u v.2.val) = 0
    rw [map_add,map_smul,rad,he,smul_zero,zero_add]
  have h := Submodule.finrank_mono sub
  rw [tangent_rank hw, LinearMap.finrank_range_of_inj hJ, finrank_prod,finrank_self] at h
  have hdim := D.toLinearMap.finrank_range_add_finrank_ker
  rw [show finrank ℂ (HChartSpace (d+2)) = d+2 from finrank_fin_fun ℂ] at hdim
  change 1 + finrank ℂ D.toLinearMap.ker ≤ k+1 at h
  exact ⟨finrank ℂ D.toLinearMap.range, by omega, cnCoordinates D⟩

theorem smoothGood {X W : Set (HSpace n)} (sm : SmoothProj n k W) (lt : 2*k ≤ d) :
    ∃ (r m : ℕ) (F : Fin (r+1) → MvPolynomial (Fin (n+1)) ℂ),
    (∀ i, (F i).IsHomogeneous (m+1)) ∧
    (∀ x ∈ W, ∃ z, z ≠ 0 ∧ projPt z = x ∧ ∀ i, MvPolynomial.eval z (F i) = 0) ∧
    (∀ (U : Set (HChartSpace (d+2))) (g : HChartSpace (d+2) → HChartSpace (n+1)),
      HolLiftInto X U g → ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u) →
      let p := fun t i => MvPolynomial.eval (g t) (F i)
      let D := fderiv ℂ p u
      (p u ≠ 0 → Function.Injective (fun w : ℂ × HChartSpace (d+2) => w.1 • p u + D w.2)) ∧
      (p u = 0 → ∃ c : ℕ, d+2 < 2*c ∧ ∃ L : HChartSpace (r+1) →L[ℂ] HChartSpace c,
        Function.Surjective (L.comp D))) := by
  obtain ⟨m,r,F,hm,hF,cut,reg⟩ := regular_equations sm (e:=1) (by decide)
  simp only [one_mul] at hF
  let G : Fin (r+1) → SmallHodge.ConePoly n := Fin.cons 0 F
  have hg : ∀ i, (G i).IsHomogeneous (m-1+1) := by
    rw [Nat.sub_add_cancel hm]
    intro i
    cases i using Fin.cases with
    | zero => simpa only [G, Fin.cons_zero] using MvPolynomial.isHomogeneous_zero (σ := Fin (n+1)) (R := ℂ) m
    | succ j => simpa [G] using hF j
  have zG (z : HChartSpace (n+1)) (hz : z ≠ 0) :
      projPt z ∈ W ↔ ∀ i, MvPolynomial.eval z (G i) = 0 := by
    rw [cut z hz]
    constructor
    · intro h i
      cases i using Fin.cases with
      | zero => simp [G]
      | succ j => simpa [G,value] using h j
    · intro h i
      simpa [G,value] using h i.succ
  have regG : RegularOn W k G := by
    intro P x hx v
    rw [← reg P x hx v]
    constructor
    · intro h i
      simpa [G] using h i.succ
    · intro h i
      cases i using Fin.cases with
      | zero =>
        have he : value (0 : SmallHodge.ConePoly n) = fun _ => 0 := funext fun _ => map_zero _
        simp [G,he]
      | succ j => simpa [G] using h j
  refine conormalGood G hg ?_ ?_
  · intro x hx
    obtain ⟨_,_,he⟩ := sm.1
    obtain ⟨z,hz,rfl,_⟩ := (he x).mp hx
    exact ⟨z,hz,rfl,(zG _ hz).mp hx⟩
  · intro U g h u hu hi p hp
    have hn := (h.2.2 u hu).1
    exact cnRank sm lt regG (h.2.1.differentiableAt (h.1.mem_nhds hu)) hn hi
      ((zG _ hn).mpr fun i => congrFun hp i)


end Conormal
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro n d k X W sm hk
  exact ⟨OMA.R_wp_hodge_conjecture_R2.smoothProj_smallSupport sm, smoothGood sm hk⟩

import OMAStatements.S_mo_207209_c2
import Mathlib

/-! Proof of the relative Morse perturbation statement. The perturbation is Anton Petrunin's
(MathOverflow answer 207213); genericity uses Sard's theorem in equal dimensions only. -/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace OMA.P_mo_207209_c2

/-- Parametric Sard in equal dimensions. -/
lemma sard_affine {E P G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    (S : E ≃L[ℝ] G) (F₀ : E → G) (L : E → P →L[ℝ] G) (u₀ : E)
    (hF : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ F₀ u) (hL : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ L u)
    (hs : Function.Surjective (L u₀)) :
    ∃ U ∈ 𝓝 u₀, μ {a | ∃ u ∈ U, F₀ u + L u a = 0 ∧
      ∃ v ≠ 0, fderiv ℝ F₀ u v + (fderiv ℝ L u v) a = 0} = 0 := by
  obtain ⟨R, hR⟩ := (L u₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hR' : ∀ g, L u₀ (R g) = g := fun g => by
    have := congrArg (fun T : G →L[ℝ] G => T g) hR
    simpa using this
  let N : E → G →L[ℝ] G := fun u => (L u).comp R
  have hN0 : N u₀ = 1 := hR
  have hNc : ContinuousAt N u₀ := by
    have := hL.self_of_nhds.continuousAt
    exact this.clm_comp continuousAt_const
  have hNu : ∀ᶠ u in 𝓝 u₀, IsUnit (N u) :=
    hNc.eventually (Units.isOpen.mem_nhds (by rw [hN0]; exact isUnit_one))
  obtain ⟨U, hUsub, hUo, hU0⟩ := eventually_nhds_iff.1 (hF.and (hL.and hNu))
  refine ⟨U, hUo.mem_nhds hU0, ?_⟩
  let u : P → E := fun p => u₀ + S.symm (L u₀ p)
  let κ : P →L[ℝ] P := ContinuousLinearMap.id ℝ P - R.comp (L u₀)
  let β : P → G := fun p => Ring.inverse (N (u p)) (-(F₀ (u p) + L (u p) (κ p)))
  let Ψ : P → P := fun p => κ p + R (β p)
  have hud : ∀ p, HasFDerivAt u ((S.symm : G →L[ℝ] E).comp (L u₀)) p := fun p =>
    (((S.symm : G →L[ℝ] E).comp (L u₀)).hasFDerivAt).const_add u₀
  have hβd : ∀ p, u p ∈ U → DifferentiableAt ℝ β p := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hUsub _ hp
    have h1' : DifferentiableAt ℝ (fun p => F₀ (u p)) p := h1.comp p (hud p).differentiableAt
    have h2' : DifferentiableAt ℝ (fun p => L (u p)) p := h2.comp p (hud p).differentiableAt
    have h3' : DifferentiableAt ℝ (fun p => N (u p)) p :=
      h2'.clm_comp (differentiableAt_const _)
    have h4 : DifferentiableAt ℝ (fun p => Ring.inverse (N (u p))) p := by
      obtain ⟨w, hw⟩ := h3
      have := (hasFDerivAt_ringInverse (𝕜 := ℝ) w).differentiableAt
      rw [hw] at this
      exact this.comp p h3'
    exact h4.clm_apply ((h1'.add (h2'.clm_apply κ.differentiableAt)).neg)
  have hzero : ∀ p, u p ∈ U → F₀ (u p) + L (u p) (Ψ p) = 0 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hUsub _ hp
    have h5 : L (u p) (R (β p)) = -(F₀ (u p) + L (u p) (κ p)) := by
      have := congrArg (fun T : G →L[ℝ] G => T (-(F₀ (u p) + L (u p) (κ p))))
        (Ring.mul_inverse_cancel _ h3)
      simpa [N, β] using this
    simp only [Ψ, map_add, h5]
    abel
  let T : Set P := {p | u p ∈ U ∧ (fderiv ℝ Ψ p).det = 0}
  have hnull : μ (Ψ '' T) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ Ψ) ?_
      (fun p hp => hp.2)
    intro p hp
    exact ((κ.differentiableAt.add
      (R.differentiableAt.comp p (hβd p hp.1))).hasFDerivAt).hasFDerivWithinAt
  refine measure_mono_null ?_ hnull
  rintro a ⟨x, hx, hxa, v, hv, hva⟩
  let p : P := κ a + R (S (x - u₀))
  have hLκ : ∀ q, L u₀ (κ q) = 0 := fun q => by simp [κ, hR']
  have hLp : L u₀ p = S (x - u₀) := by simp only [p, map_add, hLκ, hR', zero_add]
  have hup : u p = x := by simp only [u, hLp]; simp
  have hκp : κ p = κ a := by
    show p - R (L u₀ p) = κ a
    rw [hLp]; simp [p]
  obtain ⟨h1, h2, h3⟩ := hUsub _ hx
  have hβp : β p = L u₀ a := by
    have h6 : -(F₀ x + L x (κ a)) = N x (L u₀ a) := by
      have : a = κ a + R (L u₀ a) := by simp [κ]
      have h7 : L x a = L x (κ a) + N x (L u₀ a) := by
        conv_lhs => rw [this]
        simp [N]
      rw [h7] at hxa
      rw [← add_assoc] at hxa
      exact neg_eq_of_add_eq_zero_right hxa
    simp only [β, hup, hκp, h6]
    have := congrArg (fun T : G →L[ℝ] G => T (L u₀ a)) (Ring.inverse_mul_cancel _ h3)
    simpa using this
  have hΨp : Ψ p = a := by simp only [Ψ, hβp, hκp]; simp [κ]
  refine ⟨p, ⟨by rw [hup]; exact hx, ?_⟩, hΨp⟩
  have hup' : u p ∈ U := by rw [hup]; exact hx
  have hβ' := (hβd p hup').hasFDerivAt
  have hΨ' : HasFDerivAt Ψ (κ + R.comp (fderiv ℝ β p)) p :=
    κ.hasFDerivAt.add (R.hasFDerivAt.comp p hβ')
  let q : P := R (S v)
  have hκq : κ q = 0 := by simp [κ, q, hR']
  have hq : q ≠ 0 := by
    intro h0
    have : L u₀ q = 0 := by rw [h0]; simp
    rw [hR'] at this
    exact hv (by simpa using this)
  -- differentiate the identity
  have hF1 : HasFDerivAt (fun p => F₀ (u p)) ((fderiv ℝ F₀ x).comp
      ((S.symm : G →L[ℝ] E).comp (L u₀))) p := by
    have := h1.hasFDerivAt
    rw [← hup] at this
    rw [← hup]
    exact this.comp p (hud p)
  have hL1 : HasFDerivAt (fun p => L (u p)) ((fderiv ℝ L x).comp
      ((S.symm : G →L[ℝ] E).comp (L u₀))) p := by
    have := h2.hasFDerivAt
    rw [← hup] at this
    rw [← hup]
    exact this.comp p (hud p)
  have hG := hF1.add (hL1.clm_apply hΨ')
  have hG0 : HasFDerivAt (fun p => F₀ (u p) + L (u p) (Ψ p)) (0 : P →L[ℝ] G) p := by
    refine (hasFDerivAt_const (0 : G) p).congr_of_eventuallyEq ?_
    have : ∀ᶠ p' in 𝓝 p, u p' ∈ U := (hud p).continuousAt.eventually (hUo.mem_nhds hup')
    filter_upwards [this] with p' hp' using hzero p' hp'
  have hEq := congrArg (fun T : P →L[ℝ] G => T q) (hG.unique hG0)
  have hLq : S.symm (L u₀ q) = v := by simp [q, hR']
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearEquiv.coe_coe, hLq, hΨp, hup, hκq,
    zero_apply, zero_add] at hEq
  have hb : N x (fderiv ℝ β p q) = 0 := by
    have : L x (R (fderiv ℝ β p q)) + (fderiv ℝ F₀ x v + (fderiv ℝ L x v) a) = 0 := by
      rw [← hEq]; abel
    rw [hva, add_zero] at this
    exact this
  have hb0 : fderiv ℝ β p q = 0 := by
    have : Ring.inverse (N x) (N x (fderiv ℝ β p q)) = fderiv ℝ β p q :=
      congrArg (fun T : G →L[ℝ] G => T (fderiv ℝ β p q)) (Ring.inverse_mul_cancel _ h3)
    rw [← this, hb, map_zero]
  have hker : fderiv ℝ Ψ p q = 0 := by
    rw [hΨ'.fderiv]; simp [hκq, hb0]
  by_contra hdet
  have := (LinearMap.equivOfDetNeZero (fderiv ℝ Ψ p : P →ₗ[ℝ] P) hdet).injective
  exact hq (this (by simpa [LinearMap.equivOfDetNeZero] using hker))

/-- Generic linear perturbation along a map that is an immersion at `u₀`, in a chart. -/
lemma sard_chart {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace (P →L[ℝ] ℝ)] [BorelSpace (P →L[ℝ] ℝ)] (μ : Measure (P →L[ℝ] ℝ))
    [μ.IsAddHaarMeasure] (g : E → ℝ) (θ : E → P) (u₀ : E)
    (hg : ContDiffAt ℝ ∞ g u₀) (hθ : ContDiffAt ℝ ∞ θ u₀)
    (hinj : Function.Injective (fderiv ℝ θ u₀)) :
    ∃ U ∈ 𝓝 u₀, μ {a | ∃ u ∈ U, fderiv ℝ (fun y => g y + a (θ y)) u = 0 ∧
      ∃ v ≠ 0, fderiv ℝ (fderiv ℝ (fun y => g y + a (θ y))) u v = 0} = 0 := by
  let C :=
    (ContinuousLinearMap.compL ℝ E P ℝ).flip
  have hC : Differentiable ℝ (fun T => C T) := C.differentiable
  have hS : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  have ev : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiffAt ℝ ∞ f u₀ → ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 2 f u := by
    intro F _ _ f hf
    exact (hf.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) : ContDiffAt ℝ 2 f u₀).eventually (by decide)
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {u : E},
      ContDiffAt ℝ 2 f u → DifferentiableAt ℝ (fderiv ℝ f) u := by
    intro F _ _ f u hf
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨U, hU, hnull⟩ := sard_affine μ (ContinuousLinearEquiv.ofFinrankEq hS) (fderiv ℝ g)
    (fun u => C (fderiv ℝ θ u)) u₀ ((ev hg).mono fun u h => hd h)
    ((ev hθ).mono fun u h => (hC _).comp u (hd h)) (by
      obtain ⟨Λ, hΛ⟩ := (fderiv ℝ θ u₀).toLinearMap.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 hinj)
      intro ξ
      refine ⟨ξ.comp (LinearMap.toContinuousLinearMap Λ), ?_⟩
      ext v
      have := congrArg (fun T : E →ₗ[ℝ] E => T v) hΛ
      simp only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe] at this
      simp [C, this])
  obtain ⟨O, hOsub, hOo, hO0⟩ := eventually_nhds_iff.1 ((ev hg).and (ev hθ))
  refine ⟨U ∩ O, inter_mem hU (hOo.mem_nhds hO0), measure_mono_null ?_ hnull⟩
  rintro a ⟨u, ⟨huU, huO⟩, h1, v, hv, h2⟩
  have hform : ∀ y ∈ O, fderiv ℝ (fun y => g y + a (θ y)) y
      = fderiv ℝ g y + C (fderiv ℝ θ y) a := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hOsub y hy
    exact ((hy1.differentiableAt (by norm_num)).hasFDerivAt.add
      (a.hasFDerivAt.comp y (hy2.differentiableAt (by norm_num)).hasFDerivAt)).fderiv
  obtain ⟨hy1, hy2⟩ := hOsub u huO
  refine ⟨u, huU, by rw [← hform u huO]; exact h1, v, hv, ?_⟩
  have hev : fderiv ℝ (fun y => g y + a (θ y)) =ᶠ[𝓝 u]
      fun y => fderiv ℝ g y + C (fderiv ℝ θ y) a := by
    filter_upwards [hOo.mem_nhds huO] with y hy using hform y hy
  have hCd : DifferentiableAt ℝ (fun y => C (fderiv ℝ θ y)) u :=
    DifferentiableAt.comp (g := fun T => C T) u (hC _) (hd hy2)
  have h3 := ((hd hy1).hasFDerivAt.add
    (hCd.hasFDerivAt.clm_apply (hasFDerivAt_const a u))).fderiv
  rw [hev.fderiv_eq] at h2
  have h4 := (congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v) h3).symm.trans h2
  simpa using h4

section Charts
variable {k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]

lemma chart_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F}
    (hg : ContMDiff (𝓡 k) 𝓘(ℝ, F) ∞ g)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) {u : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ φ.target) : ContDiffAt ℝ ∞ (g ∘ φ.symm) u :=
  contMDiffAt_iff_contDiffAt.1
    (hg.contMDiffAt.comp u (contMDiffAt_symm_of_mem_maximalAtlas hφ hu))

/-- The differential of a transition map is bijective and transports derivatives. -/
lemma transition {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M)
    {x : M} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) :
    ContDiffAt ℝ ∞ (φ ∘ ψ.symm) (ψ x) ∧ (φ ∘ ψ.symm) (ψ x) = φ x ∧
    (φ ∘ ψ.symm) ∘ (ψ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id := by
  refine ⟨?_, by simp [ψ.left_inv hx'], ?_⟩
  · refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓡 k) (ψ x) ?_
      (contMDiffAt_symm_of_mem_maximalAtlas hψ (ψ.map_source hx')))
    rw [ψ.left_inv hx']
    exact contMDiffAt_of_mem_maximalAtlas hφ hx
  · have h1 : ∀ᶠ u in 𝓝 (φ x), u ∈ φ.target := φ.open_target.mem_nhds (φ.map_source hx)
    have h2 : ∀ᶠ u in 𝓝 (φ x), φ.symm u ∈ ψ.source := by
      refine (φ.continuousAt_symm (φ.map_source hx)).eventually ?_
      rw [φ.left_inv hx]
      exact ψ.open_source.mem_nhds hx'
    filter_upwards [h1, h2] with u hu1 hu2
    simp [ψ.left_inv hu2, φ.right_inv hu1]

lemma transition_inv {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M)
    {x : M} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source) (v : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (φ ∘ ψ.symm) (ψ x) (fderiv ℝ (ψ ∘ φ.symm) (φ x) v) = v := by
  obtain ⟨h1, h2, h3⟩ := transition hφ hψ hx hx'
  obtain ⟨h1', h2', -⟩ := transition hψ hφ hx' hx
  have hd := h1.differentiableAt (by simp)
  rw [← h2'] at hd
  have hc := fderiv_comp (φ x) hd (h1'.differentiableAt (by simp))
  rw [h3.fderiv_eq, fderiv_id, h2'] at hc
  exact (congrArg (fun T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) => T v) hc).symm

/-- Degenerate critical points are independent of the chart. -/
lemma degenerate_transfer {f : M → ℝ} (hf : ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ f)
    {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M)
    {x : M} (hx : x ∈ φ.source) (hx' : x ∈ ψ.source)
    (hc : fderiv ℝ (f ∘ φ.symm) (φ x) = 0) {v : EuclideanSpace ℝ (Fin k)} (hv : v ≠ 0)
    (hd : fderiv ℝ (fderiv ℝ (f ∘ ψ.symm)) (ψ x) v = 0) :
    ∃ v' ≠ 0, fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ x) v' = 0 := by
  obtain ⟨h1, h2, -⟩ := transition hφ hψ hx hx'
  let τ := φ ∘ ψ.symm
  have hτx : τ (ψ x) = φ x := h2
  have hle : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hg := chart_smooth hf hφ (φ.map_source hx)
  have hg2 : ContDiffAt ℝ 2 (f ∘ φ.symm) (τ (ψ x)) := by rw [hτx]; exact hg.of_le hle
  have hτ2 : ContDiffAt ℝ 2 τ (ψ x) := h1.of_le hle
  have hev : fderiv ℝ (f ∘ ψ.symm) =ᶠ[𝓝 (ψ x)]
      fun y => (fderiv ℝ (f ∘ φ.symm) (τ y)).comp (fderiv ℝ τ y) := by
    have e1 : f ∘ ψ.symm =ᶠ[𝓝 (ψ x)] (f ∘ φ.symm) ∘ τ := by
      have : ∀ᶠ u in 𝓝 (ψ x), ψ.symm u ∈ φ.source := by
        refine (ψ.continuousAt_symm (ψ.map_source hx')).eventually ?_
        rw [ψ.left_inv hx']
        exact φ.open_source.mem_nhds hx
      filter_upwards [this] with u hu
      simp [τ, φ.left_inv hu]
    filter_upwards [e1.fderiv (𝕜 := ℝ), hτ2.eventually (by decide),
      hτ2.continuousAt.eventually (hg2.eventually (by decide))] with y hy1 hy2 hy3
    rw [hy1]
    exact fderiv_comp y (hy3.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num))
  have hg3 : DifferentiableAt ℝ (fderiv ℝ (f ∘ φ.symm)) (τ (ψ x)) :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hτ3 : DifferentiableAt ℝ (fderiv ℝ τ) (ψ x) :=
    (hτ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD := ((hg3.hasFDerivAt.comp (ψ x)
    (hτ2.differentiableAt (by norm_num)).hasFDerivAt).clm_comp hτ3.hasFDerivAt).fderiv
  have hD' := hev.fderiv_eq.trans hD
  rw [hD'] at hd
  refine ⟨fderiv ℝ τ (ψ x) v, ?_, ?_⟩
  · intro h0
    have := transition_inv hψ hφ hx' hx v
    rw [h0, map_zero] at this
    exact hv this.symm
  · ext w
    have h3 := congrArg (fun T : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ =>
      T (fderiv ℝ (ψ ∘ φ.symm) (φ x) w)) hd
    have hw := transition_inv hφ hψ hx hx' w
    have hw' : fderiv ℝ τ (ψ x) (fderiv ℝ (ψ ∘ φ.symm) (φ x) w) = w := hw
    simpa [hc, hw', hτx] using h3

/-- The differential in a chart is the manifold differential composed with an isomorphism. -/
lemma chart_mfderiv {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k))}
    [IsManifold (𝓡 k) ∞ M]
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) {x : M} (hx : x ∈ φ.source) :
    ∃ A B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
      (∀ v, B (A v) = v) ∧ (∀ v, A (B v) = v) ∧
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (g : M → F),
        ContMDiff (𝓡 k) 𝓘(ℝ, F) ∞ g →
        ∀ v, fderiv ℝ (g ∘ φ.symm) (φ x) v = mfderiv (𝓡 k) 𝓘(ℝ, F) g x (A v) := by
  have ht := φ.map_source hx
  have h1 : MDifferentiableAt (𝓡 k) (𝓡 k) φ.symm (φ x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hφ ht).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 k) (𝓡 k) φ x :=
    (contMDiffAt_of_mem_maximalAtlas hφ hx).mdifferentiableAt (by simp)
  have hi : φ.symm (φ x) = x := φ.left_inv hx
  have h2' : MDifferentiableAt (𝓡 k) (𝓡 k) φ (φ.symm (φ x)) := by rw [hi]; exact h2
  refine ⟨mfderiv (𝓡 k) (𝓡 k) φ.symm (φ x), mfderiv (𝓡 k) (𝓡 k) φ x, ?_, ?_, ?_⟩
  · intro v
    have hc := mfderiv_comp (φ x) h2' h1
    have he : φ ∘ φ.symm =ᶠ[𝓝 (φ x)] id := by
      filter_upwards [φ.open_target.mem_nhds ht] with u hu using φ.right_inv hu
    rw [he.mfderiv_eq, mfderiv_id, hi] at hc
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) => T v)
      hc).symm
  · intro v
    have hc := mfderiv_comp x h1 h2
    have he : φ.symm ∘ φ =ᶠ[𝓝 x] id := by
      filter_upwards [φ.open_source.mem_nhds hx] with u hu using φ.left_inv hu
    rw [he.mfderiv_eq, mfderiv_id] at hc
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) => T v)
      hc).symm
  · intro F _ _ g hg v
    have hgd : MDifferentiableAt (𝓡 k) 𝓘(ℝ, F) g (φ.symm (φ x)) :=
      hg.contMDiffAt.mdifferentiableAt (by simp)
    have hc := mfderiv_comp (φ x) hgd h1
    rw [mfderiv_eq_fderiv, hi] at hc
    exact congrArg (fun T : EuclideanSpace ℝ (Fin k) →L[ℝ] F => T v) hc

lemma crit_iff [IsManifold (𝓡 k) ∞ M] {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) {x : M} (hx : x ∈ φ.source) {f : M → ℝ}
    (hf : ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ f) :
    mfderiv (𝓡 k) 𝓘(ℝ, ℝ) f x = 0 ↔ fderiv ℝ (f ∘ φ.symm) (φ x) = 0 := by
  obtain ⟨A, B, h1, h2, h3⟩ := chart_mfderiv hφ hx
  have h := h3 ℝ f hf
  constructor
  · intro h0
    ext v
    rw [h v, h0]; rfl
  · intro h0
    ext v
    have := h (B v)
    rw [h0] at this
    exact (congrArg (mfderiv (𝓡 k) 𝓘(ℝ, ℝ) f x) (h2 v)).symm.trans this.symm

lemma nat_le_infty (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 (le_top : (j : ℕ∞) ≤ ⊤)

/-- Bounds for the derivatives in a chart on a compact set. -/
lemma jet_bound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : M → P}
    (hg : ContMDiff (𝓡 k) 𝓘(ℝ, P) ∞ g)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) {K : Set M} (hK : IsCompact K)
    (hKs : K ⊆ φ.source) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (g ∘ φ.symm) (φ x)‖ ≤ C := by
  have h : ∀ j : ℕ, ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (g ∘ φ.symm) (φ x)‖ ≤ C := by
    intro j
    refine hK.exists_bound_of_continuousOn (f := fun x => iteratedFDeriv ℝ j (g ∘ φ.symm) (φ x)) ?_
    intro x hx
    have h1 := (chart_smooth hg hφ (φ.map_source (hKs hx))).continuousAt_iteratedFDeriv
      (nat_le_infty j)
    exact (ContinuousAt.comp (f := φ) h1 (φ.continuousAt (hKs hx))).continuousWithinAt
  choose C hC using h
  refine ⟨∑ j ∈ Finset.range (r + 1), |C j|, Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
  intro x hx j hj
  exact ((hC j x hx).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))

/-- A positive smooth function small enough for prescribed bounds on values and derivatives. -/
lemma shrink [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 k) ∞ M]
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Θ : M → P}
    (hΘ : ContMDiff (𝓡 k) 𝓘(ℝ, P) ∞ Θ) {B : M → ℝ} (hB : Continuous B)
    {K : ℕ → Set M} {φ : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k))}
    {δ : ℕ → ℝ} (r : ℕ → ℕ) (hK : ∀ i, IsCompact (K i)) (hKl : LocallyFinite K)
    (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) (hKs : ∀ i, K i ⊆ (φ i).source)
    (hδ : ∀ i, 0 < δ i) :
    ∃ η : M → ℝ, ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ η ∧ (∀ x, 0 < η x) ∧ (∀ x, η x * B x ≤ 1) ∧
      ∀ i, ∀ x ∈ K i, ∀ j ≤ r i,
        ‖iteratedFDeriv ℝ j ((fun y => η y • Θ y) ∘ (φ i).symm) (φ i x)‖ ≤ δ i := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 k)
  choose V hVc hVx using fun x : M => exists_compact_mem_nhds x
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 k) (s := (univ : Set M))
    isClosed_univ (fun x => interior (V x)) (fun x => isOpen_interior)
    (fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hVx x)⟩)
  let T : M → Set M := fun p => tsupport (ρ p)
  have hTc : ∀ p, IsCompact (T p) := fun p =>
    (hVc p).of_isClosed_subset (isClosed_tsupport _) ((hρ p).trans interior_subset)
  have hTl : LocallyFinite T := ρ.locallyFinite.closure
  have hρs : ∀ p, ContMDiff (𝓡 k) 𝓘(ℝ, P) ∞ (fun y => ρ p y • Θ y) := fun p =>
    (ρ p).contMDiff.smul hΘ
  choose C hC0 hC using fun p i => jet_bound (hρs p) (hφ i) (hK i) (hKs i) (r i)
  have hD : ∀ p, ∃ D : ℝ, ∀ x ∈ T p, ‖B x‖ ≤ D := fun p =>
    (hTc p).exists_bound_of_continuousOn hB.continuousOn
  choose D hD using hD
  have hSf : ∀ i, {p | (T p ∩ K i).Nonempty}.Finite := fun i =>
    hTl.finite_nonempty_inter_compact (hK i)
  have hIf : ∀ p, {i | (K i ∩ T p).Nonempty}.Finite := fun p =>
    hKl.finite_nonempty_inter_compact (hTc p)
  let S : ℕ → Finset M := fun i => (hSf i).toFinset
  let b : ℕ → ℝ := fun i => δ i / ((S i).card + 1)
  have hb : ∀ i, 0 < b i := fun i => div_pos (hδ i) (by positivity)
  have hsmall : ∀ c e : ℝ, 0 < e → ∀ᶠ d in 𝓝[>] (0 : ℝ), d * c ≤ e := by
    intro c e he
    have h1 : Tendsto (fun d : ℝ => d * c) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const c
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds he)
  have hd : ∀ p, ∃ d : ℝ, 0 < d ∧ d * D p ≤ 1 ∧
      ∀ i ∈ {i | (K i ∩ T p).Nonempty}, d * C p i ≤ b i := by
    intro p
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
    exact (h1.and ((hsmall (D p) 1 one_pos).and
      ((eventually_all_finite (hIf p)).2 fun i _ => hsmall (C p i) (b i) (hb i)))).exists
  choose d hd0 hd1 hd2 using hd
  have hval : ∀ x, (∑ᶠ p, ρ p x • d p) ∈ {e : ℝ | 0 < e ∧ e * B x ≤ 1} := by
    intro x
    refine ρ.finsum_smul_mem_convex (g := fun p _ => d p) (mem_univ x) ?_ ?_
    · intro p hp
      have hx : x ∈ T p := subset_tsupport _ hp
      refine ⟨hd0 p, le_trans ?_ (hd1 p)⟩
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hD p x hx)) (hd0 p).le
    · intro a ha c hc u v hu hv huv
      refine ⟨convex_Ioi (0 : ℝ) ha.1 hc.1 hu hv huv, ?_⟩
      simp only [smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left ha.2 hu, mul_le_mul_of_nonneg_left hc.2 hv]
  refine ⟨fun x => ∑ᶠ p, ρ p x • d p,
    ρ.contMDiff_finsum_smul (g := fun p _ => d p) (fun p x _ => contMDiffAt_const),
    fun x => (hval x).1, fun x => (hval x).2, ?_⟩
  intro i x hx j hj
  have hxs := hKs i hx
  have hcl : IsClosed (⋃ p : {p // p ∉ S i}, T p) :=
    (hTl.comp_injective Subtype.val_injective).isClosed_iUnion fun p => isClosed_tsupport _
  have hxn : x ∈ (⋃ p : {p // p ∉ S i}, T p)ᶜ := by
    intro h
    obtain ⟨p, hp⟩ := mem_iUnion.1 h
    exact p.2 ((hSf i).mem_toFinset.2 ⟨x, hp, hx⟩)
  have hev : ((fun y => (∑ᶠ p, ρ p y • d p) • Θ y) ∘ (φ i).symm) =ᶠ[𝓝 (φ i x)]
      fun u => ∑ p ∈ S i, d p • ((fun y => ρ p y • Θ y) ∘ (φ i).symm) u := by
    have h1 : ∀ᶠ u in 𝓝 (φ i x), (φ i).symm u ∈ (⋃ p : {p // p ∉ S i}, T p)ᶜ := by
      refine ((φ i).continuousAt_symm ((φ i).map_source hxs)).eventually ?_
      rw [(φ i).left_inv hxs]
      exact hcl.isOpen_compl.mem_nhds hxn
    filter_upwards [h1] with u hu
    have h2 : (∑ᶠ p, ρ p ((φ i).symm u) • d p) = ∑ p ∈ S i, ρ p ((φ i).symm u) • d p := by
      refine finsum_eq_sum_of_support_subset _ ?_
      intro p hp
      by_contra hpS
      refine hu (mem_iUnion.2 ⟨⟨p, hpS⟩, subset_tsupport _ ?_⟩)
      intro h0
      exact hp (by simp [h0])
    simp only [Function.comp_apply, h2, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [smul_smul, smul_eq_mul, mul_comm]
  have hsm : ∀ p, ContDiffAt ℝ j ((fun y => ρ p y • Θ y) ∘ (φ i).symm) (φ i x) := fun p =>
    (chart_smooth (hρs p) (hφ i) ((φ i).map_source hxs)).of_le (nat_le_infty j)
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_sum_apply
    (fun p _ => (hsm p).const_smul (d p))]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ S i, ‖iteratedFDeriv ℝ j
      (fun u => d p • ((fun y => ρ p y • Θ y) ∘ (φ i).symm) u) (φ i x)‖ ≤ b i := by
    intro p hp
    rw [iteratedFDeriv_const_smul_apply' (hsm p), norm_smul, Real.norm_of_nonneg (hd0 p).le]
    refine (mul_le_mul_of_nonneg_left (hC p i x hx j hj) (hd0 p).le).trans (hd2 p i ?_)
    have hne : (T p ∩ K i).Nonempty := (hSf i).mem_toFinset.1 hp
    show (K i ∩ T p).Nonempty
    rwa [inter_comm]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hn : (0 : ℝ) < (S i).card + 1 := by positivity
  show ((S i).card : ℝ) * (δ i / ((S i).card + 1)) ≤ δ i
  rw [mul_div_assoc', div_le_iff₀ hn]
  nlinarith [hδ i]

end Charts

section Main
open OMA.S_mo_207209_c2

lemma main_aux (k n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
    [IsManifold (𝓡 k) ∞ M] (ι : M → EuclideanSpace ℝ (Fin n))
    (hι : ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ ι)
    (hinj : ∀ x : M, Function.Injective (mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x))
    (f : M → ℝ) (hf : ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ f)
    (s : Finset ℝ) (hs : ∀ c ∈ s, IsRegularValue (k := k) f c)
    (ε : M → ℝ) (hε : Continuous ε) (hε0 : ∀ x, 0 < ε x)
    (K : ℕ → Set M) (φ : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k)))
    (δ : ℕ → ℝ) (r : ℕ → ℕ)
    (hK : ∀ i, IsCompact (K i)) (hKl : LocallyFinite K)
    (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas (𝓡 k) ∞ M) (hKs : ∀ i, K i ⊆ (φ i).source)
    (hδ : ∀ i, 0 < δ i) :
    ∃ F : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2) ∧
      F 0 = f ∧
      IsMorse (k := k) (F 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ s, F t ⁻¹' {c} = f ⁻¹' {c}) ∧
      (∃ U : Set M, IsOpen U ∧ (∀ c ∈ s, f ⁻¹' {c} ⊆ U) ∧ ∀ t : ℝ, ∀ x ∈ U, F t x = f x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |F t x - f x| ≤ ε x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsWhitneyClose K φ δ r f (F t)) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 k)
  have hchart : ∀ x : M, chartAt (EuclideanSpace ℝ (Fin k)) x ∈
      IsManifold.maximalAtlas (𝓡 k) ∞ M := fun x => IsManifold.chart_mem_maximalAtlas x
  let P := ℝ × EuclideanSpace ℝ (Fin n)
  let e : M → P := fun x => (1, ι x)
  have he : ContMDiff (𝓡 k) 𝓘(ℝ, P) ∞ e := by
    have h1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) => ((1 : ℝ), y)) :=
      contDiff_const.prodMk contDiff_id
    exact h1.contMDiff.comp hι
  -- the critical set is closed and disjoint from the level sets
  let Cr : Set M := {x | mfderiv (𝓡 k) 𝓘(ℝ, ℝ) f x = 0}
  have hCr : IsClosed Cr := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    let ψ := chartAt (EuclideanSpace ℝ (Fin k)) x
    have hxs : x ∈ ψ.source := mem_chart_source _ x
    have h1 : fderiv ℝ (f ∘ ψ.symm) (ψ x) ≠ 0 := fun h => hx ((crit_iff (hchart x) hxs hf).2 h)
    have h2 : ContinuousAt (fderiv ℝ (f ∘ ψ.symm)) (ψ x) :=
      ((chart_smooth hf (hchart x) (ψ.map_source hxs)).fderiv_right (m := 0)
        (by simp)).continuousAt
    have h3 : ∀ᶠ y in 𝓝 x, fderiv ℝ (f ∘ ψ.symm) (ψ y) ≠ 0 :=
      (ContinuousAt.comp (f := ψ) h2 (ψ.continuousAt hxs)).eventually_ne h1
    filter_upwards [h3, ψ.open_source.mem_nhds hxs] with y hy hys h
    exact hy ((crit_iff (hchart x) hys hf).1 h)
  let L : Set M := f ⁻¹' (s : Set ℝ)
  have hL : IsClosed L := s.finite_toSet.isClosed.preimage hf.continuous
  have hdisj : Disjoint L Cr := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hs (f x) hx x rfl hx'
  obtain ⟨θ, hθL, hθC, hθI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 k) (n := ⊤)
    hL hCr hdisj
  have hθs : ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ (fun x => θ x) := θ.contMDiff
  -- the product over the values
  let Q : ℝ → ℝ := fun y => ∏ c ∈ s, (y - c) ^ 2
  let q : ℝ → ℝ → ℝ := fun c y => (y - c) * ∏ c' ∈ s.erase c, (y - c') ^ 2
  have hQs : ContDiff ℝ ∞ Q := contDiff_prod fun c _ => (contDiff_id.sub contDiff_const).pow 2
  have hqc : ∀ c, Continuous (q c) := fun c => (continuous_id.sub continuous_const).mul
    (continuous_finsetProd _ fun c' _ => (continuous_id.sub continuous_const).pow 2)
  have hQq : ∀ c ∈ s, ∀ y, Q y = (y - c) * q c y := by
    intro c hc y
    simp only [Q, q]
    rw [← Finset.mul_prod_erase s _ hc]
    ring
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => Finset.prod_nonneg fun c _ => sq_nonneg _
  let Θ₁ : M → P := fun x => (θ x * Q (f x)) • e x
  have hQf : ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ (fun x => Q (f x)) := hQs.contMDiff.comp hf
  have hΘ₁ : ContMDiff (𝓡 k) 𝓘(ℝ, P) ∞ Θ₁ := (hθs.mul hQf).smul he
  let B : M → ℝ := fun x => ‖e x‖ * (Q (f x) / ε x + 2 * ∑ c ∈ s, |q c (f x)|)
  have hB : Continuous B := by
    refine he.continuous.norm.mul ((hQf.continuous.div hε fun x => (hε0 x).ne').add
      (continuous_const.mul (continuous_finsetSum _ fun c _ =>
        ((hqc c).comp hf.continuous).abs)))
  obtain ⟨η, hηs, hη0, hηB, hηW⟩ := shrink hΘ₁ hB r hK hKl hφ hKs hδ
  let h : M → ℝ := fun x => η x * (θ x * Q (f x))
  have hhs : ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ h := hηs.mul (hθs.mul hQf)
  have hh0 : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (hη0 x).le (mul_nonneg (hθI x).1 (hQ0 _))
  let Θ : M → P := fun x => η x • Θ₁ x
  have hΘh : ∀ x, Θ x = h x • e x := fun x => by simp only [Θ, Θ₁, h, smul_smul]
  have hΘ : ContMDiff (𝓡 k) 𝓘(ℝ, P) ∞ Θ := hηs.smul hΘ₁
  have hhz : ∀ x, h x = 0 → mfderiv (𝓡 k) 𝓘(ℝ, ℝ) f x ≠ 0 := by
    intro x hx hcr
    have hθ1 : θ x = 1 := hθC.self_of_nhdsSet x hcr
    have hQx : Q (f x) = 0 := by
      simpa [h, hθ1, (hη0 x).ne'] using hx
    obtain ⟨c, hc, hcx⟩ := Finset.prod_eq_zero_iff.1 hQx
    have : f x = c := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 hcx
      linarith
    exact hs c hc x this hcr
  -- estimates
  have hpt : ∀ x, ∀ a : P →L[ℝ] ℝ, ‖a‖ ≤ 1 → |a (Θ x)| ≤ ε x ∧
      ∀ c ∈ s, ∃ m : ℝ, |m| ≤ 1 / 2 ∧ a (Θ x) = (f x - c) * m := by
    intro x a ha
    have hae : |a (e x)| ≤ ‖e x‖ := by
      simpa using a.le_of_opNorm_le ha (e x)
    have hηx := hηB x
    have hη := hη0 x
    have hθ := hθI x
    have hsum0 : 0 ≤ ∑ c ∈ s, |q c (f x)| := Finset.sum_nonneg fun c _ => abs_nonneg _
    have hexp : η x * B x = η x * ‖e x‖ * (Q (f x) / ε x) +
        2 * (η x * ‖e x‖ * ∑ c ∈ s, |q c (f x)|) := by simp only [B]; ring
    have hE : 0 ≤ η x * ‖e x‖ := mul_nonneg hη.le (norm_nonneg _)
    have hp1 : 0 ≤ η x * ‖e x‖ * (Q (f x) / ε x) :=
      mul_nonneg hE (div_nonneg (hQ0 _) (hε0 x).le)
    have hp2 : 0 ≤ η x * ‖e x‖ * ∑ c ∈ s, |q c (f x)| := mul_nonneg hE hsum0
    have haΘ : a (Θ x) = h x * a (e x) := by rw [hΘh]; simp
    constructor
    · rw [haΘ, abs_mul, abs_of_nonneg (hh0 x)]
      have h1 : η x * ‖e x‖ * (Q (f x) / ε x) ≤ 1 := by linarith
      have h2 : η x * ‖e x‖ * Q (f x) ≤ ε x := by
        rw [← mul_div_assoc, div_le_one (hε0 x)] at h1
        exact h1
      calc h x * |a (e x)| ≤ h x * ‖e x‖ := mul_le_mul_of_nonneg_left hae (hh0 x)
        _ = θ x * (η x * ‖e x‖ * Q (f x)) := by simp only [h]; ring
        _ ≤ 1 * (η x * ‖e x‖ * Q (f x)) :=
            mul_le_mul_of_nonneg_right hθ.2 (mul_nonneg hE (hQ0 _))
        _ ≤ ε x := by rw [one_mul]; exact h2
    · intro c hc
      refine ⟨η x * θ x * q c (f x) * a (e x), ?_, ?_⟩
      · have h1 : |q c (f x)| ≤ ∑ c ∈ s, |q c (f x)| :=
          Finset.single_le_sum (f := fun c => |q c (f x)|) (fun c _ => abs_nonneg _) hc
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg hθ.1]
        calc η x * θ x * |q c (f x)| * |a (e x)|
            ≤ η x * θ x * |q c (f x)| * ‖e x‖ :=
              mul_le_mul_of_nonneg_left hae
                (mul_nonneg (mul_nonneg hη.le hθ.1) (abs_nonneg _))
          _ = θ x * (η x * ‖e x‖ * |q c (f x)|) := by ring
          _ ≤ 1 * (η x * ‖e x‖ * |q c (f x)|) :=
              mul_le_mul_of_nonneg_right hθ.2 (mul_nonneg hE (abs_nonneg _))
          _ ≤ 1 * (η x * ‖e x‖ * ∑ c ∈ s, |q c (f x)|) := by
              rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_left h1 hE
          _ ≤ 1 / 2 := by linarith
      · rw [haΘ]
        simp only [h]
        rw [hQq c hc]
        ring
  -- the choice of a generic parameter
  have : ProperSpace (P →L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
  let μ : Measure (P →L[ℝ] ℝ) := Measure.addHaar
  have himm : ∀ x, h x ≠ 0 → Function.Injective
      (fderiv ℝ (Θ ∘ (chartAt (EuclideanSpace ℝ (Fin k)) x).symm)
        (chartAt (EuclideanSpace ℝ (Fin k)) x x)) := by
    intro x hx
    let ψ := chartAt (EuclideanSpace ℝ (Fin k)) x
    have hxs : x ∈ ψ.source := mem_chart_source _ x
    obtain ⟨A, B', hBA, hAB, hder⟩ := chart_mfderiv (hchart x) hxs
    have hH := ((chart_smooth hhs (hchart x) (ψ.map_source hxs)).differentiableAt
      (by simp)).hasFDerivAt
    have hX := ((chart_smooth hι (hchart x) (ψ.map_source hxs)).differentiableAt
      (by simp)).hasFDerivAt
    have heq : Θ ∘ ψ.symm = fun u => ((h ∘ ψ.symm) u, (h ∘ ψ.symm) u • (ι ∘ ψ.symm) u) := by
      funext u
      show Θ (ψ.symm u) = _
      rw [hΘh]
      exact Prod.ext (mul_one _) rfl
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hD := (hH.prodMk (hH.smul hX)).fderiv
    have hv' : fderiv ℝ (Θ ∘ ψ.symm) (ψ x) v = 0 := hv
    rw [heq] at hv'
    have hv2 := (congrArg (fun T : EuclideanSpace ℝ (Fin k) →L[ℝ] P => T v) hD).symm.trans hv'
    have h1 : fderiv ℝ (h ∘ ψ.symm) (ψ x) v = 0 := congrArg Prod.fst hv2
    have h2 : (h ∘ ψ.symm) (ψ x) • fderiv ℝ (ι ∘ ψ.symm) (ψ x) v +
        fderiv ℝ (h ∘ ψ.symm) (ψ x) v • (ι ∘ ψ.symm) (ψ x) = 0 := congrArg Prod.snd hv2
    have hhx : (h ∘ ψ.symm) (ψ x) = h x := congrArg h (ψ.left_inv hxs)
    have h3 : h x • fderiv ℝ (ι ∘ ψ.symm) (ψ x) v = 0 := by
      rwa [h1, zero_smul, add_zero, hhx] at h2
    have h4 := (smul_eq_zero.1 h3).resolve_left hx
    rw [hder _ ι hι v] at h4
    have h5 : A v = 0 := hinj x (h4.trans (map_zero _).symm)
    rw [← hBA v, h5, map_zero]
  have hloc : ∀ x, ∃ O ∈ 𝓝 x, ∃ N : Set (P →L[ℝ] ℝ), h x ≠ 0 → μ N = 0 ∧ ∀ y ∈ O,
      y ∈ (chartAt (EuclideanSpace ℝ (Fin k)) x).source ∧ ∀ a : P →L[ℝ] ℝ,
      fderiv ℝ ((fun y => f y + a (Θ y)) ∘ (chartAt (EuclideanSpace ℝ (Fin k)) x).symm)
        (chartAt (EuclideanSpace ℝ (Fin k)) x y) = 0 →
      (∃ v ≠ 0, fderiv ℝ (fderiv ℝ ((fun y => f y + a (Θ y)) ∘
        (chartAt (EuclideanSpace ℝ (Fin k)) x).symm))
        (chartAt (EuclideanSpace ℝ (Fin k)) x y) v = 0) → a ∈ N := by
    intro x
    by_cases hx : h x = 0
    · exact ⟨univ, univ_mem, ∅, fun h' => absurd hx h'⟩
    let ψ := chartAt (EuclideanSpace ℝ (Fin k)) x
    have hxs : x ∈ ψ.source := mem_chart_source _ x
    obtain ⟨U, hU, hnull⟩ := sard_chart μ (f ∘ ψ.symm) (Θ ∘ ψ.symm) (ψ x)
      (chart_smooth hf (hchart x) (ψ.map_source hxs))
      (chart_smooth hΘ (hchart x) (ψ.map_source hxs)) (himm x hx)
    refine ⟨ψ.source ∩ ψ ⁻¹' U, inter_mem (ψ.open_source.mem_nhds hxs)
      ((ψ.continuousAt hxs).preimage_mem_nhds hU), _, fun _ => ⟨hnull, ?_⟩⟩
    rintro y ⟨hy1, hy2⟩
    exact ⟨hy1, fun a ha hd => ⟨ψ y, hy2, ha, hd⟩⟩
  choose O hO N hN using hloc
  obtain ⟨T, hTs, hTc, hTcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := O) (s := {x | h x ≠ 0}) fun x _ => mem_nhdsWithin_of_mem_nhds (hO x)
  have hNT : μ (⋃ x ∈ T, N x) = 0 :=
    (measure_biUnion_null_iff hTc).2 fun x hx => (hN x (hTs hx)).1
  obtain ⟨a, ha1, haN⟩ : ∃ a : P →L[ℝ] ℝ, ‖a‖ ≤ 1 ∧ a ∉ ⋃ x ∈ T, N x := by
    by_contra hcon
    push Not at hcon
    have h1 : μ (Metric.ball 0 1) = 0 := by
      refine measure_mono_null (fun a ha => hcon a ?_) hNT
      exact (mem_ball_zero_iff.1 ha).le
    exact (Metric.measure_ball_pos μ (0 : P →L[ℝ] ℝ) one_pos).ne' h1
  have haΘs : ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ (fun x => a (Θ x)) := a.contDiff.contMDiff.comp hΘ
  have hta : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖t • a‖ ≤ 1 := by
    intro t ht
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_one₀ ht.2 (norm_nonneg _) ha1
  refine ⟨fun t x => f x + t * a (Θ x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hf.comp contMDiff_snd).add (contMDiff_fst.mul (haΘs.comp contMDiff_snd))
  · funext x; simp
  · have hF1 : (fun x => f x + 1 * a (Θ x)) = fun x => f x + a (Θ x) := by
      funext x; rw [one_mul]
    show IsMorse (k := k) (fun x => f x + 1 * a (Θ x))
    rw [hF1]
    have hgs : ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ (fun x => f x + a (Θ x)) := hf.add haΘs
    refine ⟨hgs, fun x hcr ψ hψ hxψ v hv => ?_⟩
    by_cases hx : h x = 0
    · exfalso
      refine hhz x hx ((crit_iff hψ hxψ hf).2 ?_)
      have h1 := (crit_iff hψ hxψ hgs).1 hcr
      have ht := ψ.map_source hxψ
      have hfd := ((chart_smooth hf hψ ht).differentiableAt (by simp)).hasFDerivAt
      have hhd := ((chart_smooth hhs hψ ht).differentiableAt (by simp)).hasFDerivAt
      have hed := ((chart_smooth he hψ ht).differentiableAt (by simp)).hasFDerivAt
      have hhx : (h ∘ ψ.symm) (ψ x) = 0 := by simp [ψ.left_inv hxψ, hx]
      have hmin : IsLocalMin (h ∘ ψ.symm) (ψ x) := by
        refine Filter.Eventually.of_forall fun u => ?_
        rw [hhx]; exact hh0 _
      have hD := (hfd.add (hhd.mul (a.hasFDerivAt.comp (ψ x) hed))).fderiv
      have heq : (fun x => f x + a (Θ x)) ∘ ψ.symm =
          (f ∘ ψ.symm) + (h ∘ ψ.symm) * (a ∘ (e ∘ ψ.symm)) := by
        funext u
        simp [hΘh]
      rw [heq] at h1
      have h2 := hD.symm.trans h1
      rw [hmin.fderiv_eq_zero, hhx] at h2
      simpa using h2
    · obtain ⟨x₀, hx₀, hxO⟩ := mem_iUnion₂.1 (hTcov (show x ∈ {x | h x ≠ 0} from hx))
      obtain ⟨hxs, hbad⟩ := (hN x₀ (hTs hx₀)).2 x hxO
      by_contra hv0
      refine haN (mem_iUnion₂.2 ⟨x₀, hx₀, hbad a ?_ ?_⟩)
      · exact (crit_iff (hchart x₀) hxs hgs).1 hcr
      · exact degenerate_transfer hgs (hchart x₀) hψ hxs hxψ
          ((crit_iff (hchart x₀) hxs hgs).1 hcr) hv0 (ContinuousLinearMap.ext hv)
  · intro t ht c hc
    ext x
    obtain ⟨m, hm, hmx⟩ := (hpt x (t • a) (hta t ht)).2 c hc
    have hmx' : t * a (Θ x) = (f x - c) * m := hmx
    simp only [mem_preimage, mem_singleton_iff, hmx']
    constructor
    · intro h1
      have h2 : (f x - c) * (1 + m) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · have := (abs_le.1 hm).1
        linarith
    · intro h1
      rw [h1]; ring
  · obtain ⟨U, hUo, hLU, hU⟩ := mem_nhdsSet_iff_exists.1 hθL
    refine ⟨U, hUo, fun c hc x hx => hLU ?_, fun t x hx => ?_⟩
    · have : f x = c := hx
      show f x ∈ (s : Set ℝ)
      rw [this]; exact hc
    · have : θ x = 0 := hU hx
      simp [Θ, Θ₁, this]
  · intro t ht x
    have := (hpt x (t • a) (hta t ht)).1
    simpa using this
  · intro t ht i x hx j hj
    have heq : (fun y => (f y + t * a (Θ y)) - f y) ∘ (φ i).symm =
        (t • a) ∘ (Θ ∘ (φ i).symm) := by
      funext u; simp
    show ‖iteratedFDeriv ℝ j ((fun y => (f y + t * a (Θ y)) - f y) ∘ (φ i).symm) (φ i x)‖ ≤ δ i
    rw [heq]
    refine ((t • a).norm_iteratedFDeriv_comp_left
      (chart_smooth hΘ (hφ i) ((φ i).map_source (hKs i hx))) (nat_le_infty j)).trans ?_
    refine (mul_le_mul_of_nonneg_right (hta t ht) (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact hηW i x hx j hj

end Main

end OMA.P_mo_207209_c2

theorem OMA.solution : type_of% @OMA.S_mo_207209_c2.main := by
  intro k n M _ _ _ _ _ ι hι hinj f hf s hs ε hε hε0 K φ δ r hK hKl hφ hKs hδ
  exact OMA.P_mo_207209_c2.main_aux k n M ι hι hinj f hf s hs ε hε hε0 K φ δ r hK hKl hφ hKs hδ

import OMAStatements.S_mo_355999_c2
import Mathlib

namespace W355999

open MeasureTheory OMA.S_mo_355999_c2 SchwartzMap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma schwartz_decay (φ : 𝓢(V, ℂ)) (k : ℕ) : ∃ C : ℝ, ∀ ξ : V, (1 + ‖ξ‖) ^ k * ‖φ ξ‖ ≤ C := by
  refine ⟨2 ^ (k, 0).1 * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) φ,
    fun ξ => ?_⟩
  have := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0) le_rfl le_rfl φ ξ
  rwa [norm_iteratedFDeriv_zero] at this

lemma ball_measure {c : V} {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ∃ μ : Measure V, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Metric.ball c r) ∧
      ∃ C : ℝ, ∀ ξ : V, (1 + ‖ξ‖) ^ (s / 2) *
        ‖∫ x, Complex.exp (↑(-2 * Real.pi * (@inner ℝ V _ x ξ)) * Complex.I) ∂μ‖ ≤ C := by
  let f : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  let g : V → ℝ := f.normed volume
  have hg0 : ∀ x, 0 ≤ g x := f.nonneg_normed
  have hgm : Measurable g := f.continuous_normed.measurable
  let dens : V → NNReal := fun x => (g x).toNNReal
  have hdm : Measurable dens := hgm.real_toNNReal
  let μ : Measure V := volume.withDensity fun x => (dens x : ENNReal)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have : ∫⁻ x, (dens x : ENNReal) = ENNReal.ofReal (∫ x, g x) := by
      rw [ofReal_integral_eq_lintegral_ofReal f.integrable_normed (Filter.Eventually.of_forall hg0)]
      rfl
    rw [this, f.integral_normed, ENNReal.ofReal_one]
  refine ⟨μ, hprob, ?_, ?_⟩
  · rw [ae_withDensity_iff (by fun_prop)]
    refine Filter.Eventually.of_forall fun x hx => ?_
    have : g x ≠ 0 := by
      intro h; apply hx; simp [dens, h]
    have hs : x ∈ Function.support g := this
    rwa [f.support_normed_eq] at hs
  · -- the Fourier transform of the Schwartz function `g`
    let ψ : V → ℂ := fun x => (g x : ℂ)
    have hψc : HasCompactSupport ψ :=
      f.hasCompactSupport_normed.comp_left Complex.ofReal_zero
    have hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
      Complex.ofRealCLM.contDiff.comp (f.contDiff_normed (n := ⊤))
    let Ψ : 𝓢(V, ℂ) := hψc.toSchwartzMap hψs
    obtain ⟨C, hC⟩ := schwartz_decay (FourierTransform.fourier Ψ) (⌈s / 2⌉₊)
    refine ⟨max C 0 + 1, fun ξ => ?_⟩
    have hint : ∫ x, Complex.exp (↑(-2 * Real.pi * (@inner ℝ V _ x ξ)) * Complex.I) ∂μ =
        FourierTransform.fourier Ψ ξ := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq', integral_withDensity_eq_integral_smul hdm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change (dens x) • _ = _ • ψ x
      simp only [ψ, dens]
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hg0 x), Complex.real_smul, smul_eq_mul, mul_comm]
    rw [hint]
    have h1 : (1 + ‖ξ‖) ^ (s / 2) ≤ (1 + ‖ξ‖) ^ (⌈s / 2⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h1
    calc (1 + ‖ξ‖) ^ (s / 2) * ‖FourierTransform.fourier Ψ ξ‖
        ≤ (1 + ‖ξ‖) ^ ⌈s / 2⌉₊ * ‖FourierTransform.fourier Ψ ξ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ C := hC ξ
      _ ≤ max C 0 + 1 := by linarith [le_max_left C 0]

lemma fdim_eq (d : ℕ) (A : Set V) {c : V} {r : ℝ} (hr : 0 < r) (hA : Metric.ball c r ⊆ A) :
    fdim d A = d := by
  unfold fdim
  apply IsGreatest.csSup_eq
  refine ⟨Set.mem_insert_of_mem _ ⟨⟨by positivity, le_rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨μ, h1, h2, h3⟩ := ball_measure (c := c) hr (d : ℝ)
    exact ⟨μ, h1, h2.mono fun x hx => hA hx, h3⟩
  · rintro s (rfl | ⟨hs, -⟩)
    · positivity
    · exact hs.2

end W355999

open W355999 OMA.S_mo_355999_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_355999_c2.main := by
  intro n hn A hA a b hab hsub
  have ha0 : 0 ≤ a := (hA (hsub ⟨le_rfl, hab.le⟩)).1
  have hr : 0 < (b - a) / 2 := by linarith
  have h1 : fdim 1 A = 1 := by
    have := fdim_eq 1 A (c := (a + b) / 2) hr (by
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact hsub ⟨by linarith, by linarith⟩)
    simpa using this
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let c : EuclideanSpace ℝ (Fin n) := ((a + b) / 2) • e
  have hc : ‖c‖ = (a + b) / 2 := by
    simp only [c, norm_smul, he, mul_one, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith)
  have hn' : fdim n {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ A} = n := by
    refine fdim_eq n _ (c := c) hr ?_
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have := abs_norm_sub_norm_le x c
    rw [hc] at this
    have h2 := lt_of_le_of_lt this hx
    rw [abs_lt] at h2
    exact hsub ⟨by linarith, by linarith⟩
  refine ⟨hn', h1, ?_⟩
  rw [hn', h1]; ring

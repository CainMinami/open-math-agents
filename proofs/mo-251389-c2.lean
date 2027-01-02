import OMAStatements.S_mo_251389_c2
import Mathlib

namespace P251389
open MeasureTheory ENNReal Set Filter Topology OMA.S_mo_251389_c2
open scoped NNReal RealInnerProductSpace

lemma sq_add_le (D : ℝ≥0∞) (δ : ℝ≥0) :
    (D + δ) ^ 2 ≤ ((1 + δ : ℝ≥0) : ℝ≥0∞) * D ^ 2 + ((δ + δ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  by_cases hD : D = ∞
  · subst hD
    have : ((1 + δ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      rw [Ne, ENNReal.coe_eq_zero]; positivity
    simp
  · lift D to ℝ≥0 using hD
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [mul_nonneg δ.2 (sq_nonneg ((D : ℝ) - 1)), D.2, δ.2]

lemma exists_selection {F : Type} [NormedAddCommGroup F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] (S : Set F) (hS : S.Nonempty) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ q : F → F, Measurable q ∧ ∀ z, q z ∈ S ∧ edist z (q z) ≤ Metric.infEDist z S + δ := by
  classical
  have := hS.to_subtype
  let d : ℕ → F := fun n => (TopologicalSpace.denseSeq S n : F)
  have h : ∀ z, ∃ n, edist z (d n) ≤ Metric.infEDist z S + δ := by
    intro z
    have h1 : Metric.infEDist z S < Metric.infEDist z S + δ :=
      ENNReal.lt_add_right (Metric.infEDist_ne_top hS) (by simpa using hδ.ne')
    obtain ⟨y, hy, hlt⟩ := Metric.infEDist_lt_iff.1 h1
    have hopen : IsOpen {w : S | edist z (w : F) < Metric.infEDist z S + δ} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨_, hw, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq S).inter_open_nonempty _ hopen
      ⟨⟨y, hy⟩, hlt⟩
    exact ⟨n, hw.le⟩
  refine ⟨fun z => d (Nat.find (h z)), ?_, fun z => ⟨Subtype.coe_prop _, Nat.find_spec (h z)⟩⟩
  exact Measurable.find (f := fun n _ => d n) (fun n => measurable_const)
    (fun n => measurableSet_le (by fun_prop) (by fun_prop)) h

lemma exists_proj {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (S : Set F) (hS : S.Nonempty) (hc : IsClosed S) (hv : Convex ℝ S) :
    ∃ q : F → F, Continuous q ∧ ∀ z, q z ∈ S ∧ ‖z - q z‖ = Metric.infDist z S := by
  have h := exists_norm_eq_iInf_of_complete_convex hS hc.isComplete hv
  choose q hq hq2 using h
  refine ⟨q, ?_, fun z => ⟨hq z, ?_⟩⟩
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hv (hq x)).1 (hq2 x) _ (hq y)
    have h2 := (norm_eq_iInf_iff_real_inner_le_zero hv (hq y)).1 (hq2 y) _ (hq x)
    have h3 : ⟪x - y, q x - q y⟫ = ‖q x - q y‖ ^ 2 - ⟪x - q x, q y - q x⟫ - ⟪y - q y, q x - q y⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    have h4 := real_inner_le_norm (x - y) (q x - q y)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (x - y), norm_nonneg (q x - q y)]
  · rw [hq2, Metric.infDist_eq_iInf]
    simp only [dist_eq_norm]

section
variable {H H' Ω : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [SecondCountableTopology H']
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℝ → Ω → H} {P : H → (H → H') → ℝ≥0∞} {t : ℝ}

/-- maps into the target lift to admissible Borel maps -/
lemma lift_adm [MeasurableSpace H'] [BorelSpace H'] {φ : H → H'} (hφ : φ ∈ Maps H H') (q : H' → H')
    (hq : Measurable q) (hqS : ∀ z, q z ∈ target P φ) :
    ∃ g, (φ, g) ∈ Adm μ X P t 0 ∧ ∀ x, φ (g x) = q (φ x) := by
  have hg : ∀ x, ∃ y, P y φ = 0 ∧ φ y = q (φ x) := fun x => hqS (φ x)
  choose g hg0 hg using hg
  have hm : Measurable g := by
    have hemb : MeasurableEmbedding φ := hφ.2.continuous.measurableEmbedding hφ.1.1
    rw [← hemb.measurable_comp_iff]
    have : φ ∘ g = q ∘ φ := funext hg
    rw [this]
    exact hq.comp hφ.2.continuous.measurable
  refine ⟨g, ⟨hφ, hm, Eventually.of_forall fun ω => ?_⟩, hg⟩
  simp [hg0]

lemma lower (hX : Measurable (Function.uncurry X)) {φ : H → H'} {g : H → H}
    (hP : Measurable fun y => P y φ) (h : (φ, g) ∈ Adm μ X P t 0) :
    V μ X P t φ ≤ cost μ X t φ g := by
  obtain ⟨-, hg, hc⟩ := h
  refine lintegral_mono_ae ?_
  filter_upwards [hc] with ω hω
  have hm : Measurable fun s => P (g (X s ω)) φ :=
    hP.comp (hg.comp (hX.comp (measurable_id.prodMk measurable_const)))
  have h0 := (lintegral_eq_zero_iff hm).1 (le_antisymm hω bot_le)
  refine lintegral_mono_ae ?_
  filter_upwards [h0] with s hs
  gcongr
  rw [← edist_eq_enorm_sub, edist_comm]
  exact Metric.infEDist_le_edist_of_mem ⟨_, hs, rfl⟩

lemma upper {φ : H → H'} (hφ : φ ∈ Maps H H') (hS : (target P φ).Nonempty) :
    ⨅ g ∈ {g | (φ, g) ∈ Adm μ X P t 0}, cost μ X t φ g ≤ V μ X P t φ := by
  by_cases hV : V μ X P t φ = ∞
  · rw [hV]; exact le_top
  borelize H'
  have hstep : ∀ δ : ℝ≥0, 0 < δ → ⨅ g ∈ {g | (φ, g) ∈ Adm μ X P t 0}, cost μ X t φ g ≤
      ((1 + δ : ℝ≥0) : ℝ≥0∞) * V μ X P t φ + ((δ + δ ^ 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal t := by
    intro δ hδ
    obtain ⟨q, hq, hqS⟩ := exists_selection (target P φ) hS δ hδ
    obtain ⟨g, hg, hgq⟩ := lift_adm (μ := μ) (X := X) (t := t) hφ q hq (fun z => (hqS z).1)
    refine (iInf₂_le g hg).trans ?_
    calc cost μ X t φ g ≤ ∫⁻ ω, (∫⁻ s in Icc 0 t,
          (((1 + δ : ℝ≥0) : ℝ≥0∞) * Metric.infEDist (φ (X s ω)) (target P φ) ^ 2 +
            ((δ + δ ^ 2 : ℝ≥0) : ℝ≥0∞))) ∂μ := by
          refine lintegral_mono fun ω => lintegral_mono fun s => ?_
          refine le_trans ?_ (sq_add_le _ δ)
          simp only [hgq]
          gcongr
          rw [← edist_eq_enorm_sub, edist_comm]
          exact (hqS _).2
      _ = _ := by
          simp only [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ coe_ne_top,
            Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, lintegral_const, measure_univ, mul_one]
          rfl
  generalize ⨅ g ∈ {g | (φ, g) ∈ Adm μ X P t 0}, cost μ X t φ g = I at hstep ⊢
  generalize V μ X P t φ = v at hstep hV ⊢
  lift v to ℝ≥0 using hV
  have hT : ENNReal.ofReal t = ((t.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  have hcont : Continuous fun δ : ℝ≥0 => (((1 + δ) * v + (δ + δ ^ 2) * t.toNNReal : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp (by fun_prop)
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  refine (hstep δ hδ).trans (le_of_eq ?_)
  rw [hT]; push_cast; rfl

lemma value (hX : Measurable (Function.uncurry X)) (ht : 0 < t) {φ : H → H'} (hφ : φ ∈ Maps H H')
    (hP : Measurable fun y => P y φ) :
    ⨅ g ∈ {g | (φ, g) ∈ Adm μ X P t 0}, cost μ X t φ g = V μ X P t φ := by
  refine le_antisymm ?_ (le_iInf₂ fun g hg => lower hX hP hg)
  rcases (target P φ).eq_empty_or_nonempty with h | h
  · have : V μ X P t φ = ∞ := by
      simp only [V, h, Metric.infEDist_empty]
      simp [ht, ENNReal.top_mul]
    rw [this]; exact le_top
  · exact upper hφ h

lemma infEDist_scale (c : ℝ) (hc : 0 < c) (z : H') (S : Set H') :
    Metric.infEDist (c • z) ((fun y => c • y) '' S) = ENNReal.ofReal c * Metric.infEDist z S := by
  have := infEDist_smul₀ hc.ne' S z
  rw [ENNReal.smul_def, smul_eq_mul] at this
  rw [show ENNReal.ofReal c = ((‖c‖₊ : ℝ≥0) : ℝ≥0∞) by
    rw [← enorm_eq_nnnorm, Real.enorm_eq_ofReal hc.le], ← this]
  rfl

lemma scale {φ : H → H'} (hP : ∀ c : ℝ, 0 < c → ∀ y, P y (c • φ) = P y φ) (c : ℝ) (hc : 0 < c) :
    V μ X P t (c • φ) = ENNReal.ofReal c ^ 2 * V μ X P t φ := by
  have hT : target P (c • φ) = (fun y => c • y) '' target P φ := by
    unfold target
    rw [Set.image_image]
    simp only [hP c hc]
    rfl
  have hfin : ENNReal.ofReal c ^ 2 ≠ ∞ := by finiteness
  unfold V
  rw [hT, ← lintegral_const_mul' _ _ hfin]
  refine lintegral_congr fun ω => ?_
  rw [← lintegral_const_mul' _ _ hfin]
  refine lintegral_congr fun s => ?_
  rw [Pi.smul_apply, infEDist_scale c hc, mul_pow]
end

end P251389

open MeasureTheory ENNReal Set Filter Topology OMA.S_mo_251389_c2 P251389 in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_251389_c2.main := by
  intro H H' Ω _ _ _ _ _ _ _ _ _ _ _ μ _ X P t hX hP ht
  have h1 : ∀ φ ∈ Maps H H', ⨅ g ∈ {g | (φ, g) ∈ Adm μ X P t 0}, cost μ X t φ g = V μ X P t φ :=
    fun φ hφ => value hX ht hφ (hP φ hφ)
  have h2 : ⨅ p ∈ Adm μ X P t 0, cost μ X t p.1 p.2 = ⨅ φ ∈ Maps H H', V μ X P t φ := by
    refine le_antisymm (le_iInf₂ fun φ hφ => ?_) (le_iInf₂ fun p hp => ?_)
    · rw [← h1 φ hφ]
      exact le_iInf₂ fun g hg => iInf₂_le (φ, g) hg
    · exact (iInf₂_le p.1 hp.1).trans (lower hX (hP _ hp.1) hp)
  refine ⟨h1, h2, ?_, ?_⟩
  · intro φ hφ hne hcl hcv
    borelize H'
    obtain ⟨q, hq, hqS⟩ := exists_proj _ hne hcl hcv
    obtain ⟨g, hg, hgq⟩ := lift_adm (μ := μ) (X := X) (t := t) hφ q hq.measurable
      (fun z => (hqS z).1)
    refine ⟨g, hg, ?_, fun x => ?_⟩
    · refine lintegral_congr fun ω => lintegral_congr fun s => ?_
      rw [hgq, ← edist_eq_enorm_sub, edist_comm, edist_dist, dist_eq_norm, (hqS _).2,
        Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]
    · rw [hgq]; exact hqS _
  · rintro hsc ⟨φ, hφ, hV⟩
    rw [h2, ← le_zero_iff]
    have hle : ∀ c : ℝ, 0 < c → ⨅ φ ∈ Maps H H', V μ X P t φ ≤
        ENNReal.ofReal c ^ 2 * V μ X P t φ := by
      intro c hc
      rw [← scale (hsc φ hφ) c hc]
      refine iInf₂_le (c • φ) ⟨?_, hφ.2.const_smul c⟩
      exact (MulAction.bijective (Units.mk0 c hc.ne')).comp hφ.1
    have hcont : Tendsto (fun c : ℝ => ENNReal.ofReal c ^ 2 * V μ X P t φ) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun c : ℝ => ENNReal.ofReal c ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have := (((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [Function.comp_def] using this
      simpa using ENNReal.Tendsto.mul_const h3 (Or.inr hV)
    refine ge_of_tendsto hcont ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact hle c hc

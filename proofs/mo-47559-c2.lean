import OMAStatements.S_mo_47559_c2
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
open OMA.S_mo_47559_c2

namespace GraphSampling
variable {b : ℝ} {s : ℝ≥0}

private lemma md : Measurable (density b s) :=
  ((measurable_gaussianPDF b s).comp measurable_fst).mul
    ((measurable_gaussianPDF 0 1).comp measurable_snd.fst)

private lemma dpos (hs : s ≠ 0) (p : Point) : density b s p ≠ 0 :=
  mul_ne_zero (gaussianPDF_pos b hs p.1).ne' (gaussianPDF_pos 0 one_ne_zero p.2.1).ne'

private lemma normalized (hs : s ≠ 0) : IsProbabilityMeasure (proposal b s) := by
  constructor
  rw [proposal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    base, lintegral_prod _ md.aemeasurable]
  have mg := measurable_gaussianPDF 0 1
  have inner (y : ℝ) : (∫⁻ z, density b s (y,z)
      ∂(volume : Measure ℝ).prod (volume.restrict (Ioo 0 1))) = gaussianPDF b s y := by
    have m : Measurable (fun z : ℝ × ℝ => density b s (y,z)) :=
      (md (b := b) (s := s)).comp (show Measurable (fun z : ℝ × ℝ => (y,z)) by fun_prop)
    rw [lintegral_prod _ m.aemeasurable]
    simp only [density, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, mul_one]
    rw [lintegral_const_mul _ mg, lintegral_gaussianPDF_eq_one _ one_ne_zero, mul_one]
  simp_rw [inner]
  exact lintegral_gaussianPDF_eq_one b hs

variable (α κ b β γ x : ℝ)

private lemma mn : Measurable (fun p : Point =>
    (Ioi 0).indicator (T α κ b p.1) p.2.1 * U β γ b x p.1 p.2.2) := by
  apply Measurable.mul
  · simp only [Set.indicator, mem_Ioi]
    apply Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst)
    · unfold T
      fun_prop
    · exact measurable_const
  · unfold U
    fun_prop

private lemma mw : Measurable (weight α κ b β γ x s) :=
  (mn α κ b β γ x).div md

private lemma wf (hs : s ≠ 0) (p : Point) : weight α κ b β γ x s p ≠ ∞ := by
  apply ENNReal.div_ne_top _ (dpos hs p)
  apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
  by_cases h : p.2.1 ∈ Ioi (0 : ℝ) <;> simp [h, T]

private lemma expectation (hs : s ≠ 0) :
    (∫⁻ p, weight α κ b β γ x s p ∂proposal b s) = value α κ b β γ x := by
  rw [proposal, lintegral_withDensity_eq_lintegral_mul _ md (mw ..)]
  have cancel (p : Point) : (density b s * weight α κ b β γ x s) p =
      (Ioi 0).indicator (T α κ b p.1) p.2.1 * U β γ b x p.1 p.2.2 :=
    ENNReal.mul_div_cancel (dpos hs p) (ENNReal.mul_ne_top gaussianPDF_ne_top gaussianPDF_ne_top)
  simp_rw [cancel]
  rw [base, lintegral_prod _ (mn α κ b β γ x).aemeasurable]
  apply lintegral_congr
  intro y
  have mt : Measurable (T α κ b y) := by unfold T; fun_prop
  have mu : Measurable (U β γ b x y) := by unfold U; fun_prop
  rw [lintegral_prod_mul (mt.indicator measurableSet_Ioi).aemeasurable mu.aemeasurable,
    lintegral_indicator measurableSet_Ioi]

variable (P : Measure Point) [IsProbabilityMeasure P]

private lemma finiteMean (f : Point → ℝ≥0∞) (mf : Measurable f)
    (ff : ∀ p, f p ≠ ∞) (hi : (∫⁻ p, f p ∂P) ≠ ∞) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ENNReal.ofReal ((∑ i ∈ Finset.range n, (f (ω i)).toReal) / n))
        atTop (𝓝 (∫⁻ p, f p ∂P)) := by
  let g := fun p => (f p).toReal
  have mg : Measurable g := mf.ennreal_toReal
  let X := fun (i : ℕ) (ω : ℕ → Point) => g (ω i)
  let Q := Measure.infinitePi (fun _ : ℕ => P)
  have same (i : ℕ) : IdentDistrib (X i) g Q P :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).hasLaw.identDistrib
      (MeasurePreserving.id P).hasLaw).comp mg
  have ind : iIndepFun X Q :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => g) (fun _ => mg)
  have hi' : Integrable (X 0) Q := (same 0).integrable_iff.mpr
    (integrable_toReal_of_lintegral_ne_top mf.aemeasurable hi)
  have h := strong_law_ae_real X hi' (fun _ _ hij => ind.indepFun hij)
    (fun i => (same i).trans (same 0).symm)
  rw [(same 0).integral_eq, show (∫ p, g p ∂P) = (∫⁻ p, f p ∂P).toReal from
    integral_toReal mf.aemeasurable (ae_of_all _ fun p => (ff p).lt_top)] at h
  filter_upwards [h] with ω hω
  simpa only [ENNReal.ofReal_toReal hi] using ENNReal.tendsto_ofReal hω

/- Even without a first moment, all bounded truncations obey the strong law
on one event of probability one. Their means exhaust the extended integral. -/
private lemma allMeans (f : Point → ℝ≥0∞) (mf : Measurable f) (ff : ∀ p, f p ≠ ∞) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ENNReal.ofReal ((∑ i ∈ Finset.range n, (f (ω i)).toReal) / n))
        atTop (𝓝 (∫⁻ p, f p ∂P)) := by
  by_cases hi : (∫⁻ p, f p ∂P) ≠ ∞
  · exact finiteMean P f mf ff hi
  push Not at hi
  let F := fun (k : ℕ) (p : Point) => min (f p) (k : ℝ≥0∞)
  have mF (k : ℕ) : Measurable (F k) := mf.min measurable_const
  have mono : Monotone F := fun _ _ h p => min_le_min_left _ (Nat.cast_le.mpr h)
  have supF (p : Point) : (⨆ k, F k p) = f p := by
    change (⨆ k : ℕ, f p ⊓ (k : ℝ≥0∞)) = f p
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have supI : (⨆ k, ∫⁻ p, F k p ∂P) = ∞ := by
    rw [← lintegral_iSup mF mono]
    simp_rw [supF, hi]
  have laws := ae_all_iff.mpr (fun k : ℕ => finiteMean P (F k) (mF k)
    (fun p => ((min_le_right (f p) (k : ℝ≥0∞)).trans_lt (ENNReal.natCast_lt_top k)).ne)
    ((lintegral_mono (μ := P) (f := F k) (g := fun _ => (k : ℝ≥0∞))
      (fun p => min_le_right _ _)).trans_lt (lintegral_const_lt_top (by simp))).ne)
  rw [hi]
  filter_upwards [laws] with ω hω
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => (not_top_lt ha).elim⟩
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp (ha.trans_eq supI.symm)
  filter_upwards [(hω k).eventually (lt_mem_nhds hk)] with n hn
  exact lt_of_lt_of_le hn (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => ENNReal.toReal_mono (ff (ω i)) (min_le_left _ _))
    (Nat.cast_nonneg n)))

end GraphSampling

open GraphSampling

theorem OMA.solution : type_of% @OMA.S_mo_47559_c2.main := by
  intro α κ b β γ _ _ _ _ s hs grid
  have hp : IsProbabilityMeasure (proposal b s) := normalized hs
  refine ⟨hp, ?_⟩
  apply ae_all_iff.mpr
  intro j
  rw [← expectation α κ b β γ (grid j) hs]
  exact allMeans (proposal b s) _ (mw ..) (wf α κ b β γ (grid j) hs)

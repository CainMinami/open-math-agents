import OMAStatements.S_mo_263670_c2

open MeasureTheory Filter Topology Set Real OMA.S_mo_263670_c2
namespace FreeEnergy
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  {f g : X → ℝ} {h : ℝ}

noncomputable def Z (t : ℝ) (u : X → ℝ) := ∫ x, exp (u x / t) ∂μ
noncomputable def F (t : ℝ) (u : X → ℝ) := t * log (Z μ t u)

lemma integ (hf : Continuous f) (t : ℝ) :
    Integrable (fun x => exp (f x / t)) μ :=
  (hf.div_const t).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)

lemma pos (hf : Continuous f) (t : ℝ) : 0 < Z μ t f :=
  integral_pos_of_integrable_nonneg_nonzero (x := Classical.arbitrary X)
    (hf.div_const t).rexp (integ μ hf t) (fun _ => (exp_pos _).le) (exp_pos _).ne'

lemma constF (hh : h ≠ 0) (c : ℝ) : F μ h (fun _ => c) = c := by
  simp [F, Z, mul_div_cancel₀, hh]

lemma invF (hh : h ≠ 0) (hf : Continuous f) :
    exp (F μ h f / h) = Z μ h f := by
  rw [F, mul_div_cancel_left₀ _ hh, exp_log (pos μ hf h)]

lemma flip (t : ℝ) (u : X → ℝ) : F μ (-t) (-u) = -F μ t u := by
  simp [F, Z]

lemma strictP (hh : 0 < h) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x, f x ≤ g x) (hlt : ∃ x, f x < g x) : F μ h f < F μ h g := by
  obtain ⟨x, hx⟩ := hlt
  apply mul_lt_mul_of_pos_left _ hh
  apply log_lt_log (pos μ hf h)
  apply sub_pos.mp
  unfold Z
  rw [← integral_sub (integ μ hg h) (integ μ hf h)]
  exact integral_pos_of_integrable_nonneg_nonzero (x := x)
    ((hg.div_const h).rexp.sub (hf.div_const h).rexp)
    ((integ μ hg h).sub (integ μ hf h))
    (fun y => sub_nonneg.mpr (exp_le_exp.mpr (div_le_div_of_nonneg_right (hle y) hh.le)))
    (sub_pos.mpr (exp_lt_exp.mpr (div_lt_div_of_pos_right hx hh))).ne'

lemma strictF (hh : h ≠ 0) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x, f x ≤ g x) (hlt : ∃ x, f x < g x) : F μ h f < F μ h g := by
  rcases lt_or_gt_of_ne hh with hn | hp
  · obtain ⟨x, hx⟩ := hlt
    have p := strictP μ (neg_pos.mpr hn) hg.neg hf.neg
      (fun y => neg_le_neg (hle y)) ⟨x, neg_lt_neg hx⟩
    rw [flip, flip] at p
    exact neg_lt_neg_iff.mp p
  exact strictP μ hp hf hg hle hlt

lemma upperLimit (hf : Continuous f) (b : X) (hb : ∀ x, f x ≤ f b) :
    Tendsto (fun t => F μ t f) (𝓝[>] 0) (𝓝 (f b)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c, hac, hcb⟩ := exists_between ha
    let U := {x | c < f x}
    have ho : IsOpen U := isOpen_lt continuous_const hf
    have hm : 0 < μ.real U :=
      ENNReal.toReal_pos (ho.measure_pos μ ⟨b, hcb⟩).ne' (measure_ne_top μ U)
    have ht : Tendsto (fun t : ℝ => t * log (μ.real U) + c) (𝓝[>] 0) (𝓝 c) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds :
        𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const (log (μ.real U))).add_const c
    filter_upwards [ht.eventually (lt_mem_nhds hac), self_mem_nhdsWithin] with t hat hpos
    have hp : 0 < t := hpos
    have low : μ.real U * exp (c / t) ≤ Z μ t f := by
      calc
        _ = ∫ _ : X in U, exp (c / t) ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in U, exp (f x / t) ∂μ :=
          setIntegral_mono_on (integrable_const _) (integ μ hf t).integrableOn
            ho.measurableSet (fun x hx =>
              exp_le_exp.mpr (div_le_div_of_nonneg_right (le_of_lt hx) hp.le))
        _ ≤ _ := integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun _ => (exp_pos _).le) (integ μ hf t)
    have bound := mul_le_mul_of_nonneg_left
      (log_le_log (mul_pos hm (exp_pos _)) low) hp.le
    rw [log_mul hm.ne' (exp_pos _).ne', log_exp, mul_add, mul_div_cancel₀ _ hp.ne'] at bound
    exact lt_of_lt_of_le hat bound
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    apply lt_of_le_of_lt _ ha
    conv_rhs => rw [← constF μ hp.ne' (f b)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply log_le_log (pos μ hf t)
    exact integral_mono (integ μ hf t) (integrable_const _)
      (fun x => exp_le_exp.mpr (div_le_div_of_nonneg_right (hb x) hp.le))

end FreeEnergy
open FreeEnergy

theorem OMA.solution : type_of% @OMA.S_mo_263670_c2.main := by
  intro X _ _ _ _ _ μ _ _
  refine ⟨F μ, ?_, ?_⟩
  · intro h hh f hf
    refine ⟨rfl, constF μ hh, ?_, ?_, fun g hg => strictF μ hh hf hg⟩
    · intro c
      have e : Z μ h (fun x => c + f x) = exp (c / h) * Z μ h f := by
        unfold Z
        simp only [add_div, exp_add, integral_const_mul]
      rw [F, e, log_mul (exp_pos _).ne' (pos μ hf h).ne', log_exp,
        mul_add, mul_div_cancel₀ _ hh, F]
    · intro g hg
      have e : Z μ h (fun x => addH h (f x) (g x)) = Z μ h f + Z μ h g := by
        unfold Z
        rw [← integral_add (integ μ hf h) (integ μ hg h)]
        apply integral_congr_ae
        filter_upwards with x
        simp only [addH, mul_div_cancel_left₀ _ hh, exp_log (add_pos (exp_pos _) (exp_pos _))]
      rw [F, e]
      unfold addH
      rw [invF μ hh hf, invF μ hh hg]
  · intro f hf
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
    have lo : ∀ x, f a ≤ f x := fun x => ha (mem_univ x)
    have hi : ∀ x, f x ≤ f b := fun x => hb (mem_univ x)
    refine ⟨a, b, fun x => ⟨lo x, hi x⟩, ?_, upperLimit μ hf b hi, ?_⟩
    · intro h hh hab
      constructor
      · simpa only [constF μ hh] using
          strictF μ hh (continuous_const (y := f a)) hf lo ⟨b, hab⟩
      · simpa only [constF μ hh] using
          strictF μ hh hf (continuous_const (y := f b)) hi ⟨a, hab⟩
    · have hn : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds :
            𝓝[<] (0 : ℝ) ≤ 𝓝 0)).neg
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact neg_pos.mpr (show t < 0 from ht)
      have p := (upperLimit μ hf.neg a (fun x => neg_le_neg (lo x))).comp
        hn
      simpa only [Function.comp_def, FreeEnergy.flip, Pi.neg_apply, neg_neg] using p.neg

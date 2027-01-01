import OMAStatements.S_mo_260021_c2
open MeasureTheory Filter Set OMA.S_mo_260021_c2
open scoped Topology
noncomputable section

namespace Quad260021
variable {d : ℕ}
abbrev P (d : ℕ) := Fin d → ℝ

def idx (n : ℕ) (x : P d) : Fin d → ℤ :=
  fun i => ⌊x i * ((n : ℝ) + 1)⌋

lemma fiber (n : ℕ) (k : Fin d → ℤ) :
    {x : P d | idx n x = k} =
    univ.pi (fun i => Ico (mesh n k i) (mesh n k i + 1 / ((n : ℝ) + 1))) := by
  ext x
  have hp : 0 < (n : ℝ) + 1 := by positivity
  simp only [mem_ofPred_eq, funext_iff, idx, Int.floor_eq_iff, Set.mem_pi, mem_univ,
    forall_const, mem_Ico, mesh, ← add_div, div_le_iff₀ hp, lt_div_iff₀ hp]

lemma error (n : ℕ) (x : P d) :
    ‖x - mesh n (idx n x)‖ ≤ 1 / ((n : ℝ) + 1) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))).mpr
  intro i
  have h : x ∈ {y : P d | idx n y = idx n x} := rfl
  rw [fiber] at h
  obtain ⟨hl, hu⟩ := h i (mem_univ i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

lemma sum_eq (n : ℕ) (f : P d → ℝ)
    (hi : Integrable (fun x : P d => f (mesh n (idx n x)))) :
    (∑' k : Fin d → ℤ, (1 / ((n : ℝ) + 1)) ^ d * f (mesh n k)) =
    ∫ x : P d, f (mesh n (idx n x)) := by
  let s := fun k : Fin d → ℤ => {x : P d | idx n x = k}
  have hm : Measurable (idx n (d := d)) := by unfold idx; fun_prop
  have ms : ∀ k, MeasurableSet (s k) := fun k => hm (measurableSet_singleton k)
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    exact disjoint_left.mpr fun x hx hy => hij ((show idx n x = i from hx).symm.trans hy)
  have hu : ⋃ k, s k = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨idx n x, rfl⟩
  have he := integral_iUnion ms hd (hi.integrableOn)
  rw [hu, setIntegral_univ] at he
  rw [he]
  apply tsum_congr
  intro k
  symm
  calc
    _ = ∫ _ in s k, f (mesh n k) := by
      apply setIntegral_congr_fun (ms k)
      intro x hx
      dsimp
      rw [show idx n x = k from hx]
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, show s k = _ from fiber n k,
        volume_pi_pi]
      simp [Real.volume_Ico, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity :
        0 ≤ ((n : ℝ) + 1)⁻¹)]


lemma grid (s : Set (P d)) (hs : IsCompact s) (g : P d → ℝ) (hg : Continuous g)
    (hc : ∀ᵐ x ∂volume, ContinuousAt (s.indicator g) x) :
    Tendsto (fun n : ℕ => ∑' k : Fin d → ℤ,
      (1 / ((n : ℝ) + 1)) ^ d * s.indicator g (mesh n k))
      atTop (𝓝 (∫ x, s.indicator g x)) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let t := Metric.closedBall (0 : P d) (1 + B)
  let bound := t.indicator (fun _ => |C|)
  let F := fun n (x : P d) => s.indicator g (mesh n (idx n x))
  have hb : Integrable bound := by
    apply IntegrableOn.integrable_indicator _ measurableSet_closedBall
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have h : Measurable (idx n (d := d)) := by unfold idx; fun_prop
    exact ((measurable_of_countable (fun k => s.indicator g (mesh n k))).comp h).aestronglyMeasurable
  have hle (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := by
    apply Eventually.of_forall
    intro x
    by_cases h : mesh n (idx n x) ∈ s
    · have hx : x ∈ t := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_norm_sub_add x (mesh n (idx n x))).trans
          (add_le_add ((error n x).trans (div_le_one_of_le₀ (by simp) (by positivity))) (hB _ h))
      unfold F bound
      rw [indicator_of_mem h, indicator_of_mem hx]
      exact (hC _ h).trans (le_abs_self _)
    · unfold F bound
      rw [indicator_of_notMem h, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hi (n : ℕ) : Integrable (F n) := hb.mono' (hm n) (hle n)
  simp_rw [sum_eq _ _ (hi _)]
  apply tendsto_integral_of_dominated_convergence bound hm hb hle
  filter_upwards [hc] with x hx
  apply hx.tendsto.comp (show Tendsto (fun n => mesh n (idx n x)) atTop (𝓝 x) from ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact error n x)
    tendsto_one_div_add_atTop_nhds_zero_nat

end Quad260021


theorem OMA.solution : type_of% @OMA.S_mo_260021_c2.main := by
  intro m hm G _hG a R b
  let e : Quad260021.P (2*m) ≃ₜ V m :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2*m) => ℝ)).symm.toHomeomorph.trans
      b.repr.symm.toHomeomorph
  have he : MeasurePreserving e volume volume :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp _)
  let S := {x : V m | ‖x‖ ^ 2 ≤ R}
  have hn : Continuous (fun x : V m => ‖x‖ ^ 2) := by fun_prop
  have hs : IsCompact S := by
    apply (isCompact_closedBall (0 : V m) (Real.sqrt R)).of_isClosed_subset
      (isClosed_le hn continuous_const)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le hx
  have hg : Continuous (density G a) := by
    unfold density
    fun_prop
  have ha : ∀ᵐ y : V m ∂volume, y ∉ Metric.sphere (0 : V m) (Real.sqrt R) := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using Measure.addHaar_sphere (volume : Measure (V m)) 0 (Real.sqrt R)
  let g := density G a ∘ e
  have hcomp : (e ⁻¹' S).indicator g = (S.indicator (density G a)) ∘ e := by
    ext x
    simp [indicator, g]
  have hc : ∀ᵐ x ∂volume, ContinuousAt ((e ⁻¹' S).indicator g) x := by
    rw [hcomp]
    filter_upwards [he.quasiMeasurePreserving.ae ha] with x hx
    apply ContinuousAt.comp _ e.continuous.continuousAt
    have hne : ‖e x‖ ^ 2 ≠ R := by
      intro h
      apply hx
      rw [Metric.mem_sphere, dist_zero_right, ← h, Real.sqrt_sq (norm_nonneg _)]
    rcases hne.lt_or_gt with h | h
    · apply hg.continuousAt.congr
      filter_upwards [hn.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact (indicator_of_mem (show y ∈ S from le_of_lt hy) _).symm
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [hn.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact (indicator_of_notMem (show y ∉ S from not_le.mpr hy) _).symm
  have H := Quad260021.grid (e ⁻¹' S) (e.isCompact_preimage.mpr hs) g
    (hg.comp e.continuous) hc
  rw [hcomp, Function.comp_def, he.integral_comp e.measurableEmbedding,
    integral_indicator hs.measurableSet] at H
  exact H

end

import OMAStatements.S_mo_132443_c2

open MeasureTheory Set Filter OMA.S_mo_132443_c2
noncomputable section
namespace ExampleLP

/- 两个动作的转移密度几乎处处相同。高收益动作在目标点 0
额外贡献 1/x，行积分不变，但逐点平衡要求该点的流入有限。 -/
def r (a : Bool) (_ : ℝ) : ℝ := if a then 1 else 0
def p (a : Bool) (x y : ℝ) : ℝ := if a then (if y = 0 then 1 + x⁻¹ else 1) else 1

lemma nz : ∀ᵐ x ∂μ, x ≠ 0 := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

lemma one : (∫ _ : ℝ, (1 : ℝ) ∂μ) = 1 := by
  simp [μ, Measure.real, Real.volume_Icc]

lemma rows : ∀ a, Measurable (Function.uncurry (p a)) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, (∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ p a x y) ∧
    Integrable (p a x) μ ∧ (∫ y, p a x y ∂μ) = 1 := by
  intro a
  constructor
  · change Measurable (fun z : ℝ × ℝ => p a z.1 z.2)
    cases a
    · exact measurable_const
    · simp only [p, if_true]
      exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        (measurable_const.add measurable_fst.inv) measurable_const
  intro x hx
  have h : p a x =ᵐ[μ] fun _ => 1 := by
    filter_upwards [nz] with y hy
    cases a <;> simp [p, hy]
  refine ⟨?_, (integrable_const (1 : ℝ)).congr h.symm, (integral_congr_ae h).trans one⟩
  intro y _
  have hx' := hx.1
  unfold p
  split_ifs <;> positivity

lemma value (π : Bool → ℝ → ℝ) : reward r π = ∫ x, π true x ∂μ := by
  simp [reward, r]

lemma strict {π : Bool → ℝ → ℝ} (h : feasible p π) : reward r π < 1 := by
  obtain ⟨hi, hn, hm, hb⟩ := h
  simp only [Fintype.sum_bool] at hm hb
  rw [integral_add (hi true) (hi false)] at hm
  have hf : 0 ≤ᵐ[μ] π false := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hn false x hx
  have hpos := integral_nonneg_of_ae hf
  rw [value]
  by_contra! hge
  have hz := (integral_eq_zero_iff_of_nonneg_ae hf (hi false)).mp (by linarith)
  have ht : π true =ᵐ[μ] fun _ => 1 := by
    filter_upwards [nz, hz, ae_restrict_mem measurableSet_Icc] with y hy he hy'
    have e := (hb y hy').2
    simp [p, hy, integral_add (hi true) (hi false), hm, show π false y = 0 from he] at e
    exact e
  have hi0 := (hb 0 (by simp)).1
  have hinv : Integrable (fun x : ℝ => x⁻¹) μ := by
    apply (hi0.sub (integrable_const (1 : ℝ))).congr
    filter_upwards [ht, hz] with x hx he
    simp [p, show π true x = 1 from hx, show π false x = 0 from he]
  have hh := (intervalIntegrable_iff_integrableOn_Icc_of_le (f := fun x : ℝ => x⁻¹)
    (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)).mpr hinv
  simp [intervalIntegrable_inv_iff] at hh

/- 在 [t,1] 使用高收益动作，并在 0 处补足流入量。 -/
lemma approx (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ π, feasible p π ∧ reward r π = 1 - t := by
  let g := (Icc t 1).indicator (fun _ => (1 : ℝ))
  have sub : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht.le le_rfl
  have ig : Integrable g μ := (integrable_const _).indicator measurableSet_Icc
  have bg (x : ℝ) : g x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x ∈ Icc t 1 <;> simp [g, h]
  let f := fun x : ℝ => x⁻¹ * g x
  have fi : Integrable f μ := by
    have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Icc t 1) volume :=
      (continuousOn_id.inv₀ (fun x hx => (ht.trans_le hx.1).ne')).integrableOn_compact
        isCompact_Icc
    have e : f = (Icc t 1).indicator (fun x : ℝ => x⁻¹) := by
      ext x
      by_cases h : x ∈ Icc t 1 <;> simp [f, g, h]
    rw [e, integrable_indicator_iff measurableSet_Icc]
    unfold IntegrableOn μ
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left sub]
    exact hi
  let c := ∫ x, f x ∂μ
  have hc : 0 ≤ c := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (inv_nonneg.mpr hx.1) (bg x).1
  let b := fun x : ℝ => 1 - g x + (if x = 0 then c else 0)
  have be : b =ᵐ[μ] fun x => 1 - g x := by
    filter_upwards [nz] with x hx
    simp [b, hx]
  let π := fun a : Bool => if a then g else b
  have i1 : Integrable (fun _ => (1 : ℝ)) μ := integrable_const _
  refine ⟨π, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (_|_)
    · exact (i1.sub ig).congr be.symm
    · exact ig
  · rintro (_|_) x _
    · change 0 ≤ b x
      exact add_nonneg (sub_nonneg.mpr (bg x).2) (ite_nonneg hc le_rfl)
    · exact (bg x).1
  · refine (integral_congr_ae ?_).trans one
    filter_upwards [be] with x hx
    simp [π, show b x = 1 - g x from hx]
  · intro y _
    have e : (fun x => ∑ a, p a x y * π a x) =ᵐ[μ]
        (fun x => 1 + (if y = 0 then f x else 0)) := by
      filter_upwards [be] with x hx
      by_cases hy : y = 0 <;> simp [p, π, hy, show b x = 1 - g x from hx, f]
      ring
    constructor
    · apply Integrable.congr _ e.symm
      by_cases hy : y = 0
      · simpa only [if_pos hy] using (show Integrable (fun x => 1 + f x) μ from i1.add fi)
      · simp [hy]
    · rw [integral_congr_ae e]
      by_cases hy : y = 0
      · simp [π, b, hy, integral_add i1 fi, c]
        ring
      · simp [π, b, hy]
  · rw [value]
    change (∫ x, g x ∂μ) = _
    unfold g μ
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left sub]
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht')]

end ExampleLP
open ExampleLP

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132443_c2.main) := by
  intro h
  obtain ⟨ρ, hρ, eρ⟩ := approx 1 zero_lt_one le_rfl
  obtain ⟨π, hπ, best⟩ := h Bool 0 1 r p
    (by intro a; cases a <;> simp [r] <;> exact measurable_const) rows ⟨ρ, hρ⟩
  have lo := best ρ hρ
  have hi := strict hπ
  obtain ⟨σ, hσ, eσ⟩ := approx ((1 - reward r π) / 2) (by linarith) (by linarith)
  linarith [best σ hσ]

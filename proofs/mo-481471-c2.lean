import OMAStatements.S_mo_481471_c2
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open OMA.S_mo_481471_c2

namespace BrownianSigns

lemma bounded (a : Param) (t : ℝ≥0) (ω : Ω) : |integrand a t ω| ≤ 1 := by
  let g := fun i => cut a.2.1 (grid a.1 i) t
  have hm : Monotone g := by
    intro i j hij
    unfold g cut grid
    push_cast
    exact min_le_min le_rfl (max_le_max le_rfl (add_le_add le_rfl
      (div_le_div_of_nonneg_right (by gcongr) (by unfold width; positivity))))
  unfold integrand signedSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ i ∈ Finset.range ((a.1 + 1)^2), (g (i+1) - g i) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))
      rw [abs_mul]
      split <;> simp only [abs_neg, abs_one, one_mul] <;> exact h
    _ ≤ 1 := by
      rw [Finset.sum_range_sub]
      exact sub_le_self _ (le_min zero_le_one (le_max_left _ _)) |>.trans (min_le_left _ _)

lemma smooth (b : ℝ≥0 → ℝ) (hb : Continuous b) (x : ℝ≥0) :
    Tendsto (fun k => ∫ u : ℝ in (0 : ℝ)..1, b (x + (width k * u).toNNReal))
      atTop (𝓝 (b x)) := by
  have hc : Continuous (fun r : ℝ => ∫ u : ℝ in (0 : ℝ)..1, b (x + (r*u).toNNReal)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun r u : ℝ => b (x + (r*u).toNNReal)) _ continuous_const
    unfold Function.uncurry
    fun_prop
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [Function.comp_def] using (hc.tendsto 0).comp hw

lemma dominates (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (hb : Continuous (B · ω)) (n : ℕ) :
    ENNReal.ofReal (∑ i ∈ Finset.range ((n+1)^2), |B (grid n (i+1)) ω - B (grid n i) ω|) ≤
      ⨆ a : Param, ENNReal.ofReal |terminal B a ω| := by
  let s := Finset.range ((n+1)^2)
  let pos := s.filter (fun i => B (grid n i) ω ≤ B (grid n (i+1)) ω)
  let a : ℕ → Param := fun k => (n,k,pos)
  have hl : Tendsto (fun k => terminal B (a k) ω) atTop
      (𝓝 (∑ i ∈ s, |B (grid n (i+1)) ω - B (grid n i) ω|)) := by
    unfold terminal signedSum
    apply tendsto_finsetSum
    intro i hi
    have he : |B (grid n (i+1)) ω - B (grid n i) ω| =
        (if i ∈ pos then (1 : ℝ) else -1) * (B (grid n (i+1)) ω - B (grid n i) ω) := by
      simp only [pos, Finset.mem_filter, hi, true_and]
      split
      · rw [abs_of_nonneg (sub_nonneg.mpr ‹_›), one_mul]
      · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ‹_›)), neg_one_mul]
    rw [he]
    exact tendsto_const_nhds.mul ((smooth _ hb _).sub (smooth _ hb _))
  have h := ENNReal.tendsto_ofReal hl.abs
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)] at h
  exact le_of_tendsto h (Eventually.of_forall fun k =>
    le_iSup (fun p => ENNReal.ofReal |terminal B p ω|) (a k))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

lemma positive (h : IsBrownianReal B P) : 0 < ∫ ω, |B 1 ω| ∂P := by
  have hn : ∀ᵐ x ∂gaussianReal 0 1, x ≠ (0 : ℝ) := by
    rw [ae_iff]
    apply gaussianReal_absolutelyContinuous 0 one_ne_zero
    simp
  have hz := ((h.hasLaw_eval 1).ae_iff (p := fun x => x ≠ 0) (by measurability)).mpr hn
  refine lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) ?_
  intro he
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun ω => abs_nonneg (B 1 ω)) (h.integrable_eval 1).abs).mp he.symm
  obtain ⟨ω, hw, hw'⟩ := (hz.and ha).exists
  exact hw (abs_eq_zero.mp hw')

omit [IsProbabilityMeasure P] in
lemma increment (h : IsBrownianReal B P) (n i : ℕ) :
    (∫ ω, |B (grid n (i+1)) ω - B (grid n i) ω| ∂P) =
      (1 / ((n : ℝ)+1)) * ∫ ω, |B 1 ω| ∂P := by
  let c : ℝ := 1 / ((n : ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  have hl : HasLaw (fun ω => c * B 1 ω)
      (gaussianReal 0 (nndist (grid n (i+1) : ℝ) (grid n i : ℝ))) P := by
    have hv : nndist (grid n (i+1) : ℝ) (grid n i : ℝ) = NNReal.mk (c^2) (sq_nonneg _) := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, NNReal.coe_mk]
      unfold grid c
      push_cast
      rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity), div_pow, one_pow]
    rw [hv]
    simpa only [mul_zero, mul_one] using gaussianReal_const_mul (h.hasLaw_eval 1) c
  have h₁ := (h.hasLaw_sub (grid n (i+1)) (grid n i)).integral_comp
    (f := fun x : ℝ => |x|) (by fun_prop)
  have h₂ := hl.integral_comp (f := fun x : ℝ => |x|) (by fun_prop)
  simpa only [Function.comp_def, Pi.sub_apply, abs_mul, abs_of_pos hc, integral_const_mul]
    using h₁.trans h₂.symm

lemma diverges (h : IsBrownianReal B P) :
    (∫⁻ ω, ⨆ a : Param, ENNReal.ofReal |terminal B a ω| ∂P) = ⊤ := by
  let L := ∫⁻ ω, ⨆ a : Param, ENNReal.ofReal |terminal B a ω| ∂P
  let C := ∫ ω, |B 1 ω| ∂P
  have hc : 0 < C := positive h
  change L = ⊤
  by_contra hL
  obtain ⟨n, hn⟩ := exists_nat_gt (L.toReal / C)
  have hgt := (div_lt_iff₀ hc).mp hn
  let d := fun i : ℕ => fun ω => |B (grid n (i+1)) ω - B (grid n i) ω|
  let s := Finset.range ((n+1)^2)
  have hi : ∀ i ∈ s, Integrable (d i) P :=
    fun i _ => ((h.integrable_eval _).sub (h.integrable_eval _)).abs
  have he : (∫ ω, ∑ i ∈ s, d i ω ∂P) = ((n : ℝ)+1) * C := by
    rw [integral_finsetSum s hi]
    simp only [d, increment h, Finset.sum_const, s, Finset.card_range, nsmul_eq_mul]
    push_cast
    unfold C
    field_simp
  have hb : ENNReal.ofReal (((n : ℝ)+1) * C) ≤ L := by
    rw [← he, ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum s hi)
      (Eventually.of_forall fun ω => Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact lintegral_mono_ae (h.cont.mono fun ω hw => dominates B ω hw n)
  have := (ENNReal.ofReal_le_iff_le_toReal hL).mp hb
  linarith

end BrownianSigns

theorem OMA.solution : type_of% @OMA.S_mo_481471_c2.main := by
  intro Ω m P inst B F h
  refine ⟨fun _ => isStoppingTime_const F 2, fun _ _ => measurable_const,
    fun _ _ => le_rfl, fun _ => continuous_const, ?_, BrownianSigns.bounded,
    BrownianSigns.diverges h⟩
  intro ω
  apply continuous_prod_of_discrete_left.mpr
  intro a
  unfold integrand signedSum cut
  dsimp only
  apply continuous_finsetSum
  intro i _
  by_cases hi : i ∈ a.2.2 <;> simp only [hi, if_true, if_false] <;> fun_prop

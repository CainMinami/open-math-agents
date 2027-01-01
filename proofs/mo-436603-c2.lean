import OMAStatements.S_mo_436603_c2

open MeasureTheory Filter Set
open scoped Topology

private theorem ascent {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {L : V → ℝ} {θ : V} {a : V →L[ℝ] ℝ}
    (h : HasFDerivAt L a θ) :
    let g := (InnerProductSpace.toDual ℝ V).symm a
    g ≠ 0 → ∀ᶠ η : ℝ in 𝓝[>] 0, L θ < L (θ + η • g) := by
  intro g hg
  have hp : 0 < a g := by
    rw [← InnerProductSpace.toDual_symm_apply]
    exact real_inner_self_pos.mpr hg
  have hd : HasDerivAt (fun t : ℝ => θ + t • g) g 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const g).const_add θ)
  have hl := h.comp_hasDerivAt_of_eq 0 hd (by simp)
  filter_upwards [hl.tendsto_slope_zero_right.eventually (lt_mem_nhds hp),
    self_mem_nhdsWithin] with t ht htpos
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt htpos)))

private theorem meanStep {X U V I : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [Fintype I]
    {p : X → ℝ} {d : X → U} (a : I → U) (R : U →L[ℝ] V) (θ : V) (η : ℝ)
    (hi : Integrable p μ) (hp : (∫ y, p y ∂μ) = 1)
    (hd : Integrable (fun y => p y • d y) μ) :
    (∫ y, p y • (θ + η • R (∑ i, (a i + d y))) ∂μ) =
      θ + η • R (∑ i, (a i + ∫ y, p y • d y ∂μ)) := by
  let f := fun i y => p y • a i + p y • d y
  have hf : ∀ i ∈ Finset.univ, Integrable (f i) μ :=
    fun i _ => (hi.smul_const (a i)).add hd
  have he : (∫ y, ∑ i, f i y ∂μ) = ∑ i, (a i + ∫ y, p y • d y ∂μ) := by
    rw [integral_finsetSum _ hf]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    rw [integral_add (hi.smul_const _) hd, integral_smul_const, hp, one_smul]
  have hs := integrable_finsetSum _ hf
  have eq (y : X) : p y • (θ + η • R (∑ i, (a i + d y))) =
      p y • θ + η • R (∑ i, f i y) := by
    rw [smul_add, smul_comm (p y) η, ← map_smul, Finset.smul_sum]
    simp only [smul_add, f]
  simp_rw [eq]
  have hη : Integrable (fun y => η • R (∑ i, f i y)) μ := (R.integrable_comp hs).smul η
  rw [integral_add (hi.smul_const θ) hη,
    integral_smul_const, hp, one_smul, integral_smul, R.integral_comp_comm hs, he]

-- Adapt the differentiation argument from the parent proof to the whole batch.
theorem OMA.solution : type_of% @OMA.S_mo_436603_c2.main := by
  intro n m V E D θ x s bound w Z p L R score estimate step hs hm hi hp hDm hb hbi hD hx
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ s, ‖-(w t y • D t y)‖ ≤ bound y := by
    simpa only [norm_neg] using hb
  have hz : HasFDerivAt Z (∫ y, -(w θ y • D θ y) ∂volume) θ := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := w)
      (F' := fun t y => -(w t y • D t y)) hs hm hi hDm.neg hbound hbi
    filter_upwards [hD] with y hy t ht
    convert (hy t ht).neg.exp using 1 <;> try simp [w, smul_neg]
    all_goals rfl
  have heq : (Z θ)⁻¹ • (∫ y, -(w θ y • D θ y) ∂volume) =
      -(∫ y, p θ y • D θ y ∂volume) := by
    rw [integral_neg, smul_neg, ← integral_smul]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change (Z θ)⁻¹ • (w θ y • D θ y) = (w θ y / Z θ) • D θ y
      rw [smul_smul, div_eq_mul_inv, mul_comm]
  have hlog := hz.log hp.ne'
  rw [heq] at hlog
  have hL : HasFDerivAt L score θ := by
    apply HasFDerivAt.fun_sum (A := fun i t => Real.log (p t (x i)))
    intro i _
    have hh := (hx i).neg.sub hlog
    rw [sub_neg_eq_add] at hh
    apply hh.congr_of_eventuallyEq
    have hne : ∀ᶠ t in 𝓝 θ, Z t ≠ 0 := hz.continuousAt.eventually_ne hp.ne'
    filter_upwards [hne] with t ht
    simp [p, w, Real.log_div (Real.exp_ne_zero _) ht]
  refine ⟨hL, ?_, ascent hL⟩
  intro η
  have hnorm : (∫ y, p θ y ∂volume) = 1 := by
    unfold p
    rw [integral_div, div_self hp.ne']
  have hw : Integrable (fun y => w θ y • D θ y) volume := by
    apply hbi.mono' hDm
    filter_upwards [hb] with y hy
    exact hy θ (mem_of_mem_nhds hs)
  have hd : Integrable (fun y => p θ y • D θ y) volume := by
    have he (y : V) : p θ y • D θ y = (Z θ)⁻¹ • (w θ y • D θ y) := by
      rw [smul_smul, mul_comm, ← div_eq_mul_inv]
    simp_rw [he]
    exact hw.smul (Z θ)⁻¹
  exact meanStep (fun i => -D θ (x i)) R.toContinuousLinearEquiv.toContinuousLinearMap
    θ η (hi.div_const (Z θ)) hnorm hd

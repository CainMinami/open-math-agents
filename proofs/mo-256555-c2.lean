import OMAStatements.S_mo_256555_c2

open MeasureTheory InnerProductSpace Set MeasurableSpace
open scoped RealInnerProductSpace
namespace OMA.S_mo_256555_c2

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℕ → E) (P : ℕ → ℕ → ℝ) (hP : ∀ i j, P i j = ⟪v i, v j⟫)

private lemma expandGS (k : ℕ) :
    gramSchmidt ℝ v k = v k - ∑ i : Finset.Iio k,
      (⟪gramSchmidt ℝ v i, v k⟫ / ‖gramSchmidt ℝ v i‖ ^ 2) • gramSchmidt ℝ v i := by
  have h := gramSchmidt_def'' ℝ v k
  rw [← Finset.sum_attach, Finset.attach_eq_univ] at h
  exact eq_sub_iff_add_eq.mpr h.symm

private lemma diagGS (k : ℕ) :
    ⟪gramSchmidt ℝ v k, v k⟫ = ‖gramSchmidt ℝ v k‖ ^ 2 := by
  have h := congrArg (fun x => ⟪gramSchmidt ℝ v k, x⟫) (gramSchmidt_def'' ℝ v k)
  simp only [inner_add_right, real_inner_self_eq_norm_sq, inner_sum, inner_smul_right] at h
  rw [h, Finset.sum_eq_zero, add_zero]
  intro i hi
  rw [gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hi).ne', mul_zero]

include hP

private lemma entries (k j : ℕ) :
    table P k j = ⟪gramSchmidt ℝ v k, v j⟫ := by
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    rw [table, hP, expandGS, inner_sub_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < k := Finset.mem_Iio.mp i.property
    rw [ih _ hi, ih _ hi, ih _ hi, diagGS, real_inner_smul_left]

private lemma pivot (k : ℕ) : table P k k = ‖gramSchmidt ℝ v k‖ ^ 2 :=
  (entries v P hP k k).trans (diagGS v k)

private lemma vectors (k : ℕ) : transform P v k = gramSchmidtNormed ℝ v k := by
  have aux : residual P v k = gramSchmidt ℝ v k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [residual, expandGS]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih _ (Finset.mem_Iio.mp i.property), pivot v P hP, entries v P hP]
  rw [transform, aux, pivot v P hP, Real.sqrt_sq (norm_nonneg _)]
  rfl

private lemma coefficients (x : E) (k : ℕ) :
    transform P (fun j => ⟪v j, x⟫) k = ⟪gramSchmidtNormed ℝ v k, x⟫ := by
  have aux : residual P (fun j => ⟪v j, x⟫) k = ⟪gramSchmidt ℝ v k, x⟫ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [residual, expandGS, inner_sub_left, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih _ (Finset.mem_Iio.mp i.property), pivot v P hP, entries v P hP,
        real_inner_smul_left, smul_eq_mul]
  rw [transform, aux, pivot v P hP, Real.sqrt_sq (norm_nonneg _),
    gramSchmidtNormed, real_inner_smul_left, smul_eq_mul]
  rfl
end

section
variable {n : ℕ} (e : ℕ → Cuts n) (he : Function.Surjective e)

include he

private lemma generates :
    (inferInstance : MeasurableSpace (Fin n → ℝ)) = generateFrom (range (boxes e)) := by
  apply le_antisymm
  · change MeasurableSpace.pi ≤ _
    unfold MeasurableSpace.pi
    refine iSup_le fun i => ?_
    rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iio_rat,
      comap_generateFrom]
    apply generateFrom_mono
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨q, rfl⟩ := mem_iUnion.mp hs
    obtain ⟨k, hk⟩ := he {(i,q)}
    exact ⟨k, by ext x; simp [boxes, hk, box]⟩
  · apply generateFrom_le
    rintro _ ⟨k, rfl⟩
    unfold boxes box
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply p.1) measurable_const

private lemma total (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] :
    (Submodule.span ℝ (range (step μ e)))ᗮ = ⊥ := by
  have hpi : IsPiSystem (range (boxes e)) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    obtain ⟨k, hk⟩ := he (e i ∪ e j)
    exact ⟨k, by ext x; simp [boxes, hk, box, or_imp, forall_and]⟩
  refine eq_bot_iff.mpr fun f hf => ?_
  have hint : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hz (k : ℕ) : ∫ x in boxes e k, f x ∂μ = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hf (step μ e k)
      (Submodule.subset_span (mem_range_self k))
    unfold step at h
    rwa [L2.inner_indicatorConstLp_one] at h
  have hall : ∫ x, f x ∂μ = 0 := by
    obtain ⟨k, hk⟩ := he ∅
    simpa [boxes, hk, box] using hz k
  change f = 0
  apply Lp.ext
  refine Filter.EventuallyEq.trans (hint.ae_eq_zero_of_forall_setIntegral_eq_zero ?_)
    (Lp.coeFn_zero ℝ 2 μ).symm
  intro s hs _
  refine MeasurableSpace.induction_on_inter (C := fun t _ => ∫ x in t, f x ∂μ = 0)
    (generates e he) hpi (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨k, rfl⟩
    exact hz k
  · intro t ht ih
    rw [setIntegral_compl ht hint, hall, ih, sub_zero]
  · intro t hd hm ih
    rw [integral_iUnion hm hd hint.integrableOn]
    simp [ih]
end

end OMA.S_mo_256555_c2

open OMA.S_mo_256555_c2

theorem OMA.solution : type_of% @OMA.S_mo_256555_c2.main := by
  intro n
  refine ⟨exists_surjective_nat _, ?_⟩
  intro e he π hπ μ P I
  let : IsProbabilityMeasure μ := by unfold μ law; infer_instance
  let v := step μ e
  have hP : ∀ i j, P i j = ⟪v i, v j⟫ := by
    intro i j
    unfold v step
    exact (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ _ _).symm
  let w : I → Lp ℝ 2 μ := fun i => gramSchmidtNormed ℝ v i.val
  have active (k : ℕ) : 0 < table P k k ↔ gramSchmidtNormed ℝ v k ≠ 0 := by
    rw [pivot v P hP, gramSchmidtNormed]
    constructor
    · intro h
      have hn : gramSchmidt ℝ v k ≠ 0 := by
        intro hz
        simp [hz] at h
      exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn)) hn
    · intro h
      have hn : gramSchmidt ℝ v k ≠ 0 := by
        intro hz
        exact h (by rw [hz, smul_zero])
      exact pow_pos (norm_pos_iff.mpr hn) _
  have orth : Orthonormal ℝ w := by
    apply (gramSchmidtNormed_orthonormal' (𝕜 := ℝ) v).comp
      (fun i : I => ⟨i.val, (active _).mp i.property⟩)
    intro i j h
    have hval := congrArg Subtype.val h
    exact Subtype.ext hval
  have full : (Submodule.span ℝ (range w))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← total e he μ]
    apply Submodule.orthogonal_le
    change Submodule.span ℝ (range v) ≤ _
    rw [← span_gramSchmidt ℝ v, ← span_gramSchmidtNormed_range (𝕜 := ℝ) v]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    by_cases hk : gramSchmidtNormed ℝ v k = 0
    · rw [hk]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨k, (active k).mpr hk⟩, rfl⟩
  let b := HilbertBasis.mkOfOrthogonalEqBot orth full
  have hb : ⇑b = w := HilbertBasis.coe_mkOfOrthogonalEqBot orth full
  refine ⟨b, fun i => ?_, ?_⟩
  · rw [hb]
    exact (vectors v P hP i.val).symm
  intro f c
  have hc : ∀ i : I, b.repr f i = c i := by
    intro i
    rw [HilbertBasis.repr_apply_apply, hb]
    have hint : (fun k => ∫ x in boxes e k, f x ∂μ) = (fun k => ⟪v k, f⟫) := by
      funext k
      unfold v step
      rw [L2.inner_indicatorConstLp_one]
    unfold c
    rw [hint]
    exact (coefficients v P hP f i.val).symm
  refine ⟨hc, ?_⟩
  simpa only [hc] using b.hasSum_repr f

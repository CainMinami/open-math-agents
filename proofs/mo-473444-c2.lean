import OMAStatements.S_mo_473444_c2

open OMA.S_mo_473444_c2 MeasureTheory
open scoped InnerProductSpace

private theorem expansion (D : Set ℂ) [CompactSpace (closure D)]
    (u : C(closure D, ℂ)) (hu : u ∈ entire D) :
    ∃ a : ℕ → ℂ, HasSum (fun n => a n • mon D n) u := by
  obtain ⟨f, hf, he⟩ := hu
  let a := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  have series (z : ℂ) : HasSum (fun n => a n * z ^ n) (f z) := by
    simpa only [a, sub_zero, smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using
      Complex.hasSum_taylorSeries_of_entire hf 0 z
  let R := ‖mon D 1‖
  have hs : Summable (fun n => a n • mon D n) := by
    refine Summable.of_norm_bounded (series (R : ℂ)).summable.norm ?_
    intro n
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
    intro z
    have hz : ‖z.val‖ ≤ R := by
      simpa [mon, R] using (mon D 1).norm_coe_le_norm z
    change ‖a n * z.val ^ n‖ ≤ ‖a n * (R : ℂ) ^ n‖
    rw [norm_mul (a n) (z.val ^ n), norm_mul (a n) ((R : ℂ) ^ n), norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ R from norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
  refine ⟨a, ?_⟩
  have eq : ∑' n, a n • mon D n = u := by
    ext z
    rw [he]
    exact (hs.hasSum.mapL (ContinuousMap.evalCLM ℂ z)).unique (series z)
  exact eq ▸ hs.hasSum

theorem OMA.solution : type_of% @OMA.S_mo_473444_c2.main := by
  intro D _ h T F _
  let : CompactSpace (closure D) := isCompact_iff_compactSpace.mp h
  let S := (entire D).map T.toLinearMap
  change F ∈ S.topologicalClosure ↔ _
  rw [← S.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  constructor
  · intro hF g hg
    apply hF g
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨a, ha⟩ := expansion D u hu
    have hs := ha.mapL ((innerSL ℂ g).comp T)
    simp only [ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply, hg,
      smul_zero] at hs
    exact hs.unique hasSum_zero
  · intro hF g hg
    apply hF g
    intro n
    apply (S.mem_orthogonal' g).mp hg
    exact ⟨mon D n, ⟨fun z : ℂ => z ^ n, differentiable_id.pow n, fun _ => rfl⟩, rfl⟩

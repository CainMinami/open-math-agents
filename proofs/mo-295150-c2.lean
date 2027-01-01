import OMAStatements.S_mo_295150_c2


private theorem closedSpan {R E : Type} [CommRing R] [LieRing E] [LieAlgebra R E]
    {n : ℕ} (x : Fin n → E) (d : Fin n → Fin n → Fin n → R)
    (h : ∀ i j, ⁅x i, x j⁆ = ∑ k, d i j k • x k) :
    ∃ L : LieSubalgebra R E, L.toSubmodule = Submodule.span R (Set.range x) := by
  let S := Submodule.span R (Set.range x)
  refine ⟨{ S with lie_mem' := ?_ }, rfl⟩
  intro a b ha hb
  change ⁅a, b⁆ ∈ S
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j, rfl⟩ := hb
      rw [h]
      exact S.sum_mem fun k _ => S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
    | zero => rw [lie_zero]; exact S.zero_mem
    | add _ _ _ _ hu hv => rw [lie_add]; exact S.add_mem hu hv
    | smul r _ _ hu => rw [lie_smul]; exact S.smul_mem r hu
  | zero => rw [zero_lie]; exact S.zero_mem
  | add _ _ _ _ hu hv => rw [add_lie]; exact S.add_mem hu hv
  | smul r _ _ hu => rw [smul_lie]; exact S.smul_mem r hu

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_295150_c2.main := by
  classical
  intro B A _ _ _ _ _ _ n X c br
  let _ : LieRing (Module.End B A) := LieRing.ofAssociativeRing
  constructor
  · have h : ∀ i j, ⁅(X i).toLinearMap, (X j).toLinearMap⁆ =
        ∑ k, c i j k • (X k).toLinearMap := by
      intro i j
      apply LinearMap.ext
      intro f
      rw [LinearMap.sum_apply]
      exact br i j f
    obtain ⟨L, e⟩ := closedSpan (R := B) (E := Module.End B A) (fun i => (X i).toLinearMap) c h
    refine ⟨L, e, ?_⟩
    rw [e]
    exact Submodule.fg_span (Set.finite_range _)
  intro C _ _ π χ sur scalar tangent
  let _ : LieRing (Module.End ℝ C) := LieRing.ofAssociativeRing
  obtain ⟨s, hs⟩ := π.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  let Y : Fin n → Module.End ℝ C := fun i =>
    π.toLinearMap.comp (((X i).toLinearMap.restrictScalars ℝ).comp s)
  have res : ∀ i f, Y i (π f) = π (X i f) := by
    intro i f
    have eq : π (s (π f)) = π f := DFunLike.congr_fun hs (π f)
    have hz := tangent i (s (π f) - f) (by rw [map_sub, eq, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at hz
    exact hz
  have rel : ∀ i j, ⁅Y i, Y j⁆ = ∑ k, χ (c i j k) • Y k := by
    intro i j
    apply LinearMap.ext
    intro g
    obtain ⟨f, rfl⟩ := sur g
    rw [LinearMap.sum_apply]
    change Y i (Y j (π f)) - Y j (Y i (π f)) = ∑ k, χ (c i j k) • Y k (π f)
    simp only [res, ← map_sub π, br, map_sum, scalar]
  obtain ⟨L, e⟩ := closedSpan (R := ℝ) (E := Module.End ℝ C) Y (fun i j k => χ (c i j k)) rel
  refine ⟨Y, L, res, rel, e, ?_⟩
  change FiniteDimensional ℝ L.toSubmodule ∧ Module.finrank ℝ L.toSubmodule ≤ n
  rw [e]
  constructor
  · exact FiniteDimensional.span_of_finite ℝ (Set.finite_range Y)
  · apply (finrank_span_le_card (R := ℝ) (Set.range Y)).trans
    rw [Set.toFinset_card]
    simpa using Fintype.card_range_le Y

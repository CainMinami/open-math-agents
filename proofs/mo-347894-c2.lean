import OMAStatements.S_mo_347894_c2

open NormedSpace InnerProductSpace MeasureTheory OMA.S_mo_347894_c2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem weakClosed {S : Set H} (hc : IsClosed S) (hv : Convex ℝ S) :
    IsClosed (toWeakSpace ℝ H '' S) := by
  rw [← closure_eq_iff_isClosed, ← hv.toWeakSpace_closure ℝ, hc.closure_eq]

private theorem weakCompact {W : Set H} (hc : IsClosed W) (hv : Convex ℝ W)
    (hb : ∀ w ∈ W, ‖w‖ ≤ 1) : IsCompact (toWeakSpace ℝ H '' W) := by
  have h := weakClosed hc hv
  rw [← h.closure_eq]
  apply isCompact_closure_of_isBounded ℝ H
  · rw [Set.preimage_image_eq _ (toWeakSpace ℝ H).injective]
    exact (show Bornology.IsBounded (Metric.closedBall (0 : H) 1) from Metric.isBounded_closedBall).subset fun w hw => by
      simpa using hb w hw
  · intro F _
    let f : StrongDual ℝ (StrongDual ℝ H) := StrongDual.toWeakDual.symm F
    let T : H →L[ℝ] StrongDual ℝ H := (toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨toWeakSpace ℝ H ((toDual ℝ H).symm (f.comp T)), ?_⟩
    apply StrongDual.toWeakDual.symm.injective
    apply ContinuousLinearMap.ext
    intro l
    obtain ⟨x, rfl⟩ := (toDual ℝ H).surjective l
    change inner ℝ x ((toDual ℝ H).symm (f.comp T)) = (f.comp T) x
    rw [real_inner_comm, toDual_symm_apply]

theorem OMA.solution : type_of% @OMA.S_mo_347894_c2.main := by
  intro E H _ _ _ _ base p _ _ W hW hc hv _ hb κ _ _
  intro μ htests levels
  let : Nonempty (tests μ) := htests.to_subtype
  let A := toWeakSpace ℝ H '' W
  let : CompactSpace A := isCompact_iff_compactSpace.mp (weakCompact hc hv hb)
  let back : A → W := fun z => ⟨(toWeakSpace ℝ H).symm z.val, by
    obtain ⟨w, hw, he⟩ := z.property
    rw [← he, LinearEquiv.symm_apply_apply]
    exact hw⟩
  let q : tests μ → A → ℝ := fun g z => energy μ (κ (back z)) g.val / ‖g.val‖ ^ 2
  have usc (g : tests μ) : UpperSemicontinuous (q g) := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro t
    have hp : 0 < ‖g.val‖ ^ 2 := pow_pos (norm_pos_iff.mpr g.property.1) _
    let S := {w : W | t * ‖g.val‖ ^ 2 ≤ energy μ (κ w) g.val}
    have hs := levels g (t * ‖g.val‖ ^ 2)
    have he : q g ⁻¹' Set.Ici t =
        (Subtype.val : A → WeakSpace ℝ H) ⁻¹' (toWeakSpace ℝ H '' (Subtype.val '' S)) := by
      ext z
      change t ≤ energy μ (κ (back z)) g.val / ‖g.val‖ ^ 2 ↔ _
      rw [le_div_iff₀ hp]
      constructor
      · intro hz
        exact ⟨(back z).val, ⟨back z, hz, rfl⟩, (toWeakSpace ℝ H).apply_symm_apply z.val⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, he⟩
        have hwz : back z = w := Subtype.ext (by
          change (toWeakSpace ℝ H).symm z.val = w.val
          rw [← he, LinearEquiv.symm_apply_apply])
        rw [hwz]
        exact hw
    rw [he]
    exact (weakClosed hs.1 hs.2).preimage continuous_subtype_val
  have bdd (z : A) : BddBelow (Set.range fun g => q g z) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact div_nonneg (integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _) (sq_nonneg _)
  have ha : (Set.univ : Set A).Nonempty := by
    obtain ⟨w, hw⟩ := hW
    exact ⟨⟨_, w, hw, rfl⟩, Set.mem_univ _⟩
  obtain ⟨z, _, hz⟩ := UpperSemicontinuousOn.exists_isMaxOn ha isCompact_univ
    ((upperSemicontinuous_ciInf bdd usc).upperSemicontinuousOn Set.univ)
  refine ⟨back z, fun w => ?_⟩
  let y : A := ⟨_, w.val, w.property, rfl⟩
  have hy : back y = w := Subtype.ext ((toWeakSpace ℝ H).symm_apply_apply w.val)
  have h : (⨅ g, q g y) ≤ (⨅ g, q g z) := hz (Set.mem_univ y)
  dsimp only [q] at h
  rwa [hy] at h

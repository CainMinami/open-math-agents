import OMAStatements.S_mo_352366_c2

section
open OMA.S_mo_352366_c2

private theorem gradPart :
    arcs (-1/2) (1/2) ∈ Submodule.span ℝ (Set.range (incidence src tgt)) := by
  rw [show arcs (-1/2) (1/2) = (-1/2 : ℝ) • incidence src tgt 0 by
    ext i; fin_cases i <;> norm_num [arcs, incidence, src, tgt]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private theorem cyclePart :
    arcs (3/2) (3/2) ∈ Submodule.span ℝ (Set.range lens) := by
  rw [show arcs (3/2) (3/2) = (3/2 : ℝ) • lens () by
    ext i; fin_cases i <;> norm_num [arcs, lens]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_mo_352366_c2.main := by
  refine ⟨fun s t b hb w => ?_, ?_, ?_, ?_,
    ⟨?_, cyclePart, gradPart, ?_, ?_, ?_, ?_⟩,
    ⟨?_, Submodule.zero_mem _, gradPart, ?_, ?_, ?_, ?_⟩⟩
  · let B := Submodule.span ℝ (Set.range b)
    let D := Submodule.span ℝ (Set.range (incidence s t))
    have bd : B ⟂ D := Submodule.isOrtho_span.2 (by
      rintro _ ⟨f, rfl⟩ _ ⟨v, rfl⟩
      exact inner_eq_zero_symm.1 (congrFun (hb f) v))
    obtain ⟨x, hx, r, hr, hw⟩ := Submodule.exists_add_mem_mem_orthogonal (K := B) w
    obtain ⟨y, hy, z, hz, he⟩ := Submodule.exists_add_mem_mem_orthogonal (K := D) r
    have hz' := (Bᗮ.add_mem_iff_right (bd.ge hy)).1 (he ▸ hr)
    have h0 {I : Type} (a : I → type_of% w) (u) (hu : u ∈ (Submodule.span ℝ (Set.range a))ᗮ) :
        (fun i => inner ℝ (a i) u) = 0 :=
      funext fun i => hu _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨x, y, z, by rw [hw, he, add_assoc], hx, hy, h0 _ _ (bd.le hx),
      h0 _ _ (bd.ge hy), h0 _ _ hz, h0 _ _ hz'⟩
  all_goals norm_num [PiLp.ext_iff, funext_iff, Fin.forall_fin_two, divergence, curl,
    incidence, src, tgt, lens, arcs, PiLp.inner_apply, Fin.sum_univ_two]
end

import OMAStatements.S_mo_390844

-- Source: https://mathoverflow.net/questions/390844
-- Credit: @marcusbuffett, original proof (#72281). This is a shorter proof by a different argument:
-- a nonzero maximal minor replaces Hall's marriage theorem.
--  * If D ⊙ E has rank p, then p of its rows form an invertible p x p matrix. Its determinant is
--    nonzero, so some term of the Leibniz expansion is nonzero, and that term is a transversal.
--  * Conversely, let D have standard basis rows along the transversal f. The rows f of D and of
--    D ⊙ E form invertible diagonal matrices, so both ranks are p.

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_390844.main := by
  intro d p E
  constructor
  · rintro ⟨D, _, h⟩
    have := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (D ⊙ E).row)
    rw [← rank_eq_finrank_span_row, h] at this
    obtain ⟨g, hg, -, hl⟩ := this
    choose f hf using hg
    have hd := ((isUnit_iff_isUnit_det (of g)).1 (linearIndependent_rows_iff_isUnit.1 hl)).ne_zero
    rw [det_apply] at hd
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    refine ⟨f ∘ s, fun i j h => s.injective (hl.injective ?_), fun j h => ?_⟩
    · simp_all [← hf]
    · exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_smul hs) j (Finset.mem_univ j) (by simp_all [← hf])
  · rintro ⟨f, hf, hE⟩
    have key (M : Matrix (Fin d) (Fin p) ℂ) (h : ∀ i j, M (f i) j = 0 ↔ i ≠ j) : M.rank = p := by
      have hM : M.submatrix f id = diagonal fun j => M (f j) j := by
        ext i j
        by_cases i = j <;> simp_all
      exact M.rank_le_width.antisymm (by simpa [hM, rank_diagonal, h] using M.rank_submatrix_le f id)
    exact ⟨submatrix 1 id f, key _ (by simp [one_apply, hf.eq_iff]),
      key _ (by simp [one_apply, hf.eq_iff]; grind)⟩

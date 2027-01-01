import OMAStatements.S_mo_352366_c2

open OMA.S_mo_352366_c2
open scoped InnerProductSpace

private theorem perpendicular {I E : Type} [Fintype E] (a : I → Flow E) (x : Flow E)
    (h : ∀ i, inner ℝ (a i) x = 0) :
    x ∈ (Submodule.span ℝ (Set.range a))ᗮ := by
  have hle : Submodule.span ℝ (Set.range a) ≤ (ℝ ∙ x)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h i)
  apply Submodule.orthogonal_le hle
  rw [Submodule.orthogonal_orthogonal]
  exact Submodule.mem_span_singleton_self x

private theorem splitFlow {V E F : Type} [Fintype E] [DecidableEq V]
    (s t : E → V) (b : F → Flow E) (hb : ∀ f, divergence s t (b f) = 0)
    (w : Flow E) : ∃ x y z, Decomposition s t b w x y z := by
  let B := Submodule.span ℝ (Set.range b)
  let D := Submodule.span ℝ (Set.range (incidence s t))
  have bd : B ≤ Dᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    exact perpendicular (incidence s t) (b f) (congrFun (hb f))
  have db : D ≤ Bᗮ := by
    have h := Submodule.orthogonal_le bd
    rwa [Submodule.orthogonal_orthogonal] at h
  obtain ⟨x, hx, r, hr, hw⟩ := Submodule.exists_add_mem_mem_orthogonal (K := B) w
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.exists_add_mem_mem_orthogonal (K := D) r
  have hz' : z ∈ Bᗮ := by
    rw [he] at hr
    simpa using Bᗮ.sub_mem hr (db hy)
  have div0 (u : Flow E) (hu : u ∈ Dᗮ) : divergence s t u = 0 := by
    funext v
    exact (D.mem_orthogonal u).mp hu _ (Submodule.subset_span (Set.mem_range_self v))
  have curl0 (u : Flow E) (hu : u ∈ Bᗮ) : curl b u = 0 := by
    funext f
    exact (B.mem_orthogonal u).mp hu _ (Submodule.subset_span (Set.mem_range_self f))
  exact ⟨x, y, z, by rw [hw, he, add_assoc], hx, hy, div0 x (bd hx),
    curl0 y (db hy), div0 z hz, curl0 z hz'⟩

private theorem gradPart :
    arcs (-1/2) (1/2) ∈ Submodule.span ℝ (Set.range (incidence src tgt)) := by
  have h : arcs (-1/2) (1/2) = (-1/2 : ℝ) • incidence src tgt 0 := by
    ext i
    fin_cases i <;> norm_num [arcs, incidence, src, tgt]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

private theorem cyclePart :
    arcs (3/2) (3/2) ∈ Submodule.span ℝ (Set.range lens) := by
  have h : arcs (3/2) (3/2) = (3/2 : ℝ) • lens () := by
    ext i
    fin_cases i <;> norm_num [arcs, lens]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

theorem OMA.solution : type_of% @OMA.S_mo_352366_c2.main := by
  refine ⟨fun s t b hb w => splitFlow s t b hb w, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    funext i
    fin_cases i <;> norm_num [divergence, incidence, src, tgt, lens, arcs,
      PiLp.inner_apply, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num [divergence, incidence, src, tgt, arcs,
      PiLp.inner_apply, Fin.sum_univ_two]
  · norm_num [curl, lens, arcs, PiLp.inner_apply, Fin.sum_univ_two]
  · refine ⟨?_, cyclePart, gradPart, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> norm_num [arcs]
    · funext i
      fin_cases i <;> norm_num [divergence, incidence, src, tgt, arcs,
        PiLp.inner_apply, Fin.sum_univ_two]
    · funext f
      norm_num [curl, lens, arcs, PiLp.inner_apply, Fin.sum_univ_two]
    · funext v
      simp [divergence]
    · funext f
      simp [curl]
  · refine ⟨?_, Submodule.zero_mem _, gradPart, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> norm_num [arcs]
    · funext v
      simp [divergence]
    · funext f
      cases f
    · funext i
      fin_cases i <;> norm_num [divergence, incidence, src, tgt, arcs,
        PiLp.inner_apply, Fin.sum_univ_two]
    · funext f
      cases f

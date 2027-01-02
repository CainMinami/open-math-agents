import OMAStatements.S_mo_418902_c2
open OMA.S_mo_418902_c2 Set

theorem OMA.solution : type_of% @OMA.S_mo_418902_c2.main := by
  intro G H _ _ _ _ _ _ _ hinf ρ hc x hx W
  have mem (g : G) : ρ g x ∈ W := Submodule.subset_span ⟨g, rfl⟩
  have xm : x ∈ W := by have h := mem 1; rw [map_one] at h; exact h
  have inv : invariant ρ W := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      have h := mem (g * k); rw [map_mul] at h; exact h
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact W.add_mem ha hb
    | smul a b _ hb => rw [map_smul]; exact W.smul_mem a hb
  refine ⟨inv, ?_, ?_, ?_⟩
  · intro h
    exact hx (by simpa [h] using xm)
  · intro h
    let F (n : ℕ) (p : Fin n → ℂ × G) := ∑ i, (p i).1 • ρ (p i).2 x
    have cont (n : ℕ) : Continuous (F n) := by
      unfold F
      exact continuous_finsetSum _ fun i _ =>
        (continuous_apply i).fst.smul ((hc x).comp (continuous_apply i).snd)
    have cover : (⋃ n, range (F n)) = univ := by
      apply eq_univ_of_forall
      intro y
      have hy : y ∈ W := h.symm ▸ Submodule.mem_top
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
      let e := Fintype.equivFin c.support
      refine mem_iUnion.mpr ⟨Fintype.card c.support, fun i => (c (e.symm i), (e.symm i).val), ?_⟩
      unfold F Finsupp.sum
      rw [← Finset.sum_attach c.support]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    obtain ⟨K, hK, hu⟩ := isSigmaCompact_iUnion (fun n => range (F n))
      (fun n => isSigmaCompact_range (cont n))
    obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed
      (fun n => (hK n).isClosed) (hu.trans cover)
    obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    exact hinf (FiniteDimensional.of_isCompact_closedBall ℂ hr
      ((hK n).of_isClosed_subset Metric.isClosed_closedBall hs))
  · intro hirr
    have hi : invariant ρ W.topologicalClosure := by
      intro g y hy
      exact closure_minimal (s := (W : Set H))
        (t := (ρ g) ⁻¹' closure (W : Set H))
        (fun a ha => subset_closure (inv g a ha))
        (isClosed_closure.preimage (ρ g).continuous) hy
    rcases hirr _ W.isClosed_topologicalClosure hi with hb | ht
    · have hxm := W.le_topologicalClosure xm
      exact (hx (by simpa [hb] using hxm)).elim
    · intro y
      change y ∈ W.topologicalClosure
      rw [ht]
      exact Submodule.mem_top

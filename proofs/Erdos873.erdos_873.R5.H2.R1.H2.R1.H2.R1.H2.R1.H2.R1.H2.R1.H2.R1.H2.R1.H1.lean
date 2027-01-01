import OMAReductions.R_Erdos873_erdos_873_R5_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

open OAI.NumberTheory.Transcendence.Tensor.Diagonal
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R5_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos873_erdos_873_R5_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 OAI.ABC._milestoneProp_9
  intro s a V G terminal hp hfin
  classical
  -- Index one horizontal sum per panel and cable.
  let e : (s.pid × Fin s.L) ≃ Fin (s.N * s.L) :=
    Fintype.equivFinOfCardEq (by
      change Fintype.card ((Fin s.L → Bool) × Fin s.L) = 2 ^ s.L * s.L
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
  let D (q : s.pid × Fin s.L) (j : Fin s.n) : Dart (Sigma V) :=
    embedDart q.1 (s.cableStub hp q.1 (q.2, j))
  let test : (Dart (Sigma V) → ℚ) →ₗ[ℚ] (Fin (s.N * s.L) → ℚ) :=
    { toFun := fun x k => ∑ j, x (D (e.symm k) j)
      map_add' := by
        intro x y
        funext k
        simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext k
        exact (Finset.smul_sum (r := c) (s := Finset.univ)
          (f := fun j => x (D (e.symm k) j))).symm }
  refine ⟨test, ?_⟩
  intro u hu ht
  have horizontal (p : s.pid) (i : Fin s.L) : ∑ j, (u (D (p, i) j)).1 = 0 := by
    have h := congrFun ht (e (p, i))
    change (∑ j, (u (D (e.symm (e (p, i))) j)).1) = 0 at h
    rw [e.symm_apply_apply] at h
    exact h

  let f (p : s.pid) (t : Fin (a + s.L * s.n)) :=
    u (embedDart p ((hp p).root t, 0))
  let b (p : s.pid) (i : Fin s.L) := area (List.ofFn fun j => u (D (p, i) j))
  have panelArea (p : s.pid) : totalArea (u ∘ embedDart p) = ∑ i, b p i := by
    -- Restrict the flow to this panel, leaving all its roots on the boundary.
    have hflow : (G p).Flow (List.ofFn fun t => ((hp p).root t, 0))
        (u ∘ embedDart p) := by
      constructor
      · intro v
        exact hu.sum ⟨p, v⟩
      · intro d hd
        have hother : d ∉ Set.range (s.cableStub hp p) := by
          rintro ⟨⟨i, j⟩, rfl⟩
          exact hd (List.mem_ofFn.mpr ⟨s.cableTerm a i j, rfl⟩)
        have h := hu.neg (embedDart p d) List.not_mem_nil
        rw [s.joinCables_flip_other hp p d hother] at h
        exact h
    rw [(hp p).disk _ hflow, List.map_ofFn]
    change area (List.ofFn (f p)) = ∑ i, b p i
    refine Scale.blocks (a := a) (m := s.L) (n := s.n) (f p) ?_ ?_
    · intro t ht'
      -- The roots before the cable blocks are fixed by the joined flip.
      have hother : ((hp p).root t, 0) ∉ Set.range (s.cableStub hp p) := by
        apply (s.not_mem_cableStub_iff hp p _).mpr
        intro _ t' hroot
        have he : t = t' := Option.some.inj (((hp p).terminal_root t).symm.trans hroot)
        rw [← he]
        exact ht'
      apply hu.zero (embedDart p ((hp p).root t, 0)) List.not_mem_nil
      rw [s.joinCables_flip_other hp p _ hother, (hp p).flip_root t]
    · exact horizontal p

  rw [totalArea_sigma u]
  calc
    _ = ∑ p, ∑ i, b p i := Finset.sum_congr rfl fun p _ => panelArea p
    _ = ∑ i, ∑ p, b p i := Finset.sum_comm
    _ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      -- The other end of a cable reverses the darts and negates the flow.
      have opposite (p : s.pid) : b (s.neighbor p i) i = -b p i := by
        refine Scale.area_rev_neg (fun j => u (D (p, i) j))
          (fun j => u (D (s.neighbor p i, i) j)) ?_
        intro j
        have h := hu.neg (embedDart p (s.cableStub hp p (i, j))) List.not_mem_nil
        rw [s.joinCables_flip_stub hp p i j] at h
        exact h
      let E : Equiv.Perm s.pid :=
        ⟨fun p => s.neighbor p i, fun p => s.neighbor p i,
          fun p => s.neighbor_neighbor p i, fun p => s.neighbor_neighbor p i⟩
      have h : (∑ p, b (s.neighbor p i) i) = ∑ p, b p i :=
        Equiv.sum_comp E (fun p => b p i)
      simp only [opposite, Finset.sum_neg_distrib] at h
      exact neg_eq_self.mp h

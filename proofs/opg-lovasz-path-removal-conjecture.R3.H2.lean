import OMAReductions.R_opg_lovasz_path_removal_conjecture_R3

-- Step opg-lovasz-path-removal-conjecture.R3.H2
-- Reduction by @Qwert-ly. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Shortcut lemma: if q joins p.getVert i to p.getVert j and avoids C, then
-- take i ++ q ++ drop j is a walk from x to y avoiding C, so minimality gives j ≤ i + |q|.
-- A one-edge q shows every chord joins consecutive vertices (so p is induced) and that
-- x sees only p.getVert 1. For v outside C, a two-edge q through v shows every neighbour
-- of v on p lies within two steps of the first one, so there are at most 3. The bypass
-- of p is no longer than p, so p equals its bypass and is a path.

open OMA.S_opg_lovasz_path_removal_conjecture

theorem OMA.solution : OMA.R_opg_lovasz_path_removal_conjecture_R3.H2 := by
  intro V _ G x y C p hC hmin
  classical
  have hC' : ∀ c ∈ C, c ∉ p.support := fun c hc => hC hc
  -- Shortcut lemma.
  have key : ∀ (i j : ℕ), j ≤ p.length → ∀ q : G.Walk (p.getVert i) (p.getVert j),
      (∀ c ∈ C, c ∉ q.support) → j ≤ i + q.length := by
    intro i j hj q hq
    have hw : C ⊆ {v | v ∉ ((p.take i).append (q.append (p.drop j))).support} := by
      intro c hc hcw
      rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.mem_support_append_iff] at hcw
      rcases hcw with h | h | h
      · rw [SimpleGraph.Walk.support_take] at h
        exact hC' c hc (List.take_subset _ _ h)
      · exact hq c hc h
      · rw [SimpleGraph.Walk.drop_support_eq_support_drop_min] at h
        exact hC' c hc (List.drop_subset _ _ h)
    have hl := hmin _ hw
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at hl
    have h1 : i ⊓ p.length ≤ i := inf_le_left
    omega
  -- A walk on two vertices of p avoids C.
  have two : ∀ (i j : ℕ) (h : G.Adj (p.getVert i) (p.getVert j)),
      ∀ c ∈ C, c ∉ (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil).support := by
    intro i j h c hc hcs
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons] at hcs
    rcases hcs with rfl | rfl | hcs
    · exact hC' _ hc (SimpleGraph.Walk.getVert_mem_support _ _)
    · exact hC' _ hc (SimpleGraph.Walk.getVert_mem_support _ _)
    · simp at hcs
  -- p is a path.
  have hpath : p.IsPath := by
    have hb : C ⊆ {v | v ∉ p.bypass.support} := fun c hc h =>
      hC' c hc (SimpleGraph.Walk.support_bypass_subset_support p h)
    have e := SimpleGraph.Walk.bypass_eq_self_of_length_le_length_bypass p (hmin _ hb)
    rw [← e]
    exact SimpleGraph.Walk.bypass_isPath p
  -- p is induced.
  have hind : ∀ u ∈ p.support, ∀ v ∈ p.support, G.Adj u v → s(u, v) ∈ p.edges := by
    intro u hu v hv huv
    obtain ⟨i, rfl, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
    obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
    have e1 := key i j hj _ (two i j huv)
    have e2 := key j i hi _ (two j i huv.symm)
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at e1 e2
    have hne : i ≠ j := fun h => huv.ne (h ▸ rfl)
    rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain rfl : j = i + 1 := by omega
      exact ⟨i, by omega, rfl⟩
    · obtain rfl : i = j + 1 := by omega
      exact ⟨j, by omega, Sym2.eq_swap⟩
  refine ⟨⟨hpath, hind⟩, ?_, ?_⟩
  · -- x sees only p.getVert 1 on p.
    have hx : (G.neighborSet x ∩ {w | w ∈ p.support}) ⊆ {p.getVert 1} := by
      rintro w ⟨hw1, hw2⟩
      obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw2
      have hadj : G.Adj (p.getVert 0) (p.getVert j) := by
        rw [SimpleGraph.Walk.getVert_zero]
        exact (G.mem_neighborSet _ _).mp hw1
      have e1 := key 0 j hj _ (two 0 j hadj)
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at e1
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact hadj.ne rfl
      obtain rfl : j = 1 := by omega
      rfl
    exact (Set.ncard_le_ncard hx (Set.finite_singleton _)).trans (Set.ncard_singleton _).le
  · -- Every vertex outside C sees at most three vertices of p.
    intro v hvC
    by_cases hne : ∃ i, i ≤ p.length ∧ G.Adj v (p.getVert i)
    · obtain ⟨a, ⟨ha, hva⟩, hamin⟩ : ∃ a, (a ≤ p.length ∧ G.Adj v (p.getVert a)) ∧
          ∀ j, j ≤ p.length → G.Adj v (p.getVert j) → a ≤ j :=
        ⟨Nat.find hne, Nat.find_spec hne, fun j hj h => Nat.find_min' hne ⟨hj, h⟩⟩
      have hsub : (G.neighborSet v ∩ {w | w ∈ p.support}) ⊆
          ((Finset.Icc a (a + 2)).image p.getVert : Set V) := by
        rintro w ⟨hw1, hw2⟩
        obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw2
        have hadj : G.Adj v (p.getVert j) := (G.mem_neighborSet _ _).mp hw1
        have haj : a ≤ j := hamin j hj hadj
        have e1 := key a j hj (SimpleGraph.Walk.cons hva.symm
            (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)) (by
          intro c hc hcs
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons] at hcs
          rcases hcs with rfl | rfl | rfl | hcs
          · exact hC' _ hc (SimpleGraph.Walk.getVert_mem_support _ _)
          · exact hvC hc
          · exact hC' _ hc (SimpleGraph.Walk.getVert_mem_support _ _)
          · simp at hcs)
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at e1
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
        exact ⟨j, ⟨haj, by omega⟩, rfl⟩
      calc (G.neighborSet v ∩ {w | w ∈ p.support}).ncard
          ≤ (((Finset.Icc a (a + 2)).image p.getVert : Finset V) : Set V).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = ((Finset.Icc a (a + 2)).image p.getVert).card := Set.ncard_coe_finset _
        _ ≤ (Finset.Icc a (a + 2)).card := Finset.card_image_le
        _ = 3 := by rw [Nat.card_Icc]; omega
    · have hempty : G.neighborSet v ∩ {w | w ∈ p.support} = ∅ := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hw1 hw2
        obtain ⟨j, rfl, hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw2
        exact hne ⟨j, hj, (G.mem_neighborSet _ _).mp hw1⟩
      rw [hempty, Set.ncard_empty]
      omega

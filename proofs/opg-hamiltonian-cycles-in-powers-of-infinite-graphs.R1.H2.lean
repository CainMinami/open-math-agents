import OMAReductions.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1

-- Credit: @longvvy

open SimpleGraph in
private theorem path (V : Type) [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (u : V) :
    ∃ L : List V, L.Nodup ∧ (∀ x, x ∈ L) ∧ L.head? = some u ∧
      (∀ w ∈ L.getLast?, ∃ p : T.Walk w u, p.length ≤ 1) ∧
      L.IsChain fun a b => ∃ p : T.Walk a b, p.length ≤ 3 := by
  cases subsingleton_or_nontrivial V
  · refine ⟨[u], List.nodup_singleton u, fun x => by simp [Subsingleton.elim x u], rfl, ?_, .singleton _⟩
    rintro w ⟨⟩
    exact ⟨.nil, Nat.zero_le _⟩
  obtain ⟨v, huv⟩ := hT.connected.preconnected.exists_adj_of_nontrivial u
  let T' := T.deleteEdges {s(u, v)}
  have hnot : ¬T'.Reachable u v := isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic huv
  have build (r r' : V) (hr : ¬T'.Reachable r r') : ∃ L : List V, L.Nodup ∧
      (∀ x, x ∈ L ↔ T'.Reachable x r) ∧ L.head? = some r ∧
      (∀ w ∈ L.getLast?, ∃ p : T.Walk w r, p.length ≤ 1) ∧
      L.IsChain fun a b => ∃ p : T.Walk a b, p.length ≤ 3 := by
    let C := T'.connectedComponentMk r
    have : Nat.card C.supp < Nat.card V :=
      Finite.card_subtype_lt (x := r') fun h => hr (ConnectedComponent.exact h).symm
    obtain ⟨L, hnd, hmem, hh, hl, hc⟩ := path _ (T.induce C.supp)
      ⟨C.connected_toSimpleGraph.mono (comap_monotone _ (deleteEdges_le _)), hT.isAcyclic.induce _⟩
      ⟨r, rfl⟩
    have f k (a b : C.supp) : (∃ p : (T.induce C.supp).Walk a b, p.length ≤ k) →
        ∃ p : T.Walk a b, p.length ≤ k :=
      fun ⟨p, hp⟩ => ⟨p.map (Embedding.induce _).toHom, (p.length_map _).trans_le hp⟩
    refine ⟨L.map Subtype.val, hnd.map Subtype.val_injective, fun x => ?_, by rw [List.head?_map, hh]; rfl, ?_,
      (List.isChain_map _).2 (hc.imp (f 3))⟩
    · simp [hmem]
      exact ConnectedComponent.eq
    · rw [List.getLast?_map]
      intro w hw
      obtain ⟨a, ha, rfl⟩ := Option.mem_map.1 hw
      exact f 1 _ _ (hl a ha)
  obtain ⟨L1, n1, m1, h1, e1, c1⟩ := build u v hnot
  obtain ⟨L2, n2, m2, h2, e2, c2⟩ := build v u fun h => hnot h.symm
  have hsplit w : T'.Reachable w u ∨ T'.Reachable w v := by
    induction (reachable_iff_reflTransGen ..).1 (hT.connected u w) with
    | refl => exact .inl .rfl
    | @tail b c _ h ih =>
      by_cases e : s(b, c) = s(u, v)
      · rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨-, rfl⟩
        exacts [.inr .rfl, .inl .rfl]
      · have h' := (deleteEdges_adj.2 ⟨h, e⟩ : T'.Adj b c).reachable.symm
        exact ih.imp h'.trans h'.trans
  refine ⟨L1 ++ L2.reverse, n1.append (List.nodup_reverse.2 n2) fun x hx hy =>
      hnot (((m1 x).1 hx).symm.trans ((m2 x).1 (List.mem_reverse.1 hy))),
    fun x => by simpa [m1, m2] using hsplit x, by simp [h1], fun w hw => ?_,
    c1.append (List.isChain_reverse.2 (c2.imp fun a b ⟨p, hp⟩ => ⟨p.reverse, by simpa⟩))
      fun a ha b hb => ?_⟩
  · simp [h2] at hw
    subst hw
    exact ⟨.cons huv.symm .nil, le_rfl⟩
  · obtain ⟨p, hp⟩ := e1 a ha
    obtain ⟨q, hq⟩ := e2 b (by simpa using hb)
    exact ⟨p.append (.cons huv q.reverse), by simp; omega⟩
termination_by Nat.card V

theorem OMA.solution : OMA.R_opg_hamiltonian_cycles_in_powers_of_infinite_graphs_R1.H2 := by
  intro V _ _ G h3 hG
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨L, hnd, hmem, hh, hl, hc⟩ := path V T hT u
  obtain _ | ⟨a, t⟩ := L
  · cases hh
  cases hh
  let e : Fin (t.length + 1) ≃ V := hnd.getEquivOfForallMemList _ hmem
  have := Fintype.card_congr e
  have key (i : Fin (t.length + 1)) : ∃ p : T.Walk (e i) (e (i + 1)), p.length ≤ 3 := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.last_add_one]
      obtain ⟨p, hp⟩ := hl (e (Fin.last _)) (by simp [List.getLast?_eq_getElem?]; rfl)
      exact ⟨p, hp.trans (by omega)⟩
    | cast i =>
      rw [Fin.coeSucc_eq_succ]
      exact hc.getElem i (by simp)
  simp at this
  refine ⟨t.length + 1, by omega, e, fun (i : Fin (t.length + 1)) => ?_⟩
  obtain ⟨p, hp⟩ := key i
  exact ⟨e.injective.ne (show i ≠ i + 1 by simp [-List.length_eq_zero_iff]; omega), Or.inl
    ((SimpleGraph.edist_anti hTG).trans ((SimpleGraph.edist_le p).trans (Nat.cast_le.2 hp)))⟩

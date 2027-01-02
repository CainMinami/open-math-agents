import OMAStatements.S_mo_298147_c2

open OMA.S_mo_298147_c2

private def walks {n : ℕ} (E : Finset (Edge n)) (i : Fin n) :=
  Finset.univ.filter fun p : Edge n => steps i p ⊆ E

private theorem countWalks {n : ℕ} (E : Finset (Edge n)) (i : Fin n) :
    ((adj E)^3).diag i = (walks E i).card := by
  rw [Matrix.diag_apply, pow_succ', pow_two, Matrix.mul_apply]
  unfold walks
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [steps, Finset.insert_subset_iff, adj, mul_ite]
  split_ifs <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_298147_c2.main := by
  intro n b A
  constructor
  · rintro ⟨ha, hb⟩
    let E : Finset (Edge n) := Finset.univ.filter fun p => A p.1 p.2 = 1
    have he : A = adj E := by
      ext i j
      rcases ha i j with h | h <;> simp [adj, E, h]
    rw [he] at hb
    refine ⟨walks E, fun i => (countWalks E i).symm.trans (congrFun hb i),
      Finset.univ \ E, ?_, E, Finset.mem_Icc.mpr ⟨?_, ?_⟩, he⟩
    · intro i p hp
      simp only [walks, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨e, hs, hn⟩ := Finset.not_subset.mp hp
      exact ⟨e, hs, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩
    · intro e h
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      obtain ⟨p, hp, hs⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp hp).2 hs
    · intro e h
      simp [h]
  · rintro ⟨T, ht, D, hd, E, hE, rfl⟩
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hE
    constructor
    · intro i j
      unfold adj
      split <;> simp
    · funext i
      have hw : walks E i = T i := by
        ext p
        simp only [walks, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hs
          by_contra hp
          obtain ⟨e, he, hd'⟩ := hd i p hp
          exact (Finset.mem_sdiff.mp (hu (hs he))).2 hd'
        · intro hp e he
          exact hl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨p, hp, he⟩⟩)
      rw [countWalks, hw, ht]

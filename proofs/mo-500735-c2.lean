import OMAStatements.S_mo_500735_c2

open OMA.S_mo_500735_c2

theorem OMA.solution : type_of% @OMA.S_mo_500735_c2.main := by
  classical
  intro G _ _
  constructor
  · intro x hx
    let H := Subgroup.zpowers x
    let t := Finset.univ.filter (fun y : H => orderOf y = orderOf x)
    let e : H ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
    have hH : Fintype.card H = orderOf x := Fintype.card_zpowers
    have hc : (t.map e).card = Nat.totient (orderOf x) := by
      rw [Finset.card_map]
      exact IsCyclic.card_orderOf_eq_totient (α := H) (show orderOf x ∣ Fintype.card H by
        rw [hH])
    have hs : Chowla (t.map e) := by
      constructor
      · rw [← Finset.card_pos, hc]
        exact Nat.totient_pos.mpr (by omega)
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
        change (t.map e).card < orderOf (y : G)
        rw [hc, Subgroup.orderOf_coe, (Finset.mem_filter.mp hy).2]
        exact Nat.totient_lt _ hx
    unfold chowlaSize
    apply le_trans _ (Finset.le_sup (f := fun s : Finset G => if Chowla s then s.card else 0)
      (Finset.mem_univ (t.map e)))
    simp [hs, hc]
  · intro H d hd
    unfold chowlaSize
    apply Finset.sup_le
    intro s _
    split
    next hs =>
      by_cases h : ∃ x ∈ s, x ∈ H
      · obtain ⟨x, hx, hH⟩ := h
        have hlt := (hs.2 x hx).trans_le (hd x hH)
        omega
      · let e : H ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
        let t := Finset.univ.map e
        have ht : t.card = Nat.card H := by
          simp [t, Nat.card_eq_fintype_card]
        have hdis : Disjoint s t := by
          apply Finset.disjoint_left.mpr
          intro x hx hxt
          obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hxt
          exact h ⟨_, hx, y.property⟩
        have hb := Finset.card_le_univ (s ∪ t)
        rw [Finset.card_union_of_disjoint hdis, ht] at hb
        omega
    next => exact Nat.zero_le _

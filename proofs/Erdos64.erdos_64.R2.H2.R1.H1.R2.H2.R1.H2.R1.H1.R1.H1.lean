import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-
Proof of Erdos64.erdos_64.R2.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H1:
Eliminates |W| ∈ {23, 24} for 4-regular {C_4, C_5}-free graphs containing a triangle {a, b, c}
with a non-triangle edge c u.
Credits: sibling proofs/Erdos64.erdos_64.R2.H2.R1.H1.R2.H2.R1.H2.R1.H2.lean by @ErwinTxp
(TriangleGrowth RangePath/noFour/closeInterval framework; here turn fails at non-triangle
edge c u, so we expand the 2-ball around {a, b, c} and force an explicit C_8).
-/

open SimpleGraph Finset

private lemma no_c5_of_five {W : Type} {H : SimpleGraph W}
    (h5 : ¬ cycleGraph 5 ⊑ H) {v0 v1 v2 v3 v4 : W}
    (e01 : H.Adj v0 v1) (e12 : H.Adj v1 v2) (e23 : H.Adj v2 v3)
    (e34 : H.Adj v3 v4) (e40 : H.Adj v4 v0)
    (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h24 : v2 ≠ v4) :
    False := by
  have h01 := H.ne_of_adj e01
  have h12 := H.ne_of_adj e12
  have h23 := H.ne_of_adj e23
  have h34 := H.ne_of_adj e34
  have h40 := H.ne_of_adj e40
  apply h5
  refine ⟨⟨⟨![v0, v1, v2, v3, v4], ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (dsimp; first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e34 | exact e34.symm | exact e40 | exact e40.symm)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals first
      | exact False.elim (h01 hij) | exact False.elim (h01 hij.symm)
      | exact False.elim (h02 hij) | exact False.elim (h02 hij.symm)
      | exact False.elim (h03 hij) | exact False.elim (h03 hij.symm)
      | exact False.elim (h40 hij) | exact False.elim (h40 hij.symm)
      | exact False.elim (h12 hij) | exact False.elim (h12 hij.symm)
      | exact False.elim (h13 hij) | exact False.elim (h13 hij.symm)
      | exact False.elim (h14 hij) | exact False.elim (h14 hij.symm)
      | exact False.elim (h23 hij) | exact False.elim (h23 hij.symm)
      | exact False.elim (h24 hij) | exact False.elim (h24 hij.symm)
      | exact False.elim (h34 hij) | exact False.elim (h34 hij.symm)

private lemma c8_of_eight {W : Type} {H : SimpleGraph W}
    {v0 v1 v2 v3 v4 v5 v6 v7 : W}
    (e01 : H.Adj v0 v1) (e12 : H.Adj v1 v2) (e23 : H.Adj v2 v3) (e34 : H.Adj v3 v4)
    (e45 : H.Adj v4 v5) (e56 : H.Adj v5 v6) (e67 : H.Adj v6 v7) (e70 : H.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List W).Nodup) :
    cycleGraph 8 ⊑ H := by
  have hinj : Function.Injective ![v0, v1, v2, v3, v4, v5, v6, v7] := by
    intro i j hij
    have hget : ∀ k : Fin 8, (![v0, v1, v2, v3, v4, v5, v6, v7] k) =
        ([v0, v1, v2, v3, v4, v5, v6, v7] : List W)[k.val]'(by simp) := by
      intro k; fin_cases k <;> rfl
    rw [hget i, hget j] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  refine ⟨⟨⟨![v0, v1, v2, v3, v4, v5, v6, v7], ?_⟩, hinj⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd hij (by decide)
      | (dsimp; first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e34 | exact e34.symm | exact e45 | exact e45.symm | exact e56 | exact e56.symm | exact e67 | exact e67.symm | exact e70 | exact e70.symm)

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro W H _ _ _ hdeg hsq htri h5 _ h24
  obtain ⟨a, b, c, hab, hbc, hca, c1, hcc1, hc1_notri⟩ := htri
  have hne_ab := H.ne_of_adj hab
  have hne_bc := H.ne_of_adj hbc
  have hne_ca := H.ne_of_adj hca
  have two_out : ∀ {x y z : W}, H.Adj x y → H.Adj y z → H.Adj z x →
      ∃ x1 x2 : W, x1 ≠ x2 ∧ (H.neighborFinset x \ {y, z}) = {x1, x2} := by
    intro x y z hxy hyz hzx
    have hsub : ({y, z} : Finset W) ⊆ H.neighborFinset x := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (H.mem_neighborFinset _ _).2 hxy
      · exact (H.mem_neighborFinset _ _).2 hzx.symm
    have hcard : (H.neighborFinset x \ {y, z}).card = 2 := by
      rw [card_sdiff, inter_eq_left.2 hsub, H.card_neighborFinset_eq_degree, hdeg x, card_pair (H.ne_of_adj hyz)]
    exact Finset.card_eq_two.mp hcard
  obtain ⟨a1, a2, ha12, ha_out⟩ := two_out hab hbc hca
  obtain ⟨b1, b2, hb12, hb_out⟩ := two_out hbc hca hab
  have hc1_ne_a : c1 ≠ a := by
    rintro rfl; exact hc1_notri ⟨b, hbc.symm, hab.symm⟩
  have hc1_ne_b : c1 ≠ b := by
    rintro rfl; exact hc1_notri ⟨a, hca, hab⟩
  have hc1_mem_out : c1 ∈ H.neighborFinset c \ {a, b} := by
    simp [H.mem_neighborFinset, hcc1, hc1_ne_a, hc1_ne_b]
  have hc_sub : ({a, b} : Finset W) ⊆ H.neighborFinset c := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (H.mem_neighborFinset _ _).2 hca
    · exact (H.mem_neighborFinset _ _).2 hbc.symm
  have hc_out_card : ((H.neighborFinset c \ {a, b}).erase c1).card = 1 := by
    rw [card_erase_of_mem hc1_mem_out, card_sdiff, inter_eq_left.2 hc_sub, H.card_neighborFinset_eq_degree, hdeg c, card_pair hne_ab]
  obtain ⟨c2, hc2_eq⟩ := Finset.card_eq_one.mp hc_out_card
  have hc2_mem : c2 ∈ (H.neighborFinset c \ {a, b}).erase c1 := by rw [hc2_eq]; simp
  have hc2_ne_c1 : c2 ≠ c1 := (mem_erase.1 hc2_mem).1
  have hcc2 : H.Adj c c2 := (H.mem_neighborFinset c c2).1 (mem_sdiff.1 (mem_erase.1 hc2_mem).2).1
  have hc2_ne_a : c2 ≠ a := by
    intro h; exact (mem_sdiff.1 (mem_erase.1 hc2_mem).2).2 (by simp [h])
  have hc2_ne_b : c2 ≠ b := by
    intro h; exact (mem_sdiff.1 (mem_erase.1 hc2_mem).2).2 (by simp [h])
  have hc12_nadj : ¬ H.Adj c1 c2 := fun h => hc1_notri ⟨c2, hcc2, h.symm⟩
  have mem_out_props : ∀ {x y z x1 x2 : W}, (H.neighborFinset x \ {y, z}) = {x1, x2} →
      H.Adj x x1 ∧ H.Adj x x2 ∧ x1 ≠ y ∧ x1 ≠ z ∧ x2 ≠ y ∧ x2 ≠ z := by
    intro x y z x1 x2 heq
    have h1 : x1 ∈ H.neighborFinset x \ {y, z} := by rw [heq]; simp
    have h2 : x2 ∈ H.neighborFinset x \ {y, z} := by rw [heq]; simp
    simp only [mem_sdiff, H.mem_neighborFinset, mem_insert, mem_singleton, not_or] at h1 h2
    exact ⟨h1.1, h2.1, h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩
  obtain ⟨haa1, haa2, ha1_b, ha1_c, ha2_b, ha2_c⟩ := mem_out_props ha_out
  obtain ⟨hbb1, hbb2, hb1_c, hb1_a, hb2_c, hb2_a⟩ := mem_out_props hb_out
  have no_cross_adj_tri : ∀ {x y z w : W}, H.Adj x y → H.Adj y z → H.Adj z x →
      H.Adj x w → w ≠ y → w ≠ z → ¬ H.Adj y w := by
    intro x y z w hxy hyz hzx hxw hwy hwz hyw
    rcases hsq x w y z hxw hyw.symm hyz hzx with h | h
    · exact H.ne_of_adj hxy h
    · exact hwz h
  have ha1_nb : ¬ H.Adj b a1 := no_cross_adj_tri hab hbc hca haa1 ha1_b ha1_c
  have ha1_nc : ¬ H.Adj c a1 := no_cross_adj_tri hca.symm hbc.symm hab.symm haa1 ha1_c ha1_b
  have ha2_nb : ¬ H.Adj b a2 := no_cross_adj_tri hab hbc hca haa2 ha2_b ha2_c
  have ha2_nc : ¬ H.Adj c a2 := no_cross_adj_tri hca.symm hbc.symm hab.symm haa2 ha2_c ha2_b
  have hb1_nc : ¬ H.Adj c b1 := no_cross_adj_tri hbc hca hab hbb1 hb1_c hb1_a
  have hb1_na : ¬ H.Adj a b1 := no_cross_adj_tri hab.symm hca.symm hbc.symm hbb1 hb1_a hb1_c
  have hb2_nc : ¬ H.Adj c b2 := no_cross_adj_tri hbc hca hab hbb2 hb2_c hb2_a
  have hb2_na : ¬ H.Adj a b2 := no_cross_adj_tri hab.symm hca.symm hbc.symm hbb2 hb2_a hb2_c
  have hc1_na : ¬ H.Adj a c1 := no_cross_adj_tri hca hab hbc hcc1 hc1_ne_a hc1_ne_b
  have hc1_nb : ¬ H.Adj b c1 := no_cross_adj_tri hbc.symm hab.symm hca.symm hcc1 hc1_ne_b hc1_ne_a
  have hc2_na : ¬ H.Adj a c2 := no_cross_adj_tri hca hab hbc hcc2 hc2_ne_a hc2_ne_b
  have hc2_nb : ¬ H.Adj b c2 := no_cross_adj_tri hbc.symm hab.symm hca.symm hcc2 hc2_ne_b hc2_ne_a
  have ha1_ne_b1 : a1 ≠ b1 := fun h => ha1_nb (h ▸ hbb1)
  have ha1_ne_b2 : a1 ≠ b2 := fun h => ha1_nb (h ▸ hbb2)
  have ha1_ne_c1 : a1 ≠ c1 := fun h => ha1_nc (h ▸ hcc1)
  have ha1_ne_c2 : a1 ≠ c2 := fun h => ha1_nc (h ▸ hcc2)
  have ha2_ne_b1 : a2 ≠ b1 := fun h => ha2_nb (h ▸ hbb1)
  have ha2_ne_b2 : a2 ≠ b2 := fun h => ha2_nb (h ▸ hbb2)
  have ha2_ne_c1 : a2 ≠ c1 := fun h => ha2_nc (h ▸ hcc1)
  have ha2_ne_c2 : a2 ≠ c2 := fun h => ha2_nc (h ▸ hcc2)
  have hb1_ne_c1 : b1 ≠ c1 := fun h => hb1_nc (h ▸ hcc1)
  have hb1_ne_c2 : b1 ≠ c2 := fun h => hb1_nc (h ▸ hcc2)
  have hb2_ne_c1 : b2 ≠ c1 := fun h => hb2_nc (h ▸ hcc1)
  have hb2_ne_c2 : b2 ≠ c2 := fun h => hb2_nc (h ▸ hcc2)
  have no_cross_out : ∀ {x y xi yj : W}, H.Adj x y → H.Adj x xi → H.Adj y yj →
      xi ≠ y → yj ≠ x → ¬ H.Adj xi yj := by
    intro x y xi yj hxy hxxi hyyj h1 h2 hadj
    rcases hsq x xi yj y hxxi hadj hyyj.symm hxy.symm with h | h
    · exact h2 h.symm
    · exact h1 h
  let L01 : Finset W := {a, b, c, a1, a2, b1, b2, c1, c2}
  have hL01_card : L01.card = 9 := by
    have ha1_a := (H.ne_of_adj haa1).symm
    have ha2_a := (H.ne_of_adj haa2).symm
    have hb1_b := (H.ne_of_adj hbb1).symm
    have hb2_b := (H.ne_of_adj hbb2).symm
    have hc1_c := (H.ne_of_adj hcc1).symm
    have hc2_c := (H.ne_of_adj hcc2).symm
    simp only [L01]
    rw [card_insert_of_notMem (by simp [hne_ab, hne_ca.symm, ha1_a.symm, ha2_a.symm, hb1_a.symm, hb2_a.symm, hc1_ne_a.symm, hc2_ne_a.symm])]
    rw [card_insert_of_notMem (by simp [hne_bc, ha1_b.symm, ha2_b.symm, hb1_b.symm, hb2_b.symm, hc1_ne_b.symm, hc2_ne_b.symm])]
    rw [card_insert_of_notMem (by simp [ha1_c.symm, ha2_c.symm, hb1_c.symm, hb2_c.symm, hc1_c.symm, hc2_c.symm])]
    rw [card_insert_of_notMem (by simp [ha12, ha1_ne_b1, ha1_ne_b2, ha1_ne_c1, ha1_ne_c2])]
    rw [card_insert_of_notMem (by simp [ha2_ne_b1, ha2_ne_b2, ha2_ne_c1, ha2_ne_c2])]
    rw [card_insert_of_notMem (by simp [hb12, hb1_ne_c1, hb1_ne_c2])]
    rw [card_insert_of_notMem (by simp [hb2_ne_c1, hb2_ne_c2])]
    rw [card_insert_of_notMem (by simp [hc2_ne_c1.symm])]
    simp
  let F : W → Finset W := fun x => H.neighborFinset x \ L01
  have hFc1 : (F c1).card = 3 := by
    have hinter : H.neighborFinset c1 ∩ L01 = {c} := by
      ext v; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
        · exact (hc1_na hv.symm).elim
        · exact (hc1_nb hv.symm).elim
        · rfl
        · exact (no_cross_out hca.symm haa1 hcc1 ha1_c hc1_ne_a hv.symm).elim
        · exact (no_cross_out hca.symm haa2 hcc1 ha2_c hc1_ne_a hv.symm).elim
        · exact (no_cross_out hbc hbb1 hcc1 hb1_c hc1_ne_b hv.symm).elim
        · exact (no_cross_out hbc hbb2 hcc1 hb2_c hc1_ne_b hv.symm).elim
        · exact (H.loopless.irrefl _ hv).elim
        · exact (hc12_nadj hv).elim
      · rintro rfl; exact ⟨hcc1.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    have h := card_sdiff_add_card_inter (H.neighborFinset c1) L01
    rw [hinter, card_singleton, H.card_neighborFinset_eq_degree, hdeg c1] at h
    exact by dsimp [F]; omega
  have hFc2 : (F c2).card = 3 := by
    have hinter : H.neighborFinset c2 ∩ L01 = {c} := by
      ext v; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
        · exact (hc2_na hv.symm).elim
        · exact (hc2_nb hv.symm).elim
        · rfl
        · exact (no_cross_out hca.symm haa1 hcc2 ha1_c hc2_ne_a hv.symm).elim
        · exact (no_cross_out hca.symm haa2 hcc2 ha2_c hc2_ne_a hv.symm).elim
        · exact (no_cross_out hbc hbb1 hcc2 hb1_c hc2_ne_b hv.symm).elim
        · exact (no_cross_out hbc hbb2 hcc2 hb2_c hc2_ne_b hv.symm).elim
        · exact (hc12_nadj hv.symm).elim
        · exact (H.loopless.irrefl _ hv).elim
      · rintro rfl; exact ⟨hcc2.symm, Or.inr (Or.inr (Or.inl rfl))⟩
    have h := card_sdiff_add_card_inter (H.neighborFinset c2) L01
    rw [hinter, card_singleton, H.card_neighborFinset_eq_degree, hdeg c2] at h
    exact by dsimp [F]; omega
  have hFa_card : ∀ (hadj : H.Adj a1 a2 → False), (F a1).card = 3 ∧ (F a2).card = 3 := by
    intro hn
    have h1 : H.neighborFinset a1 ∩ L01 = {a} := by
      ext v; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
        · rfl
        · exact (ha1_nb hv.symm).elim
        · exact (ha1_nc hv.symm).elim
        · exact (H.loopless.irrefl _ hv).elim
        · exact (hn hv).elim
        · exact (no_cross_out hab haa1 hbb1 ha1_b hb1_a hv).elim
        · exact (no_cross_out hab haa1 hbb2 ha1_b hb2_a hv).elim
        · exact (no_cross_out hca.symm haa1 hcc1 ha1_c hc1_ne_a hv).elim
        · exact (no_cross_out hca.symm haa1 hcc2 ha1_c hc2_ne_a hv).elim
      · rintro rfl; exact ⟨haa1.symm, Or.inl rfl⟩
    have h2 : H.neighborFinset a2 ∩ L01 = {a} := by
      ext v; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
        · rfl
        · exact (ha2_nb hv.symm).elim
        · exact (ha2_nc hv.symm).elim
        · exact (hn hv.symm).elim
        · exact (H.loopless.irrefl _ hv).elim
        · exact (no_cross_out hab haa2 hbb1 ha2_b hb1_a hv).elim
        · exact (no_cross_out hab haa2 hbb2 ha2_b hb2_a hv).elim
        · exact (no_cross_out hca.symm haa2 hcc1 ha2_c hc1_ne_a hv).elim
        · exact (no_cross_out hca.symm haa2 hcc2 ha2_c hc2_ne_a hv).elim
      · rintro rfl; exact ⟨haa2.symm, Or.inl rfl⟩
    have c1' := card_sdiff_add_card_inter (H.neighborFinset a1) L01
    have c2' := card_sdiff_add_card_inter (H.neighborFinset a2) L01
    rw [h1, card_singleton, H.card_neighborFinset_eq_degree, hdeg a1] at c1'
    rw [h2, card_singleton, H.card_neighborFinset_eq_degree, hdeg a2] at c2'
    exact ⟨by dsimp [F]; omega, by dsimp [F]; omega⟩
  have hFb_card : ∀ (hadj : H.Adj b1 b2 → False), (F b1).card = 3 ∧ (F b2).card = 3 := by
    intro hn
    have h1 : H.neighborFinset b1 ∩ L01 = {b} := by
      ext v; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
        · exact (hb1_na hv.symm).elim
        · rfl
        · exact (hb1_nc hv.symm).elim
        · exact (no_cross_out hab haa1 hbb1 ha1_b hb1_a hv.symm).elim
        · exact (no_cross_out hab haa2 hbb1 ha2_b hb1_a hv.symm).elim
        · exact (H.loopless.irrefl _ hv).elim
        · exact (hn hv).elim
        · exact (no_cross_out hbc hbb1 hcc1 hb1_c hc1_ne_b hv).elim
        · exact (no_cross_out hbc hbb1 hcc2 hb1_c hc2_ne_b hv).elim
      · rintro rfl; exact ⟨hbb1.symm, Or.inr (Or.inl rfl)⟩
    have h2 : H.neighborFinset b2 ∩ L01 = {b} := by
      ext v; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hv, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
        · exact (hb2_na hv.symm).elim
        · rfl
        · exact (hb2_nc hv.symm).elim
        · exact (no_cross_out hab haa1 hbb2 ha1_b hb2_a hv.symm).elim
        · exact (no_cross_out hab haa2 hbb2 ha2_b hb2_a hv.symm).elim
        · exact (hn hv.symm).elim
        · exact (H.loopless.irrefl _ hv).elim
        · exact (no_cross_out hbc hbb2 hcc1 hb2_c hc1_ne_b hv).elim
        · exact (no_cross_out hbc hbb2 hcc2 hb2_c hc2_ne_b hv).elim
      · rintro rfl; exact ⟨hbb2.symm, Or.inr (Or.inl rfl)⟩
    have c1' := card_sdiff_add_card_inter (H.neighborFinset b1) L01
    have c2' := card_sdiff_add_card_inter (H.neighborFinset b2) L01
    rw [h1, card_singleton, H.card_neighborFinset_eq_degree, hdeg b1] at c1'
    rw [h2, card_singleton, H.card_neighborFinset_eq_degree, hdeg b2] at c2'
    exact ⟨by dsimp [F]; omega, by dsimp [F]; omega⟩
  have hF_ge2 : ∀ (x x1 x2 : W),
      H.neighborFinset x1 ∩ L01 ⊆ {x, x2} → 2 ≤ (F x1).card := by
    intro x x1 x2 hsub
    have hi : (H.neighborFinset x1 ∩ L01).card ≤ 2 :=
      (card_le_card hsub).trans card_le_two
    have hc := card_sdiff_add_card_inter (H.neighborFinset x1) L01
    rw [H.card_neighborFinset_eq_degree, hdeg x1] at hc
    dsimp [F]; omega
  have hFa1_ge2 : 2 ≤ (F a1).card := hF_ge2 a a1 a2 (by
    intro v hv; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton] at hv ⊢
    rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (ha1_nb hv.1.symm).elim
    · exact (ha1_nc hv.1.symm).elim
    · exact (H.loopless.irrefl _ hv.1).elim
    · exact Or.inr rfl
    · exact (no_cross_out hab haa1 hbb1 ha1_b hb1_a hv.1).elim
    · exact (no_cross_out hab haa1 hbb2 ha1_b hb2_a hv.1).elim
    · exact (no_cross_out hca.symm haa1 hcc1 ha1_c hc1_ne_a hv.1).elim
    · exact (no_cross_out hca.symm haa1 hcc2 ha1_c hc2_ne_a hv.1).elim)
  have hFa2_ge2 : 2 ≤ (F a2).card := hF_ge2 a a2 a1 (by
    intro v hv; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton] at hv ⊢
    rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (ha2_nb hv.1.symm).elim
    · exact (ha2_nc hv.1.symm).elim
    · exact Or.inr rfl
    · exact (H.loopless.irrefl _ hv.1).elim
    · exact (no_cross_out hab haa2 hbb1 ha2_b hb1_a hv.1).elim
    · exact (no_cross_out hab haa2 hbb2 ha2_b hb2_a hv.1).elim
    · exact (no_cross_out hca.symm haa2 hcc1 ha2_c hc1_ne_a hv.1).elim
    · exact (no_cross_out hca.symm haa2 hcc2 ha2_c hc2_ne_a hv.1).elim)
  have hFb1_ge2 : 2 ≤ (F b1).card := hF_ge2 b b1 b2 (by
    intro v hv; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton] at hv ⊢
    rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hb1_na hv.1.symm).elim
    · exact Or.inl rfl
    · exact (hb1_nc hv.1.symm).elim
    · exact (no_cross_out hab haa1 hbb1 ha1_b hb1_a hv.1.symm).elim
    · exact (no_cross_out hab haa2 hbb1 ha2_b hb1_a hv.1.symm).elim
    · exact (H.loopless.irrefl _ hv.1).elim
    · exact Or.inr rfl
    · exact (no_cross_out hbc hbb1 hcc1 hb1_c hc1_ne_b hv.1).elim
    · exact (no_cross_out hbc hbb1 hcc2 hb1_c hc2_ne_b hv.1).elim)
  have hFb2_ge2 : 2 ≤ (F b2).card := hF_ge2 b b2 b1 (by
    intro v hv; simp only [mem_inter, H.mem_neighborFinset, L01, mem_insert, mem_singleton] at hv ⊢
    rcases hv.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hb2_na hv.1.symm).elim
    · exact Or.inl rfl
    · exact (hb2_nc hv.1.symm).elim
    · exact (no_cross_out hab haa1 hbb2 ha1_b hb2_a hv.1.symm).elim
    · exact (no_cross_out hab haa2 hbb2 ha2_b hb2_a hv.1.symm).elim
    · exact Or.inr rfl
    · exact (H.loopless.irrefl _ hv.1).elim
    · exact (no_cross_out hbc hbb2 hcc1 hb2_c hc1_ne_b hv.1).elim
    · exact (no_cross_out hbc hbb2 hcc2 hb2_c hc2_ne_b hv.1).elim)
  have disj_same : ∀ {x x1 x2 : W}, H.Adj x x1 → H.Adj x x2 → x1 ≠ x2 → x ∈ L01 →
      Disjoint (F x1) (F x2) := by
    intro x x1 x2 h1 h2 hne hx
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvL : v ∉ L01 := (mem_sdiff.1 hv1).2
    have hxv : x ≠ v := fun h => hvL (h ▸ hx)
    have e1 := (H.mem_neighborFinset x1 v).1 (mem_sdiff.1 hv1).1
    have e2 := (H.mem_neighborFinset x2 v).1 (mem_sdiff.1 hv2).1
    rcases hsq x x1 v x2 h1 e1 e2.symm h2.symm with h | h
    · exact hxv h
    · exact hne h
  have disj_diff : ∀ {x y x1 y1 : W}, H.Adj x y → H.Adj x x1 → H.Adj y y1 →
      x1 ≠ y → y1 ≠ x → x1 ≠ y1 → x ∈ L01 → y ∈ L01 →
      Disjoint (F x1) (F y1) := by
    intro x y x1 y1 hxy hx1 hy1 hx1y hy1x hxy1 hx hy
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvL : v ∉ L01 := (mem_sdiff.1 hv1).2
    have e1 := (H.mem_neighborFinset x1 v).1 (mem_sdiff.1 hv1).1
    have e2 := (H.mem_neighborFinset y1 v).1 (mem_sdiff.1 hv2).1
    exact no_c5_of_five h5 hxy hy1 e2 e1.symm hx1.symm hy1x.symm (fun h => hvL (h ▸ hx))
      (fun h => hvL (h ▸ hy)) hx1y.symm hxy1.symm
  let O : Finset W := {a1, a2, b1, b2, c1, c2}
  have hF_pw : Set.PairwiseDisjoint (O : Set W) F := by
    intro x hx y hy hne
    change Disjoint (F x) (F y)
    simp only [mem_coe, O, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (hne rfl).elim
      | exact disj_same haa1 haa2 ha12 (by simp [L01])
      | exact disj_same haa2 haa1 ha12.symm (by simp [L01])
      | exact disj_same hbb1 hbb2 hb12 (by simp [L01])
      | exact disj_same hbb2 hbb1 hb12.symm (by simp [L01])
      | exact disj_same hcc1 hcc2 hc2_ne_c1.symm (by simp [L01])
      | exact disj_same hcc2 hcc1 hc2_ne_c1 (by simp [L01])
      | exact disj_diff hab haa1 hbb1 ha1_b hb1_a ha1_ne_b1 (by simp [L01]) (by simp [L01])
      | exact disj_diff hab haa1 hbb2 ha1_b hb2_a ha1_ne_b2 (by simp [L01]) (by simp [L01])
      | exact disj_diff hab haa2 hbb1 ha2_b hb1_a ha2_ne_b1 (by simp [L01]) (by simp [L01])
      | exact disj_diff hab haa2 hbb2 ha2_b hb2_a ha2_ne_b2 (by simp [L01]) (by simp [L01])
      | exact disj_diff hab.symm hbb1 haa1 hb1_a ha1_b ha1_ne_b1.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hab.symm hbb2 haa1 hb2_a ha1_b ha1_ne_b2.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hab.symm hbb1 haa2 hb1_a ha2_b ha2_ne_b1.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hab.symm hbb2 haa2 hb2_a ha2_b ha2_ne_b2.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hca.symm haa1 hcc1 ha1_c hc1_ne_a ha1_ne_c1 (by simp [L01]) (by simp [L01])
      | exact disj_diff hca.symm haa1 hcc2 ha1_c hc2_ne_a ha1_ne_c2 (by simp [L01]) (by simp [L01])
      | exact disj_diff hca.symm haa2 hcc1 ha2_c hc1_ne_a ha2_ne_c1 (by simp [L01]) (by simp [L01])
      | exact disj_diff hca.symm haa2 hcc2 ha2_c hc2_ne_a ha2_ne_c2 (by simp [L01]) (by simp [L01])
      | exact disj_diff hca hcc1 haa1 hc1_ne_a ha1_c ha1_ne_c1.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hca hcc2 haa1 hc2_ne_a ha1_c ha1_ne_c2.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hca hcc1 haa2 hc1_ne_a ha2_c ha2_ne_c1.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hca hcc2 haa2 hc2_ne_a ha2_c ha2_ne_c2.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hbc hbb1 hcc1 hb1_c hc1_ne_b hb1_ne_c1 (by simp [L01]) (by simp [L01])
      | exact disj_diff hbc hbb1 hcc2 hb1_c hc2_ne_b hb1_ne_c2 (by simp [L01]) (by simp [L01])
      | exact disj_diff hbc hbb2 hcc1 hb2_c hc1_ne_b hb2_ne_c1 (by simp [L01]) (by simp [L01])
      | exact disj_diff hbc hbb2 hcc2 hb2_c hc2_ne_b hb2_ne_c2 (by simp [L01]) (by simp [L01])
      | exact disj_diff hbc.symm hcc1 hbb1 hc1_ne_b hb1_c hb1_ne_c1.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hbc.symm hcc2 hbb1 hc2_ne_b hb1_c hb1_ne_c2.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hbc.symm hcc1 hbb2 hc1_ne_b hb2_c hb2_ne_c1.symm (by simp [L01]) (by simp [L01])
      | exact disj_diff hbc.symm hcc2 hbb2 hc2_ne_b hb2_c hb2_ne_c2.symm (by simp [L01]) (by simp [L01])
  let L2 : Finset W := O.biUnion F
  have hL2_card : L2.card = (F a1).card + (F a2).card + (F b1).card + (F b2).card + (F c1).card + (F c2).card := by
    rw [Finset.card_biUnion hF_pw]
    simp only [O]
    rw [sum_insert (by simp [ha12, ha1_ne_b1, ha1_ne_b2, ha1_ne_c1, ha1_ne_c2])]
    rw [sum_insert (by simp [ha2_ne_b1, ha2_ne_b2, ha2_ne_c1, ha2_ne_c2])]
    rw [sum_insert (by simp [hb12, hb1_ne_c1, hb1_ne_c2])]
    rw [sum_insert (by simp [hb2_ne_c1, hb2_ne_c2])]
    rw [sum_insert (by simp [hc2_ne_c1.symm])]
    rw [sum_singleton]
    omega
  have hdisj_L : Disjoint L01 L2 := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨x, _, hvx⟩ := mem_biUnion.1 hv2
    exact (mem_sdiff.1 hvx).2 hv1
  let B : Finset W := L01 ∪ L2
  have hB_card : B.card = 9 + (F a1).card + (F a2).card + (F b1).card + (F b2).card + 6 := by
    rw [card_union_of_disjoint hdisj_L, hL01_card, hL2_card, hFc1, hFc2]
    omega
  have hB_le : B.card ≤ 24 := (card_le_card (subset_univ B)).trans (by simpa using h24)
  have ha1a2 : H.Adj a1 a2 := by
    by_contra hn
    obtain ⟨h1, h2⟩ := hFa_card hn
    omega
  have hb1b2 : H.Adj b1 b2 := by
    by_contra hn
    obtain ⟨h1, h2⟩ := hFb_card hn
    omega
  have hRem_le : (Finset.univ \ B).card ≤ 1 := by
    have h := card_sdiff_add_card_inter (Finset.univ : Finset W) B
    rw [univ_inter, card_univ] at h
    omega
  have hFc1_pos : 0 < (F c1).card := by omega
  obtain ⟨x0, hx0⟩ := card_pos.1 hFc1_pos
  have hc1x0 : H.Adj c1 x0 := (H.mem_neighborFinset c1 x0).1 (mem_sdiff.1 hx0).1
  have hx0_nL01 : x0 ∉ L01 := (mem_sdiff.1 hx0).2
  let AB2 : Finset W := F a1 ∪ F a2 ∪ F b1 ∪ F b2
  have hx0_no_L01 : ∀ v ∈ L01, H.Adj x0 v → v = c1 := by
    intro v hv hadj
    simp only [L01, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hsq _ c c1 x0 hca.symm hcc1 hc1x0 hadj with h | h
      · exact (hc1_ne_a h.symm).elim
      · exact (hx0_nL01 (h ▸ by simp [L01])).elim
    · rcases hsq _ c c1 x0 hbc hcc1 hc1x0 hadj with h | h
      · exact (hc1_ne_b h.symm).elim
      · exact (hx0_nL01 (h ▸ by simp [L01])).elim
    · exact (hc1_notri ⟨x0, hadj.symm, hc1x0.symm⟩).elim
    · exact (no_c5_of_five h5 hca haa1 hadj.symm hc1x0.symm hcc1.symm
        ha1_c.symm (fun h => hx0_nL01 (h ▸ by simp [L01])) (fun h => hx0_nL01 (h ▸ by simp [L01]))
        hc1_ne_a.symm ha1_ne_c1).elim
    · exact (no_c5_of_five h5 hca haa2 hadj.symm hc1x0.symm hcc1.symm
        ha2_c.symm (fun h => hx0_nL01 (h ▸ by simp [L01])) (fun h => hx0_nL01 (h ▸ by simp [L01]))
        hc1_ne_a.symm ha2_ne_c1).elim
    · exact (no_c5_of_five h5 hbc.symm hbb1 hadj.symm hc1x0.symm hcc1.symm
        hb1_c.symm (fun h => hx0_nL01 (h ▸ by simp [L01])) (fun h => hx0_nL01 (h ▸ by simp [L01]))
        hc1_ne_b.symm hb1_ne_c1).elim
    · exact (no_c5_of_five h5 hbc.symm hbb2 hadj.symm hc1x0.symm hcc1.symm
        hb2_c.symm (fun h => hx0_nL01 (h ▸ by simp [L01])) (fun h => hx0_nL01 (h ▸ by simp [L01]))
        hc1_ne_b.symm hb2_ne_c1).elim
    · rfl
    · rcases hsq c c1 x0 _ hcc1 hc1x0 hadj hcc2.symm with h | h
      · exact (hx0_nL01 (h ▸ by simp [L01])).elim
      · exact (hc2_ne_c1 h.symm).elim
  have hx0_no_Fc2 : ∀ v ∈ F c2, ¬ H.Adj x0 v := by
    intro v hv hadj
    have hvL := (mem_sdiff.1 hv).2
    have hc2v := (H.mem_neighborFinset c2 v).1 (mem_sdiff.1 hv).1
    exact no_c5_of_five h5 hcc1 hc1x0 hadj hc2v.symm hcc2.symm
      (fun h => hx0_nL01 (h ▸ by simp [L01])) (fun h => hvL (h ▸ by simp [L01]))
      (fun h => hvL (h ▸ by simp [L01])) hc2_ne_c1.symm (fun h => hx0_nL01 (h ▸ by simp [L01]))
  have hx0_Fc1_le1 : (H.neighborFinset x0 ∩ F c1).card ≤ 1 := by
    rw [card_le_one]
    intro y1 hy1 y2 hy2
    have ey1 := (H.mem_neighborFinset x0 y1).1 (mem_inter.1 hy1).1
    have ey2 := (H.mem_neighborFinset x0 y2).1 (mem_inter.1 hy2).1
    have cy1 := (H.mem_neighborFinset c1 y1).1 (mem_sdiff.1 (mem_inter.1 hy1).2).1
    have cy2 := (H.mem_neighborFinset c1 y2).1 (mem_sdiff.1 (mem_inter.1 hy2).2).1
    rcases hsq c1 y1 x0 y2 cy1 ey1.symm ey2 cy2.symm with h | h
    · exact (hx0_nL01 (h ▸ by simp [L01])).elim
    · exact h
  have hsub_nx0 : H.neighborFinset x0 ⊆ {c1} ∪ (H.neighborFinset x0 ∩ F c1) ∪ (Finset.univ \ B) ∪ AB2 := by
    intro v hv
    have hadj := (H.mem_neighborFinset x0 v).1 hv
    by_cases hvB : v ∈ B
    · rcases mem_union.1 hvB with hvL | hv2
      · have hvc1 := hx0_no_L01 v hvL hadj
        subst hvc1; simp
      · obtain ⟨x, hxO, hvx⟩ := mem_biUnion.1 hv2
        simp only [O, mem_insert, mem_singleton] at hxO
        rcases hxO with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [AB2, hvx]
        · simp [AB2, hvx]
        · simp [AB2, hvx]
        · simp [AB2, hvx]
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨hv, hvx⟩)))
        · exact (hx0_no_Fc2 v hvx hadj).elim
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨mem_univ v, hvB⟩))
  have hAB2_hit : (H.neighborFinset x0 ∩ AB2).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hsub3 : H.neighborFinset x0 ⊆ {c1} ∪ (H.neighborFinset x0 ∩ F c1) ∪ (Finset.univ \ B) := by
      intro v hv
      rcases mem_union.1 (hsub_nx0 hv) with h3 | hAB
      · exact h3
      · exfalso; exact Finset.notMem_empty v (hempty ▸ mem_inter.2 ⟨hv, hAB⟩)
    have hle := card_le_card hsub3
    rw [H.card_neighborFinset_eq_degree, hdeg x0] at hle
    have h1 := (card_union_le ({c1} ∪ (H.neighborFinset x0 ∩ F c1)) (Finset.univ \ B)).trans (Nat.add_le_add_right (card_union_le ({c1} : Finset W) (H.neighborFinset x0 ∩ F c1)) _)
    rw [card_singleton] at h1
    omega
  obtain ⟨v, hv⟩ := hAB2_hit
  have hx0v : H.Adj x0 v := (H.mem_neighborFinset x0 v).1 (mem_inter.1 hv).1
  have hvAB2 : v ∈ AB2 := (mem_inter.1 hv).2
  have build_c8 : ∀ {p q p1 p2 : W},
      H.Adj p q → H.Adj q c → H.Adj p p1 → H.Adj p p2 → H.Adj p1 p2 →
      p ∈ L01 → q ∈ L01 → p1 ∈ L01 → p2 ∈ L01 →
      p ≠ q → p ≠ c → q ≠ c → p1 ≠ p → p1 ≠ q → p1 ≠ c → p2 ≠ p → p2 ≠ q → p2 ≠ c →
      p1 ≠ p2 → p1 ≠ c1 → p2 ≠ c1 → p ≠ c1 → q ≠ c1 →
      v ∈ F p1 → x0 ≠ v →
      ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H := by
    intro p q p1 p2 hpq hqc hpp1 hpp2 hp12 hpL hqL hp1L hp2L
      hpq' hpc hqc' hp1p hp1q hp1c hp2p hp2q hp2c hp12' hp1c1 hp2c1 hpc1 hqc1 hvp1 hx0v'
    have hvL := (mem_sdiff.1 hvp1).2
    have hp1v := (H.mem_neighborFinset p1 v).1 (mem_sdiff.1 hvp1).1
    have hc_ne_c1 := H.ne_of_adj hcc1
    refine ⟨3, le_rfl, c8_of_eight hp12 hpp2.symm hpq hqc hcc1 hc1x0 hx0v hp1v.symm ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨hp12', hp1p, hp1q, hp1c, hp1c1, fun h => hx0_nL01 (h ▸ hp1L), fun h => hvL (h ▸ hp1L)⟩,
      ⟨hp2p, hp2q, hp2c, hp2c1, fun h => hx0_nL01 (h ▸ hp2L), fun h => hvL (h ▸ hp2L)⟩,
      ⟨hpq', hpc, hpc1, fun h => hx0_nL01 (h ▸ hpL), fun h => hvL (h ▸ hpL)⟩,
      ⟨hqc', hqc1, fun h => hx0_nL01 (h ▸ hqL), fun h => hvL (h ▸ hqL)⟩,
      ⟨hc_ne_c1, fun h => hx0_nL01 (h ▸ by simp [L01]), fun h => hvL (h ▸ by simp [L01])⟩,
      ⟨fun h => hx0_nL01 (h ▸ by simp [L01]), fun h => hvL (h ▸ by simp [L01])⟩,
      ⟨hx0v', not_false⟩⟩
  have ha1_a := (H.ne_of_adj haa1).symm
  have ha2_a := (H.ne_of_adj haa2).symm
  have hb1_b := (H.ne_of_adj hbb1).symm
  have hb2_b := (H.ne_of_adj hbb2).symm
  simp only [AB2, mem_union] at hvAB2
  rcases hvAB2 with ((hv1 | hv2) | hv3) | hv4
  · exact build_c8 hab hbc haa1 haa2 ha1a2 (by simp [L01]) (by simp [L01]) (by simp [L01]) (by simp [L01])
      hne_ab hne_ca.symm hne_bc ha1_a ha1_b ha1_c ha2_a ha2_b ha2_c ha12 ha1_ne_c1 ha2_ne_c1
      hc1_ne_a.symm hc1_ne_b.symm hv1 (H.ne_of_adj hx0v)
  · exact build_c8 hab hbc haa2 haa1 ha1a2.symm (by simp [L01]) (by simp [L01]) (by simp [L01]) (by simp [L01])
      hne_ab hne_ca.symm hne_bc ha2_a ha2_b ha2_c ha1_a ha1_b ha1_c ha12.symm ha2_ne_c1 ha1_ne_c1
      hc1_ne_a.symm hc1_ne_b.symm hv2 (H.ne_of_adj hx0v)
  · exact build_c8 hab.symm hca.symm hbb1 hbb2 hb1b2 (by simp [L01]) (by simp [L01]) (by simp [L01]) (by simp [L01])
      hne_ab.symm hne_bc hne_ca.symm hb1_b hb1_a hb1_c hb2_b hb2_a hb2_c hb12 hb1_ne_c1 hb2_ne_c1
      hc1_ne_b.symm hc1_ne_a.symm hv3 (H.ne_of_adj hx0v)
  · exact build_c8 hab.symm hca.symm hbb2 hbb1 hb1b2.symm (by simp [L01]) (by simp [L01]) (by simp [L01]) (by simp [L01])
      hne_ab.symm hne_bc hne_ca.symm hb2_b hb2_a hb2_c hb1_b hb1_a hb1_c hb12.symm hb2_ne_c1 hb1_ne_c1
      hc1_ne_b.symm hc1_ne_a.symm hv4 (H.ne_of_adj hx0v)

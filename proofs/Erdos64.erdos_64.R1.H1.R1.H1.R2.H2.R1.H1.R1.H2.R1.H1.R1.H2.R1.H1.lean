import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
Full closure of Erdos64.erdos_64.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1:
every cubic, bridgeless, girth >= 6 graph on 14 <= |V| <= 15 vertices with a distinguished
vertex r has an 8-cycle avoiding r, contradicting the hypothesis that every C_{2^k} (k >= 3)
contains r.
1. Handshaking gives 2 ∣ |V|, ruling out |V| = 15 (forcing |V| = 14).
2. Root the 2-hop Moore tree at an edge (u, v) with u = r; Core {u,v,a1,a2,b1,b2} + A1 + A2 + B1 + B2
   has 14 pairwise distinct vertices, exhausting Finset.univ.
3. Each y ∈ B1 has one neighbor in A1 and one in A2, and no-C4 forces the two vertices of B1
   to match to distinct vertices of A1 and A2, yielding the explicit 8-cycle
   a1 - w1 - y1 - w2 - a2 - w2' - y1' - w1' - a1, which avoids u = r.
-/

open SimpleGraph

private lemma card_two_eq_pair {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2) :
    ∃ x y, x ≠ y ∧ s = {x, y} := by
  exact Finset.card_eq_two.mp hs

private def copy_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : (cycleGraph l.length).Copy G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem, List.getLast_eq_getElem] using h
  refine ⟨⟨l.get, ?_⟩, distinct.injective_get⟩
  intro i j adj
  have diff : i - j = 1 ∨ j - i = 1 := by
    simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

private lemma cubic_girth6_cap15_copy8_avoiding
    (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V)
    (h10 : 10 < Fintype.card V) (h15 : Fintype.card V ≤ 15)
    (hreg : ∀ v, G.degree v = 3)
    (hno3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hno4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno5 : ∀ a b x y z, G.Adj a b → G.Adj b x → G.Adj x y → G.Adj y z → ¬ G.Adj z a) :
    ∃ c : (cycleGraph 8).Copy G, r ∉ Set.range c := by
  classical
  -- Step 1: Handshaking gives 2 ∣ |V|, ruling out |V| = 15.
  have heven : 2 ∣ Fintype.card V := by
    have hs := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : V, G.degree v = 3 * Fintype.card V := by
      simp [hreg, mul_comm]
    rw [hsum] at hs
    omega
  -- Step 2: Pick an edge (u, v) and build the 14-vertex Moore tree around (u, v).
  let u : V := r
  have hnu : (G.neighborFinset u).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg u]
  have hnu_pos : (G.neighborFinset u).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv_mem⟩ := hnu_pos
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hv_mem
  have hnv : (G.neighborFinset v).card = 3 := by rw [G.card_neighborFinset_eq_degree, hreg v]
  have hu_mem_v : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
  -- Neighbors of u other than v: {a1, a2}
  have hAu_card : ((G.neighborFinset u).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv_mem, hnu]
  obtain ⟨a1, a2, ha12, hAu_eq⟩ := card_two_eq_pair hAu_card
  have ha1_er : a1 ∈ (G.neighborFinset u).erase v := by rw [hAu_eq]; simp
  have ha2_er : a2 ∈ (G.neighborFinset u).erase v := by rw [hAu_eq]; simp
  have hua1 : G.Adj u a1 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase ha1_er)
  have hua2 : G.Adj u a2 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase ha2_er)
  have ha1v : a1 ≠ v := Finset.ne_of_mem_erase ha1_er
  have ha2v : a2 ≠ v := Finset.ne_of_mem_erase ha2_er
  -- Neighbors of v other than u: {b1, b2}
  have hBv_card : ((G.neighborFinset v).erase u).card = 2 := by
    rw [Finset.card_erase_of_mem hu_mem_v, hnv]
  obtain ⟨b1, b2, hb12, hBv_eq⟩ := card_two_eq_pair hBv_card
  have hb1_er : b1 ∈ (G.neighborFinset v).erase u := by rw [hBv_eq]; simp
  have hb2_er : b2 ∈ (G.neighborFinset v).erase u := by rw [hBv_eq]; simp
  have hvb1 : G.Adj v b1 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hb1_er)
  have hvb2 : G.Adj v b2 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hb2_er)
  have hb1u : b1 ≠ u := Finset.ne_of_mem_erase hb1_er
  have hb2u : b2 ≠ u := Finset.ne_of_mem_erase hb2_er
  -- Second-hop sets A1, A2, B1, B2 (each of size 2)
  let A1 := (G.neighborFinset a1).erase u
  let A2 := (G.neighborFinset a2).erase u
  let B1 := (G.neighborFinset b1).erase v
  let B2 := (G.neighborFinset b2).erase v
  have hA1_card : A1.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hua1.symm),
        G.card_neighborFinset_eq_degree, hreg a1]
  have hA2_card : A2.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hua2.symm),
        G.card_neighborFinset_eq_degree, hreg a2]
  have hB1_card : B1.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvb1.symm),
        G.card_neighborFinset_eq_degree, hreg b1]
  have hB2_card : B2.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvb2.symm),
        G.card_neighborFinset_eq_degree, hreg b2]
  -- Pairwise distinctness of the 6 core vertices {u, v, a1, a2, b1, b2}
  have ha1b1 : a1 ≠ b1 := fun h => hno3 u v a1 huv (h ▸ hvb1) hua1.symm
  have ha1b2 : a1 ≠ b2 := fun h => hno3 u v a1 huv (h ▸ hvb2) hua1.symm
  have ha2b1 : a2 ≠ b1 := fun h => hno3 u v a2 huv (h ▸ hvb1) hua2.symm
  have ha2b2 : a2 ≠ b2 := fun h => hno3 u v a2 huv (h ▸ hvb2) hua2.symm
  let Core : Finset V := {u, v, a1, a2, b1, b2}
  have hCore_card : Core.card = 6 := by
    simp only [Core]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hb12]
    · simp [ha2b1, ha2b2]
    · simp [ha12, ha1b1, ha1b2]
    · simp [ha1v.symm, ha2v.symm, hvb1.ne, hvb2.ne]
    · simp [huv.ne, hua1.ne, hua2.ne, hb1u.symm, hb2u.symm]
  -- Helper: no element of A1 or A2 is in Core
  have hA1_Core : Disjoint A1 Core := by
    rw [Finset.disjoint_left]
    intro x hx hxc
    have hxu : x ≠ u := Finset.ne_of_mem_erase hx
    have ha1x : G.Adj a1 x := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
    simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hxc
    rcases hxc with h | h | h | h | h | h <;> (try subst x)
    · exact hxu rfl
    · exact hno3 u a1 v hua1 ha1x huv.symm
    · exact ha1x.ne rfl
    · exact hno3 u a1 a2 hua1 ha1x hua2.symm
    · rcases hno4 u a1 b1 v hua1 ha1x hvb1.symm huv.symm with h | h
      · exact hb1u h.symm
      · exact ha1v h
    · rcases hno4 u a1 b2 v hua1 ha1x hvb2.symm huv.symm with h | h
      · exact hb2u h.symm
      · exact ha1v h
  have hA2_Core : Disjoint A2 Core := by
    rw [Finset.disjoint_left]
    intro x hx hxc
    have hxu : x ≠ u := Finset.ne_of_mem_erase hx
    have ha2x : G.Adj a2 x := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
    simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hxc
    rcases hxc with h | h | h | h | h | h <;> (try subst x)
    · exact hxu rfl
    · exact hno3 u a2 v hua2 ha2x huv.symm
    · exact hno3 u a2 a1 hua2 ha2x hua1.symm
    · exact ha2x.ne rfl
    · rcases hno4 u a2 b1 v hua2 ha2x hvb1.symm huv.symm with h | h
      · exact hb1u h.symm
      · exact ha2v h
    · rcases hno4 u a2 b2 v hua2 ha2x hvb2.symm huv.symm with h | h
      · exact hb2u h.symm
      · exact ha2v h
  have hB1_Core : Disjoint B1 Core := by
    rw [Finset.disjoint_left]
    intro x hx hxc
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    have hb1x : G.Adj b1 x := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
    simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hxc
    rcases hxc with h | h | h | h | h | h <;> (try subst x)
    · exact hno3 v b1 u hvb1 hb1x huv
    · exact hxv rfl
    · rcases hno4 v b1 a1 u hvb1 hb1x hua1.symm huv with h | h
      · exact ha1v h.symm
      · exact hb1u h
    · rcases hno4 v b1 a2 u hvb1 hb1x hua2.symm huv with h | h
      · exact ha2v h.symm
      · exact hb1u h
    · exact hb1x.ne rfl
    · exact hno3 v b1 b2 hvb1 hb1x hvb2.symm
  have hB2_Core : Disjoint B2 Core := by
    rw [Finset.disjoint_left]
    intro x hx hxc
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    have hb2x : G.Adj b2 x := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
    simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hxc
    rcases hxc with h | h | h | h | h | h <;> (try subst x)
    · exact hno3 v b2 u hvb2 hb2x huv
    · exact hxv rfl
    · rcases hno4 v b2 a1 u hvb2 hb2x hua1.symm huv with h | h
      · exact ha1v h.symm
      · exact hb2u h
    · rcases hno4 v b2 a2 u hvb2 hb2x hua2.symm huv with h | h
      · exact ha2v h.symm
      · exact hb2u h
    · exact hno3 v b2 b1 hvb2 hb2x hvb1.symm
    · exact hb2x.ne rfl
  -- Pairwise disjointness among A1, A2, B1, B2
  have hA1_A2 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxu : x ≠ u := Finset.ne_of_mem_erase hx1
    have ha1x : G.Adj a1 x := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx1)
    have ha2x : G.Adj a2 x := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx2)
    rcases hno4 u a1 x a2 hua1 ha1x ha2x.symm hua2.symm with h | h
    · exact hxu h.symm
    · exact ha12 h
  have hB1_B2 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx1
    have hb1x : G.Adj b1 x := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx1)
    have hb2x : G.Adj b2 x := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx2)
    rcases hno4 v b1 x b2 hvb1 hb1x hb2x.symm hvb2.symm with h | h
    · exact hxv h.symm
    · exact hb12 h
  have hA1_B1 : Disjoint A1 B1 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hno5 u a1 x b1 v hua1 ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx1))
      ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx2)).symm hvb1.symm huv.symm
  have hA1_B2 : Disjoint A1 B2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hno5 u a1 x b2 v hua1 ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx1))
      ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx2)).symm hvb2.symm huv.symm
  have hA2_B1 : Disjoint A2 B1 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hno5 u a2 x b1 v hua2 ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx1))
      ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx2)).symm hvb1.symm huv.symm
  have hA2_B2 : Disjoint A2 B2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hno5 u a2 x b2 v hua2 ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx1))
      ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx2)).symm hvb2.symm huv.symm
  -- Total Moore tree S has card 14
  let S : Finset V := Core ∪ A1 ∪ A2 ∪ B1 ∪ B2
  have hS_card : S.card = 14 := by
    simp only [S]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        hCore_card, hA1_card, hA2_card, hB1_card, hB2_card]
    · exact hA1_Core.symm
    · exact Finset.disjoint_union_left.mpr ⟨hA2_Core.symm, hA1_A2⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hB1_Core.symm, hA1_B1⟩, hA2_B1⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hB2_Core.symm, hA1_B2⟩, hA2_B2⟩,
         hB1_B2⟩
  have h14_le : 14 ≤ Fintype.card V := hS_card ▸ Finset.card_le_univ S
  have hcard14 : Fintype.card V = 14 := by omega
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
  -- Step 3: For every y ∈ B1, both neighbors of y other than b1 lie in A1 ∪ A2, one in A1 and one in A2!
  have hB1_nbrs : ∀ y ∈ B1, (∃ w ∈ A1, G.Adj y w) ∧ (∃ w ∈ A2, G.Adj y w) := by
    intro y hy
    have hb1y : G.Adj b1 y := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hy)
    have hyv : y ≠ v := Finset.ne_of_mem_erase hy
    have hNy_card : ((G.neighborFinset y).erase b1).card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hb1y.symm),
          G.card_neighborFinset_eq_degree, hreg y]
    obtain ⟨z1, z2, hz12, hNy_eq⟩ := card_two_eq_pair hNy_card
    have hz_in_A : ∀ z ∈ (G.neighborFinset y).erase b1, z ∈ A1 ∪ A2 := by
      intro z hz
      have hzb1 : z ≠ b1 := Finset.ne_of_mem_erase hz
      have hyz : G.Adj y z := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hz)
      have hzS : z ∈ S := hS_univ ▸ Finset.mem_univ z
      simp only [S, Finset.mem_union] at hzS
      rcases hzS with (((hzC | hzA1) | hzA2) | hzB1) | hzB2
      · exfalso
        simp only [Core, Finset.mem_insert, Finset.mem_singleton] at hzC
        rcases hzC with h | h | h | h | h | h <;> (try subst z)
        · rcases hno4 v b1 y u hvb1 hb1y hyz huv with h | h
          · exact hyv h.symm
          · exact hb1u h
        · exact hno3 v b1 y hvb1 hb1y hyz
        · exact hno5 u a1 y b1 v hua1 hyz.symm hb1y.symm hvb1.symm huv.symm
        · exact hno5 u a2 y b1 v hua2 hyz.symm hb1y.symm hvb1.symm huv.symm
        · exact hzb1 rfl
        · rcases hno4 v b1 y b2 hvb1 hb1y hyz hvb2.symm with h | h
          · exact hyv h.symm
          · exact hb12 h
      · exact Finset.mem_union_left _ hzA1
      · exact Finset.mem_union_right _ hzA2
      · exfalso
        exact hno3 b1 y z hb1y hyz ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hzB1)).symm
      · exfalso
        exact hno5 v b1 y z b2 hvb1 hb1y hyz
          ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hzB2)).symm hvb2.symm
    have hz1_er : z1 ∈ (G.neighborFinset y).erase b1 := by rw [hNy_eq]; simp
    have hz2_er : z2 ∈ (G.neighborFinset y).erase b1 := by rw [hNy_eq]; simp
    have hyz1 : G.Adj y z1 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hz1_er)
    have hyz2 : G.Adj y z2 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hz2_er)
    rcases Finset.mem_union.mp (hz_in_A z1 hz1_er) with h1A1 | h1A2 <;>
      rcases Finset.mem_union.mp (hz_in_A z2 hz2_er) with h2A1 | h2A2
    · exfalso
      have ha1z1 : G.Adj a1 z1 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h1A1)
      have ha1z2 : G.Adj a1 z2 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h2A1)
      rcases hno4 a1 z1 y z2 ha1z1 hyz1.symm hyz2 ha1z2.symm with h | h
      · exact Finset.disjoint_left.mp hB1_Core hy (h ▸ by simp [Core])
      · exact hz12 h
    · exact ⟨⟨z1, h1A1, hyz1⟩, ⟨z2, h2A2, hyz2⟩⟩
    · exact ⟨⟨z2, h2A1, hyz2⟩, ⟨z1, h1A2, hyz1⟩⟩
    · exfalso
      have ha2z1 : G.Adj a2 z1 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h1A2)
      have ha2z2 : G.Adj a2 z2 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h2A2)
      rcases hno4 a2 z1 y z2 ha2z1 hyz1.symm hyz2 ha2z2.symm with h | h
      · exact Finset.disjoint_left.mp hB1_Core hy (h ▸ by simp [Core])
      · exact hz12 h
  -- Unpack B1 = {y1, y1'} and their neighbors w1, w1' ∈ A1 and w2, w2' ∈ A2!
  obtain ⟨y1, y1', hy1_ne, hB1_eq⟩ := card_two_eq_pair hB1_card
  have hy1_mem : y1 ∈ B1 := by rw [hB1_eq]; simp
  have hy1'_mem : y1' ∈ B1 := by rw [hB1_eq]; simp
  obtain ⟨⟨w1, hw1_mem, hy1w1⟩, ⟨w2, hw2_mem, hy1w2⟩⟩ := hB1_nbrs y1 hy1_mem
  obtain ⟨⟨w1', hw1'_mem, hy1'w1'⟩, ⟨w2', hw2'_mem, hy1'w2'⟩⟩ := hB1_nbrs y1' hy1'_mem
  have ha1w1 : G.Adj a1 w1 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw1_mem)
  have ha1w1' : G.Adj a1 w1' := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw1'_mem)
  have ha2w2 : G.Adj a2 w2 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw2_mem)
  have ha2w2' : G.Adj a2 w2' := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hw2'_mem)
  have hb1y1 : G.Adj b1 y1 := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hy1_mem)
  have hb1y1' : G.Adj b1 y1' := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hy1'_mem)
  have hw1_ne : w1 ≠ w1' := by
    rintro rfl
    rcases hno4 b1 y1 w1 y1' hb1y1 hy1w1 hy1'w1'.symm hb1y1'.symm with h | h
    · exact Finset.disjoint_left.mp hA1_Core hw1_mem (h.symm ▸ by simp [Core])
    · exact hy1_ne h
  have hw2_ne : w2 ≠ w2' := by
    rintro rfl
    rcases hno4 b1 y1 w2 y1' hb1y1 hy1w2 hy1'w2'.symm hb1y1'.symm with h | h
    · exact Finset.disjoint_left.mp hA2_Core hw2_mem (h.symm ▸ by simp [Core])
    · exact hy1_ne h
  -- All 8 vertices a1, w1, y1, w2, a2, w2', y1', w1' are pairwise distinct!
  have ha1_in_C : a1 ∈ Core := by simp [Core]
  have ha2_in_C : a2 ∈ Core := by simp [Core]
  have hne_a1_w1 : a1 ≠ w1 := fun h => Finset.disjoint_left.mp hA1_Core hw1_mem (h ▸ ha1_in_C)
  have hne_a1_w1' : a1 ≠ w1' := fun h => Finset.disjoint_left.mp hA1_Core hw1'_mem (h ▸ ha1_in_C)
  have hne_a1_w2 : a1 ≠ w2 := fun h => Finset.disjoint_left.mp hA2_Core hw2_mem (h ▸ ha1_in_C)
  have hne_a1_w2' : a1 ≠ w2' := fun h => Finset.disjoint_left.mp hA2_Core hw2'_mem (h ▸ ha1_in_C)
  have hne_a1_y1 : a1 ≠ y1 := fun h => Finset.disjoint_left.mp hB1_Core hy1_mem (h ▸ ha1_in_C)
  have hne_a1_y1' : a1 ≠ y1' := fun h => Finset.disjoint_left.mp hB1_Core hy1'_mem (h ▸ ha1_in_C)
  have hne_a2_w1 : a2 ≠ w1 := fun h => Finset.disjoint_left.mp hA1_Core hw1_mem (h ▸ ha2_in_C)
  have hne_a2_w1' : a2 ≠ w1' := fun h => Finset.disjoint_left.mp hA1_Core hw1'_mem (h ▸ ha2_in_C)
  have hne_a2_w2 : a2 ≠ w2 := fun h => Finset.disjoint_left.mp hA2_Core hw2_mem (h ▸ ha2_in_C)
  have hne_a2_w2' : a2 ≠ w2' := fun h => Finset.disjoint_left.mp hA2_Core hw2'_mem (h ▸ ha2_in_C)
  have hne_a2_y1 : a2 ≠ y1 := fun h => Finset.disjoint_left.mp hB1_Core hy1_mem (h ▸ ha2_in_C)
  have hne_a2_y1' : a2 ≠ y1' := fun h => Finset.disjoint_left.mp hB1_Core hy1'_mem (h ▸ ha2_in_C)
  have hne_w1_y1 : w1 ≠ y1 := fun h => Finset.disjoint_left.mp hA1_B1 hw1_mem (h ▸ hy1_mem)
  have hne_w1_y1' : w1 ≠ y1' := fun h => Finset.disjoint_left.mp hA1_B1 hw1_mem (h ▸ hy1'_mem)
  have hne_w1'_y1 : w1' ≠ y1 := fun h => Finset.disjoint_left.mp hA1_B1 hw1'_mem (h ▸ hy1_mem)
  have hne_w1'_y1' : w1' ≠ y1' := fun h => Finset.disjoint_left.mp hA1_B1 hw1'_mem (h ▸ hy1'_mem)
  have hne_w1_w2 : w1 ≠ w2 := fun h => Finset.disjoint_left.mp hA1_A2 hw1_mem (h ▸ hw2_mem)
  have hne_w1_w2' : w1 ≠ w2' := fun h => Finset.disjoint_left.mp hA1_A2 hw1_mem (h ▸ hw2'_mem)
  have hne_w1'_w2 : w1' ≠ w2 := fun h => Finset.disjoint_left.mp hA1_A2 hw1'_mem (h ▸ hw2_mem)
  have hne_w1'_w2' : w1' ≠ w2' := fun h => Finset.disjoint_left.mp hA1_A2 hw1'_mem (h ▸ hw2'_mem)
  have hne_y1_w2 : y1 ≠ w2 := fun h => Finset.disjoint_left.mp hA2_B1 hw2_mem (h ▸ hy1_mem)
  have hne_y1_w2' : y1 ≠ w2' := fun h => Finset.disjoint_left.mp hA2_B1 hw2'_mem (h ▸ hy1_mem)
  have hne_y1'_w2 : y1' ≠ w2 := fun h => Finset.disjoint_left.mp hA2_B1 hw2_mem (h ▸ hy1'_mem)
  have hne_y1'_w2' : y1' ≠ w2' := fun h => Finset.disjoint_left.mp hA2_B1 hw2'_mem (h ▸ hy1'_mem)
  -- Explicit 8-cycle avoiding u = r: a1 - w1 - y1 - w2 - a2 - w2' - y1' - w1' - a1
  let ring : List V := [a1, w1, y1, w2, a2, w2', y1', w1']
  have hnodup : ring.Nodup := by
    simp [ring, hne_a1_w1, hne_a1_y1, hne_a1_w2, ha12, hne_a1_w2', hne_a1_y1', hne_a1_w1',
      hne_w1_y1, hne_w1_w2, hne_a2_w1.symm, hne_w1_w2', hne_w1_y1', hw1_ne,
      hne_y1_w2, hne_a2_y1.symm, hne_y1_w2', hy1_ne, hne_w1'_y1.symm,
      hne_a2_w2.symm, hw2_ne, hne_y1'_w2.symm, hne_w1'_w2.symm,
      hne_a2_w2', hne_a2_y1', hne_a2_w1',
      hne_y1'_w2'.symm, hne_w1'_w2'.symm, hne_w1'_y1'.symm]
  have hchain : ring.IsChain G.Adj := by
    simp [ring, ha1w1, hy1w1.symm, hy1w2, ha2w2.symm, ha2w2', hy1'w2'.symm, hy1'w1']
  have hclose : ∀ h : ring ≠ [], G.Adj (ring.getLast h) (ring.head h) := by
    simpa [ring] using ha1w1'.symm
  refine ⟨copy_of_ring G ring (by simp [ring]) hnodup hchain hclose, ?_⟩
  rintro ⟨i, hi⟩
  have hu_in_C : u ∈ Core := by simp [Core]
  have hmem : r ∈ ring := hi ▸ List.get_mem ring i
  have hne_u_w1 : u ≠ w1 := fun h => Finset.disjoint_left.mp hA1_Core hw1_mem (h ▸ hu_in_C)
  have hne_u_w1' : u ≠ w1' := fun h => Finset.disjoint_left.mp hA1_Core hw1'_mem (h ▸ hu_in_C)
  have hne_u_w2 : u ≠ w2 := fun h => Finset.disjoint_left.mp hA2_Core hw2_mem (h ▸ hu_in_C)
  have hne_u_w2' : u ≠ w2' := fun h => Finset.disjoint_left.mp hA2_Core hw2'_mem (h ▸ hu_in_C)
  have hne_u_y1 : u ≠ y1 := fun h => Finset.disjoint_left.mp hB1_Core hy1_mem (h ▸ hu_in_C)
  have hne_u_y1' : u ≠ y1' := fun h => Finset.disjoint_left.mp hB1_Core hy1'_mem (h ▸ hu_in_C)
  simp only [ring, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · exact hua1.ne h
  · exact hne_u_w1 h
  · exact hne_u_y1 h
  · exact hne_u_w2 h
  · exact hua2.ne h
  · exact hne_u_w2' h
  · exact hne_u_y1' h
  · exact hne_u_w1' h

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G _ _ r h10 h15 _hconn hreg _hbr _h36 hc4 _hex hall hc3 hc5 _h14
  have hno3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
    intro a b c hab hbc hca
    exact hc3 ⟨copy_of_ring G [a, b, c] (by simp)
      (by simp [hab.ne, hca.ne.symm, hbc.ne]) (by simp [hab, hbc]) (by simpa using hca)⟩
  have hno4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y := by
    intro a x b y h1 h2 h3 h4
    by_contra h
    push Not at h
    exact hc4 ⟨copy_of_ring G [a, x, b, y] (by simp)
      (by simp [h1.ne, h.1, h4.ne.symm, h2.ne, h.2, h3.ne])
      (by simp [h1, h2, h3]) (by simpa using h4)⟩
  have hno5 : ∀ a b x y z, G.Adj a b → G.Adj b x → G.Adj x y → G.Adj y z → ¬ G.Adj z a := by
    intro a b x y z hab hbx hxy hyz hza
    have hax : a ≠ x := by rintro rfl; exact hno3 a y z hxy hyz hza
    have hay : a ≠ y := by rintro rfl; exact hno3 a b x hab hbx hxy
    have haz : a ≠ z := (G.ne_of_adj hza).symm
    have hby : b ≠ y := by rintro rfl; exact hno3 a b z hab hyz hza
    have hbz : b ≠ z := by rintro rfl; exact hno3 b x y hbx hxy hyz
    have hxz : x ≠ z := by rintro rfl; exact hno3 a b x hab hbx hza
    exact hc5 ⟨copy_of_ring G [a, b, x, y, z] (by simp)
      (by simp [hab.ne, hax, hay, haz, hbx.ne, hby, hbz, hxy.ne, hxz, hyz.ne])
      (by simp [hab, hbx, hxy, hyz]) (by simpa using hza)⟩
  obtain ⟨c, hc⟩ := cubic_girth6_cap15_copy8_avoiding V G r h10 h15 hreg hno3 hno4 hno5
  exact (hc (hall 3 (by decide) c)).elim

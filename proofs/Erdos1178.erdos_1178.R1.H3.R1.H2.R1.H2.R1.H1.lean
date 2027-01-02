import OMAReductions.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1_H2_R1
import Mathlib
/-! A finite packing lemma. For k=floor((e-1)/4), a block has at
most k neighbors including itself if adjacency requires agreement on
at least four vertices, or three vertices when e is a multiple of four.
For a partial final block, linearity permits taking i edges that add at
most i new vertices, for i=1,2,3. We then take a maximal separated family.
The argument also applies without a coloring or a specified center.

The small-cover and maximal-family arguments build on the earlier reductions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4424a6bf8ff85683cc1e0be15679658ce75d27f9/reductions/Erdos1178.erdos_1178.R1.H3.R1.lean (via LTS Wiki)
-/
section
open Finset
variable {V : Type} [DecidableEq V]

theorem partialBlock (C : Finset (Finset V)) (S : Finset V)
    (lin : C.IsLinearHypergraph) (four : C.card=4)
    (three : (C.biUnion id \ S).card ≤ 3) (r : ℕ) (lr : r ≤ 3) :
    ∃ T ⊆ C, T.card=r ∧ (T.biUnion id \ S).card ≤ r := by
  have sub {T} (st : T ⊆ C) : T.biUnion id \ S ⊆ C.biUnion id \ S :=
    sdiff_subset_sdiff_left S (biUnion_subset_biUnion_of_subset_left _ st)
  interval_cases r
  · exact ⟨∅,empty_subset _,rfl,by simp⟩
  · obtain ⟨a,ha,le⟩ : ∃ a ∈ C, (a \ S).card ≤ 1 := by
      by_contra! h
      have dis : (C : Set (Finset V)).PairwiseDisjoint fun a => (a \ S).powersetCard 2 := by
        intro a ha b hb ne
        refine disjoint_left.mpr fun t ta tb => ?_
        obtain ⟨ta,ct⟩ := mem_powersetCard.mp ta
        have := card_le_card (subset_inter (ta.trans sdiff_subset)
          ((mem_powersetCard.mp tb).1.trans sdiff_subset))
        have := lin ha hb ne
        omega
      have := (card_le_card_biUnion dis fun a ha => powersetCard_nonempty.mpr (h a ha)).trans
        (card_le_card (t := (C.biUnion id \ S).powersetCard 2) <| biUnion_subset.mpr fun a ha =>
          powersetCard_mono (sdiff_subset_sdiff_left S (subset_biUnion_of_mem id ha)))
      rw [card_powersetCard,four] at this
      exact absurd (this.trans (Nat.choose_le_choose 2 three)) (by decide)
    exact ⟨{a},singleton_subset_iff.mpr ha,rfl,by simpa⟩
  · by_cases sm : (C.biUnion id \ S).card ≤ 2
    · obtain ⟨T,st,ct⟩ := exists_subset_card_eq (show 2≤C.card by omega)
      exact ⟨T,st,ct,(card_le_card (sub st)).trans sm⟩
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (not_le.mp (mt (le_trans · one_le_two) sm))
    obtain ⟨v,hv,big⟩ : ∃ v ∈ C.biUnion id \ S, 2 ≤ (C.filter (v ∉ ·)).card := by
      by_contra! bad
      have : (C.filter fun a => x ∈ a ∧ y ∈ a).card ≤ 1 := card_le_one.mpr fun a ha b hb => by
        by_contra ab
        rw [mem_filter] at ha hb
        exact xy (card_le_one.mp (lin ha.1 hb.1 ab) x (by simp [*]) y (by simp [*]))
      have := C.card_filter_add_card_filter_not fun a => x ∈ a ∧ y ∈ a
      simp only [not_and_or,filter_or] at this
      have := card_union_le (C.filter (x ∉ ·)) (C.filter (y ∉ ·))
      have := bad x hx
      have := bad y hy
      omega
    obtain ⟨T,ht,ct⟩ := exists_subset_card_eq big
    have st := ht.trans (filter_subset _ _)
    refine ⟨T,st,ct,Nat.le_of_lt_succ ((card_lt_card ((ssubset_iff_of_subset (sub st)).mpr
      ⟨v,hv,fun h => ?_⟩)).trans_le three)⟩
    obtain ⟨a,ha,x⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
    exact (mem_filter.mp (ht ha)).2 x
  · obtain ⟨T,st,ct⟩ := exists_subset_card_eq (show 3≤C.card by omega)
    exact ⟨T,st,ct,(card_le_card (sub st)).trans three⟩

theorem packed {D E : Finset (Finset (Finset V))} (h : (D : Set (Finset (Finset V))).Pairwise Disjoint)
    (sz : ∀ B∈D, B.card=4 ∧ (B.biUnion id).card=7) (sub : E ⊆ D) :
    (E.biUnion id).card = E.card*4 :=
  (card_biUnion (h.mono sub)).trans (sum_const_nat fun B hB => (sz B (sub hB)).1)

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ e D G big room lin free pack dis sz
  classical
  let z := if 4 ∣ e then 3 else 4
  have zb : 3 ≤ z ∧ z ≤ 4 := by dsimp [z];split <;> omega
  obtain ⟨E,mx⟩ := exists_maximal (s := D.powerset.filter fun E : Finset (Finset (Finset V)) =>
    (E : Set (Finset (Finset V))).Pairwise fun B C => (B.biUnion id ∩ C.biUnion id).card < z) ⟨∅,by simp⟩
  obtain ⟨ed,sp⟩ := mem_filter.mp mx.1
  have sub := mem_powerset.mp ed
  refine ⟨E,sub,?_,sp⟩
  let near (B : Finset (Finset V)) := D.filter fun C => z ≤ (B.biUnion id ∩ C.biUnion id).card
  have covers : D ⊆ E.biUnion near := by
    intro C hc
    by_contra miss
    have low : ∀ B ∈ E, (B.biUnion id ∩ C.biUnion id).card < z := fun B hb =>
      lt_of_not_ge fun high => miss (mem_biUnion.mpr ⟨B,hb,mem_filter.mpr ⟨hc,high⟩⟩)
    have := low C (mx.2 (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hc sub),by
      rw [coe_insert]
      exact sp.insert fun B hb _ => ⟨by simpa only [inter_comm] using low B hb,low B hb⟩⟩)
      (subset_insert _ _) (mem_insert_self _ _))
    rw [inter_self,(sz _ hc).2] at this
    omega
  have bound : D.card ≤ E.card*((e-1)/4) := by
    refine (card_le_card covers).trans (card_biUnion_le_card_mul E near _ fun B hb => ?_)
    replace hb := sub hb
    let S := B.biUnion id
    have size : S.card=7 := (sz _ hb).2
    have bn : B ∈ near B := mem_filter.mpr ⟨hb,by simp only [inter_self,(sz _ hb).2];omega⟩
    have nd : near B ⊆ D := filter_subset _ _
    have ext (C) (h : C ∈ near B) : (C.biUnion id \ S).card ≤ 7-z := by
      obtain ⟨hc,hz : z ≤ (S ∩ C.biUnion id).card⟩ := mem_filter.mp h
      rw [card_sdiff,(sz _ hc).2]
      omega
    by_contra! h
    obtain ⟨F,bf,fn,cf⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr bn) (n := e/4)
      (by simp;omega) (by omega)
    rw [singleton_subset_iff] at bf
    have fd := fn.trans nd
    let A := F.biUnion id
    have ag : A ⊆ G := pack ▸ biUnion_subset_biUnion_of_subset_left id fd
    have ab : (A.biUnion id \ S).card ≤ (F.erase B).card*4 := by
      refine (card_le_card fun x hx => ?_).trans (card_biUnion_le_card_mul _ (fun C => C.biUnion id \ S) 4
        fun C hc => (ext C (fn (mem_of_mem_erase hc))).trans (by omega))
      simp only [A,S,mem_sdiff,mem_biUnion,mem_erase,id] at hx ⊢
      obtain ⟨⟨a,⟨C,hc,ac⟩,xa⟩,ns⟩ := hx
      exact ⟨C,⟨by rintro rfl; exact ns ⟨a,ac,xa⟩,hc⟩,⟨a,ac,xa⟩,ns⟩
    obtain ⟨T,tg,td,tc,ts⟩ : ∃ T ⊆ G, Disjoint A T ∧ T.card=e%4 ∧ (T.biUnion id \ S).card ≤ e%4 := by
      by_cases div : 4∣e
      · exact ⟨∅,empty_subset _,disjoint_empty_right _,by simp;omega,by simp⟩
      obtain ⟨C,hC,out⟩ := exists_mem_notMem_of_card_lt_card (show F.card < (near B).card by omega)
      have cg : C ⊆ G := pack ▸ subset_biUnion_of_mem id (nd hC)
      obtain ⟨T,st,tc,ts⟩ := partialBlock C S (fun _ ha _ ht => lin (cg ha) (cg ht))
        (sz _ (nd hC)).1 ((ext C hC).trans (by simp [z,div])) (e%4) (by omega)
      exact ⟨T,st.trans cg,((disjoint_biUnion_left _ _ _).mpr fun R hr =>
        dis (fd hr) (nd hC) (ne_of_mem_of_not_mem hr out)).mono_right st,tc,ts⟩
    have wc : (A ∪ T).card = e := by rw [card_union_of_disjoint td,packed dis sz fd];omega
    obtain ⟨U,su,uc⟩ := exists_superset_card_eq (show (S ∪ (A ∪ T).biUnion id).card ≤ e+3 by
      rw [union_comm,← card_sdiff_add_card,union_biUnion,union_sdiff_distrib]
      have := card_union_le (A.biUnion id \ S) (T.biUnion id \ S)
      have := card_erase_of_mem bf
      omega) room
    exact free ⟨U,uc,wc.ge.trans (card_le_card fun a ha => mem_filter.mpr ⟨union_subset ag tg ha,
      (subset_biUnion_of_mem id ha).trans (subset_union_right.trans su)⟩)⟩
  rw [← pack,packed dis sz subset_rfl,packed dis sz sub]
  exact (Nat.mul_le_mul_right 4 bound).trans_eq (by ring)
end

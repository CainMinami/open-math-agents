import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Proof of `Erdos64.erdos_64.R3.H1.R1.H1.R1.H1.R1.H1.R1.H1`:
Every cubic girth-≥ 5 C₈-free graph satisfies `13 ≤ |V|`, contradicting `|V| ≤ 12`.

Proof by 4-walk counting from an arbitrary root `s0 : V`:
- There are `3 * 2 * 2 * 2 = 24` non-backtracking walks of length 4 starting at `s0`.
- Since `G` is triangle-free and C₄-free, every such walk is a simple path ending in `V \ {s0}`.
- If two walks to the same endpoint `t` differ in both their 1st and 3rd vertices, their
  internal vertices are pairwise disjoint, giving a simple 8-cycle, contradicting `h8`.
- Hence for every `t ≠ s0`, all length-4 walks to `t` share either their 1st or 3rd vertex,
  giving at most 2 walks per endpoint.
- Summing yields `24 ≤ 2 * (|V| - 1)`, so `13 ≤ |V|`, contradicting `|V| ≤ 12`.
-/

open SimpleGraph Finset
open scoped Classical

private lemma common_neighbor_unique {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (h4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : V} (hab : a ≠ b)
    (hax : G.Adj a x) (hxb : G.Adj x b) (hay : G.Adj a y) (hyb : G.Adj y b) :
    x = y := by
  by_contra hxy
  have hx : x ∈ G.neighborFinset a ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G a x).mpr hax, (mem_neighborFinset G b x).mpr hxb.symm⟩
  have hy : y ∈ G.neighborFinset a ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset G a y).mpr hay, (mem_neighborFinset G b y).mpr hyb.symm⟩
  have hle := h4 a b hab
  have h2 : 2 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card := by
    have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
    exact hcard ▸ Finset.card_le_card hsub
  omega

private lemma no_c4 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (h4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False :=
  hbd (common_neighbor_unique G h4 hac hab hbc hda.symm hcd.symm)

private lemma mk_walk_cycle8 {V : Type} (G : SimpleGraph V) {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  let c : G.Walk v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h67 (.cons h70 .nil)))))))
  have hsup : c.support.tail.Nodup := by
    have hrot : ([v1, v2, v3, v4, v5, v6, v7, v0] : List V).Nodup := by
      have h1 : ([v0] ++ [v1, v2, v3, v4, v5, v6, v7] : List V).Nodup := hnd
      have h2 := (List.nodup_append.mp h1)
      exact List.nodup_append.mpr ⟨h2.2.1, h2.1, fun x hx y hy => (h2.2.2 y hy x hx).symm⟩
    simpa [c] using hrot
  have hedge : c.edges.Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨n01, n02, n03, n04, n05, n06, n07⟩,
                     ⟨n12, n13, n14, n15, n16, n17⟩,
                     ⟨n23, n24, n25, n26, n27⟩,
                     ⟨n34, n35, n36, n37⟩,
                     ⟨n45, n46, n47⟩,
                     ⟨n56, n57⟩,
                     ⟨n67, _⟩⟩
    simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff,
      not_false_eq_true]
    tauto
  refine ⟨v0, c, ?_, by simp [c]⟩
  rw [Walk.isCycle_def]
  exact ⟨⟨hedge⟩, by simp [c], hsup⟩

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ h12 hle _ _ _ hdeg h4 h8 h3
  exfalso
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s0⟩ := hne
  let step : V → V → Finset V := fun prev cur => (G.neighborFinset cur).erase prev
  have hstep_card : ∀ prev cur, G.Adj prev cur → (step prev cur).card = 2 := by
    intro prev cur hadj
    have hmem : prev ∈ G.neighborFinset cur := (mem_neighborFinset G cur prev).mpr hadj.symm
    rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree, hdeg cur]
  let W4 : Finset (V × V × V × V) :=
    (G.neighborFinset s0).biUnion fun x1 =>
      (step s0 x1).biUnion fun x2 =>
        (step x1 x2).biUnion fun x3 =>
          (step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩
  have hW4_mem : ∀ p : V × V × V × V, p ∈ W4 ↔
      G.Adj s0 p.1 ∧ G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2 ∧
      p.2.1 ≠ s0 ∧ p.2.2.1 ≠ p.1 ∧ p.2.2.2 ≠ p.2.1 := by
    rintro ⟨x1, x2, x3, x4⟩
    simp only [W4, step, Finset.mem_biUnion, Finset.mem_map, Finset.mem_erase,
      mem_neighborFinset]
    constructor
    · rintro ⟨a1, ha1, a2, ⟨ha2ne, ha2⟩, a3, ⟨ha3ne, ha3⟩, a4, ⟨ha4ne, ha4⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨e1, hEq⟩
      rcases Prod.mk.inj hEq with ⟨e2, hEq⟩
      rcases Prod.mk.inj hEq with ⟨e3, e4⟩
      subst e1; subst e2; subst e3; subst e4
      exact ⟨ha1, ha2, ha3, ha4, ha2ne, ha3ne, ha4ne⟩
    · rintro ⟨h01, h12, h23, h34, h20, h31, h42⟩
      exact ⟨x1, h01, x2, ⟨h20, h12⟩, x3, ⟨h31, h23⟩, x4, ⟨h42, h34⟩, rfl⟩
  have hW4_card : W4.card = 24 := by
    have hdisj1 : Set.PairwiseDisjoint (↑(G.neighborFinset s0) : Set V)
        (fun x1 => (step s0 x1).biUnion fun x2 =>
          (step x1 x2).biUnion fun x3 =>
            (step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpa hpb
      simp only [Finset.mem_biUnion, Finset.mem_map] at hpa hpb
      rcases hpa with ⟨_, _, _, _, _, _, rfl⟩
      rcases hpb with ⟨_, _, _, _, _, _, hEq⟩
      exact hab (congrArg Prod.fst hEq).symm
    rw [Finset.card_biUnion hdisj1]
    have hinner1 : ∀ x1 ∈ G.neighborFinset s0,
        ((step s0 x1).biUnion fun x2 =>
          (step x1 x2).biUnion fun x3 =>
            (step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩).card = 8 := by
      intro x1 hx1
      have h01 : G.Adj s0 x1 := (mem_neighborFinset G s0 x1).mp hx1
      have hdisj2 : Set.PairwiseDisjoint (↑(step s0 x1) : Set V)
          (fun x2 => (step x1 x2).biUnion fun x3 =>
            (step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩) := by
        intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpa hpb
        simp only [Finset.mem_biUnion, Finset.mem_map] at hpa hpb
        rcases hpa with ⟨_, _, _, _, rfl⟩
        rcases hpb with ⟨_, _, _, _, hEq⟩
        exact hab (congrArg (fun q => q.2.1) hEq).symm
      rw [Finset.card_biUnion hdisj2]
      have hinner2 : ∀ x2 ∈ step s0 x1,
          ((step x1 x2).biUnion fun x3 =>
            (step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩).card = 4 := by
        intro x2 hx2
        have h12 : G.Adj x1 x2 := (mem_neighborFinset G x1 x2).mp (Finset.mem_of_mem_erase hx2)
        have hdisj3 : Set.PairwiseDisjoint (↑(step x1 x2) : Set V)
            (fun x3 => (step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩) := by
          intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hpa hpb
          simp only [Finset.mem_map] at hpa hpb
          rcases hpa with ⟨_, _, rfl⟩
          rcases hpb with ⟨_, _, hEq⟩
          exact hab (congrArg (fun q => q.2.2.1) hEq).symm
        rw [Finset.card_biUnion hdisj3]
        have hinner3 : ∀ x3 ∈ step x1 x2,
            ((step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩).card = 2 := by
          intro x3 hx3
          have h23 : G.Adj x2 x3 := (mem_neighborFinset G x2 x3).mp (Finset.mem_of_mem_erase hx3)
          rw [Finset.card_map, hstep_card x2 x3 h23]
        rw [Finset.sum_congr rfl hinner3, Finset.sum_const, hstep_card x1 x2 h12]; rfl
      rw [Finset.sum_congr rfl hinner2, Finset.sum_const, hstep_card s0 x1 h01]; rfl
    rw [Finset.sum_congr rfl hinner1, Finset.sum_const, card_neighborFinset_eq_degree, hdeg s0]; rfl
  have hW4_simple : ∀ p ∈ W4,
      s0 ≠ p.1 ∧ s0 ≠ p.2.1 ∧ s0 ≠ p.2.2.1 ∧ s0 ≠ p.2.2.2 ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
      p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 := by
    intro ⟨x1, x2, x3, x4⟩ hp
    rcases (hW4_mem _).mp hp with ⟨h01, h12, h23, h34, h20, h31, h42⟩
    have h01_ne : s0 ≠ x1 := G.ne_of_adj h01
    have h12_ne : x1 ≠ x2 := G.ne_of_adj h12
    have h23_ne : x2 ≠ x3 := G.ne_of_adj h23
    have h34_ne : x3 ≠ x4 := G.ne_of_adj h34
    have h03_ne : s0 ≠ x3 := fun heq => h3 s0 x1 x2 h01 h12 (heq ▸ h23)
    have h14_ne : x1 ≠ x4 := fun heq => h3 x1 x2 x3 h12 h23 (heq ▸ h34)
    have h04_ne : s0 ≠ x4 := fun heq => no_c4 G h4 h01 h12 h23 (heq ▸ h34) h20.symm h31.symm
    exact ⟨h01_ne, h20.symm, h03_ne, h04_ne, h12_ne, h31.symm, h14_ne, h23_ne, h42.symm, h34_ne⟩
  have hno_match : ∀ p ∈ W4, ∀ q ∈ W4, p.2.2.2 = q.2.2.2 → p.1 ≠ q.1 → p.2.2.1 ≠ q.2.2.1 → False := by
    intro ⟨x1, x2, x3, t⟩ hp ⟨y1, y2, y3, t'⟩ hq ht h1 h3ne
    dsimp only at ht h1 h3ne
    subst ht
    rcases (hW4_mem _).mp hp with ⟨h01, h12, h23, h34, h20, h31, h42⟩
    rcases (hW4_mem _).mp hq with ⟨g01, g12, g23, g34, g20, g31, g42⟩
    rcases hW4_simple _ hp with ⟨s01, s02, s03, s04, s12, s13, s14, s23, s24, s34⟩
    rcases hW4_simple _ hq with ⟨r01, r02, r03, r04, r12, r13, r14, r23, r24, r34⟩
    have hx1y2 : x1 ≠ y2 := fun heq => h3 s0 y1 y2 g01 g12 (heq ▸ h01.symm)
    have hx1y3 : x1 ≠ y3 := fun heq => no_c4 G h4 g01 g12 g23 (heq ▸ h01.symm) g20.symm g31.symm
    have hx2y1 : x2 ≠ y1 := fun heq => h3 s0 x1 x2 h01 h12 (heq ▸ g01.symm)
    have hx2y2 : x2 ≠ y2 := fun heq => no_c4 G h4 h01 h12 (heq ▸ g12.symm) g01.symm s02 h1
    have hx2y3 : x2 ≠ y3 := fun heq => h3 x2 x3 t h23 h34 (heq ▸ g34.symm)
    have hx3y1 : x3 ≠ y1 := fun heq => no_c4 G h4 h01 h12 h23 (heq ▸ g01.symm) h20.symm h31.symm
    have hx3y2 : x3 ≠ y2 := fun heq => h3 y2 y3 t g23 g34 (heq ▸ h34.symm)
    have hnd : ([s0, x1, x2, x3, t, y3, y2, y1] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      refine ⟨⟨s01, s02, s03, s04, r03, r02, r01⟩,
              ⟨s12, s13, s14, hx1y3, hx1y2, h1⟩,
              ⟨s23, s24, hx2y3, hx2y2, hx2y1⟩,
              ⟨s34, h3ne, hx3y2, hx3y1⟩,
              ⟨r34.symm, r24.symm, r14.symm⟩,
              ⟨r23.symm, r13.symm⟩,
              ⟨r12.symm, not_false⟩⟩
    exact h8 (mk_walk_cycle8 G h01 h12 h23 h34 g34.symm g23.symm g12.symm g01.symm hnd)
  let F : V → Finset (V × V × V × V) := fun t => W4.filter (fun p => p.2.2.2 = t)
  have hF_le : ∀ t ∈ (Finset.univ : Finset V).erase s0, (F t).card ≤ 2 := by
    intro t _
    by_cases hempty : (F t).Nonempty
    · rcases hempty with ⟨p0, hp0⟩
      have hp0W : p0 ∈ W4 := (Finset.mem_filter.mp hp0).1
      have hp0t : p0.2.2.2 = t := (Finset.mem_filter.mp hp0).2
      have hrow_or_col : (∀ p ∈ F t, p.1 = p0.1) ∨ (∀ p ∈ F t, p.2.2.1 = p0.2.2.1) := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨⟨p, hp, hp1⟩, ⟨q, hq, hq3⟩⟩
        have hpW : p ∈ W4 := (Finset.mem_filter.mp hp).1
        have hpt : p.2.2.2 = t := (Finset.mem_filter.mp hp).2
        have hqW : q ∈ W4 := (Finset.mem_filter.mp hq).1
        have hqt : q.2.2.2 = t := (Finset.mem_filter.mp hq).2
        have hp3 : p.2.2.1 = p0.2.2.1 := by
          by_contra hne3
          exact hno_match p hpW p0 hp0W (hpt.trans hp0t.symm) hp1 hne3
        have hq1 : q.1 = p0.1 := by
          by_contra hne1
          exact hno_match q hqW p0 hp0W (hqt.trans hp0t.symm) hne1 hq3
        exact hno_match p hpW q hqW (hpt.trans hqt.symm) (hq1.symm ▸ hp1) (hp3.symm ▸ hq3.symm)
      rcases hrow_or_col with hrow | hcol
      · have h01 : G.Adj s0 p0.1 := ((hW4_mem p0).mp hp0W).1
        calc (F t).card
            ≤ (step s0 p0.1).card := by
              apply Finset.card_le_card_of_injOn (fun p => p.2.1)
              · intro p hp
                have hpW := (Finset.mem_filter.mp hp).1
                rcases (hW4_mem p).mp hpW with ⟨_, h12, _, _, h20, _, _⟩
                rw [hrow p hp] at h12
                exact Finset.mem_erase.mpr ⟨h20, (mem_neighborFinset G p0.1 p.2.1).mpr h12⟩
              · intro p hp q hq heq
                dsimp only at heq
                have hpW := (Finset.mem_filter.mp hp).1
                have hpt := (Finset.mem_filter.mp hp).2
                have hqW := (Finset.mem_filter.mp hq).1
                have hqt := (Finset.mem_filter.mp hq).2
                have h1eq : p.1 = q.1 := (hrow p hp).trans (hrow q hq).symm
                have h4eq : p.2.2.2 = q.2.2.2 := hpt.trans hqt.symm
                have hp23 := ((hW4_mem p).mp hpW).2.2.1
                have hp34 := ((hW4_mem p).mp hpW).2.2.2.1
                have hq23 := ((hW4_mem q).mp hqW).2.2.1
                have hq34 := ((hW4_mem q).mp hqW).2.2.2.1
                have hp24 : p.2.1 ≠ p.2.2.2 := (hW4_simple p hpW).2.2.2.2.2.2.2.2.1
                have h3eq : p.2.2.1 = q.2.2.1 :=
                  common_neighbor_unique G h4 hp24 hp23 hp34 (heq ▸ hq23) (h4eq ▸ hq34)
                rcases p with ⟨p1, p2, p3, p4⟩
                rcases q with ⟨q1, q2, q3, q4⟩
                simp only [Prod.mk.injEq] at h1eq heq h3eq h4eq ⊢
                exact ⟨h1eq, heq, h3eq, h4eq⟩
          _ = 2 := hstep_card s0 p0.1 h01
      · have h34 : G.Adj p0.2.2.1 t := hp0t ▸ ((hW4_mem p0).mp hp0W).2.2.2.1
        calc (F t).card
            ≤ (step t p0.2.2.1).card := by
              apply Finset.card_le_card_of_injOn (fun p => p.2.1)
              · intro p hp
                have hpW := (Finset.mem_filter.mp hp).1
                have hpt := (Finset.mem_filter.mp hp).2
                rcases (hW4_mem p).mp hpW with ⟨_, _, h23, _, _, _, h42⟩
                rw [hcol p hp] at h23
                rw [hpt] at h42
                exact Finset.mem_erase.mpr ⟨h42.symm, (mem_neighborFinset G p0.2.2.1 p.2.1).mpr h23.symm⟩
              · intro p hp q hq heq
                dsimp only at heq
                have hpW := (Finset.mem_filter.mp hp).1
                have hpt := (Finset.mem_filter.mp hp).2
                have hqW := (Finset.mem_filter.mp hq).1
                have hqt := (Finset.mem_filter.mp hq).2
                have h3eq : p.2.2.1 = q.2.2.1 := (hcol p hp).trans (hcol q hq).symm
                have h4eq : p.2.2.2 = q.2.2.2 := hpt.trans hqt.symm
                have hp01 := ((hW4_mem p).mp hpW).1
                have hp12 := ((hW4_mem p).mp hpW).2.1
                have hq01 := ((hW4_mem q).mp hqW).1
                have hq12 := ((hW4_mem q).mp hqW).2.1
                have hs02 : s0 ≠ p.2.1 := (hW4_simple p hpW).2.1
                have h1eq : p.1 = q.1 :=
                  common_neighbor_unique G h4 hs02 hp01 hp12 hq01 (heq ▸ hq12)
                rcases p with ⟨p1, p2, p3, p4⟩
                rcases q with ⟨q1, q2, q3, q4⟩
                simp only [Prod.mk.injEq] at h1eq heq h3eq h4eq ⊢
                exact ⟨h1eq, heq, h3eq, h4eq⟩
          _ = 2 := hstep_card t p0.2.2.1 h34.symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; simp
  have hsum : W4.card = ∑ t ∈ (Finset.univ : Finset V).erase s0, (F t).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [F, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter]
      constructor
      · intro hp
        exact ⟨p.2.2.2, (hW4_simple p hp).2.2.2.1.symm, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩
        exact hp
    · intro t1 _ t2 _ hne
      change Disjoint (F t1) (F t2)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hle_sum : ∑ t ∈ (Finset.univ : Finset V).erase s0, (F t).card ≤
      ∑ _t ∈ (Finset.univ : Finset V).erase s0, 2 :=
    Finset.sum_le_sum hF_le
  have hcard_erase : ((Finset.univ : Finset V).erase s0).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s0), Finset.card_univ]
  rw [Finset.sum_const, smul_eq_mul, hcard_erase] at hle_sum
  omega

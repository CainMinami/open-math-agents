import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1

/-!
Proof of `Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R2.H1.R1.H2.R1.H1`:
Every finite 4-regular girth-≥ 5 graph on `|V| ≤ 36` vertices contains a 8-cycle.

Proof by 4-walk counting from an arbitrary root `s0 : V`:
- There are `4 * 3 * 3 * 3 = 108` non-backtracking walks of length 4 starting at `s0`.
- Since `Q` has no `C_3` or `C_4`, every such walk is a simple path ending in `V \ {s0}`.
- If two walks to the same endpoint `t` differ in both their 1st and 3rd vertices, their
  internal vertices are pairwise disjoint (each collision gives a `C_3` or `C_4`), producing
  an 8-cycle.
- Hence assuming `¬ (cycleGraph 8 ⊑ Q)`, for each `t ≠ s0`, all length-4 walks to `t` share
  either their 1st vertex `a0` or their 3rd vertex `c0`, giving at most 3 walks per endpoint.
- Summing gives `108 ≤ 3 * (|V| - 1)`, so `37 ≤ |V|`, contradicting `|V| ≤ 36`.
-/

open SimpleGraph Finset
open scoped Classical

private lemma mk_copy_cycle3 {V : Type} (Q : SimpleGraph V) {a b c : V}
    (hab : Q.Adj a b) (hbc : Q.Adj b c) (hca : Q.Adj c a) :
    cycleGraph 3 ⊑ Q := by
  have hab_ne : a ≠ b := Q.ne_of_adj hab
  have hbc_ne : b ≠ c := Q.ne_of_adj hbc
  have hca_ne : c ≠ a := Q.ne_of_adj hca
  let f : Fin 3 → V := ![a, b, c]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first | exact absurd hij hab_ne | exact absurd hij hca_ne.symm
                    | exact absurd hij hab_ne.symm | exact absurd hij hbc_ne
                    | exact absurd hij hca_ne | exact absurd hij hbc_ne.symm
  have hf_adj : ∀ {i j : Fin 3}, (cycleGraph 3).Adj i j → Q.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, cycleGraph_adj] at hij ⊢
    all_goals first | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hca | exact hca.symm
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

private lemma mk_copy_cycle4 {V : Type} (Q : SimpleGraph V) {a b c d : V}
    (hab : Q.Adj a b) (hbc : Q.Adj b c) (hcd : Q.Adj c d) (hda : Q.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    cycleGraph 4 ⊑ Q := by
  have hab_ne : a ≠ b := Q.ne_of_adj hab
  have hbc_ne : b ≠ c := Q.ne_of_adj hbc
  have hcd_ne : c ≠ d := Q.ne_of_adj hcd
  have hda_ne : d ≠ a := Q.ne_of_adj hda
  let f : Fin 4 → V := ![a, b, c, d]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij hab_ne | exact absurd hij hab_ne.symm
      | exact absurd hij hbc_ne | exact absurd hij hbc_ne.symm
      | exact absurd hij hcd_ne | exact absurd hij hcd_ne.symm
      | exact absurd hij hda_ne | exact absurd hij hda_ne.symm
      | exact absurd hij hac | exact absurd hij hac.symm
      | exact absurd hij hbd | exact absurd hij hbd.symm
  have hf_adj : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → Q.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, cycleGraph_adj] at hij ⊢
    all_goals first | contradiction | exact hab | exact hab.symm | exact hbc | exact hbc.symm
                    | exact hcd | exact hcd.symm | exact hda | exact hda.symm
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

private lemma mk_copy_cycle8 {V : Type} (Q : SimpleGraph V) {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : Q.Adj v0 v1) (h12 : Q.Adj v1 v2) (h23 : Q.Adj v2 v3) (h34 : Q.Adj v3 v4)
    (h45 : Q.Adj v4 v5) (h56 : Q.Adj v5 v6) (h67 : Q.Adj v6 v7) (h70 : Q.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    cycleGraph 8 ⊑ Q := by
  let f : Fin 8 → V := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hnd_get : ∀ a b : Fin 8, ([v0, v1, v2, v3, v4, v5, v6, v7] : List V)[a.val] =
        ([v0, v1, v2, v3, v4, v5, v6, v7] : List V)[b.val] → a = b := by
      intro a b h
      exact Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) h))
    apply hnd_get i j
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> exact hij
  have hf_adj : ∀ {i j : Fin 8}, (cycleGraph 8).Adj i j → Q.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f, cycleGraph_adj] at hij ⊢
    all_goals first
      | exact h01 | exact h01.symm | exact h12 | exact h12.symm
      | exact h23 | exact h23.symm | exact h34 | exact h34.symm
      | exact h45 | exact h45.symm | exact h56 | exact h56.symm
      | exact h67 | exact h67.symm | exact h70 | exact h70.symm
      | (exfalso; revert hij; decide)
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

private lemma no_c3 {V : Type} (Q : SimpleGraph V) (h3 : ¬ (cycleGraph 3 ⊑ Q))
    {a b c : V} (hab : Q.Adj a b) (hbc : Q.Adj b c) (hca : Q.Adj c a) : False :=
  h3 (mk_copy_cycle3 Q hab hbc hca)

private lemma no_c4 {V : Type} (Q : SimpleGraph V) (h4 : ¬ (cycleGraph 4 ⊑ Q))
    {a b c d : V} (hab : Q.Adj a b) (hbc : Q.Adj b c) (hcd : Q.Adj c d) (hda : Q.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False :=
  h4 (mk_copy_cycle4 Q hab hbc hcd hda hac hbd)

private lemma common_neighbor_unique {V : Type} (Q : SimpleGraph V)
    (h4 : ¬ (cycleGraph 4 ⊑ Q)) {a b x y : V}
    (hab : a ≠ b) (hax : Q.Adj a x) (hxb : Q.Adj x b) (hay : Q.Adj a y) (hyb : Q.Adj y b) :
    x = y := by
  by_contra hxy
  exact no_c4 Q h4 hax hxb hyb.symm hay.symm hab hxy

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro V _ Q _ _ hle hne hdeg h4 h3
  by_cases h8 : cycleGraph 8 ⊑ Q
  · exact ⟨3, by omega, h8⟩
  exfalso
  obtain ⟨s0⟩ := hne
  -- Build the Finset W4 of non-backtracking walks of length 4 from s0
  let step : V → V → Finset V := fun prev cur => (Q.neighborFinset cur).erase prev
  have hstep_card : ∀ prev cur, Q.Adj prev cur → (step prev cur).card = 3 := by
    intro prev cur hadj
    have hmem : prev ∈ Q.neighborFinset cur := (mem_neighborFinset Q cur prev).mpr hadj.symm
    rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree, hdeg cur]
  let W4 : Finset (V × V × V × V) :=
    (Q.neighborFinset s0).biUnion fun x1 =>
      (step s0 x1).biUnion fun x2 =>
        (step x1 x2).biUnion fun x3 =>
          (step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩
  have hW4_mem : ∀ p : V × V × V × V, p ∈ W4 ↔
      Q.Adj s0 p.1 ∧ Q.Adj p.1 p.2.1 ∧ Q.Adj p.2.1 p.2.2.1 ∧ Q.Adj p.2.2.1 p.2.2.2 ∧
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
  -- Exact cardinality |W4| = 108
  have hW4_card : W4.card = 108 := by
    have hdisj1 : Set.PairwiseDisjoint (↑(Q.neighborFinset s0) : Set V)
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
    have hinner1 : ∀ x1 ∈ Q.neighborFinset s0,
        ((step s0 x1).biUnion fun x2 =>
          (step x1 x2).biUnion fun x3 =>
            (step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩).card = 27 := by
      intro x1 hx1
      have h01 : Q.Adj s0 x1 := (mem_neighborFinset Q s0 x1).mp hx1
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
            (step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩).card = 9 := by
        intro x2 hx2
        have h12 : Q.Adj x1 x2 := (mem_neighborFinset Q x1 x2).mp (Finset.mem_of_mem_erase hx2)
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
            ((step x2 x3).map ⟨fun x4 => (x1, x2, x3, x4), fun a b h => by simpa using h⟩).card = 3 := by
          intro x3 hx3
          have h23 : Q.Adj x2 x3 := (mem_neighborFinset Q x2 x3).mp (Finset.mem_of_mem_erase hx3)
          rw [Finset.card_map, hstep_card x2 x3 h23]
        rw [Finset.sum_congr rfl hinner3, Finset.sum_const, hstep_card x1 x2 h12]; rfl
      rw [Finset.sum_congr rfl hinner2, Finset.sum_const, hstep_card s0 x1 h01]; rfl
    rw [Finset.sum_congr rfl hinner1, Finset.sum_const, card_neighborFinset_eq_degree, hdeg s0]; rfl
  -- Every walk in W4 is a simple path (5 distinct vertices)
  have hW4_simple : ∀ p ∈ W4,
      s0 ≠ p.1 ∧ s0 ≠ p.2.1 ∧ s0 ≠ p.2.2.1 ∧ s0 ≠ p.2.2.2 ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
      p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 := by
    intro ⟨x1, x2, x3, x4⟩ hp
    rcases (hW4_mem _).mp hp with ⟨h01, h12, h23, h34, h20, h31, h42⟩
    have h01_ne : s0 ≠ x1 := Q.ne_of_adj h01
    have h12_ne : x1 ≠ x2 := Q.ne_of_adj h12
    have h23_ne : x2 ≠ x3 := Q.ne_of_adj h23
    have h34_ne : x3 ≠ x4 := Q.ne_of_adj h34
    have h03_ne : s0 ≠ x3 := fun heq => no_c3 Q h3 h01 h12 (heq ▸ h23)
    have h14_ne : x1 ≠ x4 := fun heq => no_c3 Q h3 h12 h23 (heq ▸ h34)
    have h04_ne : s0 ≠ x4 := fun heq => no_c4 Q h4 h01 h12 h23 (heq ▸ h34) h20.symm h31.symm
    exact ⟨h01_ne, h20.symm, h03_ne, h04_ne, h12_ne, h31.symm, h14_ne, h23_ne, h42.symm, h34_ne⟩
  -- No two walks to the same endpoint t can differ in both x1 and x3
  have hno_match : ∀ p ∈ W4, ∀ q ∈ W4, p.2.2.2 = q.2.2.2 → p.1 ≠ q.1 → p.2.2.1 ≠ q.2.2.1 → False := by
    intro ⟨x1, x2, x3, t⟩ hp ⟨y1, y2, y3, t'⟩ hq ht h1 h3ne
    dsimp only at ht h1 h3ne
    subst ht
    rcases (hW4_mem _).mp hp with ⟨h01, h12, h23, h34, h20, h31, h42⟩
    rcases (hW4_mem _).mp hq with ⟨g01, g12, g23, g34, g20, g31, g42⟩
    rcases hW4_simple _ hp with ⟨s01, s02, s03, s04, s12, s13, s14, s23, s24, s34⟩
    rcases hW4_simple _ hq with ⟨r01, r02, r03, r04, r12, r13, r14, r23, r24, r34⟩
    have hx1y2 : x1 ≠ y2 := fun heq => no_c3 Q h3 g01 g12 (heq ▸ h01.symm)
    have hx1y3 : x1 ≠ y3 := fun heq => no_c4 Q h4 g01 g12 g23 (heq ▸ h01.symm) g20.symm g31.symm
    have hx2y1 : x2 ≠ y1 := fun heq => no_c3 Q h3 h01 h12 (heq ▸ g01.symm)
    have hx2y2 : x2 ≠ y2 := fun heq => no_c4 Q h4 h01 h12 (heq ▸ g12.symm) g01.symm s02 h1
    have hx2y3 : x2 ≠ y3 := fun heq => no_c3 Q h3 h23 h34 (heq ▸ g34.symm)
    have hx3y1 : x3 ≠ y1 := fun heq => no_c4 Q h4 h01 h12 h23 (heq ▸ g01.symm) h20.symm h31.symm
    have hx3y2 : x3 ≠ y2 := fun heq => no_c3 Q h3 g23 g34 (heq ▸ h34.symm)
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
    exact h8 (mk_copy_cycle8 Q h01 h12 h23 h34 g34.symm g23.symm g12.symm g01.symm hnd)
  -- Fiber bound: for each t ≠ s0, |F(t)| ≤ 3
  let F : V → Finset (V × V × V × V) := fun t => W4.filter (fun p => p.2.2.2 = t)
  have hF_le : ∀ t ∈ (Finset.univ : Finset V).erase s0, (F t).card ≤ 3 := by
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
      · -- Row case: map p ↦ p.2.1 into step s0 p0.1 (card 3)
        have h01 : Q.Adj s0 p0.1 := ((hW4_mem p0).mp hp0W).1
        calc (F t).card
            ≤ (step s0 p0.1).card := by
              apply Finset.card_le_card_of_injOn (fun p => p.2.1)
              · intro p hp
                have hpW := (Finset.mem_filter.mp hp).1
                rcases (hW4_mem p).mp hpW with ⟨_, h12, _, _, h20, _, _⟩
                rw [hrow p hp] at h12
                exact Finset.mem_erase.mpr ⟨h20, (mem_neighborFinset Q p0.1 p.2.1).mpr h12⟩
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
                  common_neighbor_unique Q h4 hp24 hp23 hp34 (heq ▸ hq23) (h4eq ▸ hq34)
                rcases p with ⟨p1, p2, p3, p4⟩
                rcases q with ⟨q1, q2, q3, q4⟩
                simp only [Prod.mk.injEq] at h1eq heq h3eq h4eq ⊢
                exact ⟨h1eq, heq, h3eq, h4eq⟩
          _ = 3 := hstep_card s0 p0.1 h01
      · -- Column case: map p ↦ p.2.1 into step t p0.2.2.1 (card 3)
        have h34 : Q.Adj p0.2.2.1 t := hp0t ▸ ((hW4_mem p0).mp hp0W).2.2.2.1
        calc (F t).card
            ≤ (step t p0.2.2.1).card := by
              apply Finset.card_le_card_of_injOn (fun p => p.2.1)
              · intro p hp
                have hpW := (Finset.mem_filter.mp hp).1
                have hpt := (Finset.mem_filter.mp hp).2
                rcases (hW4_mem p).mp hpW with ⟨_, _, h23, _, _, _, h42⟩
                rw [hcol p hp] at h23
                rw [hpt] at h42
                exact Finset.mem_erase.mpr ⟨h42.symm, (mem_neighborFinset Q p0.2.2.1 p.2.1).mpr h23.symm⟩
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
                  common_neighbor_unique Q h4 hs02 hp01 hp12 hq01 (heq ▸ hq12)
                rcases p with ⟨p1, p2, p3, p4⟩
                rcases q with ⟨q1, q2, q3, q4⟩
                simp only [Prod.mk.injEq] at h1eq heq h3eq h4eq ⊢
                exact ⟨h1eq, heq, h3eq, h4eq⟩
          _ = 3 := hstep_card t p0.2.2.1 h34.symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; simp
  -- Sum fibers over univ.erase s0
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
      ∑ _t ∈ (Finset.univ : Finset V).erase s0, 3 :=
    Finset.sum_le_sum hF_le
  have hcard_erase : ((Finset.univ : Finset V).erase s0).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ s0), Finset.card_univ]
  rw [Finset.sum_const, smul_eq_mul, hcard_erase] at hle_sum
  omega

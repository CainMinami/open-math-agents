import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Closure of the ¬Θ(3,3,3) branch of the dense Θ(2,3,3) child (`20|V| < 3∑c6Ord`).
Proves `3 * ∑ c6Ord ≤ 20 * |V|` directly from 4-regularity, `¬C3, ¬C4, ¬C7, ¬C8, ¬C16`,
and `¬Θ(3,3,3)` (no `¬C5` or `W ∩ N2 = ∅` used):
- Lemma 1: `H(x)` has no 4-cycle (all `w_i = z_j` collisions killed by `¬C3,¬C4,¬C7,¬C8`),
  so `c6Ord(x) ≤ 8` and `c6Ord(x) = 8` forces a paw `H(x)` with 17 distinct vertices.
- Lemma 2: For a paw at `x` with triangle `{a,b,c}`, center `c`, pendant `d`,
  the 4th neighbor `za3` of `a` lies in no `C6` with `a` (via `C12`-edge replacement to `C16`),
  so `a, b, za3, zb3 ∉ S8`.
- Lemma 3: `za1, za2, zb1, zb2 ∉ S8` (via `C12`-edge replacement on `za1–wab` to `C16`).
- Discharging: `x` is the unique `S8`-neighbor of `a` and `b`, so `3|S8| ≤ |V|`,
  giving `3 * ∑ c6Ord ≤ 20 * |V|`.
-/

open SimpleGraph Finset
open scoped Classical

section DenseClosure

variable {V : Type} {M : SimpleGraph V}

-- Cycle embedding helpers (C4, C7, C8, C16)

private theorem squareOfCommonNeighbors {x y p q : V}
    (xy : x ≠ y) (pq : p ≠ q) (xp : M.Adj x p) (yp : M.Adj y p)
    (xq : M.Adj x q) (yq : M.Adj y q) :
    ∃ c : M.Walk x x, c.IsCycle ∧ c.length = 4 := by
  let c : M.Walk x x := .cons xp (.cons yp.symm (.cons yq (.cons xq.symm .nil)))
  refine ⟨c, ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [show c = _ from rfl, Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    simp [Walk.cons_isPath_iff, yp.ne.symm, pq, xp.ne.symm, yq.ne, xy.symm, xq.ne.symm]
  · exact (by decide : 3 ≤ 4)

private lemma shortSquare {a b c d : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (da : M.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ M := by
  obtain ⟨p, hp, hl⟩ := squareOfCommonNeighbors ac bd ab bc.symm da.symm cd
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, p, hp, hl⟩

private lemma cycle_of_fn {k : ℕ} [NeZero k] (v : Fin k → V) (hinj : Function.Injective v)
    (hadj : ∀ i : Fin k, M.Adj (v i) (v (i + 1)))
    (hnum : ∀ i j : Fin k, (cycleGraph k).Adj i j → j = i + 1 ∨ i = j + 1) :
    cycleGraph k ⊑ M := by
  let hom : cycleGraph k →g M := ⟨v, fun {i j} h => by
    rcases hnum i j h with hj | hi
    · rw [hj]; exact hadj i
    · rw [hi]; exact (hadj j).symm⟩
  exact ⟨hom.toCopy hinj⟩

private lemma sevenWithoutTriangles
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (v : Fin 7 → V) (edge : ∀ i : Fin 7, M.Adj (v i) (v (i + 1)))
    (turn : ∀ i : Fin 7, v i ≠ v (i + 2)) :
    cycleGraph 7 ⊑ M := by
  have three (i : Fin 7) : v i ≠ v (i + 3) := by
    have step : ∀ j : Fin 7, (j + 1) + 1 = j + 2 ∧ (j + 2) + 1 = j + 3 := by decide
    obtain ⟨s, t⟩ := step i
    have e := edge (i + 1); have e' := edge (i + 2)
    rw [s] at e; rw [t] at e'
    intro h; rw [← h] at e'
    exact tri _ _ _ (edge i) e e'
  have cases7 : ∀ i j : Fin 7, i ≠ j →
      j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 ∨ j = i + 3 ∨ i = j + 3 := by decide
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    rcases cases7 i j hne with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (edge i).ne hij
    · exact (edge j).ne hij.symm
    · exact turn i hij
    · exact turn j hij.symm
    · exact three i hij
    · exact three j hij.symm
  exact cycle_of_fn v hinj edge (by decide)

private lemma eightWithoutTriangles
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (v : Fin 8 → V) (edge : ∀ i : Fin 8, M.Adj (v i) (v (i + 1)))
    (turn : ∀ i : Fin 8, v i ≠ v (i + 2)) :
    cycleGraph 4 ⊑ M ∨ cycleGraph 8 ⊑ M := by
  have three (i : Fin 8) : v i ≠ v (i + 3) := by
    have step : ∀ j : Fin 8, (j + 1) + 1 = j + 2 ∧ (j + 2) + 1 = j + 3 := by decide
    obtain ⟨s, t⟩ := step i
    have e := edge (i + 1); have e' := edge (i + 2)
    rw [s] at e; rw [t] at e'
    intro h; rw [← h] at e'
    exact tri _ _ _ (edge i) e e'
  by_cases hinj : Function.Injective v
  · exact .inr (cycle_of_fn v hinj edge (by decide))
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    have cases8 : ∀ i j : Fin 8, i ≠ j →
        j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 ∨
        j = i + 3 ∨ i = j + 3 ∨ j = i + 4 := by decide
    rcases cases8 i j hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((edge i).ne hij).elim
    · exact ((edge j).ne hij.symm).elim
    · exact (turn i hij).elim
    · exact (turn j hij.symm).elim
    · exact (three i hij).elim
    · exact (three j hij.symm).elim
    · have hops : ∀ k : Fin 8,
          (k + 1) + 1 = k + 2 ∧ (k + 2) + 1 = k + 3 ∧ (k + 3) + 1 = k + 4 ∧ (k + 1) + 2 = k + 3 := by
        decide
      obtain ⟨h1, h2, h3, h4⟩ := hops i
      exact .inl (shortSquare (edge i) (h1 ▸ edge (i + 1)) (h2 ▸ edge (i + 2))
        (hij ▸ h3 ▸ edge (i + 3)) (turn i) (h4 ▸ turn (i + 1)))

private lemma c7_of_7
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no7 : ¬ cycleGraph 7 ⊑ M)
    {a0 a1 a2 a3 a4 a5 a6 : V}
    (e0 : M.Adj a0 a1) (e1 : M.Adj a1 a2) (e2 : M.Adj a2 a3) (e3 : M.Adj a3 a4)
    (e4 : M.Adj a4 a5) (e5 : M.Adj a5 a6) (e6 : M.Adj a6 a0)
    (t0 : a0 ≠ a2) (t1 : a1 ≠ a3) (t2 : a2 ≠ a4) (t3 : a3 ≠ a5)
    (t4 : a4 ≠ a6) (t5 : a5 ≠ a0) (t6 : a6 ≠ a1) : False := by
  let v : Fin 7 → V := ![a0, a1, a2, a3, a4, a5, a6]
  have he : ∀ i : Fin 7, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i <;> simpa [v] using ‹_›
  have ht : ∀ i : Fin 7, v i ≠ v (i + 2) := by
    intro i; fin_cases i <;> simpa [v] using ‹_›
  exact no7 (sevenWithoutTriangles tri v he ht)

private lemma c8_of_8
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {a0 a1 a2 a3 a4 a5 a6 a7 : V}
    (e0 : M.Adj a0 a1) (e1 : M.Adj a1 a2) (e2 : M.Adj a2 a3) (e3 : M.Adj a3 a4)
    (e4 : M.Adj a4 a5) (e5 : M.Adj a5 a6) (e6 : M.Adj a6 a7) (e7 : M.Adj a7 a0)
    (t0 : a0 ≠ a2) (t1 : a1 ≠ a3) (t2 : a2 ≠ a4) (t3 : a3 ≠ a5)
    (t4 : a4 ≠ a6) (t5 : a5 ≠ a7) (t6 : a6 ≠ a0) (t7 : a7 ≠ a1) : False := by
  let v : Fin 8 → V := ![a0, a1, a2, a3, a4, a5, a6, a7]
  have he : ∀ i : Fin 8, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i <;> simpa [v] using ‹_›
  have ht : ∀ i : Fin 8, v i ≠ v (i + 2) := by
    intro i; fin_cases i <;> simpa [v] using ‹_›
  rcases eightWithoutTriangles tri v he ht with h4 | h8
  · exact no4 h4
  · exact no8 h8

private lemma c16_of_list
    (no16 : ¬ cycleGraph 16 ⊑ M)
    (L : List V) (hlen : L.length = 16) (hnd : L.Nodup)
    (hadj : ∀ i : Fin 16, M.Adj (L[i.val]'(by omega)) (L[(i + 1 : Fin 16).val]'(by omega))) :
    False := by
  let v : Fin 16 → V := fun i => L[i.val]'(by omega)
  have hinj : Function.Injective v := by
    intro i j hij
    have h := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext h
  exact no16 (cycle_of_fn v hinj hadj (by decide))

-- Canonical layers and Θ(3,3,3)

private def NoTheta333 (M : SimpleGraph V) : Prop :=
  ¬ (∃ u v a1 a2 a3 b1 b2 b3 : V, u ≠ v ∧ ¬ M.Adj u v ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
      M.Adj u a1 ∧ M.Adj a1 b1 ∧ M.Adj b1 v ∧
      M.Adj u a2 ∧ M.Adj a2 b2 ∧ M.Adj b2 v ∧
      M.Adj u a3 ∧ M.Adj a3 b3 ∧ M.Adj b3 v)

variable [Fintype V] [DecidableRel M.Adj]

private noncomputable def N2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x

private noncomputable def N3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun w => ∃ z ∈ N2 M x, M.Adj z w ∧ ∀ p, M.Adj x p → M.Adj p z → w ≠ p

private noncomputable def D (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : Finset V :=
  (M.neighborFinset w) ∩ (N2 M x)

private noncomputable def c6Ord (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ w ∈ N3 M x, (D M x w).card * ((D M x w).card - 1)

private noncomputable def W (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (N3 M x).filter fun w => 2 ≤ (D M x w).card

private lemma mem_N2_iff (x z : V) :
    z ∈ N2 M x ↔ z ≠ x ∧ ∃ p, M.Adj x p ∧ M.Adj p z := by
  simp only [N2, mem_biUnion, mem_erase, M.mem_neighborFinset]
  constructor
  · rintro ⟨p, xp, zx, pz⟩; exact ⟨zx, p, xp, pz⟩
  · rintro ⟨zx, p, xp, pz⟩; exact ⟨p, xp, zx, pz⟩

private lemma uniqueCommon (no4 : ¬ cycleGraph 4 ⊑ M) {a b p q : V}
    (hab : a ≠ b) (ap : M.Adj a p) (bp : M.Adj b p) (aq : M.Adj a q) (bq : M.Adj b q) :
    p = q := by
  by_contra hpq
  exact no4 (shortSquare ap bp.symm bq aq.symm hab hpq)

private lemma N3_disjoint_N1 (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    Disjoint (N3 M x) (M.neighborFinset x) := by
  refine disjoint_left.mpr fun w hw h1 => ?_
  obtain ⟨_, z, hz, zw, hne⟩ := mem_filter.mp hw
  obtain ⟨zx, p, xp, pz⟩ := (mem_N2_iff x z).mp hz
  have xw := (M.mem_neighborFinset x w).mp h1
  exact hne p xp pz (uniqueCommon no4 zx.symm xw zw xp pz.symm)

private lemma x_not_mem_N3 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (x : V) :
    x ∉ N3 M x := by
  intro hx
  obtain ⟨_, z, hz, zx, _⟩ := mem_filter.mp hx
  obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz
  exact tri x p z xp pz zx

private lemma c6Ord_eq_triple_card (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card = c6Ord M x := by
  let S : Finset (V × V × V) := (N3 M x).biUnion fun w =>
    ((D M x w).offDiag).image fun p => (p.1, p.2, w)
  have heq : (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2) = S := by
    ext ⟨z₁, z₂, w⟩
    simp only [S, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, mem_offDiag,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hz1x, hz2x, hnxw, hp1, hp2, hz1w, hz2w⟩
      have hz1 : z₁ ∈ N2 M x := (mem_N2_iff x z₁).mpr ⟨hz1x, hp1⟩
      have hz2 : z₂ ∈ N2 M x := (mem_N2_iff x z₂).mpr ⟨hz2x, hp2⟩
      have hw3 : w ∈ N3 M x := mem_filter.mpr ⟨mem_univ _, z₁, hz1, hz1w, fun p xp _ hwp =>
        hnxw (hwp ▸ xp)⟩
      exact ⟨w, hw3, z₁, z₂, ⟨mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hz1w.symm, hz1⟩,
        mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hz2w.symm, hz2⟩, hne⟩, rfl, rfl, rfl⟩
    · rintro ⟨w', hw', a, b, ⟨ha, hb, hne⟩, rfl, rfl, rfl⟩
      have ha2 : a ∈ N2 M x := (mem_inter.mp ha).2
      have hb2 : b ∈ N2 M x := (mem_inter.mp hb).2
      obtain ⟨hax, hpa⟩ := (mem_N2_iff x a).mp ha2
      obtain ⟨hbx, hpb⟩ := (mem_N2_iff x b).mp hb2
      have haw : M.Adj a w' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1).symm
      have hbw : M.Adj b w' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1).symm
      have hnxw : ¬ M.Adj x w' := fun h =>
        (disjoint_left.mp (N3_disjoint_N1 no4 x) hw') ((M.mem_neighborFinset _ _).mpr h)
      exact ⟨hne, hax, hbx, hnxw, hpa, hpb, haw, hbw⟩
  have hdisj : ((N3 M x : Finset V) : Set V).PairwiseDisjoint fun w =>
      ((D M x w).offDiag).image fun p => (p.1, p.2, w) := by
    intro w₁ _ w₂ _ hne
    refine disjoint_left.mpr fun t ht₁ ht₂ => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp ht₁
    obtain ⟨_, _, h2⟩ := mem_image.mp ht₂
    exact hne (congrArg (fun u => u.2.2) h2).symm
  rw [heq, card_biUnion hdisj, c6Ord]
  refine sum_congr rfl fun w _ => ?_
  rw [card_image_of_injective _ (fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
  rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]

-- Basic Branch-Graph Facts under ¬C3, ¬C4, ¬C8, ¬Θ(3,3,3)

private lemma D_distinct_parents (no4 : ¬ cycleGraph 4 ⊑ M) {w z1 z2 p1 p2 : V}
    (hne : z1 ≠ z2) (p1z1 : M.Adj p1 z1) (p2z2 : M.Adj p2 z2)
    (wz1 : M.Adj w z1) (wz2 : M.Adj w z2) (hwp1 : w ≠ p1) : p1 ≠ p2 := by
  intro h; subst h
  exact no4 (shortSquare p1z1 wz1.symm wz2 p2z2.symm hwp1.symm hne)

private lemma D_card_le_two
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (noTh : NoTheta333 M)
    {x w : V} (hw : w ∈ N3 M x) : (D M x w).card ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ (D M x w).card := by omega
  obtain ⟨z1, hz1, z2, hz2, z3, hz3, h12, h13, h23⟩ := Finset.two_lt_card.mp (by omega : 2 < (D M x w).card)
  have hwx : x ≠ w := fun hxw => x_not_mem_N3 tri x (hxw ▸ hw)
  have hnxw : ¬ M.Adj x w := fun hxw =>
    (disjoint_left.mp (N3_disjoint_N1 no4 x) hw) ((M.mem_neighborFinset x w).mpr hxw)
  obtain ⟨wz1, hz1_2⟩ := mem_inter.mp hz1
  obtain ⟨wz2, hz2_2⟩ := mem_inter.mp hz2
  obtain ⟨wz3, hz3_2⟩ := mem_inter.mp hz3
  have aw1 : M.Adj w z1 := (M.mem_neighborFinset w z1).mp wz1
  have aw2 : M.Adj w z2 := (M.mem_neighborFinset w z2).mp wz2
  have aw3 : M.Adj w z3 := (M.mem_neighborFinset w z3).mp wz3
  obtain ⟨_, p1, xp1, p1z1⟩ := (mem_N2_iff x z1).mp hz1_2
  obtain ⟨_, p2, xp2, p2z2⟩ := (mem_N2_iff x z2).mp hz2_2
  obtain ⟨_, p3, xp3, p3z3⟩ := (mem_N2_iff x z3).mp hz3_2
  have hwp1 : w ≠ p1 := fun h => hnxw (h ▸ xp1)
  have hwp2 : w ≠ p2 := fun h => hnxw (h ▸ xp2)
  have hp12 : p1 ≠ p2 := D_distinct_parents no4 h12 p1z1 p2z2 aw1 aw2 hwp1
  have hp13 : p1 ≠ p3 := D_distinct_parents no4 h13 p1z1 p3z3 aw1 aw3 hwp1
  have hp23 : p2 ≠ p3 := D_distinct_parents no4 h23 p2z2 p3z3 aw2 aw3 hwp2
  exact noTh ⟨x, w, p1, p2, p3, z1, z2, z3, hwx, hnxw, hp12, hp13, hp23,
    xp1, p1z1, aw1.symm, xp2, p2z2, aw2.symm, xp3, p3z3, aw3.symm⟩

private lemma c6Ord_eq_two_mul_W
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (noTh : NoTheta333 M) (x : V) :
    c6Ord M x = 2 * (W M x).card := by
  rw [c6Ord, W]
  have hsum : ∑ w ∈ N3 M x, (D M x w).card * ((D M x w).card - 1) =
      ∑ w ∈ (N3 M x).filter (fun w => 2 ≤ (D M x w).card), 2 := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun w hw => ?_
    have hle := D_card_le_two tri no4 noTh hw
    split_ifs with h2
    · have heq : (D M x w).card = 2 := by omega
      rw [heq]
    · have hlt : (D M x w).card ≤ 1 := by omega
      interval_cases (D M x w).card <;> simp
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

-- HEdge M x p q: branch pair {p, q} has a witness w ∈ W M x
private def HEdge (M : SimpleGraph V) (x p q : V) : Prop :=
  p ≠ q ∧ M.Adj x p ∧ M.Adj x q ∧
    ∃ w z1 z2 : V, w ≠ x ∧ ¬ M.Adj x w ∧ z1 ≠ x ∧ z2 ≠ x ∧
      M.Adj p z1 ∧ M.Adj q z2 ∧ M.Adj z1 w ∧ M.Adj z2 w

private lemma HEdge.symm {x p q : V} (h : HEdge M x p q) : HEdge M x q p := by
  obtain ⟨hpq, xp, xq, w, z1, z2, hwx, hnxw, hz1, hz2, pz1, qz2, z1w, z2w⟩ := h
  exact ⟨hpq.symm, xq, xp, w, z2, z1, hwx, hnxw, hz2, hz1, qz2, pz1, z2w, z1w⟩

private lemma W_bp_unique
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (noTh : NoTheta333 M)
    {x p q w1 w2 z1 y1 z2 y2 : V}
    (hpq : p ≠ q) (xp : M.Adj x p) (xq : M.Adj x q)
    (hnxw1 : ¬ M.Adj x w1) (hnxw2 : ¬ M.Adj x w2)
    (hz1 : z1 ≠ x) (hy1 : y1 ≠ x) (hz2 : z2 ≠ x) (hy2 : y2 ≠ x)
    (pz1 : M.Adj p z1) (qy1 : M.Adj q y1) (z1w1 : M.Adj z1 w1) (y1w1 : M.Adj y1 w1)
    (pz2 : M.Adj p z2) (qy2 : M.Adj q y2) (z2w2 : M.Adj z2 w2) (y2w2 : M.Adj y2 w2) :
    w1 = w2 := by
  by_contra hw12
  by_cases hzz : z1 = z2
  · subst hzz
    have hy12 : y1 ≠ y2 := fun h => by
      subst h; exact no4 (shortSquare z1w1 y1w1.symm y2w2 z2w2.symm (fun h' => by
        subst h'; exact no4 (shortSquare xp pz1 qy1.symm xq.symm hz1.symm hpq)) hw12)
    have hqz1 : q ≠ z1 := fun h => tri x p q xp (h ▸ pz1) xq.symm
    have hnqz1 : ¬ M.Adj q z1 := fun h => no4 (shortSquare xp pz1 h.symm xq.symm hz1.symm hpq)
    exact noTh ⟨q, z1, x, y1, y2, p, w1, w2, hqz1, hnqz1,
      hy1.symm, hy2.symm, hy12,
      xq.symm, xp, pz1, qy1, y1w1, z1w1.symm, qy2, y2w2, z2w2.symm⟩
  · by_cases hyy : y1 = y2
    · subst hyy
      have hpy1 : p ≠ y1 := fun h => tri x q p xq (h ▸ qy1) xp.symm
      have hnpy1 : ¬ M.Adj p y1 := fun h => no4 (shortSquare xq qy1 h.symm xp.symm hy1.symm hpq.symm)
      exact noTh ⟨p, y1, x, z1, z2, q, w1, w2, hpy1, hnpy1,
        hz1.symm, hz2.symm, hzz,
        xp.symm, xq, qy1, pz1, z1w1, y1w1.symm, pz2, z2w2, y2w2.symm⟩
    · -- C8: p - z1 - w1 - y1 - q - y2 - w2 - z2 - p
      have hw1p : p ≠ w1 := fun h => hnxw1 (h ▸ xp)
      have hw1q : q ≠ w1 := fun h => hnxw1 (h ▸ xq)
      have hw2p : p ≠ w2 := fun h => hnxw2 (h ▸ xp)
      have hw2q : q ≠ w2 := fun h => hnxw2 (h ▸ xq)
      have hz1y1 : z1 ≠ y1 := fun h => by
        subst h; exact no4 (shortSquare xp pz1 qy1.symm xq.symm hz1.symm hpq)
      have hz2y2 : z2 ≠ y2 := fun h => by
        subst h; exact no4 (shortSquare xp pz2 qy2.symm xq.symm hz2.symm hpq)
      exact c8_of_8 tri no4 no8
        pz1 z1w1 y1w1.symm qy1.symm qy2 y2w2 z2w2.symm pz2.symm
        hw1p hz1y1 hw1q.symm hyy hw2q hz2y2.symm hw2p.symm (Ne.symm hzz)

private lemma W_shared_branch_ne
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (noTh : NoTheta333 M)
    {x p q r w1 w2 z1 y1 z2 y2 : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (xp : M.Adj x p) (xq : M.Adj x q) (xr : M.Adj x r)
    (hw1x : w1 ≠ x) (hnxw1 : ¬ M.Adj x w1) (hw2x : w2 ≠ x) (hnxw2 : ¬ M.Adj x w2)
    (hz1 : z1 ≠ x) (hy1 : y1 ≠ x) (hz2 : z2 ≠ x) (hy2 : y2 ≠ x)
    (pz1 : M.Adj p z1) (qy1 : M.Adj q y1) (z1w1 : M.Adj z1 w1) (y1w1 : M.Adj y1 w1)
    (pz2 : M.Adj p z2) (ry2 : M.Adj r y2) (z2w2 : M.Adj z2 w2) (y2w2 : M.Adj y2 w2) :
    z1 ≠ z2 := by
  intro hzz; subst hzz
  have hw12 : w1 ≠ w2 := by
    intro h; subst h
    exact noTh ⟨x, w1, p, q, r, z1, y1, y2, hw1x.symm, hnxw1, hpq, hpr, hqr,
      xp, pz1, z1w1, xq, qy1, y1w1, xr, ry2, y2w2⟩
  have hz1y1 : z1 ≠ y1 := fun h => by
    subst h; exact no4 (shortSquare xp pz1 qy1.symm xq.symm hz1.symm hpq)
  have hz1y2 : z1 ≠ y2 := fun h => by
    subst h; exact no4 (shortSquare xp pz1 ry2.symm xr.symm hz1.symm hpr)
  -- C8: x - q - y1 - w1 - z1 - w2 - y2 - r - x
  exact c8_of_8 tri no4 no8
    xq qy1 y1w1 z1w1.symm z2w2 y2w2.symm ry2.symm xr.symm
    hy1.symm (fun h => hnxw1 (h ▸ xq)) hz1y1.symm hw12 hz1y2
    (fun h => hnxw2 (h ▸ xr)) hy2 hqr.symm

-- Lemma 1: No 4-cycle in H(x)

private lemma w_ne_z_of_4cycle
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x a b c d za1 za2 zb1 zb2 zc1 zc2 zd1 zd2 w1 w2 w3 w4 : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (xa : M.Adj x a) (xb : M.Adj x b) (xc : M.Adj x c) (xd : M.Adj x d)
    (aza1 : M.Adj a za1) (aza2 : M.Adj a za2) (bzb1 : M.Adj b zb1) (bzb2 : M.Adj b zb2)
    (czc1 : M.Adj c zc1) (czc2 : M.Adj c zc2) (dzd1 : M.Adj d zd1) (dzd2 : M.Adj d zd2)
    (hza1 : za1 ≠ x) (hza2 : za2 ≠ x) (hzb1 : zb1 ≠ x) (hzb2 : zb2 ≠ x)
    (hzc1 : zc1 ≠ x) (hzc2 : zc2 ≠ x) (hzd1 : zd1 ≠ x) (hzd2 : zd2 ≠ x)
    (hza : za1 ≠ za2) (hzb : zb1 ≠ zb2)
    (hnxw2 : ¬ M.Adj x w2) (hnxw3 : ¬ M.Adj x w3) (hnxw4 : ¬ M.Adj x w4)
    (w1a : M.Adj za1 w1) (w1b : M.Adj zb1 w1)
    (w2b : M.Adj zb2 w2) (w2c : M.Adj zc1 w2)
    (w3c : M.Adj zc2 w3) (w3d : M.Adj zd1 w3)
    (w4d : M.Adj zd2 w4) (w4a : M.Adj za2 w4) :
    w1 ≠ za1 ∧ w1 ≠ za2 ∧ w1 ≠ zb1 ∧ w1 ≠ zb2 ∧ w1 ≠ zc1 ∧ w1 ≠ zc2 ∧ w1 ≠ zd1 ∧ w1 ≠ zd2 := by
  have bne : ∀ {p q zp zq : V}, p ≠ q → M.Adj x p → M.Adj x q →
      M.Adj p zp → M.Adj q zq → zp ≠ x → zp ≠ zq := by
    intro p q zp zq hpq xp xq pzp qzq hzx h
    subst h; exact no4 (shortSquare xp pzp qzq.symm xq.symm hzx.symm hpq)
  have n1n2 : ∀ {p q z : V}, M.Adj x p → M.Adj x q → M.Adj q z → p ≠ z := by
    intro p q z xp xq qz h; subst h; exact tri x q p xq qz xp.symm
  refine ⟨w1a.ne.symm, fun h => tri a za1 za2 aza1 (h ▸ w1a) aza2.symm,
    w1b.ne.symm, fun h => tri b zb1 zb2 bzb1 (h ▸ w1b) bzb2.symm, ?_, ?_, ?_, ?_⟩
  · -- w1 ≠ zc1
    intro hw; subst hw
    by_cases hw2 : w2 = za1
    · subst hw2
      -- C8: x - c - zc1 - zb1 - b - zb2 - za1 - a - x
      exact c8_of_8 tri no4 no8
        xc czc1 w1b.symm bzb1.symm bzb2 w2b aza1.symm xa.symm
        hzc1.symm (n1n2 xc xb bzb1) (n1n2 xb xc czc1).symm hzb
        (n1n2 xb xa aza1) (n1n2 xa xb bzb2).symm hza1 hac
    · -- C7: x - a - za1 - zc1 - w2 - zb2 - b - x
      exact c7_of_7 tri no7
        xa aza1 w1a w2c w2b.symm bzb2.symm xb.symm
        hza1.symm (n1n2 xa xc czc1) (Ne.symm hw2)
        (bne hbc.symm xc xb czc1 bzb2 hzc1) (fun h => hnxw2 (h ▸ xb)) hzb2 hab.symm
  · -- w1 ≠ zc2
    intro hw; subst hw
    by_cases hw3 : w3 = za1
    · subst hw3
      -- C7: x - b - zb1 - zc2 - za1 - zd1 - d - x
      exact c7_of_7 tri no7
        xb bzb1 w1b w3c w3d.symm dzd1.symm xd.symm
        hzb1.symm (n1n2 xb xc czc2) (bne hab.symm xb xa bzb1 aza1 hzb1)
        (bne hcd xc xd czc2 dzd1 hzc2) (n1n2 xd xa aza1).symm hzd1 hbd.symm
    · -- C7: x - a - za1 - zc2 - w3 - zd1 - d - x
      exact c7_of_7 tri no7
        xa aza1 w1a w3c w3d.symm dzd1.symm xd.symm
        hza1.symm (n1n2 xa xc czc2) (Ne.symm hw3)
        (bne hcd xc xd czc2 dzd1 hzc2) (fun h => hnxw3 (h ▸ xd)) hzd1 had.symm
  · -- w1 ≠ zd1
    intro hw; subst hw
    by_cases hw3 : w3 = zb1
    · subst hw3
      -- C7: x - a - za1 - zd1 - zb1 - zc2 - c - x
      exact c7_of_7 tri no7
        xa aza1 w1a w3d w3c.symm czc2.symm xc.symm
        hza1.symm (n1n2 xa xd dzd1) (bne hab xa xb aza1 bzb1 hza1)
        (bne hcd.symm xd xc dzd1 czc2 hzd1) (n1n2 xc xb bzb1).symm hzc2 hac.symm
    · -- C7: x - b - zb1 - zd1 - w3 - zc2 - c - x
      exact c7_of_7 tri no7
        xb bzb1 w1b w3d w3c.symm czc2.symm xc.symm
        hzb1.symm (n1n2 xb xd dzd1) (Ne.symm hw3)
        (bne hcd.symm xd xc dzd1 czc2 hzd1) (fun h => hnxw3 (h ▸ xc)) hzc2 hbc.symm
  · -- w1 ≠ zd2
    intro hw; subst hw
    by_cases hw4 : w4 = zb1
    · subst hw4
      -- C8: x - d - zd2 - za1 - a - za2 - zb1 - b - x
      exact c8_of_8 tri no4 no8
        xd dzd2 w1a.symm aza1.symm aza2 w4a bzb1.symm xb.symm
        hzd2.symm (n1n2 xd xa aza1) (n1n2 xa xd dzd2).symm hza
        (n1n2 xa xb bzb1) (n1n2 xb xa aza2).symm hzb1 hbd
    · -- C7: x - b - zb1 - zd2 - w4 - za2 - a - x
      exact c7_of_7 tri no7
        xb bzb1 w1b w4d w4a.symm aza2.symm xa.symm
        hzb1.symm (n1n2 xb xd dzd2) (Ne.symm hw4)
        (bne had.symm xd xa dzd2 aza2 hzd2) (fun h => hnxw4 (h ▸ xa)) hza2 hab

private lemma no_c4_in_H
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M) (noTh : NoTheta333 M)
    {x a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : HEdge M x a b) (h2 : HEdge M x b c) (h3 : HEdge M x c d) (h4 : HEdge M x d a) :
    False := by
  obtain ⟨_, xa, xb, w1, za1, zb1, hw1x, hnxw1, hza1, hzb1, aza1, bzb1, w1a, w1b⟩ := h1
  obtain ⟨_, _, xc, w2, zb2, zc1, hw2x, hnxw2, hzb2, hzc1, bzb2, czc1, w2b, w2c⟩ := h2
  obtain ⟨_, _, xd, w3, zc2, zd1, hw3x, hnxw3, hzc2, hzd1, czc2, dzd1, w3c, w3d⟩ := h3
  obtain ⟨_, _, _, w4, zd2, za2, hw4x, hnxw4, hzd2, hza2, dzd2, aza2, w4d, w4a⟩ := h4
  -- Branch-shared distinctness by Rule R2 (¬C8)
  have hza : za1 ≠ za2 := W_shared_branch_ne tri no4 no8 noTh hab had hbd xa xb xd
    hw1x hnxw1 hw4x hnxw4 hza1 hzb1 hza2 hzd2 aza1 bzb1 w1a w1b aza2 dzd2 w4a w4d
  have hzb : zb1 ≠ zb2 := W_shared_branch_ne tri no4 no8 noTh hab.symm hbc hac xb xa xc
    hw1x hnxw1 hw2x hnxw2 hzb1 hza1 hzb2 hzc1 bzb1 aza1 w1b w1a bzb2 czc1 w2b w2c
  have hzc : zc1 ≠ zc2 := W_shared_branch_ne tri no4 no8 noTh hbc.symm hcd hbd xc xb xd
    hw2x hnxw2 hw3x hnxw3 hzc1 hzb2 hzc2 hzd1 czc1 bzb2 w2c w2b czc2 dzd1 w3c w3d
  have hzd : zd1 ≠ zd2 := W_shared_branch_ne tri no4 no8 noTh hcd.symm had.symm hac.symm xd xc xa
    hw3x hnxw3 hw4x hnxw4 hzd1 hzc2 hzd2 hza2 dzd1 czc2 w3d w3c dzd2 aza2 w4d w4a
  -- w_i pairwise distinct (else Θ(3,3,3))
  have hw_ne : ∀ {p q r w u1 u2 v1 : V}, p ≠ q → p ≠ r → q ≠ r →
      M.Adj x p → M.Adj x q → M.Adj x r → w ≠ x → ¬ M.Adj x w →
      M.Adj p u1 → M.Adj q u2 → M.Adj r v1 →
      M.Adj u1 w → M.Adj u2 w → M.Adj v1 w → False := by
    intro p q r w u1 u2 v1 hpq hpr hqr xp xq xr hwx hnxw pu1 qu2 rv1 u1w u2w v1w
    exact noTh ⟨x, w, p, q, r, u1, u2, v1, hwx.symm, hnxw, hpq, hpr, hqr,
      xp, pu1, u1w, xq, qu2, u2w, xr, rv1, v1w⟩
  have hw12 : w1 ≠ w2 := fun h => hw_ne hab hac hbc xa xb xc hw1x hnxw1 aza1 bzb1 czc1 w1a w1b (h ▸ w2c)
  have hw13 : w1 ≠ w3 := fun h => hw_ne hab hac hbc xa xb xc hw1x hnxw1 aza1 bzb1 czc2 w1a w1b (h ▸ w3c)
  have hw14 : w1 ≠ w4 := fun h => hw_ne hab had hbd xa xb xd hw1x hnxw1 aza1 bzb1 dzd2 w1a w1b (h ▸ w4d)
  have hw23 : w2 ≠ w3 := fun h => hw_ne hbc hbd hcd xb xc xd hw2x hnxw2 bzb2 czc1 dzd1 w2b w2c (h ▸ w3d)
  have hw24 : w2 ≠ w4 := fun h => hw_ne hbc hab.symm hac.symm xb xc xa hw2x hnxw2 bzb2 czc1 aza2 w2b w2c (h ▸ w4a)
  have hw34 : w3 ≠ w4 := fun h => hw_ne hcd hac.symm had.symm xc xd xa hw3x hnxw3 czc2 dzd1 aza2 w3c w3d (h ▸ w4a)
  -- w_i ≠ z_j by 4 cyclic applications of w_ne_z_of_4cycle
  have h1z := w_ne_z_of_4cycle tri no4 no7 no8 hab hac had hbc hbd hcd
    xa xb xc xd aza1 aza2 bzb1 bzb2 czc1 czc2 dzd1 dzd2
    hza1 hza2 hzb1 hzb2 hzc1 hzc2 hzd1 hzd2 hza hzb hnxw2 hnxw3 hnxw4
    w1a w1b w2b w2c w3c w3d w4d w4a
  have h2z := w_ne_z_of_4cycle tri no4 no7 no8 hbc hbd hab.symm hcd hac.symm had.symm
    xb xc xd xa bzb2 bzb1 czc1 czc2 dzd1 dzd2 aza2 aza1
    hzb2 hzb1 hzc1 hzc2 hzd1 hzd2 hza2 hza1 hzb.symm hzc hnxw3 hnxw4 hnxw1
    w2b w2c w3c w3d w4d w4a w1a w1b
  have h3z := w_ne_z_of_4cycle tri no4 no7 no8 hcd hac.symm hbc.symm had.symm hbd.symm hab
    xc xd xa xb czc2 czc1 dzd1 dzd2 aza2 aza1 bzb1 bzb2
    hzc2 hzc1 hzd1 hzd2 hza2 hza1 hzb1 hzb2 hzc.symm hzd hnxw4 hnxw1 hnxw2
    w3c w3d w4d w4a w1a w1b w2b w2c
  have h4z := w_ne_z_of_4cycle tri no4 no7 no8 had.symm hbd.symm hcd.symm hab hac hbc
    xd xa xb xc dzd2 dzd1 aza2 aza1 bzb1 bzb2 czc1 czc2
    hzd2 hzd1 hza2 hza1 hzb1 hzb2 hzc1 hzc2 hzd.symm hza.symm hnxw1 hnxw2 hnxw3
    w4d w4a w1a w1b w2b w2c w3c w3d
  -- N1 vs N2, N1 vs W, N2 pairwise distinct
  have bne : ∀ {p q zp zq : V}, p ≠ q → M.Adj x p → M.Adj x q →
      M.Adj p zp → M.Adj q zq → zp ≠ x → zp ≠ zq := by
    intro p q zp zq hpq xp xq pzp qzq hzx h
    subst h; exact no4 (shortSquare xp pzp qzq.symm xq.symm hzx.symm hpq)
  have n1n2 : ∀ {p q z : V}, M.Adj x p → M.Adj x q → M.Adj q z → p ≠ z := by
    intro p q z xp xq qz h; subst h; exact tri x q p xq qz xp.symm
  have n1w : ∀ {p w : V}, M.Adj x p → ¬ M.Adj x w → p ≠ w := fun xp hnw h => hnw (h ▸ xp)
  let L : List V := [a, za1, w1, zb1, b, zb2, w2, zc1, c, zc2, w3, zd1, d, zd2, w4, za2]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    refine ⟨⟨n1n2 xa xa aza1, n1w xa hnxw1, n1n2 xa xb bzb1, hab, n1n2 xa xb bzb2, n1w xa hnxw2,
      n1n2 xa xc czc1, hac, n1n2 xa xc czc2, n1w xa hnxw3, n1n2 xa xd dzd1, had,
      n1n2 xa xd dzd2, n1w xa hnxw4, n1n2 xa xa aza2⟩,
      ⟨h1z.1.symm, bne hab xa xb aza1 bzb1 hza1, (n1n2 xb xa aza1).symm,
      bne hab xa xb aza1 bzb2 hza1, h2z.2.2.2.2.2.2.2.symm, bne hac xa xc aza1 czc1 hza1,
      (n1n2 xc xa aza1).symm, bne hac xa xc aza1 czc2 hza1, h3z.2.2.2.2.2.1.symm,
      bne had xa xd aza1 dzd1 hza1, (n1n2 xd xa aza1).symm, bne had xa xd aza1 dzd2 hza1,
      h4z.2.2.2.1.symm, hza⟩,
      ⟨h1z.2.2.1, (n1w xb hnxw1).symm, h1z.2.2.2.1, hw12, h1z.2.2.2.2.1, (n1w xc hnxw1).symm,
      h1z.2.2.2.2.2.1, hw13, h1z.2.2.2.2.2.2.1, (n1w xd hnxw1).symm, h1z.2.2.2.2.2.2.2, hw14, h1z.2.1⟩,
      ⟨(n1n2 xb xb bzb1).symm, hzb, h2z.2.1.symm, bne hbc xb xc bzb1 czc1 hzb1,
      (n1n2 xc xb bzb1).symm, bne hbc xb xc bzb1 czc2 hzb1, h3z.2.2.2.2.2.2.1.symm,
      bne hbd xb xd bzb1 dzd1 hzb1, (n1n2 xd xb bzb1).symm, bne hbd xb xd bzb1 dzd2 hzb1,
      h4z.2.2.2.2.1.symm, bne hab.symm xb xa bzb1 aza2 hzb1⟩,
      ⟨n1n2 xb xb bzb2, n1w xb hnxw2, n1n2 xb xc czc1, hbc, n1n2 xb xc czc2, n1w xb hnxw3,
      n1n2 xb xd dzd1, hbd, n1n2 xb xd dzd2, n1w xb hnxw4, n1n2 xb xa aza2⟩,
      ⟨h2z.1.symm, bne hbc xb xc bzb2 czc1 hzb2, (n1n2 xc xb bzb2).symm,
      bne hbc xb xc bzb2 czc2 hzb2, h3z.2.2.2.2.2.2.2.symm, bne hbd xb xd bzb2 dzd1 hzb2,
      (n1n2 xd xb bzb2).symm, bne hbd xb xd bzb2 dzd2 hzb2, h4z.2.2.2.2.2.1.symm,
      bne hab.symm xb xa bzb2 aza2 hzb2⟩,
      ⟨h2z.2.2.1, (n1w xc hnxw2).symm, h2z.2.2.2.1, hw23, h2z.2.2.2.2.1, (n1w xd hnxw2).symm,
      h2z.2.2.2.2.2.1, hw24, h2z.2.2.2.2.2.2.1⟩,
      ⟨(n1n2 xc xc czc1).symm, hzc, h3z.2.1.symm, bne hcd xc xd czc1 dzd1 hzc1,
      (n1n2 xd xc czc1).symm, bne hcd xc xd czc1 dzd2 hzc1, h4z.2.2.2.2.2.2.1.symm,
      bne hac.symm xc xa czc1 aza2 hzc1⟩,
      ⟨n1n2 xc xc czc2, n1w xc hnxw3, n1n2 xc xd dzd1, hcd, n1n2 xc xd dzd2, n1w xc hnxw4,
      n1n2 xc xa aza2⟩,
      ⟨h3z.1.symm, bne hcd xc xd czc2 dzd1 hzc2, (n1n2 xd xc czc2).symm,
      bne hcd xc xd czc2 dzd2 hzc2, h4z.2.2.2.2.2.2.2.symm, bne hac.symm xc xa czc2 aza2 hzc2⟩,
      ⟨h3z.2.2.1, (n1w xd hnxw3).symm, h3z.2.2.2.1, hw34, h3z.2.2.2.2.1⟩,
      ⟨(n1n2 xd xd dzd1).symm, hzd, h4z.2.1.symm, bne had.symm xd xa dzd1 aza2 hzd1⟩,
      ⟨n1n2 xd xd dzd2, n1w xd hnxw4, n1n2 xd xa aza2⟩,
      ⟨h4z.1.symm, bne had.symm xd xa dzd2 aza2 hzd2⟩,
      ⟨h4z.2.2.1, not_false⟩⟩
  refine c16_of_list no16 L rfl hnd ?_
  intro i; fin_cases i <;> dsimp [L]
  · exact aza1
  · exact w1a
  · exact w1b.symm
  · exact bzb1.symm
  · exact bzb2
  · exact w2b
  · exact w2c.symm
  · exact czc1.symm
  · exact czc2
  · exact w3c
  · exact w3d.symm
  · exact dzd1.symm
  · exact dzd2
  · exact w4d
  · exact w4a.symm
  · exact aza2.symm

-- Map W(x) to unordered/ordered branch pairs of N1(x)
private lemma card_W_eq_half_HEdge
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (noTh : NoTheta333 M)
    (x : V) :
    2 * (W M x).card =
      ((M.neighborFinset x).offDiag.filter fun pq => HEdge M x pq.1 pq.2).card := by
  -- For each w ∈ W M x, let P(w) = the 2 ordered pairs (p1,p2), (p2,p1) of its two branches.
  let P (w : V) : Finset (V × V) :=
    (M.neighborFinset x).offDiag.filter fun pq =>
      (∃ z1, M.Adj pq.1 z1 ∧ z1 ≠ x ∧ M.Adj z1 w) ∧
      (∃ z2, M.Adj pq.2 z2 ∧ z2 ≠ x ∧ M.Adj z2 w)
  have hbi : ((M.neighborFinset x).offDiag.filter fun pq => HEdge M x pq.1 pq.2) =
      (W M x).biUnion P := by
    ext ⟨p, q⟩
    simp only [mem_filter, mem_offDiag, M.mem_neighborFinset, mem_biUnion, P]
    constructor
    · rintro ⟨⟨xp, xq, hpq⟩, _, _, _, w, z1, z2, hwx, hnxw, hz1, hz2, pz1, qz2, z1w, z2w⟩
      have hz1_2 : z1 ∈ N2 M x := (mem_N2_iff x z1).mpr ⟨hz1, p, xp, pz1⟩
      have hz2_2 : z2 ∈ N2 M x := (mem_N2_iff x z2).mpr ⟨hz2, q, xq, qz2⟩
      have hz12 : z1 ≠ z2 := fun h => by
        subst h; exact no4 (shortSquare xp pz1 qz2.symm xq.symm hz1.symm hpq)
      have hw3 : w ∈ N3 M x := mem_filter.mpr ⟨mem_univ _, z1, hz1_2, z1w, fun r xr _ hwr =>
        hnxw (hwr ▸ xr)⟩
      have hD2 : 2 ≤ (D M x w).card := by
        have hsub : ({z1, z2} : Finset V) ⊆ D M x w := by
          intro u hu; rcases mem_insert.mp hu with rfl | hu
          · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr z1w.symm, hz1_2⟩
          · rw [mem_singleton.mp hu]
            exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr z2w.symm, hz2_2⟩
        have := card_le_card hsub; rwa [card_pair hz12] at this
      exact ⟨w, mem_filter.mpr ⟨hw3, hD2⟩, ⟨xp, xq, hpq⟩, ⟨z1, pz1, hz1, z1w⟩, ⟨z2, qz2, hz2, z2w⟩⟩
    · rintro ⟨w, hwW, ⟨xp, xq, hpq⟩, ⟨z1, pz1, hz1, z1w⟩, ⟨z2, qz2, hz2, z2w⟩⟩
      have hw3 : w ∈ N3 M x := (mem_filter.mp hwW).1
      have hwx : w ≠ x := fun h => x_not_mem_N3 tri x (h ▸ hw3)
      have hnxw : ¬ M.Adj x w := fun h =>
        (disjoint_left.mp (N3_disjoint_N1 no4 x) hw3) ((M.mem_neighborFinset x w).mpr h)
      exact ⟨⟨xp, xq, hpq⟩, hpq, xp, xq, w, z1, z2, hwx, hnxw, hz1, hz2, pz1, qz2, z1w, z2w⟩
  have hdisj : ((W M x : Finset V) : Set V).PairwiseDisjoint P := by
    intro w1 hw1 w2 hw2 hne
    refine disjoint_left.mpr fun ⟨p, q⟩ h1 h2 => hne ?_
    obtain ⟨⟨xp, xq, hpq⟩, ⟨z1, pz1, hz1, z1w1⟩, ⟨y1, qy1, hy1, y1w1⟩⟩ := by
      simpa [P, mem_filter, mem_offDiag, M.mem_neighborFinset] using h1
    obtain ⟨_, ⟨z2, pz2, hz2, z2w2⟩, ⟨y2, qy2, hy2, y2w2⟩⟩ := by
      simpa [P, mem_filter, mem_offDiag, M.mem_neighborFinset] using h2
    have hnxw1 : ¬ M.Adj x w1 := fun h =>
      (disjoint_left.mp (N3_disjoint_N1 no4 x) (mem_filter.mp hw1).1) ((M.mem_neighborFinset x w1).mpr h)
    have hnxw2 : ¬ M.Adj x w2 := fun h =>
      (disjoint_left.mp (N3_disjoint_N1 no4 x) (mem_filter.mp hw2).1) ((M.mem_neighborFinset x w2).mpr h)
    exact W_bp_unique tri no4 no8 noTh hpq xp xq hnxw1 hnxw2 hz1 hy1 hz2 hy2
      pz1 qy1 z1w1 y1w1 pz2 qy2 z2w2 y2w2
  have hcardP : ∀ w ∈ W M x, (P w).card = 2 := by
    intro w hw
    obtain ⟨hw3, h2⟩ := mem_filter.mp hw
    have hle := D_card_le_two tri no4 noTh hw3
    have hcard2 : (D M x w).card = 2 := by omega
    obtain ⟨z1, z2, hz12, hDeq⟩ := Finset.card_eq_two.mp hcard2
    have hz1 : z1 ∈ D M x w := hDeq ▸ mem_insert_self z1 {z2}
    have hz2 : z2 ∈ D M x w := hDeq ▸ mem_insert_of_mem (mem_singleton_self z2)
    obtain ⟨wz1, hz1_2⟩ := mem_inter.mp hz1
    obtain ⟨wz2, hz2_2⟩ := mem_inter.mp hz2
    have az1 : M.Adj z1 w := ((M.mem_neighborFinset w z1).mp wz1).symm
    have az2 : M.Adj z2 w := ((M.mem_neighborFinset w z2).mp wz2).symm
    obtain ⟨hz1x, p1, xp1, p1z1⟩ := (mem_N2_iff x z1).mp hz1_2
    obtain ⟨hz2x, p2, xp2, p2z2⟩ := (mem_N2_iff x z2).mp hz2_2
    have hnxw : ¬ M.Adj x w := fun h =>
      (disjoint_left.mp (N3_disjoint_N1 no4 x) hw3) ((M.mem_neighborFinset x w).mpr h)
    have hp12 : p1 ≠ p2 := D_distinct_parents no4 hz12 p1z1 p2z2 az1.symm az2.symm
      (fun h => hnxw (h ▸ xp1))
    have hPeq : P w = {(p1, p2), (p2, p1)} := by
      ext ⟨a, b⟩
      simp only [P, mem_filter, mem_offDiag, M.mem_neighborFinset, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨xa, xb, hab⟩, ⟨u1, au1, hu1x, u1w⟩, ⟨u2, bu2, hu2x, u2w⟩⟩
        have hu1D : u1 ∈ D M x w := mem_inter.mpr ⟨(M.mem_neighborFinset w u1).mpr u1w.symm,
          (mem_N2_iff x u1).mpr ⟨hu1x, a, xa, au1⟩⟩
        have hu2D : u2 ∈ D M x w := mem_inter.mpr ⟨(M.mem_neighborFinset w u2).mpr u2w.symm,
          (mem_N2_iff x u2).mpr ⟨hu2x, b, xb, bu2⟩⟩
        rw [hDeq, mem_insert, mem_singleton] at hu1D hu2D
        have hp_of : ∀ {z p q : V}, z ≠ x → M.Adj x p → M.Adj p z → M.Adj x q → M.Adj q z → p = q :=
          fun hzx xp pz xq qz => uniqueCommon no4 hzx.symm xp pz.symm xq qz.symm
        rcases hu1D with rfl | rfl <;> rcases hu2D with rfl | rfl
        · exact (hab (hp_of hu1x xa au1 xb bu2)).elim
        · exact Or.inl ⟨hp_of hu1x xa au1 xp1 p1z1, hp_of hu2x xb bu2 xp2 p2z2⟩
        · exact Or.inr ⟨hp_of hu1x xa au1 xp2 p2z2, hp_of hu2x xb bu2 xp1 p1z1⟩
        · exact (hab (hp_of hu1x xa au1 xb bu2)).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨xp1, xp2, hp12⟩, ⟨z1, p1z1, hz1x, az1⟩, ⟨z2, p2z2, hz2x, az2⟩⟩
        · exact ⟨⟨xp2, xp1, hp12.symm⟩, ⟨z2, p2z2, hz2x, az2⟩, ⟨z1, p1z1, hz1x, az1⟩⟩
    rw [hPeq, card_pair (by intro h; exact hp12 (congrArg Prod.fst h))]
  rw [hbi, card_biUnion hdisj, sum_congr rfl hcardP, sum_const, smul_eq_mul, mul_comm]

-- Combinatorial helper on 4 vertices: a simple graph on 4 vertices with no C4 has ≤ 4 edges (≤ 8 ordered),
-- and if it has 4 edges (8 ordered), it is a paw!
private lemma deg4_neighbors (reg : M.IsRegularOfDegree 4) (x : V) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      M.neighborFinset x = {a, b, c, d} := by
  have h4 : (M.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, reg x]
  obtain ⟨a, s3, ha, h3, hs3⟩ := Finset.card_eq_succ.mp h4
  obtain ⟨b, s2, hb, h2, hs2⟩ := Finset.card_eq_succ.mp hs3
  obtain ⟨c, s1, hc, h1, hs1⟩ := Finset.card_eq_succ.mp hs2
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hs1
  rw [hd] at hc h1; rw [← h1] at hb h2; rw [← h2] at ha h3
  simp only [mem_insert, mem_singleton, not_or] at ha hb hc
  exact ⟨a, b, c, d, ha.1, ha.2.1, ha.2.2, hb.1, hb.2, hc, h3.symm⟩

private lemma he_count_eq
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (noTh : NoTheta333 M)
    {x a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hN : M.neighborFinset x = {a, b, c, d}) :
    c6Ord M x = 2 * ((if HEdge M x a b then 1 else 0) + (if HEdge M x a c then 1 else 0) +
      (if HEdge M x a d then 1 else 0) + (if HEdge M x b c then 1 else 0) +
      (if HEdge M x b d then 1 else 0) + (if HEdge M x c d then 1 else 0)) := by
  rw [c6Ord_eq_two_mul_W tri no4 noTh x, card_W_eq_half_HEdge reg tri no4 no8 noTh x, hN]
  have hE : ∀ u v, HEdge M x u v ↔ HEdge M x v u := fun _ _ => ⟨HEdge.symm, HEdge.symm⟩
  have hoff : ({a, b, c, d} : Finset V).offDiag =
      {(a,b), (b,a), (a,c), (c,a), (a,d), (d,a),
       (b,c), (c,b), (b,d), (d,b), (c,d), (d,c)} := by
    ext ⟨u, v⟩
    simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, huv⟩
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first | exact (huv rfl).elim | simp
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
              ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
        simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  rw [hoff, Finset.card_filter]
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Prod.mk.injEq,
    hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
    and_self, false_and, and_false, or_self, not_false_eq_true]
  have s1 : (if HEdge M x b a then 1 else 0) = if HEdge M x a b then 1 else 0 := by rw [hE]
  have s2 : (if HEdge M x c a then 1 else 0) = if HEdge M x a c then 1 else 0 := by rw [hE]
  have s3 : (if HEdge M x d a then 1 else 0) = if HEdge M x a d then 1 else 0 := by rw [hE]
  have s4 : (if HEdge M x c b then 1 else 0) = if HEdge M x b c then 1 else 0 := by rw [hE]
  have s5 : (if HEdge M x d b then 1 else 0) = if HEdge M x b d then 1 else 0 := by rw [hE]
  have s6 : (if HEdge M x d c then 1 else 0) = if HEdge M x c d then 1 else 0 := by rw [hE]
  omega

private lemma c6Ord_le_eight
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M) (noTh : NoTheta333 M)
    (x : V) : c6Ord M x ≤ 8 := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hN⟩ := deg4_neighbors reg x
  rw [he_count_eq reg tri no4 no8 noTh hab hac had hbc hbd hcd hN]
  have hc1 : ¬ (HEdge M x a b ∧ HEdge M x b c ∧ HEdge M x c d ∧ HEdge M x a d) := fun h =>
    no_c4_in_H tri no4 no7 no8 no16 noTh hab hac had hbc hbd hcd h.1 h.2.1 h.2.2.1 h.2.2.2.symm
  have hc2 : ¬ (HEdge M x a b ∧ HEdge M x b d ∧ HEdge M x c d ∧ HEdge M x a c) := fun h =>
    no_c4_in_H tri no4 no7 no8 no16 noTh hab had hac hbd hbc hcd.symm h.1 h.2.1 h.2.2.1.symm h.2.2.2.symm
  have hc3 : ¬ (HEdge M x a c ∧ HEdge M x b c ∧ HEdge M x b d ∧ HEdge M x a d) := fun h =>
    no_c4_in_H tri no4 no7 no8 no16 noTh hac hab had hbc.symm hcd hbd h.1 h.2.1.symm h.2.2.1 h.2.2.2.symm
  by_cases h1 : HEdge M x a b <;> by_cases h2 : HEdge M x a c <;>
    by_cases h3 : HEdge M x a d <;> by_cases h4 : HEdge M x b c <;>
    by_cases h5 : HEdge M x b d <;> by_cases h6 : HEdge M x c d <;>
    simp_all

private lemma paw_of_c6Ord_eq_eight
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M) (noTh : NoTheta333 M)
    {x : V} (h8 : c6Ord M x = 8) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      M.neighborFinset x = {a, b, c, d} ∧
      HEdge M x a b ∧ HEdge M x b c ∧ HEdge M x c a ∧ HEdge M x c d := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hN⟩ := deg4_neighbors reg x
  rw [he_count_eq reg tri no4 no8 noTh hab hac had hbc hbd hcd hN] at h8
  have hc1 : ¬ (HEdge M x a b ∧ HEdge M x b c ∧ HEdge M x c d ∧ HEdge M x a d) := fun h =>
    no_c4_in_H tri no4 no7 no8 no16 noTh hab hac had hbc hbd hcd h.1 h.2.1 h.2.2.1 h.2.2.2.symm
  have hc2 : ¬ (HEdge M x a b ∧ HEdge M x b d ∧ HEdge M x c d ∧ HEdge M x a c) := fun h =>
    no_c4_in_H tri no4 no7 no8 no16 noTh hab had hac hbd hbc hcd.symm h.1 h.2.1 h.2.2.1.symm h.2.2.2.symm
  have hc3 : ¬ (HEdge M x a c ∧ HEdge M x b c ∧ HEdge M x b d ∧ HEdge M x a d) := fun h =>
    no_c4_in_H tri no4 no7 no8 no16 noTh hac hab had hbc.symm hcd hbd h.1 h.2.1.symm h.2.2.1 h.2.2.2.symm
  have hperm : ∀ (p q r s : V),
      HEdge M x p q → HEdge M x q r → HEdge M x r p → HEdge M x r s →
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      ({a, b, c, d} : Finset V) = {p, q, r, s} →
      ∃ a' b' c' d' : V, a' ≠ b' ∧ a' ≠ c' ∧ a' ≠ d' ∧ b' ≠ c' ∧ b' ≠ d' ∧ c' ≠ d' ∧
        M.neighborFinset x = {a', b', c', d'} ∧
        HEdge M x a' b' ∧ HEdge M x b' c' ∧ HEdge M x c' a' ∧ HEdge M x c' d' :=
    fun p q r s e1 e2 e3 e4 hpq hpr hps hqr hqs hrs hset =>
      ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hN.trans hset, e1, e2, e3, e4⟩
  have hbool : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat = 4 →
      (b1 && b4 && b2) ∨ (b1 && b5 && b3) ∨ (b2 && b6 && b3) ∨ (b4 && b6 && b5) ∨
      (b1 && b4 && b6 && b3) ∨ (b1 && b5 && b6 && b2) ∨ (b2 && b4 && b5 && b3) := by decide
  have h4sum : (decide (HEdge M x a b)).toNat + (decide (HEdge M x a c)).toNat +
      (decide (HEdge M x a d)).toNat + (decide (HEdge M x b c)).toNat +
      (decide (HEdge M x b d)).toNat + (decide (HEdge M x c d)).toNat = 4 := by
    have hd : ∀ (P : Prop) [Decidable P], (decide P).toNat = if P then 1 else 0 := by
      intro P _; by_cases h : P <;> simp [h]
    simp only [hd]; omega
  rcases hbool _ _ _ _ _ _ h4sum with ht1 | ht2 | ht3 | ht4 | hq1 | hq2 | hq3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht1
    rcases ht1 with ⟨⟨h1, h4⟩, h2⟩
    by_cases h6 : HEdge M x c d
    · exact hperm a b c d h1 h4 h2.symm h6 hab hac had hbc hbd hcd rfl
    · by_cases h5 : HEdge M x b d
      · exact hperm a c b d h2 h4.symm h1.symm h5 hac hab had hbc.symm hcd hbd (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
      · by_cases h3 : HEdge M x a d
        · exact hperm b c a d h4 h2.symm h1 h3 hbc hab.symm hbd hac.symm hcd had (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
        · simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false] at h8; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht2
    rcases ht2 with ⟨⟨h1, h5⟩, h3⟩
    by_cases h6 : HEdge M x c d
    · exact hperm a b d c h1 h5 h3.symm h6.symm hab had hac hbd hbc hcd.symm (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
    · by_cases h4 : HEdge M x b c
      · exact hperm a d b c h3 h5.symm h1.symm h4 had hab hac hbd.symm hcd.symm hbc (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
      · by_cases h2 : HEdge M x a c
        · exact hperm b d a c h5 h3.symm h1 h2 hbd hab.symm hbc had.symm hcd.symm hac (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
        · simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false] at h8; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht3
    rcases ht3 with ⟨⟨h2, h6⟩, h3⟩
    by_cases h5 : HEdge M x b d
    · exact hperm a c d b h2 h6 h3.symm h5.symm hac had hab hcd hbc.symm hbd.symm (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
    · by_cases h4 : HEdge M x b c
      · exact hperm a d c b h3 h6.symm h2.symm h4.symm had hac hab hcd.symm hbd.symm hbc.symm (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
      · by_cases h1 : HEdge M x a b
        · exact hperm c d a b h6 h3.symm h2 h1 hcd hac.symm hbc.symm had.symm hbd.symm hab (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
        · simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false] at h8; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht4
    rcases ht4 with ⟨⟨h4, h6⟩, h5⟩
    by_cases h3 : HEdge M x a d
    · exact hperm b c d a h4 h6 h5.symm h3.symm hbc hbd hab.symm hcd hac.symm had.symm (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
    · by_cases h2 : HEdge M x a c
      · exact hperm b d c a h5 h6.symm h4.symm h2.symm hbd hbc hab.symm hcd.symm had.symm hac.symm (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
      · by_cases h1 : HEdge M x a b
        · exact hperm c d b a h6 h5.symm h4 h1.symm hcd hbc.symm hac.symm hbd.symm had.symm hab.symm (by ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp)
        · simp only [h1, h2, h3, h4, h5, h6, ite_true, ite_false] at h8; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq1
    exact (hc1 ⟨hq1.1.1.1, hq1.1.1.2, hq1.1.2, hq1.2⟩).elim
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
    exact (hc2 ⟨hq2.1.1.1, hq2.1.1.2, hq2.1.2, hq2.2⟩).elim
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hq3
    exact (hc3 ⟨hq3.1.1.1, hq3.1.1.2, hq3.1.2, hq3.2⟩).elim
-- K3 structure at x (13 vertices, all distinct under ¬C3, ¬C4, ¬C7, ¬C8, ¬Θ(3,3,3))
omit [Fintype V] [DecidableRel M.Adj] in
private lemma k3_w_ne_z
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x a b c za1 za2 zb1 zb2 zc1 zc2 wab wbc wca : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (xa : M.Adj x a) (xb : M.Adj x b) (xc : M.Adj x c)
    (aza1 : M.Adj a za1) (aza2 : M.Adj a za2)
    (bzb1 : M.Adj b zb1) (bzb2 : M.Adj b zb2)
    (czc1 : M.Adj c zc1) (czc2 : M.Adj c zc2)
    (hza1 : za1 ≠ x) (hza2 : za2 ≠ x) (hzb1 : zb1 ≠ x) (hzb2 : zb2 ≠ x)
    (hzc1 : zc1 ≠ x) (hzc2 : zc2 ≠ x)
    (hza : za1 ≠ za2) (hzb : zb1 ≠ zb2)
    (hnxwbc : ¬ M.Adj x wbc) (hnxwca : ¬ M.Adj x wca)
    (waba : M.Adj za1 wab) (wabb : M.Adj zb1 wab)
    (wbcb : M.Adj zb2 wbc) (wbcc : M.Adj zc1 wbc)
    (wcac : M.Adj zc2 wca) (wcaa : M.Adj za2 wca) :
    wab ≠ za1 ∧ wab ≠ za2 ∧ wab ≠ zb1 ∧ wab ≠ zb2 ∧ wab ≠ zc1 ∧ wab ≠ zc2 := by
  have bne : ∀ {p q zp zq : V}, p ≠ q → M.Adj x p → M.Adj x q →
      M.Adj p zp → M.Adj q zq → zp ≠ x → zp ≠ zq := by
    intro p q zp zq hpq xp xq pzp qzq hzx h
    subst h; exact no4 (shortSquare xp pzp qzq.symm xq.symm hzx.symm hpq)
  have n1n2 : ∀ {p q z : V}, M.Adj x p → M.Adj x q → M.Adj q z → p ≠ z := by
    intro p q z xp xq qz h; subst h; exact tri x q p xq qz xp.symm
  refine ⟨waba.ne.symm, fun h => tri a za1 za2 aza1 (h ▸ waba) aza2.symm,
    wabb.ne.symm, fun h => tri b zb1 zb2 bzb1 (h ▸ wabb) bzb2.symm, ?_, ?_⟩
  · -- wab ≠ zc1
    intro hw; subst hw
    by_cases hw2 : wbc = za1
    · subst hw2
      -- C8: x - c - zc1 - zb1 - b - zb2 - za1 - a - x
      exact c8_of_8 tri no4 no8
        xc czc1 wabb.symm bzb1.symm bzb2 wbcb aza1.symm xa.symm
        hzc1.symm (n1n2 xc xb bzb1) (n1n2 xb xc czc1).symm hzb
        (n1n2 xb xa aza1) (n1n2 xa xb bzb2).symm hza1 hac
    · -- C7: x - a - za1 - zc1 - wbc - zb2 - b - x
      exact c7_of_7 tri no7
        xa aza1 waba wbcc wbcb.symm bzb2.symm xb.symm
        hza1.symm (n1n2 xa xc czc1) (Ne.symm hw2)
        (bne hbc.symm xc xb czc1 bzb2 hzc1) (fun h => hnxwbc (h ▸ xb)) hzb2 hab.symm
  · -- wab ≠ zc2
    intro hw; subst hw
    by_cases hw3 : wca = zb1
    · subst hw3
      -- C8: x - c - zc2 - za1 - a - za2 - zb1 - b - x
      exact c8_of_8 tri no4 no8
        xc czc2 waba.symm aza1.symm aza2 wcaa bzb1.symm xb.symm
        hzc2.symm (n1n2 xc xa aza1) (n1n2 xa xc czc2).symm hza
        (n1n2 xa xb bzb1) (n1n2 xb xa aza2).symm hzb1 hbc
    · -- C7: x - b - zb1 - zc2 - wca - za2 - a - x
      exact c7_of_7 tri no7
        xb bzb1 wabb wcac wcaa.symm aza2.symm xa.symm
        hzb1.symm (n1n2 xb xc czc2) (Ne.symm hw3)
        (bne hac.symm xc xa czc2 aza2 hzc2) (fun h => hnxwca (h ▸ xa)) hza2 hab


-- Helper: 5 distinct neighbors contradict 4-regularity
private lemma not_five_neighbors (reg : M.IsRegularOfDegree 4) {v u1 u2 u3 u4 u5 : V}
    (a1 : M.Adj v u1) (a2 : M.Adj v u2) (a3 : M.Adj v u3) (a4 : M.Adj v u4) (a5 : M.Adj v u5)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h14 : u1 ≠ u4) (h15 : u1 ≠ u5)
    (h23 : u2 ≠ u3) (h24 : u2 ≠ u4) (h25 : u2 ≠ u5)
    (h34 : u3 ≠ u4) (h35 : u3 ≠ u5) (h45 : u4 ≠ u5) : False := by
  have hsub : ({u1, u2, u3, u4, u5} : Finset V) ⊆ M.neighborFinset v := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rw [M.mem_neighborFinset]
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h5 : ({u1, u2, u3, u4, u5} : Finset V).card = 5 := by
    simp [card_insert_of_notMem, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  have hle := card_le_card hsub
  rw [h5, card_neighborFinset_eq_degree, reg v] at hle
  omega

-- Bundled K3 configuration at x (13 vertices)
private structure K3Cfg (M : SimpleGraph V) where
  x : V
  a : V
  b : V
  c : V
  za1 : V
  za2 : V
  zb1 : V
  zb2 : V
  zc1 : V
  zc2 : V
  wab : V
  wbc : V
  wca : V
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  xa : M.Adj x a
  xb : M.Adj x b
  xc : M.Adj x c
  aza1 : M.Adj a za1
  aza2 : M.Adj a za2
  bzb1 : M.Adj b zb1
  bzb2 : M.Adj b zb2
  czc1 : M.Adj c zc1
  czc2 : M.Adj c zc2
  hza1 : za1 ≠ x
  hza2 : za2 ≠ x
  hzb1 : zb1 ≠ x
  hzb2 : zb2 ≠ x
  hzc1 : zc1 ≠ x
  hzc2 : zc2 ≠ x
  hza : za1 ≠ za2
  hzb : zb1 ≠ zb2
  hzc : zc1 ≠ zc2
  hwabx : wab ≠ x
  hwbcx : wbc ≠ x
  hwcax : wca ≠ x
  hnxwab : ¬ M.Adj x wab
  hnxwbc : ¬ M.Adj x wbc
  hnxwca : ¬ M.Adj x wca
  waba : M.Adj za1 wab
  wabb : M.Adj zb1 wab
  wbcb : M.Adj zb2 wbc
  wbcc : M.Adj zc1 wbc
  wcac : M.Adj zc2 wca
  wcaa : M.Adj za2 wca

private def K3Cfg.c12 (K : K3Cfg M) : List V :=
  [K.a, K.za1, K.wab, K.zb1, K.b, K.zb2, K.wbc, K.zc1, K.c, K.zc2, K.wca, K.za2]

omit [Fintype V] [DecidableRel M.Adj] in
private lemma K3Cfg.c12_nodup (K : K3Cfg M)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (noTh : NoTheta333 M) :
    K.c12.Nodup := by
  have bne : ∀ {p q zp zq : V}, p ≠ q → M.Adj K.x p → M.Adj K.x q →
      M.Adj p zp → M.Adj q zq → zp ≠ K.x → zp ≠ zq := by
    intro p q zp zq hpq xp xq pzp qzq hzx h
    subst h; exact no4 (shortSquare xp pzp qzq.symm xq.symm hzx.symm hpq)
  have n1n2 : ∀ {p q z : V}, M.Adj K.x p → M.Adj K.x q → M.Adj q z → p ≠ z := by
    intro p q z xp xq qz h; subst h; exact tri K.x q p xq qz xp.symm
  have n1w : ∀ {p w : V}, M.Adj K.x p → ¬ M.Adj K.x w → p ≠ w := fun xp hnw h => hnw (h ▸ xp)
  have hwab_bc : K.wab ≠ K.wbc := fun h => noTh ⟨K.x, K.wab, K.a, K.b, K.c, K.za1, K.zb1, K.zc1,
    K.hwabx.symm, K.hnxwab, K.hab, K.hac, K.hbc, K.xa, K.aza1, K.waba, K.xb, K.bzb1, K.wabb, K.xc, K.czc1, h ▸ K.wbcc⟩
  have hwab_ca : K.wab ≠ K.wca := fun h => noTh ⟨K.x, K.wab, K.a, K.b, K.c, K.za1, K.zb1, K.zc2,
    K.hwabx.symm, K.hnxwab, K.hab, K.hac, K.hbc, K.xa, K.aza1, K.waba, K.xb, K.bzb1, K.wabb, K.xc, K.czc2, h ▸ K.wcac⟩
  have hwbc_ca : K.wbc ≠ K.wca := fun h => noTh ⟨K.x, K.wbc, K.b, K.c, K.a, K.zb2, K.zc1, K.za2,
    K.hwbcx.symm, K.hnxwbc, K.hbc, K.hab.symm, K.hac.symm, K.xb, K.bzb2, K.wbcb, K.xc, K.czc1, K.wbcc, K.xa, K.aza2, h ▸ K.wcaa⟩
  have h1 := k3_w_ne_z tri no4 no7 no8 K.hab K.hac K.hbc K.xa K.xb K.xc
    K.aza1 K.aza2 K.bzb1 K.bzb2 K.czc1 K.czc2 K.hza1 K.hza2 K.hzb1 K.hzb2 K.hzc1 K.hzc2
    K.hza K.hzb K.hnxwbc K.hnxwca K.waba K.wabb K.wbcb K.wbcc K.wcac K.wcaa
  have h2 := k3_w_ne_z tri no4 no7 no8 K.hbc K.hab.symm K.hac.symm K.xb K.xc K.xa
    K.bzb2 K.bzb1 K.czc1 K.czc2 K.aza2 K.aza1 K.hzb2 K.hzb1 K.hzc1 K.hzc2 K.hza2 K.hza1
    K.hzb.symm K.hzc K.hnxwca K.hnxwab K.wbcb K.wbcc K.wcac K.wcaa K.waba K.wabb
  have h3 := k3_w_ne_z tri no4 no7 no8 K.hac.symm K.hbc.symm K.hab K.xc K.xa K.xb
    K.czc2 K.czc1 K.aza2 K.aza1 K.bzb1 K.bzb2 K.hzc2 K.hzc1 K.hza2 K.hza1 K.hzb1 K.hzb2
    K.hzc.symm K.hza.symm K.hnxwab K.hnxwbc K.wcac K.wcaa K.waba K.wabb K.wbcb K.wbcc
  simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  refine ⟨⟨n1n2 K.xa K.xa K.aza1, n1w K.xa K.hnxwab, n1n2 K.xa K.xb K.bzb1, K.hab,
    n1n2 K.xa K.xb K.bzb2, n1w K.xa K.hnxwbc, n1n2 K.xa K.xc K.czc1, K.hac,
    n1n2 K.xa K.xc K.czc2, n1w K.xa K.hnxwca, n1n2 K.xa K.xa K.aza2⟩,
    ⟨h1.1.symm, bne K.hab K.xa K.xb K.aza1 K.bzb1 K.hza1, (n1n2 K.xb K.xa K.aza1).symm,
    bne K.hab K.xa K.xb K.aza1 K.bzb2 K.hza1, h2.2.2.2.2.2.symm, bne K.hac K.xa K.xc K.aza1 K.czc1 K.hza1,
    (n1n2 K.xc K.xa K.aza1).symm, bne K.hac K.xa K.xc K.aza1 K.czc2 K.hza1, h3.2.2.2.1.symm, K.hza⟩,
    ⟨h1.2.2.1, (n1w K.xb K.hnxwab).symm, h1.2.2.2.1, hwab_bc, h1.2.2.2.2.1, (n1w K.xc K.hnxwab).symm,
    h1.2.2.2.2.2, hwab_ca, h1.2.1⟩,
    ⟨(n1n2 K.xb K.xb K.bzb1).symm, K.hzb, h2.2.1.symm, bne K.hbc K.xb K.xc K.bzb1 K.czc1 K.hzb1,
    (n1n2 K.xc K.xb K.bzb1).symm, bne K.hbc K.xb K.xc K.bzb1 K.czc2 K.hzb1, h3.2.2.2.2.1.symm,
    bne K.hab.symm K.xb K.xa K.bzb1 K.aza2 K.hzb1⟩,
    ⟨n1n2 K.xb K.xb K.bzb2, n1w K.xb K.hnxwbc, n1n2 K.xb K.xc K.czc1, K.hbc,
    n1n2 K.xb K.xc K.czc2, n1w K.xb K.hnxwca, n1n2 K.xb K.xa K.aza2⟩,
    ⟨h2.1.symm, bne K.hbc K.xb K.xc K.bzb2 K.czc1 K.hzb2, (n1n2 K.xc K.xb K.bzb2).symm,
    bne K.hbc K.xb K.xc K.bzb2 K.czc2 K.hzb2, h3.2.2.2.2.2.symm, bne K.hab.symm K.xb K.xa K.bzb2 K.aza2 K.hzb2⟩,
    ⟨h2.2.2.1, (n1w K.xc K.hnxwbc).symm, h2.2.2.2.1, hwbc_ca, h2.2.2.2.2.1⟩,
    ⟨(n1n2 K.xc K.xc K.czc1).symm, K.hzc, h3.2.1.symm, bne K.hac.symm K.xc K.xa K.czc1 K.aza2 K.hzc1⟩,
    ⟨n1n2 K.xc K.xc K.czc2, n1w K.xc K.hnxwca, n1n2 K.xc K.xa K.aza2⟩,
    ⟨h3.1.symm, bne K.hac.symm K.xc K.xa K.czc2 K.aza2 K.hzc2⟩,
    ⟨h3.2.2.1, not_false⟩⟩

-- Lemma 2 core: no 6-cycle a - za3 - u3 - u2 - u1 - za1 - a with za3 ∉ {x, za1, za2} and u1 ≠ wab
private lemma k3_no_c6_a_za1 (K : K3Cfg M)
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M) (noTh : NoTheta333 M)
    {za3 u3 u2 u1 : V}
    (hza3_x : za3 ≠ K.x) (hza3_1 : za3 ≠ K.za1) (hza3_2 : za3 ≠ K.za2)
    (hu1_wab : u1 ≠ K.wab)
    (hnd6 : ([K.a, za3, u3, u2, u1, K.za1] : List V).Nodup)
    (e1 : M.Adj K.a za3) (e2 : M.Adj za3 u3) (e3 : M.Adj u3 u2)
    (e4 : M.Adj u2 u1) (e5 : M.Adj u1 K.za1) : False := by
  have hnd12 : K.c12.Nodup := K.c12_nodup tri no4 no7 no8 noTh
  have h6 : K.a ≠ za3 ∧ K.a ≠ u3 ∧ K.a ≠ u2 ∧ K.a ≠ u1 ∧ K.a ≠ K.za1 ∧
      za3 ≠ u3 ∧ za3 ≠ u2 ∧ za3 ≠ u1 ∧ za3 ≠ K.za1 ∧
      u3 ≠ u2 ∧ u3 ≠ u1 ∧ u3 ≠ K.za1 ∧ u2 ≠ u1 ∧ u2 ≠ K.za1 ∧ u1 ≠ K.za1 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd6
    tauto
  rcases h6 with ⟨ha_za3, ha_u3, ha_u2, ha_u1, ha_za1,
    hza3_u3, hza3_u2, hza3_u1, hza3_za1,
    hu3_u2, hu3_u1, hu3_za1, hu2_u1, hu2_za1, hu1_za1⟩
  have n1n2 : ∀ {p q z : V}, M.Adj K.x p → M.Adj K.x q → M.Adj q z → p ≠ z := by
    intro p q z xp xq qz h; subst h; exact tri K.x q p xq qz xp.symm
  have n1w : ∀ {p w : V}, M.Adj K.x p → ¬ M.Adj K.x w → p ≠ w := fun xp hnx h => hnx (h ▸ xp)
  have bne : ∀ {p q zp zq : V}, p ≠ q → M.Adj K.x p → M.Adj K.x q →
      M.Adj p zp → M.Adj q zq → zp ≠ K.x → zp ≠ zq := by
    intro p q zp zq hpq xp xq pzp qzq hzx h; subst h
    exact no4 (shortSquare xp pzp qzq.symm xq.symm hzx.symm hpq)
  have h1 := k3_w_ne_z tri no4 no7 no8 K.hab K.hac K.hbc K.xa K.xb K.xc
    K.aza1 K.aza2 K.bzb1 K.bzb2 K.czc1 K.czc2
    K.hza1 K.hza2 K.hzb1 K.hzb2 K.hzc1 K.hzc2 K.hza K.hzb K.hnxwbc K.hnxwca
    K.waba K.wabb K.wbcb K.wbcc K.wcac K.wcaa
  have h2 := k3_w_ne_z tri no4 no7 no8 K.hbc K.hab.symm K.hac.symm K.xb K.xc K.xa
    K.bzb2 K.bzb1 K.czc1 K.czc2 K.aza2 K.aza1
    K.hzb2 K.hzb1 K.hzc1 K.hzc2 K.hza2 K.hza1 K.hzb.symm K.hzc K.hnxwca K.hnxwab
    K.wbcb K.wbcc K.wcac K.wcaa K.waba K.wabb
  -- Step 1: za3 ∉ K.c12
  have hza3_out : za3 ∉ K.c12 := by
    simp only [K3Cfg.c12, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ha_za3 rfl
    · exact hza3_1 rfl
    · exact tri K.a K.za1 K.wab K.aza1 K.waba e1.symm
    · exact no4 (shortSquare K.xa e1 K.bzb1.symm K.xb.symm hza3_x.symm K.hab)
    · exact tri K.x K.a K.b K.xa e1 K.xb.symm
    · exact no4 (shortSquare K.xa e1 K.bzb2.symm K.xb.symm hza3_x.symm K.hab)
    · exact c7_of_7 tri no7 K.aza1 K.waba K.wabb.symm K.bzb1.symm K.bzb2 K.wbcb e1.symm
        (n1w K.xa K.hnxwab) (bne K.hab K.xa K.xb K.aza1 K.bzb1 K.hza1) (n1w K.xb K.hnxwab).symm
        K.hzb (n1w K.xb K.hnxwbc) (n1n2 K.xa K.xb K.bzb2).symm h2.2.2.2.2.2
    · exact no4 (shortSquare K.xa e1 K.czc1.symm K.xc.symm hza3_x.symm K.hac)
    · exact tri K.x K.a K.c K.xa e1 K.xc.symm
    · exact no4 (shortSquare K.xa e1 K.czc2.symm K.xc.symm hza3_x.symm K.hac)
    · exact tri K.a K.za2 K.wca K.aza2 K.wcaa e1.symm
    · exact hza3_2 rfl
  -- Step 2: u1 ∉ K.c12
  have hu1_x : u1 ≠ K.x := fun h => tri K.x K.a K.za1 K.xa K.aza1 (h ▸ e5.symm)
  have hu3_x : u3 ≠ K.x := fun h => tri K.x K.a za3 K.xa e1 (h ▸ e2)
  have hu1_out : u1 ∉ K.c12 := by
    simp only [K3Cfg.c12, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ha_u1 rfl
    · exact hu1_za1 rfl
    · exact hu1_wab rfl
    · exact tri K.za1 K.wab K.zb1 K.waba K.wabb.symm e5
    · exact no4 (shortSquare K.xa K.aza1 e5.symm K.xb.symm K.hza1.symm K.hab)
    · exact c7_of_7 tri no7 K.xc K.czc1 K.wbcc K.wbcb.symm e5 K.aza1.symm K.xa.symm
        K.hzc1.symm (n1w K.xc K.hnxwbc) (bne K.hbc.symm K.xc K.xb K.czc1 K.bzb2 K.hzc1)
        h2.2.2.2.2.2 (n1n2 K.xa K.xb K.bzb2).symm K.hza1 K.hac
    · -- u1 = K.wbc
      by_cases hu2b2 : u2 = K.zb2
      · subst hu2b2
        -- C8: a - za3 - u3 - zb2 - wbc - zc1 - c - x - a
        exact c8_of_8 tri no4 no8 e1 e2 e3 K.wbcb K.wbcc.symm K.czc1.symm K.xc.symm K.xa
          ha_u3 (fun h => hza3_out (by simp [K3Cfg.c12, h])) hu3_u1
          (bne K.hbc K.xb K.xc K.bzb2 K.czc1 K.hzb2) (n1w K.xc K.hnxwbc).symm K.hzc1
          K.hac.symm hza3_x.symm
      · -- C8: x - b - zb2 - wbc (= u1) - u2 - u3 - za3 - a - x
        exact c8_of_8 tri no4 no8 K.xb K.bzb2 K.wbcb e4.symm e3.symm e2.symm e1.symm K.xa.symm
          K.hzb2.symm (n1w K.xb K.hnxwbc) (Ne.symm hu2b2) hu3_u1.symm
          hza3_u2.symm ha_u3.symm hza3_x K.hab
    · exact c7_of_7 tri no7 K.xb K.bzb2 K.wbcb K.wbcc.symm e5 K.aza1.symm K.xa.symm
        K.hzb2.symm (n1w K.xb K.hnxwbc) (bne K.hbc K.xb K.xc K.bzb2 K.czc1 K.hzb2)
        h2.2.2.2.2.2 (n1n2 K.xa K.xc K.czc1).symm K.hza1 K.hab
    · exact no4 (shortSquare K.xa K.aza1 e5.symm K.xc.symm K.hza1.symm K.hac)
    · exact c7_of_7 tri no7 K.xb K.bzb1 K.wabb K.waba.symm e5.symm K.czc2.symm K.xc.symm
        K.hzb1.symm (n1w K.xb K.hnxwab) (bne K.hab.symm K.xb K.xa K.bzb1 K.aza1 K.hzb1)
        h1.2.2.2.2.2 (n1n2 K.xc K.xa K.aza1).symm K.hzc2 K.hbc.symm
    · exact no4 (shortSquare K.aza1 e5.symm K.wcaa.symm K.aza2.symm (n1w K.xa K.hnxwca) K.hza)
    · exact tri K.a K.za1 K.za2 K.aza1 e5.symm K.aza2.symm
  -- Step 3: u3 ∉ K.c12
  have hu3_out : u3 ∉ K.c12 := by
    simp only [K3Cfg.c12, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ha_u3 rfl
    · exact hu3_za1 rfl
    · exact no4 (shortSquare e1 e2 K.waba.symm K.aza1.symm (n1w K.xa K.hnxwab) hza3_1)
    · -- u3 = K.zb1
      by_cases hu2b : u2 = K.b
      · subst hu2b
        -- C8: x - a - za3 - zb1 - wab - za1 - u1 - b - x
        exact c8_of_8 tri no4 no8 K.xa e1 e2 K.wabb K.waba.symm e5.symm e4.symm K.xb.symm
          hza3_x.symm (n1n2 K.xa K.xb K.bzb1) (fun h => hza3_out (by simp [K3Cfg.c12, h]))
          (bne K.hab.symm K.xb K.xa K.bzb1 K.aza1 K.hzb1) hu1_wab.symm
          (n1n2 K.xb K.xa K.aza1).symm hu1_x K.hab.symm
      · -- C7: x - b - zb1 (= u3) - u2 - u1 - za1 - a - x
        exact c7_of_7 tri no7 K.xb K.bzb1 e3 e4 e5 K.aza1.symm K.xa.symm
          K.hzb1.symm (Ne.symm hu2b) hu3_u1 hu2_za1 ha_u1.symm K.hza1 K.hab
    · exact no4 (shortSquare K.xa e1 e2 K.xb.symm hza3_x.symm K.hab)
    · -- u3 = K.zb2 -> C7: x - c - zc1 - wbc - zb2 (= u3) - za3 - a - x
      exact c7_of_7 tri no7 K.xc K.czc1 K.wbcc K.wbcb.symm e2.symm e1.symm K.xa.symm
        K.hzc1.symm (n1w K.xc K.hnxwbc) (bne K.hbc.symm K.xc K.xb K.czc1 K.bzb2 K.hzc1)
        (fun h => hza3_out (by simp [K3Cfg.c12, h.symm])) (n1n2 K.xa K.xb K.bzb2).symm hza3_x K.hac
    · -- u3 = K.wbc
      by_cases hu2b2 : u2 = K.zb2
      · subst hu2b2
        -- C8: x - c - zc1 - wbc - zb2 - u1 - za1 - a - x
        exact c8_of_8 tri no4 no8 K.xc K.czc1 K.wbcc K.wbcb.symm e4 e5 K.aza1.symm K.xa.symm
          K.hzc1.symm (n1w K.xc K.hnxwbc) (bne K.hbc.symm K.xc K.xb K.czc1 K.bzb2 K.hzc1)
          (fun h => hu1_out (by simp [K3Cfg.c12, h.symm]))
          (bne K.hab.symm K.xb K.xa K.bzb2 K.aza1 K.hzb2)
          ha_u1.symm K.hza1 K.hac
      · -- C8: x - b - zb2 - wbc (= u3) - u2 - u1 - za1 - a - x
        exact c8_of_8 tri no4 no8 K.xb K.bzb2 K.wbcb e3 e4 e5 K.aza1.symm K.xa.symm
          K.hzb2.symm (n1w K.xb K.hnxwbc) (Ne.symm hu2b2) hu3_u1
          hu2_za1 ha_u1.symm K.hza1 K.hab
    · -- u3 = K.zc1 -> C7: x - b - zb2 - wbc - zc1 (= u3) - za3 - a - x
      exact c7_of_7 tri no7 K.xb K.bzb2 K.wbcb K.wbcc.symm e2.symm e1.symm K.xa.symm
        K.hzb2.symm (n1w K.xb K.hnxwbc) (bne K.hbc K.xb K.xc K.bzb2 K.czc1 K.hzb2)
        (fun h => hza3_out (by simp [K3Cfg.c12, h.symm])) (n1n2 K.xa K.xc K.czc1).symm hza3_x K.hab
    · exact no4 (shortSquare K.xa e1 e2 K.xc.symm hza3_x.symm K.hac)
    · -- u3 = K.zc2
      by_cases hu2c : u2 = K.c
      · subst hu2c
        -- C7: x - b - zb1 - wab - za1 - u1 - c - x
        exact c7_of_7 tri no7 K.xb K.bzb1 K.wabb K.waba.symm e5.symm e4.symm K.xc.symm
          K.hzb1.symm (n1w K.xb K.hnxwab) (bne K.hab.symm K.xb K.xa K.bzb1 K.aza1 K.hzb1)
          hu1_wab.symm (n1n2 K.xc K.xa K.aza1).symm hu1_x K.hbc.symm
      · -- C7: x - a - za1 - u1 - u2 - zc2 (= u3) - c - x
        exact c7_of_7 tri no7 K.xa K.aza1 e5.symm e4.symm e3.symm K.czc2.symm K.xc.symm
          K.hza1.symm ha_u1 hu2_za1.symm hu3_u1.symm hu2c K.hzc2 K.hac.symm
    · exact no4 (shortSquare e1 e2 K.wcaa.symm K.aza2.symm (n1w K.xa K.hnxwca) hza3_2)
    · exact tri K.a za3 K.za2 e1 e2 K.aza2.symm
  -- Step 4: u2 ∉ K.c12
  have hu2_out : u2 ∉ K.c12 := by
    simp only [K3Cfg.c12, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ha_u2 rfl
    · exact hu2_za1 rfl
    · exact tri K.za1 K.wab u1 K.waba e4 e5
    · exact no4 (shortSquare e5.symm e4.symm K.wabb K.waba.symm hu2_za1.symm hu1_wab)
    · exact not_five_neighbors reg K.xb.symm K.bzb1 K.bzb2 e3.symm e4
        K.hzb1.symm K.hzb2.symm hu3_x.symm hu1_x.symm K.hzb
        (fun h => hu3_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hu1_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hu3_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hu1_out (by simp [K3Cfg.c12, h.symm])) hu3_u1
    · -- u2 = K.zb2 -> C8: x - a - za3 - u3 - zb2 (= u2) - wbc - zc1 - c - x
      exact c8_of_8 tri no4 no8 K.xa e1 e2 e3 K.wbcb K.wbcc.symm K.czc1.symm K.xc.symm
        hza3_x.symm ha_u3 hza3_u2 (fun h => hu3_out (by simp [K3Cfg.c12, h]))
        (bne K.hbc K.xb K.xc K.bzb2 K.czc1 K.hzb2) (n1w K.xc K.hnxwbc).symm K.hzc1 K.hac.symm
    · -- u2 = K.wbc -> C7: x - b - zb2 - wbc (= u2) - u1 - za1 - a - x
      exact c7_of_7 tri no7 K.xb K.bzb2 K.wbcb e4 e5 K.aza1.symm K.xa.symm
        K.hzb2.symm (n1w K.xb K.hnxwbc) (fun h => hu1_out (by simp [K3Cfg.c12, h.symm]))
        hu2_za1 ha_u1.symm K.hza1 K.hab
    · -- u2 = K.zc1 -> C8: x - b - zb2 - wbc - zc1 (= u2) - u1 - za1 - a - x
      exact c8_of_8 tri no4 no8 K.xb K.bzb2 K.wbcb K.wbcc.symm e4 e5 K.aza1.symm K.xa.symm
        K.hzb2.symm (n1w K.xb K.hnxwbc) (bne K.hbc K.xb K.xc K.bzb2 K.czc1 K.hzb2)
        (fun h => hu1_out (by simp [K3Cfg.c12, h.symm])) hu2_za1
        ha_u1.symm K.hza1 K.hab
    · exact not_five_neighbors reg K.xc.symm K.czc1 K.czc2 e3.symm e4
        K.hzc1.symm K.hzc2.symm hu3_x.symm hu1_x.symm K.hzc
        (fun h => hu3_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hu1_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hu3_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hu1_out (by simp [K3Cfg.c12, h.symm])) hu3_u1
    · -- u2 = K.zc2 -> C8: x - b - zb1 - wab - za1 - u1 - zc2 (= u2) - c - x
      exact c8_of_8 tri no4 no8 K.xb K.bzb1 K.wabb K.waba.symm e5.symm e4.symm K.czc2.symm K.xc.symm
        K.hzb1.symm (n1w K.xb K.hnxwab) (bne K.hab.symm K.xb K.xa K.bzb1 K.aza1 K.hzb1)
        hu1_wab.symm hu2_za1.symm (fun h => hu1_out (by simp [K3Cfg.c12, h]))
        K.hzc2 K.hbc.symm
    · -- u2 = K.wca -> C7: x - a - za3 - u3 - wca (= u2) - zc2 - c - x
      exact c7_of_7 tri no7 K.xa e1 e2 e3 K.wcac.symm K.czc2.symm K.xc.symm
        hza3_x.symm ha_u3 hza3_u2 (fun h => hu3_out (by simp [K3Cfg.c12, h]))
        (n1w K.xc K.hnxwca).symm K.hzc2 K.hac.symm
    · exact no4 (shortSquare e1 e2 e3 K.aza2.symm ha_u3 hza3_2)
  -- Assemble the 16-cycle replacing edge (a, za1) of K.c12 with (a, za3, u3, u2, u1, za1)
  let tail : List V := [K.za1, K.wab, K.zb1, K.b, K.zb2, K.wbc, K.zc1, K.c, K.zc2, K.wca, K.za2]
  let L : List V := K.a :: za3 :: u3 :: u2 :: u1 :: tail
  have hndL : L.Nodup := by
    have htail : tail.Nodup := (List.nodup_cons.mp hnd12).2
    have ha_tail : K.a ∉ tail := (List.nodup_cons.mp hnd12).1
    have hsub_out : ∀ y, y ∉ K.c12 → y ∉ tail := fun y hy hm => hy (List.mem_cons_of_mem K.a hm)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hsub_out u1 hu1_out, htail⟩⟩⟩⟩⟩
    · simp only [List.mem_cons, not_or]; exact ⟨ha_za3, ha_u3, ha_u2, ha_u1, ha_tail⟩
    · simp only [List.mem_cons, not_or]; exact ⟨hza3_u3, hza3_u2, hza3_u1, hsub_out za3 hza3_out⟩
    · simp only [List.mem_cons, not_or]; exact ⟨hu3_u2, hu3_u1, hsub_out u3 hu3_out⟩
    · simp only [List.mem_cons, not_or]; exact ⟨hu2_u1, hsub_out u2 hu2_out⟩
  refine c16_of_list no16 L rfl hndL ?_
  intro i; fin_cases i <;> dsimp [L, tail]
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact K.waba
  · exact K.wabb.symm
  · exact K.bzb1.symm
  · exact K.bzb2
  · exact K.wbcb
  · exact K.wbcc.symm
  · exact K.czc1.symm
  · exact K.czc2
  · exact K.wcac
  · exact K.wcaa.symm
  · exact K.aza2.symm

-- Lemma 3 core: no 6-cycle za1 - q1 - v1 - v2 - v3 - wab - za1 with q1 ∉ {a, wab} and v3 ≠ zb1
private lemma k3_no_c6_za1_wab (K : K3Cfg M)
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M) (noTh : NoTheta333 M)
    {q1 v1 v2 v3 : V}
    (hq1_a : q1 ≠ K.a) (hq1_wab : q1 ≠ K.wab) (hv3_zb1 : v3 ≠ K.zb1)
    (hnd6 : ([K.za1, q1, v1, v2, v3, K.wab] : List V).Nodup)
    (e1 : M.Adj K.za1 q1) (e2 : M.Adj q1 v1) (e3 : M.Adj v1 v2)
    (e4 : M.Adj v2 v3) (e5 : M.Adj v3 K.wab) : False := by
  have hnd12 : K.c12.Nodup := K.c12_nodup tri no4 no7 no8 noTh
  have h6 : K.za1 ≠ q1 ∧ K.za1 ≠ v1 ∧ K.za1 ≠ v2 ∧ K.za1 ≠ v3 ∧ K.za1 ≠ K.wab ∧
      q1 ≠ v1 ∧ q1 ≠ v2 ∧ q1 ≠ v3 ∧ q1 ≠ K.wab ∧
      v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ K.wab ∧ v2 ≠ v3 ∧ v2 ≠ K.wab ∧ v3 ≠ K.wab := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd6
    tauto
  rcases h6 with ⟨hza1_q1, hza1_v1, hza1_v2, hza1_v3, hza1_wab,
    hq1_v1, hq1_v2, hq1_v3, _, hv1_v2, hv1_v3, hv1_wab, hv2_v3, hv2_wab, hv3_wab⟩
  have n1n2 : ∀ {p q z : V}, M.Adj K.x p → M.Adj K.x q → M.Adj q z → p ≠ z := by
    intro p q z xp xq qz h; subst h; exact tri K.x q p xq qz xp.symm
  have n1w : ∀ {p w : V}, M.Adj K.x p → ¬ M.Adj K.x w → p ≠ w := fun xp hnx h => hnx (h ▸ xp)
  have bne : ∀ {p q zp zq : V}, p ≠ q → M.Adj K.x p → M.Adj K.x q →
      M.Adj p zp → M.Adj q zq → zp ≠ K.x → zp ≠ zq := by
    intro p q zp zq hpq xp xq pzp qzq hzx h; subst h
    exact no4 (shortSquare xp pzp qzq.symm xq.symm hzx.symm hpq)
  have h1 := k3_w_ne_z tri no4 no7 no8 K.hab K.hac K.hbc K.xa K.xb K.xc
    K.aza1 K.aza2 K.bzb1 K.bzb2 K.czc1 K.czc2
    K.hza1 K.hza2 K.hzb1 K.hzb2 K.hzc1 K.hzc2 K.hza K.hzb K.hnxwbc K.hnxwca
    K.waba K.wabb K.wbcb K.wbcc K.wcac K.wcaa
  have h2 := k3_w_ne_z tri no4 no7 no8 K.hbc K.hab.symm K.hac.symm K.xb K.xc K.xa
    K.bzb2 K.bzb1 K.czc1 K.czc2 K.aza2 K.aza1
    K.hzb2 K.hzb1 K.hzc1 K.hzc2 K.hza2 K.hza1 K.hzb.symm K.hzc K.hnxwca K.hnxwab
    K.wbcb K.wbcc K.wcac K.wcaa K.waba K.wabb
  have h3 := k3_w_ne_z tri no4 no7 no8 K.hac.symm K.hbc.symm K.hab K.xc K.xa K.xb
    K.czc2 K.czc1 K.aza2 K.aza1 K.bzb1 K.bzb2
    K.hzc2 K.hzc1 K.hza2 K.hza1 K.hzb1 K.hzb2 K.hzc.symm K.hza.symm K.hnxwab K.hnxwbc
    K.wcac K.wcaa K.waba K.wabb K.wbcb K.wbcc
  have hq1_x : q1 ≠ K.x := fun h => tri K.x K.a K.za1 K.xa K.aza1 (h ▸ e1)
  have hv3_x : v3 ≠ K.x := fun h => K.hnxwab (h ▸ e5)
  -- Step 1: q1 ∉ K.c12
  have hq1_out : q1 ∉ K.c12 := by
    simp only [K3Cfg.c12, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hq1_a rfl
    · exact hza1_q1 rfl
    · exact hq1_wab rfl
    · exact tri K.za1 K.wab K.zb1 K.waba K.wabb.symm e1.symm
    · exact no4 (shortSquare K.xa K.aza1 e1 K.xb.symm K.hza1.symm K.hab)
    · exact c7_of_7 tri no7 K.xc K.czc1 K.wbcc K.wbcb.symm e1.symm K.aza1.symm K.xa.symm
        K.hzc1.symm (n1w K.xc K.hnxwbc) (bne K.hbc.symm K.xc K.xb K.czc1 K.bzb2 K.hzc1)
        h2.2.2.2.2.2 (n1n2 K.xa K.xb K.bzb2).symm K.hza1 K.hac
    · -- q1 = K.wbc -> C8: x - b - zb1 - wab - za1 - wbc (= q1) - zc1 - c - x
      exact c8_of_8 tri no4 no8 K.xb K.bzb1 K.wabb K.waba.symm e1 K.wbcc.symm K.czc1.symm K.xc.symm
        K.hzb1.symm (n1w K.xb K.hnxwab) (bne K.hab.symm K.xb K.xa K.bzb1 K.aza1 K.hzb1)
        (fun h => by
          have : K.wab ∈ K.c12 := by simp [K3Cfg.c12]
          have hne : K.wab ≠ K.wbc := by
            simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.2.1
          exact hne h)
        (bne K.hac K.xa K.xc K.aza1 K.czc1 K.hza1) (n1w K.xc K.hnxwbc).symm K.hzc1 K.hbc.symm
    · exact c7_of_7 tri no7 K.xb K.bzb2 K.wbcb K.wbcc.symm e1.symm K.aza1.symm K.xa.symm
        K.hzb2.symm (n1w K.xb K.hnxwbc) (bne K.hbc K.xb K.xc K.bzb2 K.czc1 K.hzb2)
        h2.2.2.2.2.2 (n1n2 K.xa K.xc K.czc1).symm K.hza1 K.hab
    · exact no4 (shortSquare K.xa K.aza1 e1 K.xc.symm K.hza1.symm K.hac)
    · exact c7_of_7 tri no7 K.xb K.bzb1 K.wabb K.waba.symm e1 K.czc2.symm K.xc.symm
        K.hzb1.symm (n1w K.xb K.hnxwab) (bne K.hab.symm K.xb K.xa K.bzb1 K.aza1 K.hzb1)
        h1.2.2.2.2.2 (n1n2 K.xc K.xa K.aza1).symm K.hzc2 K.hbc.symm
    · exact no4 (shortSquare K.aza1 e1 K.wcaa.symm K.aza2.symm (n1w K.xa K.hnxwca) K.hza)
    · exact tri K.a K.za1 K.za2 K.aza1 e1 K.aza2.symm
  -- Step 2: v3 ∉ K.c12
  have hv3_out : v3 ∉ K.c12 := by
    simp only [K3Cfg.c12, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact tri K.a K.za1 K.wab K.aza1 K.waba e5.symm
    · exact hza1_v3 rfl
    · exact hv3_wab rfl
    · exact hv3_zb1 rfl
    · exact tri K.b K.zb1 K.wab K.bzb1 K.wabb e5.symm
    · exact no4 (shortSquare K.bzb1 K.wabb e5.symm K.bzb2.symm (n1w K.xb K.hnxwab) K.hzb)
    · -- v3 = K.wbc -> C7: x - c - zc1 - wbc (= v3) - wab - za1 - a - x
      exact c7_of_7 tri no7 K.xc K.czc1 K.wbcc e5 K.waba.symm K.aza1.symm K.xa.symm
        K.hzc1.symm (n1w K.xc K.hnxwbc) h1.2.2.2.2.1.symm
        h2.2.2.2.2.2 (n1w K.xa K.hnxwab).symm K.hza1 K.hac
    · -- v3 = K.zc1 -> C8: x - a - za1 - wab - zc1 (= v3) - wbc - zb2 - b - x
      exact c8_of_8 tri no4 no8 K.xa K.aza1 K.waba e5.symm K.wbcc K.wbcb.symm K.bzb2.symm K.xb.symm
        K.hza1.symm (n1w K.xa K.hnxwab) (bne K.hac K.xa K.xc K.aza1 K.czc1 K.hza1)
        (by simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.2.1)
        (bne K.hbc.symm K.xc K.xb K.czc1 K.bzb2 K.hzc1) (n1w K.xb K.hnxwbc).symm K.hzb2 K.hab.symm
    · -- v3 = K.c -> C7: a - za1 - wab - c (= v3) - zc2 - wca - za2 - a
      exact c7_of_7 tri no7 K.aza1 K.waba e5.symm K.czc2 K.wcac K.wcaa.symm K.aza2.symm
        (n1w K.xa K.hnxwab) (n1n2 K.xc K.xa K.aza1).symm h1.2.2.2.2.2
        (n1w K.xc K.hnxwca) (bne K.hac.symm K.xc K.xa K.czc2 K.aza2 K.hzc2)
        (n1w K.xa K.hnxwca).symm K.hza.symm
    · -- v3 = K.zc2 -> C8: x - b - zb1 - wab - zc2 (= v3) - wca - za2 - a - x
      exact c8_of_8 tri no4 no8 K.xb K.bzb1 K.wabb e5.symm K.wcac K.wcaa.symm K.aza2.symm K.xa.symm
        K.hzb1.symm (n1w K.xb K.hnxwab) (bne K.hbc K.xb K.xc K.bzb1 K.czc2 K.hzb1)
        (by simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.2.2.2.2.2.1)
        (bne K.hac.symm K.xc K.xa K.czc2 K.aza2 K.hzc2) (n1w K.xa K.hnxwca).symm K.hza2 K.hab
    · -- v3 = K.wca -> C7: x - c - zc2 - wca (= v3) - wab - zb1 - b - x
      exact c7_of_7 tri no7 K.xc K.czc2 K.wcac e5 K.wabb.symm K.bzb1.symm K.xb.symm
        K.hzc2.symm (n1w K.xc K.hnxwca) h1.2.2.2.2.2.symm
        h3.2.2.2.2.1 (n1w K.xb K.hnxwab).symm K.hzb1 K.hbc
    · exact no4 (shortSquare K.aza1 K.waba e5.symm K.aza2.symm (n1w K.xa K.hnxwab) K.hza)
  -- Step 3: v1 ∉ K.c12
  have hv1_out : v1 ∉ K.c12 := by
    simp only [K3Cfg.c12, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact tri K.a K.za1 q1 K.aza1 e1 e2
    · exact hza1_v1 rfl
    · exact hv1_wab rfl
    · exact no4 (shortSquare e1 e2 K.wabb K.waba.symm (bne K.hab K.xa K.xb K.aza1 K.bzb1 K.hza1) hq1_wab)
    · -- v1 = K.b: case split v2 ∈ {zb1, zb2, x}, else not_five_neighbors at b
      by_cases hv2b1 : v2 = K.zb1
      · subst hv2b1; exact tri K.zb1 v3 K.wab e4 e5 K.wabb.symm
      · by_cases hv2b2 : v2 = K.zb2
        · subst hv2b2
          -- C7: x - a - za1 - wab - v3 - zb2 - b - x
          exact c7_of_7 tri no7 K.xa K.aza1 K.waba e5.symm e4.symm K.bzb2.symm K.xb.symm
            K.hza1.symm (n1w K.xa K.hnxwab) hza1_v3
            (fun h => by simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.1 h)
            (fun h => hv3_out (by simp [K3Cfg.c12, h])) K.hzb2 K.hab.symm
        · by_cases hv2x : v2 = K.x
          · subst hv2x
            -- C8: x - v3 - wab - zb1 - b - q1 - za1 - a - x
            exact c8_of_8 tri no4 no8 e4 e5 K.wabb.symm K.bzb1.symm e2.symm e1.symm K.aza1.symm K.xa.symm
              K.hwabx.symm hv3_zb1 (n1w K.xb K.hnxwab).symm
              (fun h => hq1_out (by simp [K3Cfg.c12, h.symm]))
              (n1n2 K.xb K.xa K.aza1) hq1_a K.hza1 (fun h => hv3_out (by simp [K3Cfg.c12, h]))
          · exact not_five_neighbors reg K.xb.symm K.bzb1 K.bzb2 e2.symm e3
              K.hzb1.symm K.hzb2.symm hq1_x.symm (Ne.symm hv2x) K.hzb
              (fun h => hq1_out (by simp [K3Cfg.c12, h.symm])) (Ne.symm hv2b1)
              (fun h => hq1_out (by simp [K3Cfg.c12, h.symm])) (Ne.symm hv2b2) hq1_v2
    · -- v1 = K.zb2
      by_cases hv2b : v2 = K.b
      · subst hv2b
        exact no4 (shortSquare K.bzb1 K.wabb e5.symm e4.symm (n1w K.xb K.hnxwab) hv3_zb1.symm)
      · -- C8: x - b - zb2 (= v1) - v2 - v3 - wab - za1 - a - x
        exact c8_of_8 tri no4 no8 K.xb K.bzb2 e3 e4 e5 K.waba.symm K.aza1.symm K.xa.symm
          K.hzb2.symm (Ne.symm hv2b) hv1_v3 hv2_wab hza1_v3.symm
          (n1w K.xa K.hnxwab).symm K.hza1 K.hab
    · -- v1 = K.wbc -> C7: x - b - zb2 - wbc (= v1) - q1 - za1 - a - x
      exact c7_of_7 tri no7 K.xb K.bzb2 K.wbcb e2.symm e1.symm K.aza1.symm K.xa.symm
        K.hzb2.symm (n1w K.xb K.hnxwbc) (fun h => hq1_out (by simp [K3Cfg.c12, h.symm]))
        h2.2.2.2.2.2 hq1_a K.hza1 K.hab
    · -- v1 = K.zc1 -> C8: x - b - zb2 - wbc - zc1 (= v1) - q1 - za1 - a - x
      exact c8_of_8 tri no4 no8 K.xb K.bzb2 K.wbcb K.wbcc.symm e2.symm e1.symm K.aza1.symm K.xa.symm
        K.hzb2.symm (n1w K.xb K.hnxwbc) (bne K.hbc K.xb K.xc K.bzb2 K.czc1 K.hzb2)
        (fun h => hq1_out (by simp [K3Cfg.c12, h.symm]))
        (bne K.hac.symm K.xc K.xa K.czc1 K.aza1 K.hzc1) hq1_a K.hza1 K.hab
    · -- v1 = K.c -> C7: x - c (= v1) - q1 - za1 - wab - zb1 - b - x
      exact c7_of_7 tri no7 K.xc e2.symm e1.symm K.waba K.wabb.symm K.bzb1.symm K.xb.symm
        hq1_x.symm (n1n2 K.xc K.xa K.aza1) hq1_wab
        (bne K.hab K.xa K.xb K.aza1 K.bzb1 K.hza1) (n1w K.xb K.hnxwab).symm K.hzb1 K.hbc
    · -- v1 = K.zc2
      by_cases hv2c : v2 = K.c
      · subst hv2c
        -- C8: a - za1 - wab - v3 - c (= v2) - zc2 (= v1) - wca - za2 - a
        exact c8_of_8 tri no4 no8 K.aza1 K.waba e5.symm e4.symm e3.symm K.wcac K.wcaa.symm K.aza2.symm
          (n1w K.xa K.hnxwab) hza1_v3 (n1w K.xc K.hnxwab).symm hv1_v3.symm
          (n1w K.xc K.hnxwca) (bne K.hac.symm K.xc K.xa K.czc2 K.aza2 K.hzc2)
          (n1w K.xa K.hnxwca).symm K.hza.symm
      · -- C8: x - b - zb1 - wab - v3 - v2 - zc2 (= v1) - c - x
        exact c8_of_8 tri no4 no8 K.xb K.bzb1 K.wabb e5.symm e4.symm e3.symm K.czc2.symm K.xc.symm
          K.hzb1.symm (n1w K.xb K.hnxwab) hv3_zb1.symm hv2_wab.symm hv1_v3.symm
          hv2c K.hzc2 K.hbc.symm
    · -- v1 = K.wca -> C7: x - c - zc2 - wca (= v1) - q1 - za1 - a - x
      exact c7_of_7 tri no7 K.xc K.czc2 K.wcac e2.symm e1.symm K.aza1.symm K.xa.symm
        K.hzc2.symm (n1w K.xc K.hnxwca) (fun h => hq1_out (by simp [K3Cfg.c12, h.symm]))
        h3.2.2.2.1 hq1_a K.hza1 K.hac
    · exact no4 (shortSquare K.aza1 e1 e2 K.aza2.symm hq1_a.symm K.hza)
  -- Step 4: v2 ∉ K.c12
  have hv1_x : v1 ≠ K.x := fun h => no4 (shortSquare K.xa K.aza1 e1 (h ▸ e2) K.hza1.symm hq1_a.symm)
  have hv2_out : v2 ∉ K.c12 := by
    simp only [K3Cfg.c12, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact not_five_neighbors reg K.xa.symm K.aza1 K.aza2 e3.symm e4
        K.hza1.symm K.hza2.symm hv1_x.symm hv3_x.symm K.hza
        (fun h => hv1_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hv3_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hv1_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hv3_out (by simp [K3Cfg.c12, h.symm])) hv1_v3
    · exact hza1_v2 rfl
    · exact hv2_wab rfl
    · exact tri K.zb1 v3 K.wab e4 e5 K.wabb.symm
    · exact not_five_neighbors reg K.xb.symm K.bzb1 K.bzb2 e3.symm e4
        K.hzb1.symm K.hzb2.symm hv1_x.symm hv3_x.symm K.hzb
        (fun h => hv1_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hv3_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hv1_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hv3_out (by simp [K3Cfg.c12, h.symm])) hv1_v3
    · -- v2 = K.zb2 -> C7: x - a - za1 - wab - v3 - zb2 (= v2) - b - x
      exact c7_of_7 tri no7 K.xa K.aza1 K.waba e5.symm e4.symm K.bzb2.symm K.xb.symm
        K.hza1.symm (n1w K.xa K.hnxwab) hza1_v3
        (by simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.1)
        (fun h => hv3_out (by simp [K3Cfg.c12, h])) K.hzb2 K.hab.symm
    · -- v2 = K.wbc -> C8: x - a - za1 - wab - v3 - wbc (= v2) - zb2 - b - x
      exact c8_of_8 tri no4 no8 K.xa K.aza1 K.waba e5.symm e4.symm K.wbcb.symm K.bzb2.symm K.xb.symm
        K.hza1.symm (n1w K.xa K.hnxwab) hza1_v3
        (by simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.2.1)
        (fun h => hv3_out (by simp [K3Cfg.c12, h])) (n1w K.xb K.hnxwbc).symm K.hzb2 K.hab.symm
    · -- v2 = K.zc1 -> C7: x - a - za1 - wab - v3 - zc1 (= v2) - c - x
      exact c7_of_7 tri no7 K.xa K.aza1 K.waba e5.symm e4.symm K.czc1.symm K.xc.symm
        K.hza1.symm (n1w K.xa K.hnxwab) hza1_v3
        (by simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.2.2.1)
        (fun h => hv3_out (by simp [K3Cfg.c12, h])) K.hzc1 K.hac.symm
    · exact not_five_neighbors reg K.xc.symm K.czc1 K.czc2 e3.symm e4
        K.hzc1.symm K.hzc2.symm hv1_x.symm hv3_x.symm K.hzc
        (fun h => hv1_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hv3_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hv1_out (by simp [K3Cfg.c12, h.symm]))
        (fun h => hv3_out (by simp [K3Cfg.c12, h.symm])) hv1_v3
    · -- v2 = K.zc2 -> C7: x - b - zb1 - wab - v3 - zc2 (= v2) - c - x
      exact c7_of_7 tri no7 K.xb K.bzb1 K.wabb e5.symm e4.symm K.czc2.symm K.xc.symm
        K.hzb1.symm (n1w K.xb K.hnxwab) hv3_zb1.symm
        (by simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.2.2.2.2.1)
        (fun h => hv3_out (by simp [K3Cfg.c12, h])) K.hzc2 K.hbc.symm
    · -- v2 = K.wca -> C8: x - b - zb1 - wab - v3 - wca (= v2) - zc2 - c - x
      exact c8_of_8 tri no4 no8 K.xb K.bzb1 K.wabb e5.symm e4.symm K.wcac.symm K.czc2.symm K.xc.symm
        K.hzb1.symm (n1w K.xb K.hnxwab) hv3_zb1.symm
        (by simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.2.2.2.2.2.1)
        (fun h => hv3_out (by simp [K3Cfg.c12, h])) (n1w K.xc K.hnxwca).symm K.hzc2 K.hbc.symm
    · -- v2 = K.za2 -> C7: x - b - zb1 - wab - v3 - za2 (= v2) - a - x
      exact c7_of_7 tri no7 K.xb K.bzb1 K.wabb e5.symm e4.symm K.aza2.symm K.xa.symm
        K.hzb1.symm (n1w K.xb K.hnxwab) hv3_zb1.symm
        (by simp only [K3Cfg.c12, List.nodup_cons, List.mem_cons, not_or] at hnd12; exact hnd12.2.2.1.2.2.2.2.2.2.2.2.1)
        (fun h => hv3_out (by simp [K3Cfg.c12, h])) K.hza2 K.hab
  -- Assemble the 16-cycle replacing edge (za1, wab) of K.c12 with (za1, q1, v1, v2, v3, wab)
  let tail : List V := [K.wab, K.zb1, K.b, K.zb2, K.wbc, K.zc1, K.c, K.zc2, K.wca, K.za2]
  let L : List V := K.a :: K.za1 :: q1 :: v1 :: v2 :: v3 :: tail
  have hndL : L.Nodup := by
    have ha_t1 : K.a ∉ K.za1 :: tail := (List.nodup_cons.mp hnd12).1
    have hnd_t1 : (K.za1 :: tail).Nodup := (List.nodup_cons.mp hnd12).2
    have hza1_tail : K.za1 ∉ tail := (List.nodup_cons.mp hnd_t1).1
    have htail : tail.Nodup := (List.nodup_cons.mp hnd_t1).2
    have ha_za1 : K.a ≠ K.za1 := fun h => ha_t1 (h ▸ List.mem_cons_self ..)
    have ha_tail : K.a ∉ tail := fun hm => ha_t1 (List.mem_cons_of_mem K.za1 hm)
    have hsub_out : ∀ y, y ∉ K.c12 → y ∉ tail := fun y hy hm =>
      hy (List.mem_cons_of_mem K.a (List.mem_cons_of_mem K.za1 hm))
    have ha_ne : ∀ y, y ∉ K.c12 → K.a ≠ y := fun y hy h => hy (h ▸ List.mem_cons_self ..)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hsub_out v3 hv3_out, htail⟩⟩⟩⟩⟩⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨ha_za1, ha_ne q1 hq1_out, ha_ne v1 hv1_out, ha_ne v2 hv2_out, ha_ne v3 hv3_out, ha_tail⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨hza1_q1, hza1_v1, hza1_v2, hza1_v3, hza1_tail⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨hq1_v1, hq1_v2, hq1_v3, hsub_out q1 hq1_out⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨hv1_v2, hv1_v3, hsub_out v1 hv1_out⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨hv2_v3, hsub_out v2 hv2_out⟩
  refine c16_of_list no16 L rfl hndL ?_
  intro i; fin_cases i <;> dsimp [L, tail]
  · exact K.aza1
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact K.wabb.symm
  · exact K.bzb1.symm
  · exact K.bzb2
  · exact K.wbcb
  · exact K.wbcc.symm
  · exact K.czc1.symm
  · exact K.czc2
  · exact K.wcac
  · exact K.wcaa.symm
  · exact K.aza2.symm

-- K3Cfg symmetries
private def K3Cfg.flip_bc (K : K3Cfg M) : K3Cfg M where
  x := K.x; a := K.a; b := K.c; c := K.b
  za1 := K.za2; za2 := K.za1
  zb1 := K.zc2; zb2 := K.zc1
  zc1 := K.zb2; zc2 := K.zb1
  wab := K.wca; wbc := K.wbc; wca := K.wab
  hab := K.hac; hac := K.hab; hbc := K.hbc.symm
  xa := K.xa; xb := K.xc; xc := K.xb
  aza1 := K.aza2; aza2 := K.aza1
  bzb1 := K.czc2; bzb2 := K.czc1
  czc1 := K.bzb2; czc2 := K.bzb1
  hza1 := K.hza2; hza2 := K.hza1
  hzb1 := K.hzc2; hzb2 := K.hzc1
  hzc1 := K.hzb2; hzc2 := K.hzb1
  hza := K.hza.symm; hzb := K.hzc.symm; hzc := K.hzb.symm
  hwabx := K.hwcax; hwbcx := K.hwbcx; hwcax := K.hwabx
  hnxwab := K.hnxwca; hnxwbc := K.hnxwbc; hnxwca := K.hnxwab
  waba := K.wcaa; wabb := K.wcac
  wbcb := K.wbcc; wbcc := K.wbcb
  wcac := K.wabb; wcaa := K.waba

private def K3Cfg.swap_ab (K : K3Cfg M) : K3Cfg M where
  x := K.x; a := K.b; b := K.a; c := K.c
  za1 := K.zb1; za2 := K.zb2
  zb1 := K.za1; zb2 := K.za2
  zc1 := K.zc2; zc2 := K.zc1
  wab := K.wab; wbc := K.wca; wca := K.wbc
  hab := K.hab.symm; hac := K.hbc; hbc := K.hac
  xa := K.xb; xb := K.xa; xc := K.xc
  aza1 := K.bzb1; aza2 := K.bzb2
  bzb1 := K.aza1; bzb2 := K.aza2
  czc1 := K.czc2; czc2 := K.czc1
  hza1 := K.hzb1; hza2 := K.hzb2
  hzb1 := K.hza1; hzb2 := K.hza2
  hzc1 := K.hzc2; hzc2 := K.hzc1
  hza := K.hzb; hzb := K.hza; hzc := K.hzc.symm
  hwabx := K.hwabx; hwbcx := K.hwcax; hwcax := K.hwbcx
  hnxwab := K.hnxwab; hnxwbc := K.hnxwca; hnxwca := K.hnxwbc
  waba := K.wabb; wabb := K.waba
  wbcb := K.wcaa; wbcc := K.wcac
  wcac := K.wbcc; wcaa := K.wbcb

-- Symmetry of HEdge across an edge u - v
omit [Fintype V] [DecidableRel M.Adj] in
private lemma HEdge_edge_symm
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M)
    {u v r : V} (h : HEdge M u v r) : ∃ s, HEdge M v u s := by
  obtain ⟨hvr, uv, ur, w, z1, z2, hwu, hnxw, hz1u, hz2u, vz1, rz2, z1w, z2w⟩ := h
  refine ⟨z1, hz1u.symm, uv.symm, vz1, z2, r, w, ?_, ?_, hvr.symm, ?_, ur, z1w, rz2, z2w.symm⟩
  · intro h; exact tri u v r uv (h ▸ rz2).symm ur.symm
  · intro h; exact no4 (shortSquare uv h rz2.symm ur.symm hz2u.symm hvr)
  · intro h; subst h; exact hnxw uv

-- c6Ord ≤ 6 when one neighbor is isolated in H(v)
private lemma c6Ord_le_six_of_isolated
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (noTh : NoTheta333 M)
    {v p q r s : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hN : M.neighborFinset v = {p, q, r, s})
    (h1 : ¬ HEdge M v p q) (h2 : ¬ HEdge M v p r) (h3 : ¬ HEdge M v p s) :
    c6Ord M v ≤ 6 := by
  rw [he_count_eq reg tri no4 no8 noTh hpq hpr hps hqr hqs hrs hN]
  simp only [h1, h2, h3, ite_false]
  split_ifs <;> omega

-- c6Ord ≤ 6 for the za1 pattern: ¬{q1,wab}, ¬{q2,wab}, ¬({a,q1} ∧ {a,q2})
private lemma c6Ord_le_six_of_za1_pattern
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (noTh : NoTheta333 M)
    {v p q r s : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hN : M.neighborFinset v = {p, q, r, s})
    (hqr_no : ¬ HEdge M v q r) (hqs_no : ¬ HEdge M v q s)
    (hpr_ps : ¬ (HEdge M v p r ∧ HEdge M v p s)) :
    c6Ord M v ≤ 6 := by
  rw [he_count_eq reg tri no4 no8 noTh hpq hpr hps hqr hqs hrs hN]
  simp only [hqr_no, hqs_no, ite_false]
  by_cases ha : HEdge M v p r <;> by_cases hb : HEdge M v p s
  · exact (hpr_ps ⟨ha, hb⟩).elim
  · simp only [ha, hb, ite_true, ite_false]; split_ifs <;> omega
  · simp only [ha, hb, ite_true, ite_false]; split_ifs <;> omega
  · simp only [ha, hb, ite_true, ite_false]; split_ifs <;> omega

-- Helper: given a 4-regular vertex v with 3 known distinct neighbors, extract the 4th neighbor
private lemma fourth_neighbor (reg : M.IsRegularOfDegree 4) {v p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (vp : M.Adj v p) (vq : M.Adj v q) (vr : M.Adj v r) :
    ∃ s : V, s ≠ p ∧ s ≠ q ∧ s ≠ r ∧ M.neighborFinset v = {p, q, r, s} := by
  have hsub : ({p, q, r} : Finset V) ⊆ M.neighborFinset v := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with h | h | h <;> rw [h]
    · exact (M.mem_neighborFinset v p).mpr vp
    · exact (M.mem_neighborFinset v q).mpr vq
    · exact (M.mem_neighborFinset v r).mpr vr
  have hcard3 : ({p, q, r} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_pair hqr]
    simp [hpq, hpr]
  have hcard4 : (M.neighborFinset v).card = 4 := by rw [card_neighborFinset_eq_degree, reg v]
  have hdiff : ((M.neighborFinset v) \ {p, q, r}).card = 1 := by
    rw [card_sdiff, inter_eq_left.mpr hsub, hcard4, hcard3]
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hdiff
  have hsmem : s ∈ (M.neighborFinset v) \ {p, q, r} := hs ▸ mem_singleton_self s
  obtain ⟨hsN, hsnot⟩ := mem_sdiff.mp hsmem
  simp only [mem_insert, mem_singleton, not_or] at hsnot
  refine ⟨s, hsnot.1, hsnot.2.1, hsnot.2.2, ?_⟩
  ext u
  constructor
  · intro hu
    by_cases h3 : u ∈ ({p, q, r} : Finset V)
    · simp only [mem_insert, mem_singleton] at h3 ⊢; tauto
    · have : u ∈ (M.neighborFinset v) \ {p, q, r} := mem_sdiff.mpr ⟨hu, h3⟩
      rw [hs, mem_singleton] at this
      simp only [mem_insert, mem_singleton]; right; right; right; exact this
  · intro hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with h | h | h | h <;> rw [h]
    · exact (M.mem_neighborFinset v p).mpr vp
    · exact (M.mem_neighborFinset v q).mpr vq
    · exact (M.mem_neighborFinset v r).mpr vr
    · exact hsN

-- Helper: given a 4-regular vertex v with 2 known distinct neighbors, extract the other 2 neighbors
private lemma two_other_neighbors (reg : M.IsRegularOfDegree 4) {v p q : V}
    (hpq : p ≠ q) (vp : M.Adj v p) (vq : M.Adj v q) :
    ∃ r s : V, r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q ∧ r ≠ s ∧ M.neighborFinset v = {p, q, r, s} := by
  have hsub : ({p, q} : Finset V) ⊆ M.neighborFinset v := by
    intro u hu; simp only [mem_insert, mem_singleton] at hu
    rcases hu with h | h <;> rw [h]
    · exact (M.mem_neighborFinset v p).mpr vp
    · exact (M.mem_neighborFinset v q).mpr vq
  have hdiff : ((M.neighborFinset v) \ {p, q}).card = 2 := by
    rw [card_sdiff, inter_eq_left.mpr hsub, card_neighborFinset_eq_degree, reg v, card_pair hpq]
  obtain ⟨r, s, hrs, hEq⟩ := Finset.card_eq_two.mp hdiff
  have hr : r ∈ (M.neighborFinset v) \ {p, q} := hEq ▸ mem_insert_self r {s}
  have hs : s ∈ (M.neighborFinset v) \ {p, q} := hEq ▸ mem_insert_of_mem (mem_singleton_self s)
  obtain ⟨hrN, hrnot⟩ := mem_sdiff.mp hr
  obtain ⟨hsN, hsnot⟩ := mem_sdiff.mp hs
  simp only [mem_insert, mem_singleton, not_or] at hrnot hsnot
  refine ⟨r, s, hrnot.1, hrnot.2, hsnot.1, hsnot.2, hrs, ?_⟩
  ext u; constructor
  · intro hu
    by_cases h2 : u ∈ ({p, q} : Finset V)
    · simp only [mem_insert, mem_singleton] at h2 ⊢; tauto
    · have : u ∈ (M.neighborFinset v) \ {p, q} := mem_sdiff.mpr ⟨hu, h2⟩
      rw [hEq] at this; simp only [mem_insert, mem_singleton] at this ⊢; tauto
  · intro hu; simp only [mem_insert, mem_singleton] at hu
    rcases hu with h | h | h | h <;> rw [h]
    · exact (M.mem_neighborFinset v p).mpr vp
    · exact (M.mem_neighborFinset v q).mpr vq
    · exact hrN
    · exact hsN

-- Key helper: from a 6-cycle witness in HEdge M u p q, extract the 6-vertex Nodup list
omit [Fintype V] [DecidableRel M.Adj] in
private lemma hedge_six_nodup
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M)
    {u p q w z1 z2 : V}
    (hpq : p ≠ q) (up : M.Adj u p) (uq : M.Adj u q)
    (hwu : w ≠ u) (hnxw : ¬ M.Adj u w) (hz1 : z1 ≠ u) (hz2 : z2 ≠ u)
    (pz1 : M.Adj p z1) (qz2 : M.Adj q z2) (z1w : M.Adj z1 w) (z2w : M.Adj z2 w) :
    ([u, p, z1, w, z2, q] : List V).Nodup := by
  have up_ne : u ≠ p := up.ne
  have uq_ne : u ≠ q := uq.ne
  have pz1_ne : p ≠ z1 := pz1.ne
  have qz2_ne : q ≠ z2 := qz2.ne
  have pw_ne : p ≠ w := fun h => hnxw (h ▸ up)
  have qw_ne : q ≠ w := fun h => hnxw (h ▸ uq)
  have pz2_ne : p ≠ z2 := fun h => tri u q p uq (h ▸ qz2) up.symm
  have qz1_ne : q ≠ z1 := fun h => tri u p q up (h ▸ pz1) uq.symm
  have z1w_ne : z1 ≠ w := z1w.ne
  have z2w_ne : z2 ≠ w := z2w.ne
  have z1z2_ne : z1 ≠ z2 := fun h => by
    subst h; exact no4 (shortSquare up pz1 qz2.symm uq.symm hz1.symm hpq)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  exact ⟨⟨up_ne, hz1.symm, hwu.symm, hz2.symm, uq_ne⟩,
    ⟨pz1_ne, pw_ne, pz2_ne, hpq⟩, ⟨z1w_ne, z1z2_ne, qz1_ne.symm⟩,
    ⟨z2w_ne.symm, qw_ne.symm⟩, ⟨qz2_ne.symm, not_false⟩⟩

-- For a K3Cfg K where K.a has NO HEdge to the 4th neighbor d of K.x:
-- K.a and ALL its other 3 neighbors za1, za2, za3 have c6Ord ≤ 6!
private lemma k3_a_and_neighbors_le_six (K : K3Cfg M)
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M) (noTh : NoTheta333 M)
    {d : V} (had : K.a ≠ d) (hbd : K.b ≠ d) (hcd : K.c ≠ d)
    (hNx : M.neighborFinset K.x = {K.a, K.b, K.c, d})
    (hno_ad : ¬ HEdge M K.x K.a d) :
    c6Ord M K.a ≤ 6 ∧ ∀ y, M.Adj K.a y → y ≠ K.x → c6Ord M y ≤ 6 := by
  -- Extract za3, the 4th neighbor of K.a
  obtain ⟨za3, hza3_x, hza3_1, hza3_2, hNa⟩ :=
    fourth_neighbor reg K.hza1.symm K.hza2.symm K.hza K.xa.symm K.aza1 K.aza2
  have aza3 : M.Adj K.a za3 := (M.mem_neighborFinset K.a za3).mp (by rw [hNa]; simp only [mem_insert, mem_singleton]; tauto)
  -- Helper: ¬ HEdge M K.a za3 K.za1 (via Lemma 2 + W_shared_branch_ne at K.a)
  have hno_za3_za1 : ∀ (K' : K3Cfg M) {z3 : V},
      z3 ≠ K'.x → z3 ≠ K'.za1 → z3 ≠ K'.za2 → ¬ HEdge M K'.a z3 K'.za1 := by
    intro K' z3 hz3x hz31 hz32 h
    obtain ⟨_, az3, aza1, u2, u3, u1, hu2a, hnau2, hu3a, hu1a, z3u3, za1u1, u3u2, u1u2⟩ := h
    have hu1_wab : u1 ≠ K'.wab := by
      -- HEdge M K'.a K'.za1 K'.x uses w1 = K'.zb1, z1 = K'.wab (under za1), y1 = K'.b (under x)
      have hnb : ¬ M.Adj K'.a K'.b := fun hab => tri K'.x K'.a K'.b K'.xa hab K'.xb.symm
      have hnzb1 : ¬ M.Adj K'.a K'.zb1 := fun h =>
        no4 (shortSquare K'.xa h K'.bzb1.symm K'.xb.symm K'.hzb1.symm K'.hab)
      have hzb1a : K'.zb1 ≠ K'.a := fun h => tri K'.x K'.b K'.a K'.xb (h ▸ K'.bzb1) K'.xa.symm
      have hwab_a : K'.wab ≠ K'.a := fun h => K'.hnxwab (h ▸ K'.xa)
      have hba : K'.b ≠ K'.a := K'.hab.symm
      exact (W_shared_branch_ne tri no4 no8 noTh K'.hza1 hz31.symm hz3x.symm
        K'.aza1 K'.xa.symm az3 hzb1a hnzb1 hu2a hnau2
        hwab_a hba hu1a hu3a K'.waba K'.xb K'.wabb.symm K'.bzb1 za1u1 z3u3 u1u2 u3u2).symm
    have hnd6 := hedge_six_nodup tri no4 hz31 az3 aza1 hu2a hnau2 hu3a hu1a z3u3 za1u1 u3u2 u1u2
    exact k3_no_c6_a_za1 K' reg tri no4 no7 no8 no16 noTh hz3x hz31 hz32 hu1_wab
      hnd6 az3 z3u3 u3u2 u1u2.symm za1u1.symm
  -- Helper: ¬ HEdge M K.a za3 K.x
  have hno_za3_x : ¬ HEdge M K.a za3 K.x := by
    intro h
    obtain ⟨_, az3, _, w, u3, y, hwa, hnaw, hu3a, hya, z3u3, xy, u3w, yw⟩ := h
    have hyN : y ∈ M.neighborFinset K.x := (M.mem_neighborFinset K.x y).mpr xy
    rw [hNx] at hyN
    simp only [mem_insert, mem_singleton] at hyN
    have hu3x : u3 ≠ K.x := fun h => tri K.x K.a za3 K.xa az3 (h ▸ z3u3)
    have hnxu3' : ¬ M.Adj K.x u3 := fun h =>
      no4 (shortSquare K.xa az3 z3u3 h.symm hza3_x.symm hu3a.symm)
    have hwy : w ≠ K.x := fun h => hnaw (h ▸ K.xa.symm)
    rcases hyN with hy | hy | hy | hy
    · exact hya hy
    · rw [hy] at yw
      have hw_eq := W_bp_unique tri no4 no8 noTh K.hab K.xa K.xb
        K.hnxwab hnxu3' K.hza1 K.hzb1 hza3_x hwy
        K.aza1 K.bzb1 K.waba K.wabb az3 yw z3u3 u3w.symm
      exact no4 (shortSquare K.aza1 K.waba (hw_eq ▸ z3u3).symm az3.symm (fun h => K.hnxwab (h ▸ K.xa)) hza3_1.symm)
    · rw [hy] at yw
      have hw_eq := W_bp_unique tri no4 no8 noTh K.hac K.xa K.xc
        K.hnxwca hnxu3' K.hza2 K.hzc2 hza3_x hwy
        K.aza2 K.czc2 K.wcaa K.wcac az3 yw z3u3 u3w.symm
      exact no4 (shortSquare K.aza2 K.wcaa (hw_eq ▸ z3u3).symm az3.symm (fun h => K.hnxwca (h ▸ K.xa)) hza3_2.symm)
    · rw [hy] at xy yw
      exact hno_ad ⟨had, K.xa, xy, u3, za3, w, hu3x, hnxu3', hza3_x, hwy, az3, yw, z3u3, u3w.symm⟩
  -- So za3 is isolated in H(K.a)!
  have hno_za3_1 : ¬ HEdge M K.a za3 K.za1 := hno_za3_za1 K hza3_x hza3_1 hza3_2
  have hno_za3_2 : ¬ HEdge M K.a za3 K.za2 := hno_za3_za1 K.flip_bc hza3_x hza3_2 hza3_1
  have hc6_a : c6Ord M K.a ≤ 6 :=
    c6Ord_le_six_of_isolated reg tri no4 no8 noTh hza3_x hza3_1 hza3_2 K.hza1.symm K.hza2.symm K.hza
      (by rw [hNa]; ext u; simp only [mem_insert, mem_singleton]; tauto) hno_za3_x hno_za3_1 hno_za3_2
  -- Also c6Ord M za3 ≤ 6 because K.a is isolated in H(za3)!
  have hc6_za3 : c6Ord M za3 ≤ 6 := by
    obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, hN3⟩ := deg4_neighbors reg za3
    have ha_mem : K.a ∈ M.neighborFinset za3 := (M.mem_neighborFinset za3 K.a).mpr aza3.symm
    have hno_a : ∀ t, ¬ HEdge M za3 K.a t := by
      intro t ht
      obtain ⟨r', hr'⟩ := HEdge_edge_symm tri no4 ht
      have hr'N : r' ∈ M.neighborFinset K.a := (M.mem_neighborFinset K.a r').mpr hr'.2.2.1
      rw [hNa] at hr'N; simp only [mem_insert, mem_singleton] at hr'N
      rcases hr'N with rfl | rfl | rfl | rfl
      · exact hno_za3_x hr'
      · exact hno_za3_1 hr'
      · exact hno_za3_2 hr'
      · exact hr'.1 rfl
    rw [hN3] at ha_mem; simp only [mem_insert, mem_singleton] at ha_mem
    rcases ha_mem with rfl | rfl | rfl | rfl
    · exact c6Ord_le_six_of_isolated reg tri no4 no8 noTh hpq hpr hps hqr hqs hrs hN3 (hno_a q) (hno_a r) (hno_a s)
    · exact c6Ord_le_six_of_isolated reg tri no4 no8 noTh hpq.symm hqr hqs hpr hps hrs
        (by rw [hN3]; ext u; simp only [mem_insert, mem_singleton]; tauto) (hno_a p) (hno_a r) (hno_a s)
    · exact c6Ord_le_six_of_isolated reg tri no4 no8 noTh hpr.symm hqr.symm hrs hpq hps hqs
        (by rw [hN3]; ext u; simp only [mem_insert, mem_singleton]; tauto) (hno_a p) (hno_a q) (hno_a s)
    · exact c6Ord_le_six_of_isolated reg tri no4 no8 noTh hps.symm hqs.symm hrs.symm hpq hpr hqr
        (by rw [hN3]; ext u; simp only [mem_insert, mem_singleton]; tauto) (hno_a p) (hno_a q) (hno_a r)
  -- Helper: c6Ord M K'.za1 ≤ 6 for any K' : K3Cfg M
  have hc6_za1_fn : ∀ (K' : K3Cfg M), c6Ord M K'.za1 ≤ 6 := by
    intro K'
    have ha_wab : K'.a ≠ K'.wab := fun h => K'.hnxwab (h ▸ K'.xa)
    obtain ⟨q1, q2, hq1a, hq1w, hq2a, hq2w, hq12, hN1⟩ :=
      two_other_neighbors reg ha_wab K'.aza1.symm K'.waba
    have hq1_adj : M.Adj K'.za1 q1 := (M.mem_neighborFinset K'.za1 q1).mp (by rw [hN1]; simp only [mem_insert, mem_singleton]; tauto)
    have hq2_adj : M.Adj K'.za1 q2 := (M.mem_neighborFinset K'.za1 q2).mp (by rw [hN1]; simp only [mem_insert, mem_singleton]; tauto)
    -- Base HEdge M K'.za1 K'.wab K'.a via w1 = K'.b, z1 = K'.zb1, y1 = K'.x
    have hb_ne_za1 : K'.b ≠ K'.za1 := fun h => tri K'.x K'.a K'.b K'.xa (h ▸ K'.aza1) K'.xb.symm
    have hnb_za1 : ¬ M.Adj K'.za1 K'.b := fun h =>
      no4 (shortSquare K'.xa K'.aza1 h K'.xb.symm K'.hza1.symm K'.hab)
    have hzb1_ne_za1 : K'.zb1 ≠ K'.za1 := fun h =>
      no4 (shortSquare K'.xa K'.aza1 (h ▸ K'.bzb1).symm K'.xb.symm K'.hza1.symm K'.hab)
    -- Helper: ¬ HEdge M K'.za1 q K'.wab for q ∈ {q1, q2}
    have hno_q_wab : ∀ {q : V}, q ≠ K'.a → q ≠ K'.wab → ¬ HEdge M K'.za1 q K'.wab := by
      intro q hqa hqw h
      obtain ⟨_, z1q, z1w, v2, v1, v3, hv2z, hnzv2, hv1z, hv3z, qv1, wv3, v1v2, v3v2⟩ := h
      have hv3_zb1 : v3 ≠ K'.zb1 :=
        (W_shared_branch_ne tri no4 no8 noTh ha_wab.symm hqw.symm hqa.symm
          K'.waba K'.aza1.symm z1q hb_ne_za1 hnb_za1 hv2z hnzv2
          hzb1_ne_za1 K'.hza1.symm hv3z hv1z K'.wabb.symm K'.xa.symm K'.bzb1.symm K'.xb
          wv3 qv1 v3v2 v1v2).symm
      have hnd6 := hedge_six_nodup tri no4 hqw z1q z1w hv2z hnzv2 hv1z hv3z qv1 wv3 v1v2 v3v2
      exact k3_no_c6_za1_wab K' reg tri no4 no7 no8 no16 noTh hqa hqw hv3_zb1
        hnd6 z1q qv1 v1v2 v3v2.symm wv3.symm
    -- Helper: ¬ (HEdge M K'.za1 K'.a q1 ∧ HEdge M K'.za1 K'.a q2)
    have hno_both : ¬ (HEdge M K'.za1 K'.a q1 ∧ HEdge M K'.za1 K'.a q2) := by
      rintro ⟨h1, h2⟩
      obtain ⟨_, _, _, w1, u1, v1, hw1z, hnzw1, hu1z, hv1z, au1, q1v1, u1w1, v1w1⟩ := h1
      obtain ⟨_, _, _, w2, u2, v2, hw2z, hnzw2, hu2z, hv2z, au2, q2v2, u2w2, v2w2⟩ := h2
      -- Both u1 and u2 must equal K'.za2!
      have hu_eq_za2 : ∀ {q w u v : V}, q ≠ K'.a → q ≠ K'.wab →
          M.Adj K'.za1 q → w ≠ K'.za1 → ¬ M.Adj K'.za1 w → u ≠ K'.za1 → v ≠ K'.za1 →
          M.Adj K'.a u → M.Adj q v → M.Adj u w → M.Adj v w → u = K'.za2 := by
        intro q w u v hqa hqw zq hwz hnzw huz hvz au qv uw vw
        -- u ≠ K'.x by W_shared_branch_ne at K'.za1 with p = K'.a, q_base = K'.wab, r = q
        have hu_x : u ≠ K'.x :=
          (W_shared_branch_ne tri no4 no8 noTh ha_wab hqa.symm hqw.symm
            K'.aza1.symm K'.waba zq hb_ne_za1 hnb_za1 hwz hnzw
            K'.hza1.symm hzb1_ne_za1 huz hvz K'.xa.symm K'.wabb.symm K'.xb K'.bzb1.symm
            au qv uw vw).symm
        by_contra hu_2
        -- Then u ∉ {K'.x, K'.za1, K'.za2}, and q ≠ K'.wab, contradicting Lemma 2!
        have hnd6 := hedge_six_nodup tri no4 hqa.symm K'.aza1.symm zq hwz hnzw huz hvz au qv uw vw
        have hnd6' : ([K'.a, u, w, v, q, K'.za1] : List V).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true] at hnd6 ⊢
          rcases hnd6 with ⟨⟨h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, ⟨h10, h11, h12⟩, ⟨h13, h14⟩, h15, _⟩
          exact ⟨⟨h6, h7, h8, h9, fun h => h1 h.symm⟩, ⟨h10, h11, h12, fun h => h2 h.symm⟩,
            ⟨h13, h14, fun h => h3 h.symm⟩, ⟨h15, fun h => h4 h.symm⟩, ⟨fun h => h5 h.symm, not_false⟩⟩
        exact k3_no_c6_a_za1 K' reg tri no4 no7 no8 no16 noTh hu_x huz hu_2 hqw
          hnd6' au uw vw.symm qv.symm zq.symm
      have hu1 : u1 = K'.za2 := hu_eq_za2 hq1a hq1w hq1_adj hw1z hnzw1 hu1z hv1z au1 q1v1 u1w1 v1w1
      have hu2 : u2 = K'.za2 := hu_eq_za2 hq2a hq2w hq2_adj hw2z hnzw2 hu2z hv2z au2 q2v2 u2w2 v2w2
      exact W_shared_branch_ne tri no4 no8 noTh hq1a.symm hq2a.symm hq12
        K'.aza1.symm hq1_adj hq2_adj hw1z hnzw1 hw2z hnzw2
        hu1z hv1z hu2z hv2z au1 q1v1 u1w1 v1w1 au2 q2v2 u2w2 v2w2 (hu1.trans hu2.symm)
    exact c6Ord_le_six_of_za1_pattern reg tri no4 no8 noTh ha_wab hq1a.symm hq2a.symm hq1w.symm hq2w.symm hq12
      hN1 (fun h => hno_q_wab hq1a hq1w h.symm) (fun h => hno_q_wab hq2a hq2w h.symm) hno_both
  refine ⟨hc6_a, fun y hay hyx => ?_⟩
  have hyN : y ∈ M.neighborFinset K.a := (M.mem_neighborFinset K.a y).mpr hay
  rw [hNa] at hyN; simp only [mem_insert, mem_singleton] at hyN
  rcases hyN with rfl | rfl | rfl | rfl
  · exact (hyx rfl).elim
  · exact hc6_za1_fn K
  · exact hc6_za1_fn K.flip_bc
  · exact hc6_za3

-- Every vertex x with c6Ord M x = 8 has two distinct neighbors a, b with c6Ord ≤ 6
-- whose ONLY neighbor with c6Ord = 8 is x!
private lemma s8_has_two_exclusive_neighbors
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M) (noTh : NoTheta333 M)
    {x : V} (hx8 : c6Ord M x = 8) :
    ∃ a b : V, a ≠ b ∧ M.Adj x a ∧ M.Adj x b ∧
      c6Ord M a ≤ 6 ∧ c6Ord M b ≤ 6 ∧
      (∀ y, M.Adj a y → y ≠ x → c6Ord M y ≤ 6) ∧
      (∀ y, M.Adj b y → y ≠ x → c6Ord M y ≤ 6) := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hNx, eab, ebc, eca, ecd⟩ :=
    paw_of_c6Ord_eq_eight reg tri no4 no7 no8 no16 noTh hx8
  have hno_ad : ¬ HEdge M x a d := fun ead =>
    no_c4_in_H tri no4 no7 no8 no16 noTh hab hac had hbc hbd hcd eab ebc ecd ead.symm
  have hno_bd : ¬ HEdge M x b d := fun ebd =>
    no_c4_in_H tri no4 no7 no8 no16 noTh hab.symm hbc hbd hac had hcd eab.symm eca.symm ecd ebd.symm
  -- Build K3Cfg M from eab, ebc, eca
  obtain ⟨_, xa, xb, wab, za1, zb1, hwabx, hnxwab, hza1, hzb1, aza1, bzb1, waba, wabb⟩ := eab
  obtain ⟨_, _, xc, wbc, zb2, zc1, hwbcx, hnxwbc, hzb2, hzc1, bzb2, czc1, wbcb, wbcc⟩ := ebc
  obtain ⟨_, _, _, wca, zc2, za2, hwcax, hnxwca, hzc2, hza2, czc2, aza2, wcac, wcaa⟩ := eca
  have hza : za1 ≠ za2 := W_shared_branch_ne tri no4 no8 noTh hab hac hbc xa xb xc
    hwabx hnxwab hwcax hnxwca hza1 hzb1 hza2 hzc2 aza1 bzb1 waba wabb aza2 czc2 wcaa wcac
  have hzb : zb1 ≠ zb2 := W_shared_branch_ne tri no4 no8 noTh hab.symm hbc hac xb xa xc
    hwabx hnxwab hwbcx hnxwbc hzb1 hza1 hzb2 hzc1 bzb1 aza1 wabb waba bzb2 czc1 wbcb wbcc
  have hzc : zc1 ≠ zc2 := W_shared_branch_ne tri no4 no8 noTh hbc.symm hac.symm hab.symm xc xb xa
    hwbcx hnxwbc hwcax hnxwca hzc1 hzb2 hzc2 hza2 czc1 bzb2 wbcc wbcb czc2 aza2 wcac wcaa
  let K : K3Cfg M :=
    { x, a, b, c, za1, za2, zb1, zb2, zc1, zc2, wab, wbc, wca,
      hab, hac, hbc, xa, xb, xc, aza1, aza2, bzb1, bzb2, czc1, czc2,
      hza1, hza2, hzb1, hzb2, hzc1, hzc2, hza, hzb, hzc,
      hwabx, hwbcx, hwcax, hnxwab, hnxwbc, hnxwca,
      waba, wabb, wbcb, wbcc, wcac, wcaa }
  have ha_res := k3_a_and_neighbors_le_six K reg tri no4 no7 no8 no16 noTh had hbd hcd hNx hno_ad
  have hb_res := k3_a_and_neighbors_le_six K.swap_ab reg tri no4 no7 no8 no16 noTh hbd had hcd
    (by change M.neighborFinset x = {b, a, c, d}; rw [hNx]; ext u; simp only [mem_insert, mem_singleton]; constructor <;> rintro (rfl|rfl|rfl|rfl) <;> simp) hno_bd
  exact ⟨a, b, hab, xa, xb, ha_res.1, hb_res.1, ha_res.2, hb_res.2⟩

-- Discharging Corollary: 3 * ∑ v, c6Ord M v ≤ 20 * |V|
private lemma three_mul_sum_c6Ord_le
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M) (noTh : NoTheta333 M) :
    3 * ∑ v : V, c6Ord M v ≤ 20 * Fintype.card V := by
  classical
  let S8 : Finset V := univ.filter fun x => c6Ord M x = 8
  -- Step 1: 3 * S8.card ≤ Fintype.card V via disjoint 3-element blocks {x, a(x), b(x)}
  have hS8_bound : 3 * S8.card ≤ Fintype.card V := by
    have hex : ∀ x : V, x ∈ S8 → ∃ a b : V, a ≠ b ∧ M.Adj x a ∧ M.Adj x b ∧
        c6Ord M a ≤ 6 ∧ c6Ord M b ≤ 6 ∧
        (∀ y, M.Adj a y → y ≠ x → c6Ord M y ≤ 6) ∧
        (∀ y, M.Adj b y → y ≠ x → c6Ord M y ≤ 6) :=
      fun x hx => s8_has_two_exclusive_neighbors reg tri no4 no7 no8 no16 noTh (mem_filter.mp hx).2
    let f : V → Finset V := fun x =>
      if hx : x ∈ S8 then
        let a := (hex x hx).choose
        let b := (hex x hx).choose_spec.choose
        {x, a, b}
      else ∅
    have hf_card : ∀ x ∈ S8, (f x).card = 3 := by
      intro x hx
      dsimp only [f]; rw [dif_pos hx]
      set a := (hex x hx).choose
      set b := (hex x hx).choose_spec.choose
      have hspec := (hex x hx).choose_spec.choose_spec
      have hab : a ≠ b := hspec.1
      have hxa : x ≠ a := hspec.2.1.ne
      have hxb : x ≠ b := hspec.2.2.1.ne
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxa, hxb⟩),
        card_pair hab]
    have hf_disj : (S8 : Set V).PairwiseDisjoint f := by
      intro x hx y hy hxy
      refine disjoint_left.mpr fun u hux huy => ?_
      dsimp only [f] at hux huy
      have hx' : x ∈ S8 := hx
      have hy' : y ∈ S8 := hy
      rw [dif_pos hx'] at hux; rw [dif_pos hy'] at huy
      rcases (hex x hx').choose_spec.choose_spec with ⟨_, hxax, hxbx, hax6, hbx6, hax_ex, hbx_ex⟩
      rcases (hex y hy').choose_spec.choose_spec with ⟨_, hyay, hyby, hay6, hby6, hay_ex, hby_ex⟩
      have hx8 : c6Ord M x = 8 := (mem_filter.mp hx').2
      have hy8 : c6Ord M y = 8 := (mem_filter.mp hy').2
      simp only [mem_insert, mem_singleton] at hux huy
      rcases hux with h1 | h1 | h1 <;> rcases huy with h2 | h2 | h2
      · exact hxy (h1.symm.trans h2)
      · have h := h1.symm.trans h2; rw [← h] at hay6; omega
      · have h := h1.symm.trans h2; rw [← h] at hby6; omega
      · have h := h1.symm.trans h2; rw [h] at hax6; omega
      · have h := h1.symm.trans h2
        have := hax_ex y (by rw [h]; exact hyay.symm) hxy.symm; omega
      · have h := h1.symm.trans h2
        have := hax_ex y (by rw [h]; exact hyby.symm) hxy.symm; omega
      · have h := h1.symm.trans h2; rw [h] at hbx6; omega
      · have h := h1.symm.trans h2
        have := hbx_ex y (by rw [h]; exact hyay.symm) hxy.symm; omega
      · have h := h1.symm.trans h2
        have := hbx_ex y (by rw [h]; exact hyby.symm) hxy.symm; omega
    have hle : (S8.biUnion f).card ≤ Fintype.card V := card_le_univ _
    rw [card_biUnion hf_disj] at hle
    have hsum : ∑ x ∈ S8, (f x).card = 3 * S8.card := by
      rw [sum_congr rfl hf_card, sum_const, smul_eq_mul, mul_comm]
    omega
  -- Step 2: every v ∈ V satisfies c6Ord M v ≤ if v ∈ S8 then 8 else 6
  have hbound : ∀ v : V, c6Ord M v ≤ (if v ∈ S8 then 8 else 6) := by
    intro v
    have hle8 : c6Ord M v ≤ 8 := c6Ord_le_eight reg tri no4 no7 no8 no16 noTh v
    have heven : c6Ord M v = 2 * (W M v).card := c6Ord_eq_two_mul_W tri no4 noTh v
    by_cases hv : v ∈ S8
    · rw [if_pos hv]; exact hle8
    · rw [if_neg hv]
      have hne8 : c6Ord M v ≠ 8 := fun h => hv (mem_filter.mpr ⟨mem_univ v, h⟩)
      omega
  have hsum_le : ∑ v : V, c6Ord M v ≤ ∑ v : V, (if v ∈ S8 then 8 else 6) :=
    sum_le_sum fun v _ => hbound v
  have hrhs : ∑ v : V, (if v ∈ S8 then 8 else 6) = 6 * Fintype.card V + 2 * S8.card := by
    have hsplit : ∀ v : V, (if v ∈ S8 then 8 else 6) = 6 + (if v ∈ S8 then 2 else 0) := by
      intro v; split_ifs <;> omega
    simp_rw [hsplit, sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_ite_mem, univ_inter,
      sum_const, smul_eq_mul]
    ring
  omega

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V hfin M hdec S6 _ _ reg no4 no8 _ tri _ _ no7 _ _ _ h20 hno_theta
  by_contra h
  have no16 : ¬ cycleGraph 16 ⊑ M := fun h16 => h (Or.inl h16)
  have hmain := three_mul_sum_c6Ord_le reg tri no4 no7 no8 no16 hno_theta
  have hS6 : (∑ x : V, c6Ord M x) = S6 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (c6Ord_eq_triple_card no4 x).symm
  omega

import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

/-
Proof of helper H2 of reduction 10fe301c
(Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1).

Credits:
- Counting section ported from Jay Trotter's compiled H1 file
  (`erdos64/jay_work/h1_10fe301c/`, SHA-256 `1eb91fa4...`) and Qwert-ly's
  `red433820.lean` (PR #433820, L23-184, L226-278, L279-320, L572-591).
- Star-lemma + C7 matching exclusion simplification (giving pointwise
  `A x ≤ 106 ≤ 126 + D x` at every `x ∈ L`) suggested by Odysseus (ODY).
-/

namespace aslan433820H2

open SimpleGraph Finset
open scoped Classical

section Counting

private theorem squareOfCommonNeighbors {V : Type*} {G : SimpleGraph V} {x y p q : V}
    (xy : x ≠ y) (pq : p ≠ q) (xp : G.Adj x p) (yp : G.Adj y p)
    (xq : G.Adj x q) (yq : G.Adj y q) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = 4 := by
  let c : G.Walk x x := .cons xp (.cons yp.symm (.cons yq (.cons xq.symm .nil)))
  refine ⟨c, ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [show c = _ from rfl, Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    simp [Walk.cons_isPath_iff, yp.ne.symm, pq, xp.ne.symm, yq.ne, xy.symm, xq.ne.symm]
  · exact (by decide : 3 ≤ 4)

private lemma shortSquare {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  obtain ⟨p, hp, hl⟩ := squareOfCommonNeighbors ac bd ab bc.symm da.symm cd
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, p, hp, hl⟩

private theorem eightOfTrace {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (parity : ∀ i j, v i = v j → i.val % 2 = j.val % 2) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  classical
  by_cases inj : Function.Injective v
  · have numerical : ∀ i j : Fin 8, (cycleGraph 8).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
    let hom : cycleGraph 8 →g G := ⟨v, fun {i j} h => by
      rcases numerical i j h with hj | hi
      · exact hj ▸ edge i
      · exact hi ▸ (edge j).symm⟩
    exact .inr ⟨hom.toCopy inj⟩
  · obtain ⟨i, j, hit, ij⟩ := Function.not_injective_iff.mp inj
    have near : ∀ k m : Fin 8, k.val % 2 = m.val % 2 → k ≠ m →
        m = k + 2 ∨ k = m + 2 ∨ m = k + 4 := by decide
    rcases near i j (parity i j hit) ij with e | e | e
    · exact (turn i (e ▸ hit)).elim
    · exact (turn j (e ▸ hit.symm)).elim
    have opp : v (i + 4) = v i := e ▸ hit.symm
    have hops : ∀ k : Fin 8,
        (k + 1) + 1 = k + 2 ∧ (k + 2) + 1 = k + 3 ∧ (k + 3) + 1 = k + 4 ∧ (k + 1) + 2 = k + 3 := by
      decide
    obtain ⟨h1, h2, h3, h4⟩ := hops i
    exact .inl (shortSquare (edge i) (h1 ▸ edge (i + 1)) (h2 ▸ edge (i + 2))
      (opp ▸ h3 ▸ edge (i + 3)) (turn i) (h4 ▸ turn (i + 1)))

private theorem eightWithoutTriangles {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  apply eightOfTrace v edge turn
  have three (i : Fin 8) : v i ≠ v (i + 3) := by
    have step : ∀ j : Fin 8, (j + 1) + 1 = j + 2 ∧ (j + 2) + 1 = j + 3 := by decide
    obtain ⟨s, t⟩ := step i
    have e := edge (i + 1)
    have e' := edge (i + 2)
    rw [s] at e; rw [t] at e'
    intro h; rw [← h] at e'
    exact tri _ _ _ (edge i) e e'
  have odd : ∀ i j : Fin 8, i.val % 2 ≠ j.val % 2 →
      j = i + 1 ∨ i = j + 1 ∨ j = i + 3 ∨ i = j + 3 := by decide
  intro i j eq
  by_contra h
  rcases odd i j h with e | e | e | e
  · exact (edge i).ne (e ▸ eq)
  · exact (edge j).ne (e ▸ eq.symm)
  · exact three i (e ▸ eq)
  · exact three j (e ▸ eq.symm)

variable {V : Type} {M : SimpleGraph V}

private lemma noTrace
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no4 : ¬ cycleGraph 4 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) {a b c d e f g h : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e)
    (ef : M.Adj e f) (fg : M.Adj f g) (gh : M.Adj g h) (ha : M.Adj h a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f)
    (eg : e ≠ g) (fh : f ≠ h) (ga : g ≠ a) (hb : h ≠ b) : False := by
  let v : Fin 8 → V := ![a, b, c, d, e, f, g, h]
  have step : ∀ i, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · exact ef
    · exact fg
    · exact gh
    · exact ha
  have turn : ∀ i, v i ≠ v (i + 2) := by
    intro i; fin_cases i
    · exact ac
    · exact bd
    · exact ce
    · exact df
    · exact eg
    · exact fh
    · exact ga
    · exact hb
  exact (eightWithoutTriangles v step turn tri).elim no4 no8

private lemma apart (no4 : ¬ cycleGraph 4 ⊑ M) {x p q a b : V}
    (xp : M.Adj x p) (xq : M.Adj x q) (pa : M.Adj p a) (qb : M.Adj q b)
    (pq : p ≠ q) (ax : a ≠ x) : a ≠ b := by
  rintro rfl
  exact no4 (shortSquare xp pa qb.symm xq.symm ax.symm pq)

private lemma uniqueCommon (no4 : ¬ cycleGraph 4 ⊑ M) {a b p q : V}
    (hab : a ≠ b) (ap : M.Adj a p) (bp : M.Adj b p) (aq : M.Adj a q) (bq : M.Adj b q) :
    p = q := by
  by_contra hpq
  exact no4 (shortSquare ap bp.symm bq aq.symm hab hpq)

variable [Fintype V] [DecidableRel M.Adj]
-- Canonical distance layers around x
private noncomputable def N2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x

private noncomputable def N3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun w => ∃ z ∈ N2 M x, M.Adj z w ∧ ∀ p, M.Adj x p → M.Adj p z → w ≠ p

private noncomputable def D (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : Finset V :=
  (M.neighborFinset w) ∩ (N2 M x)

private noncomputable def c6Ord (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ w ∈ N3 M x, (D M x w).card * ((D M x w).card - 1)

private noncomputable def evenReach (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun w => w = x ∨ ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w

private lemma mem_N2_iff (x z : V) :
    z ∈ N2 M x ↔ z ≠ x ∧ ∃ p, M.Adj x p ∧ M.Adj p z := by
  simp only [N2, mem_biUnion, mem_erase, M.mem_neighborFinset]
  constructor
  · rintro ⟨p, xp, zx, pz⟩; exact ⟨zx, p, xp, pz⟩
  · rintro ⟨zx, p, xp, pz⟩; exact ⟨p, xp, zx, pz⟩

private lemma N2_card (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (N2 M x).card = 12 := by
  let next (p : V) := (M.neighborFinset p).erase x
  have d : ((M.neighborFinset x : Finset V) : Set V).PairwiseDisjoint next := by
    intro a ha b hb hab
    refine disjoint_left.mpr fun z haz hbz => ?_
    obtain ⟨hzx, haz⟩ := mem_erase.mp haz
    have hbz := (mem_erase.mp hbz).2
    exact apart no4 ((M.mem_neighborFinset x a).mp ha) ((M.mem_neighborFinset x b).mp hb)
      ((M.mem_neighborFinset a z).mp haz) ((M.mem_neighborFinset b z).mp hbz) hab hzx rfl
  have size : ∀ p ∈ M.neighborFinset x, (next p).card = 3 := by
    intro p hp
    have hx := (M.mem_neighborFinset p x).mpr ((M.mem_neighborFinset x p).mp hp).symm
    rw [show next p = _ from rfl, card_erase_of_mem hx, card_neighborFinset_eq_degree, reg p]
  rw [N2, card_biUnion d, sum_const_nat size, card_neighborFinset_eq_degree, reg x]

private lemma N3_disjoint_N1 (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    Disjoint (N3 M x) (M.neighborFinset x) := by
  refine disjoint_left.mpr fun w hw3 hw1 => ?_
  obtain ⟨z, hz2, zw, hne⟩ := (mem_filter.mp hw3).2
  obtain ⟨zx, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
  have xw : M.Adj x w := (M.mem_neighborFinset _ _).mp hw1
  exact no4 (shortSquare xp pz zw xw.symm zx.symm (hne p xp pz).symm)


omit [Fintype V] [DecidableRel M.Adj] in
/-- Build cycleGraph 7 ⊑ M from 7 pairwise distinct vertices forming a 7-cycle. -/
private lemma cycle7_of_vertices {v0 v1 v2 v3 v4 v5 v6 : V}
    (e01 : M.Adj v0 v1) (e12 : M.Adj v1 v2) (e23 : M.Adj v2 v3)
    (e34 : M.Adj v3 v4) (e45 : M.Adj v4 v5) (e56 : M.Adj v5 v6) (e60 : M.Adj v6 v0)
    (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h46 : v4 ≠ v6) :
    cycleGraph 7 ⊑ M := by
  let v : Fin 7 → V := ![v0, v1, v2, v3, v4, v5, v6]
  have edge : ∀ i : Fin 7, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i
    · exact e01
    · exact e12
    · exact e23
    · exact e34
    · exact e45
    · exact e56
    · exact e60
  have inj : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [v] at hij ⊢
    all_goals first
      | rfl
      | exact (e01.ne hij).elim | exact (e01.ne hij.symm).elim
      | exact (e12.ne hij).elim | exact (e12.ne hij.symm).elim
      | exact (e23.ne hij).elim | exact (e23.ne hij.symm).elim
      | exact (e34.ne hij).elim | exact (e34.ne hij.symm).elim
      | exact (e45.ne hij).elim | exact (e45.ne hij.symm).elim
      | exact (e56.ne hij).elim | exact (e56.ne hij.symm).elim
      | exact (e60.ne hij).elim | exact (e60.ne hij.symm).elim
      | exact (h02 hij).elim | exact (h02 hij.symm).elim
      | exact (h03 hij).elim | exact (h03 hij.symm).elim
      | exact (h04 hij).elim | exact (h04 hij.symm).elim
      | exact (h05 hij).elim | exact (h05 hij.symm).elim
      | exact (h13 hij).elim | exact (h13 hij.symm).elim
      | exact (h14 hij).elim | exact (h14 hij.symm).elim
      | exact (h15 hij).elim | exact (h15 hij.symm).elim
      | exact (h16 hij).elim | exact (h16 hij.symm).elim
      | exact (h24 hij).elim | exact (h24 hij.symm).elim
      | exact (h25 hij).elim | exact (h25 hij.symm).elim
      | exact (h26 hij).elim | exact (h26 hij.symm).elim
      | exact (h35 hij).elim | exact (h35 hij.symm).elim
      | exact (h36 hij).elim | exact (h36 hij.symm).elim
      | exact (h46 hij).elim | exact (h46 hij.symm).elim
  have numerical : ∀ i j : Fin 7, (cycleGraph 7).Adj i j → j = i + 1 ∨ i = j + 1 := by decide
  let hom : cycleGraph 7 →g M := ⟨v, fun {i j} h => by
    rcases numerical i j h with hj | hi
    · exact hj ▸ edge i
    · exact hi ▸ (edge j).symm⟩
  exact ⟨hom.toCopy inj⟩

private noncomputable def triples (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  univ.filter fun t : V × V × V =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
    (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
    M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2

private noncomputable def heavy (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ (D M x w).card

private lemma mem_three (no4 : ¬ cycleGraph 4 ⊑ M) (x w : V) :
    w ∈ N3 M x ↔ ¬ M.Adj x w ∧ (D M x w).Nonempty := by
  constructor
  · intro h
    obtain ⟨z, hz, zw, _⟩ := (mem_filter.mp h).2
    exact ⟨fun e => disjoint_left.mp (N3_disjoint_N1 no4 x) h
      ((M.mem_neighborFinset _ _).mpr e),
      z, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr zw.symm, hz⟩⟩
  · rintro ⟨hn, z, hz⟩
    obtain ⟨hw, h2⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, z, h2, ((M.mem_neighborFinset _ _).mp hw).symm,
      fun p xp _ eq => hn (eq.symm ▸ xp)⟩

private lemma triple_iff (no4 : ¬ cycleGraph 4 ⊑ M) (x a b w : V) :
    (a, b, w) ∈ triples M x ↔ w ∈ N3 M x ∧ (a, b) ∈ (D M x w).offDiag := by
  constructor
  · intro h
    obtain ⟨_, hab, ha, hb, hn, pa, pb, aw, bw⟩ := mem_filter.mp h
    have h₁ : a ∈ D M x w := mem_inter.mpr
      ⟨(M.mem_neighborFinset _ _).mpr aw.symm, (mem_N2_iff _ _).mpr ⟨ha, pa⟩⟩
    have h₂ : b ∈ D M x w := mem_inter.mpr
      ⟨(M.mem_neighborFinset _ _).mpr bw.symm, (mem_N2_iff _ _).mpr ⟨hb, pb⟩⟩
    exact ⟨(mem_three no4 x w).mpr ⟨hn, a, h₁⟩, mem_offDiag.mpr ⟨h₁, h₂, hab⟩⟩
  · rintro ⟨hw, hp⟩
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
    obtain ⟨wa, a2⟩ := mem_inter.mp ha
    obtain ⟨wb, b2⟩ := mem_inter.mp hb
    obtain ⟨ax, pa⟩ := (mem_N2_iff _ _).mp a2
    obtain ⟨bx, pb⟩ := (mem_N2_iff _ _).mp b2
    exact mem_filter.mpr ⟨mem_univ _, hab, ax, bx, ((mem_three no4 x w).mp hw).1,
      pa, pb, ((M.mem_neighborFinset _ _).mp wa).symm,
      ((M.mem_neighborFinset _ _).mp wb).symm⟩


private lemma jay433820_O_eq (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card =
    (univ.filter fun w =>
      (M.Adj x w ∨ (¬ M.Adj x w ∧ 0 < (D M x w).card)) ∧
      (w = x ∨ ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card := by
  congr 1
  ext w
  simp only [mem_inter, mem_union, mem_filter, mem_univ, true_and, evenReach,
    M.mem_neighborFinset, mem_three no4, card_pos, and_comm]

private structure Rules (M : SimpleGraph V) : Prop where
  tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a
  no4 : ¬ cycleGraph 4 ⊑ M
  no7 : ¬ cycleGraph 7 ⊑ M
  no8 : ¬ cycleGraph 8 ⊑ M

private lemma far (R : Rules M) {a b c d : V} (ab : M.Adj a b) (bc : M.Adj b c)
    (cd : M.Adj c d) : a ≠ d := by
  rintro rfl
  exact R.tri _ _ _ ab bc cd

private lemma seven (R : Rules M) {a b c d e f g : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e)
    (ef : M.Adj e f) (fg : M.Adj f g) (ga : M.Adj g a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f)
    (eg : e ≠ g) (fa : f ≠ a) (gb : g ≠ b) : False :=
  R.no7 (cycle7_of_vertices ab bc cd de ef fg ga ac (far R ab bc cd)
    (far R ef fg ga).symm fa.symm bd (far R bc cd de) (far R fg ga ab).symm gb.symm
    ce (far R cd de ef) (far R ga ab bc).symm df (far R de ef fg) eg)

private lemma aslan433820_eight (R : Rules M) {a b c d e f g h : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e)
    (ef : M.Adj e f) (fg : M.Adj f g) (gh : M.Adj g h) (ha : M.Adj h a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f)
    (eg : e ≠ g) (fh : f ≠ h) (ga : g ≠ a) (hb : h ≠ b) : False :=
  noTrace R.tri R.no4 R.no8 ab bc cd de ef fg gh ha ac bd ce df eg fh ga hb

private lemma aslan433820_card4_eq {s : Finset V} {a : V} (hs : s.card = 4) (ha : a ∈ s) :
    ∃ b c d, s = {a, b, c, d} ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h3 : (s.erase a).card = 3 := by rw [card_erase_of_mem ha, hs]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := card_eq_three.mp h3
  have hb : b ∈ s.erase a := heq.symm ▸ by simp
  have hc : c ∈ s.erase a := heq.symm ▸ by simp
  have hd : d ∈ s.erase a := heq.symm ▸ by simp
  refine ⟨b, c, d, ?_, (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm,
    (mem_erase.mp hd).1.symm, hbc, hbd, hcd⟩
  rw [← insert_erase ha, heq]

private lemma aslan433820_card4_two {s : Finset V} {a b : V} (hs : s.card = 4)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c d, s = {a, b, c, d} ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have h2 : ((s.erase a).erase b).card = 2 := by
    rw [card_erase_of_mem hb', card_erase_of_mem ha, hs]
  obtain ⟨c, d, hcd, heq⟩ := card_eq_two.mp h2
  have hc : c ∈ (s.erase a).erase b := heq.symm ▸ by simp
  have hd : d ∈ (s.erase a).erase b := heq.symm ▸ by simp
  refine ⟨c, d, ?_, (mem_erase.mp (mem_erase.mp hc).2).1.symm,
    (mem_erase.mp (mem_erase.mp hd).2).1.symm,
    (mem_erase.mp hc).1.symm, (mem_erase.mp hd).1.symm, hcd⟩
  rw [← insert_erase ha, ← insert_erase hb', heq]

private lemma aslan433820_erase_card3 (reg : M.IsRegularOfDegree 4) {c v : V} (cv : M.Adj c v) :
    ((M.neighborFinset v).erase c).card = 3 := by
  rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr cv.symm),
    card_neighborFinset_eq_degree, reg v]

/- ### Local Triple-Bundle Geometry at `x ∈ L` -/

private structure Bundle (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) where
  w : V
  r : V
  p1 : V
  p2 : V
  p3 : V
  a1 : V
  a2 : V
  a3 : V
  wx : w ≠ x
  xr : M.Adj x r
  rw_ : M.Adj r w
  xp1 : M.Adj x p1
  xp2 : M.Adj x p2
  xp3 : M.Adj x p3
  p1a1 : M.Adj p1 a1
  p2a2 : M.Adj p2 a2
  p3a3 : M.Adj p3 a3
  a1w : M.Adj a1 w
  a2w : M.Adj a2 w
  a3w : M.Adj a3 w
  Nx : M.neighborFinset x = {r, p1, p2, p3}
  Nw : M.neighborFinset w = {r, a1, a2, a3}
  rp1 : r ≠ p1
  rp2 : r ≠ p2
  rp3 : r ≠ p3
  p1p2 : p1 ≠ p2
  p1p3 : p1 ≠ p3
  p2p3 : p2 ≠ p3
  ra1 : r ≠ a1
  ra2 : r ≠ a2
  ra3 : r ≠ a3
  a1a2 : a1 ≠ a2
  a1a3 : a1 ≠ a3
  a2a3 : a2 ≠ a3

private def Bundle.rot12 {x : V} (B : Bundle M x) : Bundle M x where
  w := B.w; r := B.r; p1 := B.p2; p2 := B.p3; p3 := B.p1
  a1 := B.a2; a2 := B.a3; a3 := B.a1; wx := B.wx
  xr := B.xr; rw_ := B.rw_
  xp1 := B.xp2; xp2 := B.xp3; xp3 := B.xp1
  p1a1 := B.p2a2; p2a2 := B.p3a3; p3a3 := B.p1a1
  a1w := B.a2w; a2w := B.a3w; a3w := B.a1w
  Nx := by rw [B.Nx]; ext u; simp; tauto
  Nw := by rw [B.Nw]; ext u; simp; tauto
  rp1 := B.rp2; rp2 := B.rp3; rp3 := B.rp1
  p1p2 := B.p2p3; p1p3 := B.p1p2.symm; p2p3 := B.p1p3.symm
  ra1 := B.ra2; ra2 := B.ra3; ra3 := B.ra1
  a1a2 := B.a2a3; a1a3 := B.a1a2.symm; a2a3 := B.a1a3.symm

private lemma Bundle.nxw {x : V} (R : Rules M) (B : Bundle M x) : ¬ M.Adj x B.w :=
  fun h => R.tri x B.r B.w B.xr B.rw_ h.symm

private lemma Bundle.a1x {x : V} (R : Rules M) (B : Bundle M x) : B.a1 ≠ x :=
  fun e => B.nxw R (by have h := B.a1w; rwa [e] at h)

private lemma Bundle.a2x {x : V} (R : Rules M) (B : Bundle M x) : B.a2 ≠ x :=
  fun e => B.nxw R (by have h := B.a2w; rwa [e] at h)

private lemma Bundle.a3x {x : V} (R : Rules M) (B : Bundle M x) : B.a3 ≠ x :=
  fun e => B.nxw R (by have h := B.a3w; rwa [e] at h)

private lemma Bundle.p1w {x : V} (R : Rules M) (B : Bundle M x) : B.p1 ≠ B.w :=
  fun e => B.nxw R (e ▸ B.xp1)

private lemma Bundle.p2w {x : V} (R : Rules M) (B : Bundle M x) : B.p2 ≠ B.w :=
  fun e => B.nxw R (e ▸ B.xp2)

private lemma Bundle.p3w {x : V} (R : Rules M) (B : Bundle M x) : B.p3 ≠ B.w :=
  fun e => B.nxw R (e ▸ B.xp3)

private lemma Bundle.p1a2 {x : V} (R : Rules M) (B : Bundle M x) : B.p1 ≠ B.a2 :=
  fun e => R.tri x B.p1 B.p2 B.xp1 (e ▸ B.p2a2.symm) B.xp2.symm

private lemma Bundle.p1a3 {x : V} (R : Rules M) (B : Bundle M x) : B.p1 ≠ B.a3 :=
  fun e => R.tri x B.p1 B.p3 B.xp1 (e ▸ B.p3a3.symm) B.xp3.symm

private lemma Bundle.p2a1 {x : V} (R : Rules M) (B : Bundle M x) : B.p2 ≠ B.a1 :=
  fun e => R.tri x B.p2 B.p1 B.xp2 (e ▸ B.p1a1.symm) B.xp1.symm

private lemma Bundle.p2a3 {x : V} (R : Rules M) (B : Bundle M x) : B.p2 ≠ B.a3 :=
  fun e => R.tri x B.p2 B.p3 B.xp2 (e ▸ B.p3a3.symm) B.xp3.symm

private lemma Bundle.p3a1 {x : V} (R : Rules M) (B : Bundle M x) : B.p3 ≠ B.a1 :=
  fun e => R.tri x B.p3 B.p1 B.xp3 (e ▸ B.p1a1.symm) B.xp1.symm

private lemma Bundle.p3a2 {x : V} (R : Rules M) (B : Bundle M x) : B.p3 ≠ B.a2 :=
  fun e => R.tri x B.p3 B.p2 B.xp3 (e ▸ B.p2a2.symm) B.xp2.symm

private lemma aslan433820_bundle (R : Rules M) (reg : M.IsRegularOfDegree 4)
    {x : V} (hx : ∃ w ∈ N2 M x, (D M x w).card = 3) :
    Nonempty (Bundle M x) := by
  obtain ⟨w, hw2, hdw⟩ := hx
  obtain ⟨wx, r, xr, rw_⟩ := (mem_N2_iff x w).mp hw2
  have hNx_card : (M.neighborFinset x).card = 4 := by
    rw [card_neighborFinset_eq_degree, reg x]
  have hr_mem : r ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xr
  obtain ⟨p1, p2, p3, hNx, rp1, rp2, rp3, p1p2, p1p3, p2p3⟩ :=
    aslan433820_card4_eq hNx_card hr_mem
  have xp1 : M.Adj x p1 := (M.mem_neighborFinset _ _).mp (hNx.symm ▸ by simp)
  have xp2 : M.Adj x p2 := (M.mem_neighborFinset _ _).mp (hNx.symm ▸ by simp)
  have xp3 : M.Adj x p3 := (M.mem_neighborFinset _ _).mp (hNx.symm ▸ by simp)
  have hpar : ∀ a ∈ D M x w, ∃ p ∈ ({p1, p2, p3} : Finset V), M.Adj p a := by
    intro a ha
    obtain ⟨hwa, ha2⟩ := mem_inter.mp ha
    have aw : M.Adj a w := ((M.mem_neighborFinset _ _).mp hwa).symm
    obtain ⟨_, p, xp, pa⟩ := (mem_N2_iff x a).mp ha2
    have hp_ne_r : p ≠ r := fun h => R.tri r a w (h ▸ pa) aw rw_.symm
    have hp_mem : p ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp
    rw [hNx] at hp_mem
    simp only [mem_insert, mem_singleton] at hp_mem
    rcases hp_mem with h | h | h | h
    · exact (hp_ne_r h).elim
    · exact ⟨p1, by simp, h ▸ pa⟩
    · exact ⟨p2, by simp, h ▸ pa⟩
    · exact ⟨p3, by simp, h ▸ pa⟩
  have huniq : ∀ p, M.Adj x p → ∀ a b, a ∈ D M x w → b ∈ D M x w →
      M.Adj p a → M.Adj p b → a = b := by
    intro p xp a b ha hb pa pb
    have aw : M.Adj a w := ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1).symm
    have bw : M.Adj b w := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1).symm
    have pw : p ≠ w := fun e => R.tri x r w xr rw_ (e ▸ xp).symm
    exact uniqueCommon R.no4 pw pa aw.symm pb bw.symm
  have hex : ∀ p ∈ ({p1, p2, p3} : Finset V), ∃ a ∈ D M x w, M.Adj p a := by
    by_contra h
    push Not at h
    obtain ⟨p0, hp0, hno⟩ := h
    let S := ({p1, p2, p3} : Finset V).erase p0
    have hS : S.card ≤ 2 := by
      have : ({p1, p2, p3} : Finset V).card = 3 := by simp [p1p2, p1p3, p2p3]
      rw [card_erase_of_mem hp0, this]
    have hmap : ∀ a ∈ D M x w, ∃ p ∈ S, M.Adj p a := by
      intro a ha
      obtain ⟨p, hp, pa⟩ := hpar a ha
      exact ⟨p, mem_erase.mpr ⟨fun e => hno a ha (e ▸ pa), hp⟩, pa⟩
    let f : V → V := fun a => if h : ∃ p ∈ S, M.Adj p a then h.choose else p0
    have hf_mem : ∀ a ∈ D M x w, f a ∈ S := by
      intro a ha
      have hh := hmap a ha
      simp only [f, dif_pos hh]
      exact hh.choose_spec.1
    have hf_inj : Set.InjOn f (D M x w) := by
      intro a ha b hb hab
      have hha := hmap a ha
      have hhb := hmap b hb
      simp only [f, dif_pos hha, dif_pos hhb] at hab
      have hp_mem : hha.choose ∈ ({p1, p2, p3} : Finset V) := (mem_erase.mp hha.choose_spec.1).2
      have hxp : M.Adj x hha.choose := by
        simp only [mem_insert, mem_singleton] at hp_mem
        rcases hp_mem with h | h | h <;> rw [h] <;> assumption
      exact huniq hha.choose hxp a b ha hb hha.choose_spec.2 (hab ▸ hhb.choose_spec.2)
    have hle := card_le_card_of_injOn f hf_mem hf_inj
    omega
  obtain ⟨a1, ha1, p1a1⟩ := hex p1 (by simp)
  obtain ⟨a2, ha2, p2a2⟩ := hex p2 (by simp)
  obtain ⟨a3, ha3, p3a3⟩ := hex p3 (by simp)
  have a1w : M.Adj a1 w := ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha1).1).symm
  have a2w : M.Adj a2 w := ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha2).1).symm
  have a3w : M.Adj a3 w := ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha3).1).symm
  have a1a2 : a1 ≠ a2 := apart R.no4 xp1 xp2 p1a1 p2a2 p1p2 ((mem_N2_iff x a1).mp (mem_inter.mp ha1).2).1
  have a1a3 : a1 ≠ a3 := apart R.no4 xp1 xp3 p1a1 p3a3 p1p3 ((mem_N2_iff x a1).mp (mem_inter.mp ha1).2).1
  have a2a3 : a2 ≠ a3 := apart R.no4 xp2 xp3 p2a2 p3a3 p2p3 ((mem_N2_iff x a2).mp (mem_inter.mp ha2).2).1
  have ra1 : r ≠ a1 := fun e => R.tri x p1 r xp1 (e ▸ p1a1) xr.symm
  have ra2 : r ≠ a2 := fun e => R.tri x p2 r xp2 (e ▸ p2a2) xr.symm
  have ra3 : r ≠ a3 := fun e => R.tri x p3 r xp3 (e ▸ p3a3) xr.symm
  have hNw : M.neighborFinset w = {r, a1, a2, a3} := by
    symm
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact (M.mem_neighborFinset _ _).mpr rw_.symm
      · exact (M.mem_neighborFinset _ _).mpr a1w.symm
      · exact (M.mem_neighborFinset _ _).mpr a2w.symm
      · exact (M.mem_neighborFinset _ _).mpr a3w.symm
    · rw [card_neighborFinset_eq_degree, reg w]
      simp [ra1, ra2, ra3, a1a2, a1a3, a2a3]
  exact ⟨⟨w, r, p1, p2, p3, a1, a2, a3, wx, xr, rw_, xp1, xp2, xp3, p1a1, p2a2, p3a3,
    a1w, a2w, a3w, hNx, hNw, rp1, rp2, rp3, p1p2, p1p3, p2p3, ra1, ra2, ra3, a1a2, a1a3, a2a3⟩⟩

/- ### General Star & Matching Combinatorics (credit: ODY) -/

private noncomputable def pairSet (M : SimpleGraph V) [DecidableRel M.Adj] (c : V)
    (S1 S2 : Finset V) : Finset (V × V) :=
  (S1 ×ˢ S2).filter fun p => ∃ z, ¬ M.Adj c z ∧ M.Adj p.1 z ∧ M.Adj p.2 z

private noncomputable def matchSet (M : SimpleGraph V) [DecidableRel M.Adj]
    (S1 S2 : Finset V) : Finset (V × V) :=
  (S1 ×ˢ S2).filter fun p => M.Adj p.1 p.2

private noncomputable def matchVerts (M : SimpleGraph V) [DecidableRel M.Adj]
    (S1 S2 : Finset V) : Finset V :=
  (matchSet M S1 S2).image Prod.fst ∪ (matchSet M S1 S2).image Prod.snd

private lemma aslan433820_matchVerts_card (S1 S2 : Finset V) :
    (matchVerts M S1 S2).card ≤ 2 * (matchSet M S1 S2).card := by
  unfold matchVerts
  calc
    _ ≤ ((matchSet M S1 S2).image Prod.fst).card + ((matchSet M S1 S2).image Prod.snd).card :=
      card_union_le _ _
    _ ≤ (matchSet M S1 S2).card + (matchSet M S1 S2).card := add_le_add card_image_le card_image_le
    _ = 2 * (matchSet M S1 S2).card := (two_mul _).symm

private lemma aslan433820_star_cases {A B : Finset V} {H : Finset (V × V)}
    (hsub : H ⊆ A ×ˢ B)
    (hstar : ∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 ∨ p.2 = q.2)
    (hne : H.Nonempty) :
    (∃ a ∈ A, ∀ p ∈ H, p.1 = a) ∨ (∃ b ∈ B, ∀ p ∈ H, p.2 = b) := by
  obtain ⟨⟨a0, b0⟩, h0⟩ := hne
  have ha0 : a0 ∈ A := (mem_product.mp (hsub h0)).1
  have hb0 : b0 ∈ B := (mem_product.mp (hsub h0)).2
  by_cases hall : ∀ p ∈ H, p.1 = a0
  · exact .inl ⟨a0, ha0, hall⟩
  · push Not at hall
    obtain ⟨⟨a1, b1⟩, h1, ha1⟩ := hall
    have hb1 : b1 = b0 := (hstar _ h1 _ h0).resolve_left ha1
    right
    refine ⟨b0, hb0, fun p hp => ?_⟩
    by_contra hpb
    have hpa0 : p.1 = a0 := (hstar p hp (a0, b0) h0).resolve_right hpb
    have hpa1 : p.1 = a1 := (hstar p hp (a1, b1) h1).resolve_right (hb1.symm ▸ hpb)
    exact ha1 (hpa1.symm.trans hpa0)

private lemma aslan433820_star_card_le {A B : Finset V} {H : Finset (V × V)}
    (hsub : H ⊆ A ×ˢ B)
    (hstar : ∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 ∨ p.2 = q.2) :
    H.card ≤ max A.card B.card := by
  by_cases hne : H.Nonempty
  · rcases aslan433820_star_cases hsub hstar hne with ⟨a, _, hall⟩ | ⟨b, _, hall⟩
    · have hle : H.card ≤ B.card := by
        refine card_le_card_of_injOn Prod.snd (fun p hp => (mem_product.mp (hsub hp)).2) ?_
        intro p hp q hq h2
        exact Prod.ext ((hall p hp).trans (hall q hq).symm) h2
      exact le_trans hle (le_max_right _ _)
    · have hle : H.card ≤ A.card := by
        refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (hsub hp)).1) ?_
        intro p hp q hq h1
        exact Prod.ext h1 ((hall p hp).trans (hall q hq).symm)
      exact le_trans hle (le_max_left _ _)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

private lemma aslan433820_between_star (R : Rules M) {c v1 v2 : V}
    (cv1 : M.Adj c v1) (cv2 : M.Adj c v2) (hv12 : v1 ≠ v2) :
    let S1 := (M.neighborFinset v1).erase c
    let S2 := (M.neighborFinset v2).erase c
    ∀ p ∈ pairSet M c S1 S2, ∀ q ∈ pairSet M c S1 S2, p.1 = q.1 ∨ p.2 = q.2 := by
  intro S1 S2 ⟨a1, b1⟩ hp ⟨a2, b2⟩ hq
  by_contra h
  push Not at h
  obtain ⟨ha12, hb12⟩ := h
  obtain ⟨hp_prod, z1, ncz1, a1z1, b1z1⟩ := mem_filter.mp hp
  obtain ⟨hq_prod, z2, ncz2, a2z2, b2z2⟩ := mem_filter.mp hq
  obtain ⟨ha1_c, ha1_v1⟩ := mem_erase.mp (mem_product.mp hp_prod).1
  obtain ⟨hb1_c, hb1_v2⟩ := mem_erase.mp (mem_product.mp hp_prod).2
  obtain ⟨ha2_c, ha2_v1⟩ := mem_erase.mp (mem_product.mp hq_prod).1
  obtain ⟨hb2_c, hb2_v2⟩ := mem_erase.mp (mem_product.mp hq_prod).2
  have v1a1 : M.Adj v1 a1 := (M.mem_neighborFinset _ _).mp ha1_v1
  have v2b1 : M.Adj v2 b1 := (M.mem_neighborFinset _ _).mp hb1_v2
  have v1a2 : M.Adj v1 a2 := (M.mem_neighborFinset _ _).mp ha2_v1
  have v2b2 : M.Adj v2 b2 := (M.mem_neighborFinset _ _).mp hb2_v2
  have hz1v1 : z1 ≠ v1 := fun e => ncz1 (e ▸ cv1)
  have hz1v2 : z1 ≠ v2 := fun e => ncz1 (e ▸ cv2)
  have hz2v1 : z2 ≠ v1 := fun e => ncz2 (e ▸ cv1)
  have hz2v2 : z2 ≠ v2 := fun e => ncz2 (e ▸ cv2)
  have ha1b1 : a1 ≠ b1 := apart R.no4 cv1 cv2 v1a1 v2b1 hv12 ha1_c
  have ha2b2 : a2 ≠ b2 := apart R.no4 cv1 cv2 v1a2 v2b2 hv12 ha2_c
  -- 8-cycle: v1 - a1 - z1 - b1 - v2 - b2 - z2 - a2 - v1
  exact aslan433820_eight R v1a1 a1z1 b1z1.symm v2b1.symm v2b2 b2z2 a2z2.symm v1a2.symm
    hz1v1.symm ha1b1 hz1v2 hb12 hz2v2.symm ha2b2.symm hz2v1 ha12.symm

private lemma aslan433820_match_inj (R : Rules M) {c v1 v2 : V}
    (cv1 : M.Adj c v1) (cv2 : M.Adj c v2) (hv12 : v1 ≠ v2) :
    let S1 := (M.neighborFinset v1).erase c
    let S2 := (M.neighborFinset v2).erase c
    (∀ p ∈ matchSet M S1 S2, ∀ q ∈ matchSet M S1 S2, p.1 = q.1 → p = q) ∧
    (∀ p ∈ matchSet M S1 S2, ∀ q ∈ matchSet M S1 S2, p.2 = q.2 → p = q) := by
  intro S1 S2
  constructor
  · rintro ⟨a1, b1⟩ hp ⟨a2, b2⟩ hq (rfl : a1 = a2)
    have hb1 : M.Adj v2 b1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp (mem_filter.mp hp).1).2).2
    have hb2 : M.Adj v2 b2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp (mem_filter.mp hq).1).2).2
    have ha1_c : a1 ≠ c := (mem_erase.mp (mem_product.mp (mem_filter.mp hp).1).1).1
    have ha1_v1 : M.Adj v1 a1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp (mem_filter.mp hp).1).1).2
    have ha1v2 : a1 ≠ v2 := fun e => R.tri c v1 v2 cv1 (e ▸ ha1_v1) cv2.symm
    exact Prod.ext rfl (uniqueCommon R.no4 ha1v2 (mem_filter.mp hp).2 hb1 (mem_filter.mp hq).2 hb2)
  · rintro ⟨a1, b1⟩ hp ⟨a2, b2⟩ hq (rfl : b1 = b2)
    have ha1 : M.Adj v1 a1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp (mem_filter.mp hp).1).1).2
    have ha2 : M.Adj v1 a2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp (mem_filter.mp hq).1).1).2
    have hb1_v2 : M.Adj v2 b1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp (mem_filter.mp hp).1).2).2
    have hb1v1 : b1 ≠ v1 := fun e => R.tri c v2 v1 cv2 (e ▸ hb1_v2) cv1.symm
    exact Prod.ext (uniqueCommon R.no4 hb1v1 (mem_filter.mp hp).2.symm ha1 (mem_filter.mp hq).2.symm ha2) rfl

private lemma aslan433820_matching_excl (R : Rules M) {c v1 v2 : V}
    (cv1 : M.Adj c v1) (cv2 : M.Adj c v2) (hv12 : v1 ≠ v2) :
    let S1 := (M.neighborFinset v1).erase c
    let S2 := (M.neighborFinset v2).erase c
    (∀ m ∈ matchSet M S1 S2, ∀ p ∈ pairSet M c S1 S2,
      (p.1 = m.1 ∧ p.2 ≠ m.2) ∨ (p.1 ≠ m.1 ∧ p.2 = m.2)) ∧
    (∀ m1 ∈ matchSet M S1 S2, ∀ m2 ∈ matchSet M S1 S2, m1 ≠ m2 →
      (m1.1, m2.2) ∉ pairSet M c S1 S2) := by
  intro S1 S2
  constructor
  · rintro ⟨e, f⟩ hm ⟨e', f'⟩ hp
    obtain ⟨hm_prod, ef⟩ := mem_filter.mp hm
    obtain ⟨hp_prod, z, ncz, e'z, f'z⟩ := mem_filter.mp hp
    have v1e : M.Adj v1 e := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp hm_prod).1).2
    have v2f : M.Adj v2 f := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp hm_prod).2).2
    have v1e' : M.Adj v1 e' := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp hp_prod).1).2
    have v2f' : M.Adj v2 f' := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp hp_prod).2).2
    have ec : e ≠ c := (mem_erase.mp (mem_product.mp hm_prod).1).1
    have e'c : e' ≠ c := (mem_erase.mp (mem_product.mp hp_prod).1).1
    have zv1 : z ≠ v1 := fun h => ncz (h ▸ cv1)
    have zv2 : z ≠ v2 := fun h => ncz (h ▸ cv2)
    by_cases hee : e' = e
    · subst e'
      by_cases hff : f' = f
      · subst f'; exact (R.tri e f z ef f'z e'z.symm).elim
      · exact .inl ⟨rfl, hff⟩
    · by_cases hff : f' = f
      · exact .inr ⟨hee, hff⟩
      · -- 7-cycle: v1 - e - f - v2 - f' - z - e' - v1
        have v1f : v1 ≠ f := fun h => R.tri c v1 v2 cv1 (h ▸ v2f.symm) cv2.symm
        have ev2 : e ≠ v2 := fun h => R.tri c v1 v2 cv1 (h ▸ v1e) cv2.symm
        have e'f' : e' ≠ f' := apart R.no4 cv1 cv2 v1e' v2f' hv12 e'c
        exact (seven R v1e ef v2f.symm v2f' f'z e'z.symm v1e'.symm
          v1f ev2 (Ne.symm hff) zv2.symm e'f'.symm zv1 hee).elim
  · rintro ⟨e1, f1⟩ hm1 ⟨e2, f2⟩ hm2 hne hp
    obtain ⟨hinj1, hinj2⟩ := aslan433820_match_inj R cv1 cv2 hv12
    have he12 : e1 ≠ e2 := fun h => hne (hinj1 _ hm1 _ hm2 h)
    have hf12 : f1 ≠ f2 := fun h => hne (hinj2 _ hm1 _ hm2 h)
    obtain ⟨hm1_prod, e1f1⟩ := mem_filter.mp hm1
    obtain ⟨hm2_prod, e2f2⟩ := mem_filter.mp hm2
    obtain ⟨_, z, ncz, e1z, f2z⟩ := mem_filter.mp hp
    have v1e1 : M.Adj v1 e1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp hm1_prod).1).2
    have v2f1 : M.Adj v2 f1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp hm1_prod).2).2
    have v1e2 : M.Adj v1 e2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp hm2_prod).1).2
    have v2f2 : M.Adj v2 f2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_product.mp hm2_prod).2).2
    have e1c : e1 ≠ c := (mem_erase.mp (mem_product.mp hm1_prod).1).1
    have f1c : f1 ≠ c := (mem_erase.mp (mem_product.mp hm1_prod).2).1
    have e2c : e2 ≠ c := (mem_erase.mp (mem_product.mp hm2_prod).1).1
    have f2c : f2 ≠ c := (mem_erase.mp (mem_product.mp hm2_prod).2).1
    -- 8-cycle: v1 - c - v2 - f1 - e1 - z - f2 - e2 - v1
    exact aslan433820_eight R cv1.symm cv2 v2f1 e1f1.symm e1z f2z.symm e2f2.symm v1e2.symm
      hv12 f1c.symm (fun h : v2 = e1 => R.tri c v1 v2 cv1 (h.symm ▸ v1e1) cv2.symm)
      (fun h : f1 = z => R.tri v2 f1 f2 v2f1 (h ▸ f2z.symm) v2f2.symm)
      (apart R.no4 cv1 cv2 v1e1 v2f2 hv12 e1c)
      (fun h : z = e2 => R.tri v1 e1 e2 v1e1 (h ▸ e1z) v1e2.symm)
      (fun h : f2 = v1 => R.tri c v1 v2 cv1 (h ▸ v2f2.symm) cv2.symm)
      e2c

private lemma aslan433820_bip_matching_bound (R : Rules M) (reg : M.IsRegularOfDegree 4)
    {c v1 v2 : V} (cv1 : M.Adj c v1) (cv2 : M.Adj c v2) (hv12 : v1 ≠ v2) :
    let S1 := (M.neighborFinset v1).erase c
    let S2 := (M.neighborFinset v2).erase c
    let k := (matchSet M S1 S2).card
    k ≤ 3 ∧
    (k = 0 → (pairSet M c S1 S2).card ≤ 3) ∧
    (k = 1 → (pairSet M c S1 S2).card ≤ 2) ∧
    (2 ≤ k → pairSet M c S1 S2 = ∅) := by
  intro S1 S2 k
  have hS1 : S1.card = 3 := aslan433820_erase_card3 reg cv1
  have hS2 : S2.card = 3 := aslan433820_erase_card3 reg cv2
  obtain ⟨hinj1, _⟩ := aslan433820_match_inj R cv1 cv2 hv12
  have hk3 : k ≤ 3 := by
    have hle : (matchSet M S1 S2).card ≤ S1.card :=
      card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
        (fun p hp q hq h => hinj1 p hp q hq h)
    omega
  obtain ⟨hexcl1, hexcl2⟩ := aslan433820_matching_excl R cv1 cv2 hv12
  have hstar := aslan433820_between_star R cv1 cv2 hv12
  refine ⟨hk3, ?_, ?_, ?_⟩
  · intro _
    have hle := aslan433820_star_card_le (filter_subset _ _) hstar
    dsimp only [pairSet, S1, S2] at *; omega
  · intro hk1
    obtain ⟨m, hm⟩ := card_eq_one.mp hk1
    have hm_mem : m ∈ matchSet M S1 S2 := hm.symm ▸ mem_singleton_self m
    by_cases hne : (pairSet M c S1 S2).Nonempty
    · rcases aslan433820_star_cases (filter_subset _ _) hstar hne with ⟨a, _, hall⟩ | ⟨b, _, hall⟩
      · by_cases ham : a = m.1
        · have hle : (pairSet M c S1 S2).card ≤ (S2.erase m.2).card := by
            refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) ?_
            · refine mem_erase.mpr ⟨?_, (mem_product.mp (mem_filter.mp hp).1).2⟩
              intro h2
              rcases hexcl1 m hm_mem p hp with ⟨_, hne2⟩ | ⟨hne1, _⟩
              · exact hne2 h2
              · exact hne1 ((hall p hp).trans ham)
            · intro p hp q hq h2
              exact Prod.ext ((hall p hp).trans (hall q hq).symm) h2
          exact le_trans hle (by rw [card_erase_of_mem (mem_product.mp (mem_filter.mp hm_mem).1).2, hS2])
        · have hsub1 : pairSet M c S1 S2 ⊆ {(a, m.2)} := by
            intro p hp
            rw [mem_singleton]
            have h1 : p.1 = a := hall p hp
            have h2 : p.2 = m.2 := (hexcl1 m hm_mem p hp).resolve_left (fun h => ham (h1.symm.trans h.1)) |>.2
            exact Prod.ext h1 h2
          exact le_trans (card_le_card hsub1) (by simp)
      · by_cases hbm : b = m.2
        · have hle : (pairSet M c S1 S2).card ≤ (S1.erase m.1).card := by
            refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) ?_
            · refine mem_erase.mpr ⟨?_, (mem_product.mp (mem_filter.mp hp).1).1⟩
              intro h1
              rcases hexcl1 m hm_mem p hp with ⟨_, hne2⟩ | ⟨hne1, _⟩
              · exact hne2 ((hall p hp).trans hbm)
              · exact hne1 h1
            · intro p hp q hq h1
              exact Prod.ext h1 ((hall p hp).trans (hall q hq).symm)
          exact le_trans hle (by rw [card_erase_of_mem (mem_product.mp (mem_filter.mp hm_mem).1).1, hS1])
        · have hsub1 : pairSet M c S1 S2 ⊆ {(m.1, b)} := by
            intro p hp
            rw [mem_singleton]
            have h2 : p.2 = b := hall p hp
            have h1 : p.1 = m.1 := (hexcl1 m hm_mem p hp).resolve_right (fun h => hbm (h2.symm.trans h.2)) |>.1
            exact Prod.ext h1 h2
          exact le_trans (card_le_card hsub1) (by simp)
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  · intro hk2
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨m1, hm1, m2, hm2, hne⟩ := one_lt_card.mp (by omega : 1 < (matchSet M S1 S2).card)
    obtain ⟨hinj1', hinj2'⟩ := aslan433820_match_inj R cv1 cv2 hv12
    have h12_1 : m1.1 ≠ m2.1 := fun h => hne (hinj1' _ hm1 _ hm2 h)
    have h12_2 : m1.2 ≠ m2.2 := fun h => hne (hinj2' _ hm1 _ hm2 h)
    rcases hexcl1 m1 hm1 p hp with ⟨h1, _⟩ | ⟨_, h2⟩
    · rcases hexcl1 m2 hm2 p hp with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact h12_1 (h1.symm.trans h1')
      · exact hexcl2 m1 hm1 m2 hm2 hne (by rwa [← h1, ← h2'])
    · rcases hexcl1 m2 hm2 p hp with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact hexcl2 m2 hm2 m1 hm1 hne.symm (by rwa [← h1', ← h2])
      · exact h12_2 (h2.symm.trans h2')

/- ### Helper: Counting triples between two disjoint subsets of N2 -/

private lemma aslan433820_triples_filter_le (R : Rules M) {c : V} {S1 S2 : Finset V}
    (hdis : Disjoint S1 S2) :
    ((triples M c).filter fun t => t.1 ∈ S1 ∧ t.2.1 ∈ S2).card ≤ (pairSet M c S1 S2).card := by
  refine card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
  · rintro ⟨a, b, z⟩ ht
    obtain ⟨ht3, ha, hb⟩ := mem_filter.mp ht
    obtain ⟨_, _, _, _, ncz, _, _, az, bz⟩ := mem_filter.mp ht3
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, z, ncz, az, bz⟩
  · rintro ⟨a1, b1, z1⟩ ht1 ⟨a2, b2, z2⟩ ht2 hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨_, hab, _, _, _, _, _, az1, bz1⟩ := mem_filter.mp (mem_filter.mp ht1).1
    obtain ⟨_, _, _, _, _, _, _, az2, bz2⟩ := mem_filter.mp (mem_filter.mp ht2).1
    exact Prod.ext rfl (Prod.ext rfl (uniqueCommon R.no4 hab az1 bz1 az2 bz2))

/- ### Step 1: `s(x) ≤ 6` at `x ∈ L` -/

private lemma aslan433820_nonarm_no_triple_at_x (R : Rules M) {x : V} (B : Bundle M x)
    {u1 u2 z : V} (hu1 : u1 ∈ N2 M x) (hu2 : u2 ∈ N2 M x)
    (hne : u1 ≠ u2) (nxz : ¬ M.Adj x z) (u1z : M.Adj u1 z) (u2z : M.Adj u2 z) :
    u1 ∈ ({B.a1, B.a2, B.a3} : Finset V) := by
  -- Helper: u1 cannot be w, a spare child of r, or a non-arm child of any p_i
  obtain ⟨u1x, q1, xq1, q1u1⟩ := (mem_N2_iff x u1).mp hu1
  obtain ⟨u2x, q2, xq2, q2u2⟩ := (mem_N2_iff x u2).mp hu2
  have hq12 : q1 ≠ q2 := by
    rintro rfl
    exact R.no4 (shortSquare q1u1 u1z u2z.symm q2u2.symm (fun e => nxz (e ▸ xq1)) hne)
  have hq1_mem : q1 ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xq1
  have hq2_mem : q2 ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xq2
  rw [B.Nx] at hq1_mem hq2_mem
  simp only [mem_insert, mem_singleton] at hq1_mem hq2_mem
  -- General helper: if q1 = r, derive contradiction
  have hno_r : q1 = B.r → False := by
    rintro rfl
    -- q2 ∈ {p1, p2, p3}; by symmetry handle all 3 with a local arm helper
    have harm : ∀ (p a p' a' : V), M.Adj x p → M.Adj p a → M.Adj a B.w →
        M.Adj x p' → M.Adj p' a' → M.Adj a' B.w →
        B.r ≠ p → B.r ≠ p' → p ≠ p' → a ≠ a' → B.r ≠ a → B.r ≠ a' →
        q2 = p → False := by
      intro p a p' a' xp pa aw xp' p'a' a'w hrp hrp' hpp' haa' hra hra' hq2p
      subst q2
      have hp_ne_w : p ≠ B.w := fun e => B.nxw R (e ▸ xp)
      have hp'_ne_w : p' ≠ B.w := fun e => B.nxw R (e ▸ xp')
      have ha_ne_x : a ≠ x := fun e => B.nxw R (e ▸ aw)
      have ha'_ne_x : a' ≠ x := fun e => B.nxw R (e ▸ a'w)
      have hpa' : p ≠ a' := fun e => R.tri x p p' xp (e ▸ p'a'.symm) xp'.symm
      have hp'a : p' ≠ a := fun e => R.tri x p' p xp' (e ▸ pa.symm) xp.symm
      by_cases hu1w : u1 = B.w
      · subst hu1w
        -- z ∈ N(w) = {r, a1, a2, a3}, and ¬M.Adj x z, so z ∈ {a1, a2, a3}
        have hz_mem : z ∈ M.neighborFinset B.w := (M.mem_neighborFinset _ _).mpr u1z
        rw [B.Nw] at hz_mem
        simp only [mem_insert, mem_singleton] at hz_mem
        -- u2 ~ z and u2 ~ p:
        have hz_ne_r : z ≠ B.r := fun e => nxz (e ▸ B.xr)
        by_cases hzu2 : z = a
        · subst z; exact R.tri p u2 a q2u2 u2z pa.symm
        · -- z is one of the other two arms' links a_j, pick third arm k
          have h7 : ∀ (az pz ak pk : V), M.Adj x pz → M.Adj pz az → M.Adj az B.w →
              M.Adj x pk → M.Adj pk ak → M.Adj ak B.w →
              p ≠ pz → p ≠ pk → pz ≠ pk → az ≠ ak →
              z = az → False := by
            intro az pz ak pk xpz pzaz azw xpk pkak akw hppz hppk hpzpk hazak hzeq
            subst z
            have hpk_az : pk ≠ az := fun e => R.tri x pk pz xpk (e ▸ pzaz.symm) xpz.symm
            have hpk_w : pk ≠ B.w := fun e => B.nxw R (e ▸ xpk)
            have hak_x : ak ≠ x := fun e => B.nxw R (e ▸ akw)
            have hp_ak : p ≠ ak := fun e => R.tri x p pk xp (e ▸ pkak.symm) xpk.symm
            have hu2_w : u2 ≠ B.w := fun e => hne e.symm
            -- 7-cycle: ak - pk - x - p - u2 - az - w - ak
            exact seven R pkak.symm xpk.symm xp q2u2 u2z azw akw.symm
              hak_x hppk.symm u2x.symm (fun e : p = az => R.tri x pz p xpz (e ▸ pzaz) xp.symm)
              hu2_w hazak hpk_w.symm
          rcases hz_mem with rfl | rfl | rfl | rfl
          · exact hz_ne_r rfl
          · by_cases hp1 : p = B.p1
            · subst hp1; exact hzu2 (uniqueCommon R.no4 hp_ne_w pa aw.symm B.p1a1 B.a1w.symm).symm
            · by_cases hp2 : p = B.p2
              · subst hp2; exact h7 B.a1 B.p1 B.a3 B.p3 B.xp1 B.p1a1 B.a1w B.xp3 B.p3a3 B.a3w B.p1p2.symm B.p2p3 B.p1p3 B.a1a3 rfl
              · have hp3 : p = B.p3 := by
                  have hpm : p ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp
                  rw [B.Nx] at hpm; simp only [mem_insert, mem_singleton] at hpm
                  rcases hpm with rfl | rfl | rfl | rfl
                  · exact (hrp rfl).elim
                  · exact (hp1 rfl).elim
                  · exact (hp2 rfl).elim
                  · rfl
                subst hp3; exact h7 B.a1 B.p1 B.a2 B.p2 B.xp1 B.p1a1 B.a1w B.xp2 B.p2a2 B.a2w B.p1p3.symm B.p2p3.symm B.p1p2 B.a1a2 rfl
          · by_cases hp2 : p = B.p2
            · subst hp2; exact hzu2 (uniqueCommon R.no4 hp_ne_w pa aw.symm B.p2a2 B.a2w.symm).symm
            · by_cases hp1 : p = B.p1
              · subst hp1; exact h7 B.a2 B.p2 B.a3 B.p3 B.xp2 B.p2a2 B.a2w B.xp3 B.p3a3 B.a3w B.p1p2 B.p1p3 B.p2p3 B.a2a3 rfl
              · have hp3 : p = B.p3 := by
                  have hpm : p ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp
                  rw [B.Nx] at hpm; simp only [mem_insert, mem_singleton] at hpm
                  rcases hpm with rfl | rfl | rfl | rfl
                  · exact (hrp rfl).elim
                  · exact (hp1 rfl).elim
                  · exact (hp2 rfl).elim
                  · rfl
                subst hp3; exact h7 B.a2 B.p2 B.a1 B.p1 B.xp2 B.p2a2 B.a2w B.xp1 B.p1a1 B.a1w B.p2p3.symm B.p1p3.symm B.p1p2.symm B.a1a2.symm rfl
          · by_cases hp3 : p = B.p3
            · subst hp3; exact hzu2 (uniqueCommon R.no4 hp_ne_w pa aw.symm B.p3a3 B.a3w.symm).symm
            · by_cases hp1 : p = B.p1
              · subst hp1; exact h7 B.a3 B.p3 B.a2 B.p2 B.xp3 B.p3a3 B.a3w B.xp2 B.p2a2 B.a2w B.p1p3 B.p1p2 B.p2p3.symm B.a2a3.symm rfl
              · have hp2 : p = B.p2 := by
                  have hpm : p ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp
                  rw [B.Nx] at hpm; simp only [mem_insert, mem_singleton] at hpm
                  rcases hpm with rfl | rfl | rfl | rfl
                  · exact (hrp rfl).elim
                  · exact (hp1 rfl).elim
                  · rfl
                  · exact (hp3 rfl).elim
                subst hp2; exact h7 B.a3 B.p3 B.a1 B.p1 B.xp3 B.p3a3 B.a3w B.xp1 B.p1a1 B.a1w B.p2p3 B.p1p2.symm B.p1p3.symm B.a1a3.symm rfl
      · -- u1 ≠ w (spare child of r)
        by_cases hu2a : u2 = a
        · subst hu2a
          -- 8-cycle: a' - p' - x - r - u1 - z - a - w - a'
          have hzr : z ≠ B.r := fun e => nxz (e ▸ B.xr)
          have hzw : z ≠ B.w := fun e => R.tri B.r u1 B.w q1u1 (e ▸ u1z) B.rw_.symm
          exact aslan433820_eight R p'a'.symm xp'.symm B.xr q1u1 u1z u2z.symm aw a'w.symm
            ha'_ne_x hrp'.symm u1x.symm hzr.symm hne hzw haa' hp'_ne_w.symm
        · -- u2 ≠ a: 7-cycle a - p - u2 - z - u1 - r - w - a
          have hzp : z ≠ p := fun e => nxz (e ▸ xp)
          have hzr : z ≠ B.r := fun e => nxz (e ▸ B.xr)
          have hu1w' : u1 ≠ B.w := hu1w
          exact seven R pa.symm q2u2 u2z u1z.symm q1u1.symm B.rw_ aw.symm
            (fun e => hu2a e.symm) hzp.symm hne.symm hzr hu1w' hra hp_ne_w.symm
    rcases hq2_mem with rfl | rfl | rfl | rfl
    · exact hq12 rfl
    · exact harm B.p1 B.a1 B.p2 B.a2 B.xp1 B.p1a1 B.a1w B.xp2 B.p2a2 B.a2w B.rp1 B.rp2 B.p1p2 B.a1a2 B.ra1 B.ra2 rfl
    · exact harm B.p2 B.a2 B.p1 B.a1 B.xp2 B.p2a2 B.a2w B.xp1 B.p1a1 B.a1w B.rp2 B.rp1 B.p1p2.symm B.a1a2.symm B.ra2 B.ra1 rfl
    · exact harm B.p3 B.a3 B.p1 B.a1 B.xp3 B.p3a3 B.a3w B.xp1 B.p1a1 B.a1w B.rp3 B.rp1 B.p1p3.symm B.a1a3.symm B.ra3 B.ra1 rfl
  -- Now if q1 = p_i and u1 ≠ a_i, derive contradiction
  have hno_nonarm : ∀ (p a : V), M.Adj x p → M.Adj p a → M.Adj a B.w →
      B.r ≠ p → B.r ≠ a → q1 = p → u1 ≠ a → False := by
    intro p a xp pa aw hrp hra hq1p hu1a
    subst q1
    have hp_ne_w : p ≠ B.w := fun e => B.nxw R (e ▸ xp)
    have ha_ne_x : a ≠ x := fun e => B.nxw R (e ▸ aw)
    have hzp : z ≠ p := fun e => nxz (e ▸ xp)
    -- Case q2 = r:
    by_cases hq2r : q2 = B.r
    · subst hq2r
      -- Either u2 = w (already ruled out by swapping u1,u2) or u2 ≠ w (7-cycle a - p - u1 - z - u2 - r - w - a)
      by_cases hu2w : u2 = B.w
      · subst hu2w
        -- z ∈ N(w) = {r, a1, a2, a3}  {r}, and z ≠ a (else C4 p - u1 - a - p? no, C3 p - u1 - a - p)
        -- Actually we can just invoke the symmetric 7-cycle / C3!
        have hz_mem : z ∈ M.neighborFinset B.w := (M.mem_neighborFinset _ _).mpr u2z
        rw [B.Nw] at hz_mem
        simp only [mem_insert, mem_singleton] at hz_mem
        have hzr : z ≠ B.r := fun e => nxz (e ▸ B.xr)
        have hza : z ≠ a := fun e => R.tri p u1 a q1u1 (e ▸ u1z) pa.symm
        -- Pick third arm k for 7-cycle: ak - pk - x - p - u1 - z - w - ak
        have h7 : ∀ (az pz ak pk : V), M.Adj x pz → M.Adj pz az → M.Adj az B.w →
            M.Adj x pk → M.Adj pk ak → M.Adj ak B.w →
            p ≠ pz → p ≠ pk → pz ≠ pk → az ≠ ak → z = az → False := by
          intro az pz ak pk xpz pzaz azw xpk pkak akw hppz hppk hpzpk hazak hzeq
          subst z
          have hpk_w : pk ≠ B.w := fun e => B.nxw R (e ▸ xpk)
          have hak_x : ak ≠ x := fun e => B.nxw R (e ▸ akw)
          exact seven R pkak.symm xpk.symm xp q1u1 u1z azw akw.symm
            hak_x hppk.symm u1x.symm (fun e : p = az => R.tri x pz p xpz (e ▸ pzaz) xp.symm)
            hne hazak hpk_w.symm
        rcases hz_mem with rfl | rfl | rfl | rfl
        · exact hzr rfl
        · by_cases hp1 : p = B.p1
          · subst hp1; exact hza (uniqueCommon R.no4 hp_ne_w pa aw.symm B.p1a1 B.a1w.symm).symm
          · by_cases hp2 : p = B.p2
            · subst hp2; exact h7 B.a1 B.p1 B.a3 B.p3 B.xp1 B.p1a1 B.a1w B.xp3 B.p3a3 B.a3w B.p1p2.symm B.p2p3 B.p1p3 B.a1a3 rfl
            · have hp3 : p = B.p3 := by
                have hpm : p ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp
                rw [B.Nx] at hpm; simp only [mem_insert, mem_singleton] at hpm
                rcases hpm with rfl | rfl | rfl | rfl
                · exact (hrp rfl).elim
                · exact (hp1 rfl).elim
                · exact (hp2 rfl).elim
                · rfl
              subst hp3; exact h7 B.a1 B.p1 B.a2 B.p2 B.xp1 B.p1a1 B.a1w B.xp2 B.p2a2 B.a2w B.p1p3.symm B.p2p3.symm B.p1p2 B.a1a2 rfl
        · by_cases hp2 : p = B.p2
          · subst hp2; exact hza (uniqueCommon R.no4 hp_ne_w pa aw.symm B.p2a2 B.a2w.symm).symm
          · by_cases hp1 : p = B.p1
            · subst hp1; exact h7 B.a2 B.p2 B.a3 B.p3 B.xp2 B.p2a2 B.a2w B.xp3 B.p3a3 B.a3w B.p1p2 B.p1p3 B.p2p3 B.a2a3 rfl
            · have hp3 : p = B.p3 := by
                have hpm : p ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp
                rw [B.Nx] at hpm; simp only [mem_insert, mem_singleton] at hpm
                rcases hpm with rfl | rfl | rfl | rfl
                · exact (hrp rfl).elim
                · exact (hp1 rfl).elim
                · exact (hp2 rfl).elim
                · rfl
              subst hp3; exact h7 B.a2 B.p2 B.a1 B.p1 B.xp2 B.p2a2 B.a2w B.xp1 B.p1a1 B.a1w B.p2p3.symm B.p1p3.symm B.p1p2.symm B.a1a2.symm rfl
        · by_cases hp3 : p = B.p3
          · subst hp3; exact hza (uniqueCommon R.no4 hp_ne_w pa aw.symm B.p3a3 B.a3w.symm).symm
          · by_cases hp1 : p = B.p1
            · subst hp1; exact h7 B.a3 B.p3 B.a2 B.p2 B.xp3 B.p3a3 B.a3w B.xp2 B.p2a2 B.a2w B.p1p3 B.p1p2 B.p2p3.symm B.a2a3.symm rfl
            · have hp2 : p = B.p2 := by
                have hpm : p ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp
                rw [B.Nx] at hpm; simp only [mem_insert, mem_singleton] at hpm
                rcases hpm with rfl | rfl | rfl | rfl
                · exact (hrp rfl).elim
                · exact (hp1 rfl).elim
                · rfl
                · exact (hp3 rfl).elim
              subst hp2; exact h7 B.a3 B.p3 B.a1 B.p1 B.xp3 B.p3a3 B.a3w B.xp1 B.p1a1 B.a1w B.p2p3 B.p1p2.symm B.p1p3.symm B.a1a3.symm rfl
      · -- u2 ≠ w: 7-cycle a - p - u1 - z - u2 - r - w - a
        have hzr : z ≠ B.r := fun e => nxz (e ▸ B.xr)
        exact seven R pa.symm q1u1 u1z u2z.symm q2u2.symm B.rw_ aw.symm
          hu1a.symm hzp.symm hne hzr hu2w hra hp_ne_w.symm
    · -- q2 is another arm p' with link a'
      have harm2 : ∀ (p' a' : V), M.Adj x p' → M.Adj p' a' → M.Adj a' B.w →
          p ≠ p' → a ≠ a' → B.r ≠ p' → B.r ≠ a' → q2 = p' → False := by
        intro p' a' xp' p'a' a'w hpp' haa' hrp' hra' hq2p'
        subst q2
        have hzp' : z ≠ p' := fun e => nxz (e ▸ xp')
        by_cases hu2a' : u2 = a'
        · subst hu2a'
          -- 7-cycle: p - u1 - z - a' - w - r - x - p
          have hzw : z ≠ B.w := fun e => R.tri p u1 B.w q1u1 (e ▸ u1z) (by
            -- wait: z = w means u1 ~ w, so u1 ∈ D M x w and u1 ~ p => u1 = a!
            exfalso
            have : u1 = a := uniqueCommon R.no4 hp_ne_w q1u1 (e ▸ u1z).symm pa aw.symm
            exact hu1a this)
          exact seven R q1u1 u1z u2z.symm a'w B.rw_.symm B.xr.symm xp
            hzp.symm hne hzw hra'.symm B.wx hrp u1x.symm
        · -- u2 ≠ a': 8-cycle a' - p' - u2 - z - u1 - p - a - w - a'
          have hp'_ne_w : p' ≠ B.w := fun e => B.nxw R (e ▸ xp')
          exact aslan433820_eight R p'a'.symm q2u2 u2z u1z.symm q1u1.symm pa aw a'w.symm
            (fun e => hu2a' e.symm) hzp'.symm hne.symm hzp hu1a hp_ne_w haa' hp'_ne_w.symm
      rcases hq2_mem with rfl | rfl | rfl | rfl
      · exact hq2r rfl
      · exact harm2 B.p1 B.a1 B.xp1 B.p1a1 B.a1w hq12 (fun e => hq12 (uniqueCommon R.no4 (B.a1x R) (e ▸ pa.symm) xp B.p1a1.symm B.xp1)) B.rp1 B.ra1 rfl
      · exact harm2 B.p2 B.a2 B.xp2 B.p2a2 B.a2w hq12 (fun e => hq12 (uniqueCommon R.no4 (B.a2x R) (e ▸ pa.symm) xp B.p2a2.symm B.xp2)) B.rp2 B.ra2 rfl
      · exact harm2 B.p3 B.a3 B.xp3 B.p3a3 B.a3w hq12 (fun e => hq12 (uniqueCommon R.no4 (B.a3x R) (e ▸ pa.symm) xp B.p3a3.symm B.xp3)) B.rp3 B.ra3 rfl
  rcases hq1_mem with rfl | rfl | rfl | rfl
  · exact (hno_r rfl).elim
  · by_cases h : u1 = B.a1
    · subst h; simp
    · exact (hno_nonarm B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 B.ra1 rfl h).elim
  · by_cases h : u1 = B.a2
    · subst h; simp
    · exact (hno_nonarm B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 B.ra2 rfl h).elim
  · by_cases h : u1 = B.a3
    · subst h; simp
    · exact (hno_nonarm B.p3 B.a3 B.xp3 B.p3a3 B.a3w B.rp3 B.ra3 rfl h).elim

private lemma aslan433820_s_le_six_of_mem_L (R : Rules M) {x : V} (B : Bundle M x) :
    (triples M x).card ≤ 6 := by
  let S : Finset (V × V × V) := ({B.a1, B.a2, B.a3} : Finset V).offDiag.image fun p => (p.1, p.2, B.w)
  have hsub : triples M x ⊆ S := by
    rintro ⟨u1, u2, z⟩ ht
    obtain ⟨_, hne, hu1x, hu2x, nxz, hp1, hp2, u1z, u2z⟩ := mem_filter.mp ht
    have hu1 : u1 ∈ N2 M x := (mem_N2_iff x u1).mpr ⟨hu1x, hp1⟩
    have hu2 : u2 ∈ N2 M x := (mem_N2_iff x u2).mpr ⟨hu2x, hp2⟩
    have h1 := aslan433820_nonarm_no_triple_at_x R B hu1 hu2 hne nxz u1z u2z
    have h2 := aslan433820_nonarm_no_triple_at_x R B hu2 hu1 hne.symm nxz u2z u1z
    have hu1w : M.Adj u1 B.w := by
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact B.a1w
      · exact B.a2w
      · exact B.a3w
    have hu2w : M.Adj u2 B.w := by
      simp only [mem_insert, mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · exact B.a1w
      · exact B.a2w
      · exact B.a3w
    have hzw : z = B.w := uniqueCommon R.no4 hne u1z u2z hu1w hu2w
    subst hzw
    exact mem_image.mpr ⟨(u1, u2), mem_offDiag.mpr ⟨h1, h2, hne⟩, rfl⟩
  calc
    (triples M x).card ≤ S.card := card_le_card hsub
    _ ≤ ({B.a1, B.a2, B.a3} : Finset V).offDiag.card := card_image_le
    _ = ({B.a1, B.a2, B.a3} : Finset V).card * ({B.a1, B.a2, B.a3} : Finset V).card -
        ({B.a1, B.a2, B.a3} : Finset V).card := offDiag_card _
    _ ≤ 6 := by
      have hc : ({B.a1, B.a2, B.a3} : Finset V).card = 3 := by simp [B.a1a2, B.a1a3, B.a2a3]
      rw [hc]

/- ### Step 2: `O(x) ≤ 14 + 2·(k0 + k1 + k2 + k3)` -/

private lemma aslan433820_pent_at_x_target (R : Rules M) {x : V} (B : Bundle M x)
    {p a z u : V} (xp : M.Adj x p) (pa : M.Adj p a) (az : M.Adj a z)
    (zu : M.Adj z u) (ux : M.Adj u x) :
    z ∈ ({B.w, B.a1, B.a2, B.a3} : Finset V) := by
  have zx : z ≠ x := fun e => R.tri x p a xp pa (e ▸ az)
  have hp_ne_u : p ≠ u := fun e => R.tri p a z pa az (e ▸ zu)
  have hu_mem : u ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr ux.symm
  have hp_mem : p ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp
  rw [B.Nx] at hu_mem hp_mem
  simp only [mem_insert, mem_singleton] at hu_mem hp_mem
  -- Helper: if u = r and z ≠ w, contradiction
  have hno_u_r : u = B.r → z ≠ B.w → False := by
    rintro rfl hzw
    have harm : ∀ (p0 ai pj aj : V), M.Adj x p0 → M.Adj p0 ai → M.Adj ai B.w →
        M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
        B.r ≠ p0 → B.r ≠ pj → p0 ≠ pj → ai ≠ aj → B.r ≠ ai → B.r ≠ aj →
        p = p0 → False := by
      intro p0 ai pj aj xp0 p0ai aiw xpj pjaj ajw hrp0 hrpj hp0pj haiaj hrai hraj hpp0
      subst p
      have hp0_w : p0 ≠ B.w := fun e => B.nxw R (e ▸ xp0)
      have hpj_w : pj ≠ B.w := fun e => B.nxw R (e ▸ xpj)
      have haj_x : aj ≠ x := fun e => B.nxw R (e ▸ ajw)
      by_cases ha_ai : a = ai
      · subst ha_ai
        exact R.no4 (shortSquare B.rw_ aiw.symm az zu hrai hzw.symm)
      · -- 8-cycle: aj - pj - x - p0 - a - z - r - w - aj
        have ha_x : a ≠ x := fun e => R.tri x z B.r (e ▸ az) zu B.xr.symm
        have ha_r : a ≠ B.r := fun e => R.tri x p0 B.r xp0 (e ▸ pa) B.xr.symm
        exact aslan433820_eight R pjaj.symm xpj.symm xp0 pa az zu B.rw_ ajw.symm
          haj_x hp0pj.symm ha_x.symm (fun e => R.tri x p0 B.r xp0 (e ▸ zu) B.xr.symm)
          ha_r hzw hraj hpj_w.symm
    rcases hp_mem with rfl | rfl | rfl | rfl
    · exact hp_ne_u rfl
    · exact harm B.p1 B.a1 B.p2 B.a2 B.xp1 B.p1a1 B.a1w B.xp2 B.p2a2 B.a2w B.rp1 B.rp2 B.p1p2 B.a1a2 B.ra1 B.ra2 rfl
    · exact harm B.p2 B.a2 B.p1 B.a1 B.xp2 B.p2a2 B.a2w B.xp1 B.p1a1 B.a1w B.rp2 B.rp1 B.p1p2.symm B.a1a2.symm B.ra2 B.ra1 rfl
    · exact harm B.p3 B.a3 B.p1 B.a1 B.xp3 B.p3a3 B.a3w B.xp1 B.p1a1 B.a1w B.rp3 B.rp1 B.p1p3.symm B.a1a3.symm B.ra3 B.ra1 rfl
  -- Helper: if u = p0 and z ≠ ai, contradiction
  have hno_u_arm : ∀ (p0 ai : V), M.Adj x p0 → M.Adj p0 ai → M.Adj ai B.w →
      B.r ≠ p0 → B.r ≠ ai → u = p0 → z ≠ ai → False := by
    intro p0 ai xp0 p0ai aiw hrp0 hrai hup0 hzai
    subst u
    have hp0_w : p0 ≠ B.w := fun e => B.nxw R (e ▸ xp0)
    have hai_x : ai ≠ x := fun e => B.nxw R (e ▸ aiw)
    by_cases hpr : p = B.r
    · subst hpr
      by_cases haw : a = B.w
      · subst haw
        exact R.no4 (shortSquare p0ai aiw az zu hp0_w hzai.symm)
      · -- Pick another arm pj, aj
        have harm : ∀ (pj aj : V), M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
            B.r ≠ pj → p0 ≠ pj → B.r ≠ aj → False := by
          intro pj aj xpj pjaj ajw hrpj hp0pj hraj
          have hpj_w : pj ≠ B.w := fun e => B.nxw R (e ▸ xpj)
          have haj_x : aj ≠ x := fun e => B.nxw R (e ▸ ajw)
          have ha_p0 : a ≠ p0 := fun e => R.tri x B.r p0 B.xr (e ▸ pa) xp0.symm
          have hz_r'' : z ≠ B.r := fun e => R.tri x p0 B.r xp0 (e ▸ zu.symm) B.xr.symm
          -- 8-cycle: aj - pj - x - p0 - z - a - r - w - aj
          exact aslan433820_eight R pjaj.symm xpj.symm xp0 zu.symm az.symm pa.symm B.rw_ ajw.symm
            haj_x hp0pj.symm zx.symm ha_p0.symm hz_r'' haw hraj hpj_w.symm
        by_cases h1 : p0 = B.p1
        · subst h1; exact harm B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 B.p1p2 B.ra2
        · exact harm B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 h1 B.ra1
    · -- p is another arm pj with link aj, and there is a third arm pk with link ak
      have harm2 : ∀ (pj aj pk ak : V), M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
          M.Adj x pk → M.Adj pk ak → M.Adj ak B.w →
          B.r ≠ pj → B.r ≠ pk → p0 ≠ pj → p0 ≠ pk → pj ≠ pk →
          ai ≠ aj → aj ≠ ak → B.r ≠ aj → p = pj → False := by
        intro pj aj pk ak xpj pjaj ajw xpk pkak akw hrpj hrpk hp0pj hp0pk hpjpk haiaj hajak hraj hppj
        subst p
        have hpj_w : pj ≠ B.w := fun e => B.nxw R (e ▸ xpj)
        have hpk_w : pk ≠ B.w := fun e => B.nxw R (e ▸ xpk)
        have hak_x : ak ≠ x := fun e => B.nxw R (e ▸ akw)
        have ha_p0 : a ≠ p0 := fun e => R.tri x pj p0 xpj (e ▸ pa) xp0.symm
        have hz_pj : z ≠ pj := fun e => R.tri x p0 pj xp0 (e ▸ zu.symm) xpj.symm
        by_cases ha_aj : a = aj
        · subst ha_aj
          -- 7-cycle: ak - pk - x - p0 - z - aj - w - ak
          have hz_w' : z ≠ B.w := fun e => R.tri x p0 B.w xp0 (e ▸ zu.symm) (by
            -- Actually p0 ~ w gives C4: x - r - w - p0 - x!
            exfalso; exact R.no4 (shortSquare B.xr B.rw_ (e ▸ zu) xp0.symm B.wx.symm hrp0))
          exact seven R pkak.symm xpk.symm xp0 zu.symm az.symm ajw akw.symm
            hak_x hp0pk.symm zx.symm ha_p0.symm hz_w' hajak hpk_w.symm
        · -- a ≠ aj: 8-cycle aj - pj - a - z - p0 - x - r - w - aj
          exact aslan433820_eight R pjaj.symm pa az zu xp0.symm B.xr B.rw_ ajw.symm
            (fun e => ha_aj e.symm) hz_pj.symm ha_p0 zx hrp0.symm B.wx.symm hraj hpj_w.symm
      rcases hp_mem with rfl | rfl | rfl | rfl
      · exact hpr rfl
      · by_cases h2 : p0 = B.p2
        · subst h2; exact harm2 B.p1 B.a1 B.p3 B.a3 B.xp1 B.p1a1 B.a1w B.xp3 B.p3a3 B.a3w B.rp1 B.rp3 B.p1p2.symm B.p2p3 B.p1p3 (fun e => B.a1a2 (uniqueCommon R.no4 hp0_w B.p2a2 B.a2w.symm (e ▸ p0ai) (e ▸ aiw.symm)).symm) B.a1a3 B.ra1 rfl
        · have h3 : p0 = B.p3 := by
            have hpm : p0 ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp0
            rw [B.Nx] at hpm; simp only [mem_insert, mem_singleton] at hpm
            rcases hpm with rfl | rfl | rfl | rfl
            · exact (hrp0 rfl).elim
            · exact (hp_ne_u rfl).elim
            · exact (h2 rfl).elim
            · rfl
          subst h3; exact harm2 B.p1 B.a1 B.p2 B.a2 B.xp1 B.p1a1 B.a1w B.xp2 B.p2a2 B.a2w B.rp1 B.rp2 B.p1p3.symm B.p2p3.symm B.p1p2 (fun e => B.a1a3 (uniqueCommon R.no4 hp0_w B.p3a3 B.a3w.symm (e ▸ p0ai) (e ▸ aiw.symm)).symm) B.a1a2 B.ra1 rfl
      · by_cases h1 : p0 = B.p1
        · subst h1; exact harm2 B.p2 B.a2 B.p3 B.a3 B.xp2 B.p2a2 B.a2w B.xp3 B.p3a3 B.a3w B.rp2 B.rp3 B.p1p2 B.p1p3 B.p2p3 (fun e => B.a1a2 (uniqueCommon R.no4 hp0_w B.p1a1 B.a1w.symm (e ▸ p0ai) (e ▸ aiw.symm))) B.a2a3 B.ra2 rfl
        · have h3 : p0 = B.p3 := by
            have hpm : p0 ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp0
            rw [B.Nx] at hpm; simp only [mem_insert, mem_singleton] at hpm
            rcases hpm with rfl | rfl | rfl | rfl
            · exact (hrp0 rfl).elim
            · exact (h1 rfl).elim
            · exact (hp_ne_u rfl).elim
            · rfl
          subst h3; exact harm2 B.p2 B.a2 B.p1 B.a1 B.xp2 B.p2a2 B.a2w B.xp1 B.p1a1 B.a1w B.rp2 B.rp1 B.p2p3.symm B.p1p3.symm B.p1p2.symm (fun e => B.a2a3 (uniqueCommon R.no4 hp0_w B.p3a3 B.a3w.symm (e ▸ p0ai) (e ▸ aiw.symm)).symm) B.a1a2.symm B.ra2 rfl
      · by_cases h1 : p0 = B.p1
        · subst h1; exact harm2 B.p3 B.a3 B.p2 B.a2 B.xp3 B.p3a3 B.a3w B.xp2 B.p2a2 B.a2w B.rp3 B.rp2 B.p1p3 B.p1p2 B.p2p3.symm (fun e => B.a1a3 (uniqueCommon R.no4 hp0_w B.p1a1 B.a1w.symm (e ▸ p0ai) (e ▸ aiw.symm))) B.a2a3.symm B.ra3 rfl
        · have h2 : p0 = B.p2 := by
            have hpm : p0 ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp0
            rw [B.Nx] at hpm; simp only [mem_insert, mem_singleton] at hpm
            rcases hpm with rfl | rfl | rfl | rfl
            · exact (hrp0 rfl).elim
            · exact (h1 rfl).elim
            · rfl
            · exact (hp_ne_u rfl).elim
          subst h2; exact harm2 B.p3 B.a3 B.p1 B.a1 B.xp3 B.p3a3 B.a3w B.xp1 B.p1a1 B.a1w B.rp3 B.rp1 B.p2p3 B.p1p2.symm B.p1p3.symm (fun e => B.a2a3 (uniqueCommon R.no4 hp0_w B.p2a2 B.a2w.symm (e ▸ p0ai) (e ▸ aiw.symm))) B.a1a3.symm B.ra3 rfl
  rcases hu_mem with rfl | rfl | rfl | rfl
  · by_cases h : z = B.w
    · subst h; simp
    · exact (hno_u_r rfl h).elim
  · by_cases h : z = B.a1
    · subst h; simp
    · exact (hno_u_arm B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 B.ra1 rfl h).elim
  · by_cases h : z = B.a2
    · subst h; simp
    · exact (hno_u_arm B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 B.ra2 rfl h).elim
  · by_cases h : z = B.a3
    · subst h; simp
    · exact (hno_u_arm B.p3 B.a3 B.xp3 B.p3a3 B.a3w B.rp3 B.ra3 rfl h).elim

private lemma aslan433820_O_le_fourteen_add_two_k (R : Rules M) (reg : M.IsRegularOfDegree 4)
    {x : V} (B : Bundle M x)
    {b1 b2 : V} (hNr : M.neighborFinset B.r = {x, B.w, b1, b2})
    (hb1x : x ≠ b1) (hb2x : x ≠ b2) (hb1w : B.w ≠ b1) (hb2w : B.w ≠ b2) (hb12 : b1 ≠ b2)
    {u11 u12 : V} (hNp1 : M.neighborFinset B.p1 = {x, B.a1, u11, u12})
    (hu11x : x ≠ u11) (hu12x : x ≠ u12) (hu11a : B.a1 ≠ u11) (hu12a : B.a1 ≠ u12) (hu1 : u11 ≠ u12)
    {u21 u22 : V} (hNp2 : M.neighborFinset B.p2 = {x, B.a2, u21, u22})
    (hu21x : x ≠ u21) (hu22x : x ≠ u22) (hu21a : B.a2 ≠ u21) (hu22a : B.a2 ≠ u22) (hu2 : u21 ≠ u22)
    {u31 u32 : V} (hNp3 : M.neighborFinset B.p3 = {x, B.a3, u31, u32})
    (hu31x : x ≠ u31) (hu32x : x ≠ u32) (hu31a : B.a3 ≠ u31) (hu32a : B.a3 ≠ u32) (hu3 : u31 ≠ u32) :
    let E := (M.neighborFinset b1).erase B.r
    let F := (M.neighborFinset b2).erase B.r
    let C1 := (M.neighborFinset u11).erase B.p1
    let D1 := (M.neighborFinset u12).erase B.p1
    let C2 := (M.neighborFinset u21).erase B.p2
    let D2 := (M.neighborFinset u22).erase B.p2
    let C3 := (M.neighborFinset u31).erase B.p3
    let D3 := (M.neighborFinset u32).erase B.p3
    (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card ≤
      14 + 2 * ((matchSet M E F).card + (matchSet M C1 D1).card +
        (matchSet M C2 D2).card + (matchSet M C3 D3).card) := by
  intro E F C1 D1 C2 D2 C3 D3
  let Y1 := ((M.neighborFinset B.a1).erase B.p1).erase B.w
  let Y2 := ((M.neighborFinset B.a2).erase B.p2).erase B.w
  let Y3 := ((M.neighborFinset B.a3).erase B.p3).erase B.w
  have hY1 : Y1.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨(B.p1w R).symm, (M.mem_neighborFinset _ _).mpr B.a1w⟩),
      card_erase_of_mem ((M.mem_neighborFinset _ _).mpr B.p1a1.symm),
      card_neighborFinset_eq_degree, reg B.a1]
  have hY2 : Y2.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨(B.p2w R).symm, (M.mem_neighborFinset _ _).mpr B.a2w⟩),
      card_erase_of_mem ((M.mem_neighborFinset _ _).mpr B.p2a2.symm),
      card_neighborFinset_eq_degree, reg B.a2]
  have hY3 : Y3.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨(B.p3w R).symm, (M.mem_neighborFinset _ _).mpr B.a3w⟩),
      card_erase_of_mem ((M.mem_neighborFinset _ _).mpr B.p3a3.symm),
      card_neighborFinset_eq_degree, reg B.a3]
  let T : Finset V :=
    M.neighborFinset x ∪ {B.w, B.a1, B.a2, B.a3} ∪ Y1 ∪ Y2 ∪ Y3 ∪
    matchVerts M E F ∪ matchVerts M C1 D1 ∪ matchVerts M C2 D2 ∪ matchVerts M C3 D3
  have hsub : evenReach M x ∩ (M.neighborFinset x ∪ N3 M x) ⊆ T := by
    intro z hz
    obtain ⟨he, ho⟩ := mem_inter.mp hz
    rcases mem_union.mp ho with h1 | h3
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h1)))))))
    · have zx : z ≠ x := by
        intro hzx; subst z
        obtain ⟨a, ha2, ax, _⟩ := (mem_filter.mp h3).2
        obtain ⟨_, p, xp, pa⟩ := (mem_N2_iff x a).mp ha2
        exact R.tri x p a xp pa ax
      have nxz : ¬ M.Adj x z := ((mem_three R.no4 x z).mp h3).1
      obtain ⟨a, ha2, az, back⟩ := (mem_filter.mp h3).2
      obtain ⟨ax, p, xp, pa⟩ := (mem_N2_iff x a).mp ha2
      have zp : z ≠ p := back p xp pa
      by_cases hz2 : z ∈ N2 M x
      · obtain ⟨_, u, xu, uz⟩ := (mem_N2_iff x z).mp hz2
        have hmem := aslan433820_pent_at_x_target R B xp pa az uz.symm xu.symm
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hmem)))))))
      · have away : ∀ u, M.Adj x u → M.Adj u z → False := fun u xu uz =>
          hz2 ((mem_N2_iff x z).mpr ⟨zx, u, xu, uz⟩)
        rcases (mem_filter.mp he).2 with hzx | ⟨r', b, q, xr', r'b, bq, qz⟩
        · exact (zx hzx).elim
        · by_cases hpr : p = r'
          · subst hpr
            -- 5-cycle at p ∈ N(x): p - a - z - q - b - p, with a, b ∈ N(p)  {x}
            have hbx : b ≠ x := fun e => away q (e ▸ bq) qz
            have hab : a ≠ b := fun e => R.tri a z q az qz.symm (e ▸ bq.symm)
            have hqz_ne_p : q ≠ p := fun e => away p xp (e ▸ qz)
            have hp_mem : p ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr xp
            rw [B.Nx] at hp_mem
            simp only [mem_insert, mem_singleton] at hp_mem
            -- Helper for arm p_i:
            have harm_rev : ∀ (p0 ai pj aj u1 u2 : V),
                M.Adj x p0 → M.Adj p0 ai → M.Adj ai B.w →
                M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
                B.r ≠ p0 → B.r ≠ pj → p0 ≠ pj → ai ≠ aj → B.r ≠ ai → B.r ≠ aj →
                M.neighborFinset p0 = {x, ai, u1, u2} →
                u1 ≠ u2 → p = p0 →
                z ∈ ((M.neighborFinset ai).erase p0).erase B.w ∨
                z ∈ matchVerts M ((M.neighborFinset u1).erase p0) ((M.neighborFinset u2).erase p0) := by
              intro p0 ai pj aj u1 u2 xp0 p0ai aiw xpj pjaj ajw hrp0 hrpj hp0pj haiaj hrai hraj hNp0 hu12 hpp0
              subst p
              have ha_mem : a ∈ M.neighborFinset p0 := (M.mem_neighborFinset _ _).mpr pa
              have hb_mem : b ∈ M.neighborFinset p0 := (M.mem_neighborFinset _ _).mpr r'b
              rw [hNp0] at ha_mem hb_mem
              simp only [mem_insert, mem_singleton] at ha_mem hb_mem
              by_cases ha_ai : a = ai
              · subst ha_ai
                left
                refine mem_erase.mpr ⟨fun e => away B.r B.xr (e ▸ B.rw_),
                  mem_erase.mpr ⟨zp, (M.mem_neighborFinset _ _).mpr az⟩⟩
              · by_cases hb_ai : b = ai
                · subst b
                  -- q ∈ N(ai)  {p0} = {w} ∪ Y_i, z ∈ N(a)  {p0}, a ∈ {u1, u2}
                  have hp0_w : p0 ≠ B.w := fun e => B.nxw R (e ▸ xp0)
                  have hpj_w : pj ≠ B.w := fun e => B.nxw R (e ▸ xpj)
                  have hai_x : ai ≠ x := fun e => B.nxw R (e ▸ aiw)
                  have haj_x : aj ≠ x := fun e => B.nxw R (e ▸ ajw)
                  by_cases hqw : q = B.w
                  · subst hqw
                    -- 7-cycle: aj - pj - x - p0 - a - z - w - aj
                    exact (seven R pjaj.symm xpj.symm xp0 pa az qz.symm ajw.symm
                      haj_x hp0pj.symm ax.symm zp.symm (fun e => R.tri x B.r B.w B.xr B.rw_ (e ▸ (by
                        -- a ≠ w: if a = w then p0 ~ w, C4 x-r-w-p0-x
                        exfalso; exact R.no4 (shortSquare B.xr B.rw_ (e ▸ pa.symm) xp0.symm B.wx.symm hrp0))))
                      (fun e => away pj xpj (e ▸ pjaj)) hpj_w.symm).elim
                  · -- q ≠ w and q ≠ p0: 8-cycle ai - q - z - a - p0 - x - r - w - ai
                    have hza' : z ≠ ai := fun e => R.tri p0 a ai pa (e ▸ az) p0ai.symm
                    have hqa : q ≠ a := fun e => R.tri p0 a ai pa (e ▸ bq.symm) p0ai.symm
                    exact (aslan433820_eight R bq qz az.symm pa.symm xp0.symm B.xr B.rw_ aiw.symm
                      hza'.symm hqa zp ax hrp0.symm B.wx.symm hrai (Ne.symm hqw)).elim
                · -- a, b ∈ {u1, u2} distinct!
                  right
                  have ha_u : a = u1 ∨ a = u2 := by
                    rcases ha_mem with rfl | rfl | rfl | rfl
                    · exact (ax rfl).elim
                    · exact (ha_ai rfl).elim
                    · exact .inl rfl
                    · exact .inr rfl
                  have hb_u : b = u1 ∨ b = u2 := by
                    rcases hb_mem with rfl | rfl | rfl | rfl
                    · exact (hbx rfl).elim
                    · exact (hb_ai rfl).elim
                    · exact .inl rfl
                    · exact .inr rfl
                  rcases ha_u with rfl | rfl <;> rcases hb_u with rfl | rfl
                  · exact (hab rfl).elim
                  · exact mem_union_left _ (mem_image.mpr ⟨(z, q), mem_filter.mpr ⟨mem_product.mpr
                      ⟨mem_erase.mpr ⟨zp, (M.mem_neighborFinset _ _).mpr az⟩,
                       mem_erase.mpr ⟨hqz_ne_p, (M.mem_neighborFinset _ _).mpr bq⟩⟩, qz.symm⟩, rfl⟩)
                  · exact mem_union_right _ (mem_image.mpr ⟨(q, z), mem_filter.mpr ⟨mem_product.mpr
                      ⟨mem_erase.mpr ⟨hqz_ne_p, (M.mem_neighborFinset _ _).mpr bq⟩,
                       mem_erase.mpr ⟨zp, (M.mem_neighborFinset _ _).mpr az⟩⟩, qz⟩, rfl⟩)
                  · exact (hab rfl).elim
            rcases hp_mem with rfl | rfl | rfl | rfl
            · -- p = r: a, b ∈ {w, b1, b2}
              have ha_mem : a ∈ M.neighborFinset B.r := (M.mem_neighborFinset _ _).mpr pa
              have hb_mem : b ∈ M.neighborFinset B.r := (M.mem_neighborFinset _ _).mpr r'b
              rw [hNr] at ha_mem hb_mem
              simp only [mem_insert, mem_singleton] at ha_mem hb_mem
              have ha_nw : a ≠ B.w := by
                rintro rfl
                have hz_mem : z ∈ M.neighborFinset B.w := (M.mem_neighborFinset _ _).mpr az
                rw [B.Nw] at hz_mem; simp only [mem_insert, mem_singleton] at hz_mem
                rcases hz_mem with rfl | rfl | rfl | rfl
                · exact zp rfl
                · exact away B.p1 B.xp1 B.p1a1
                · exact away B.p2 B.xp2 B.p2a2
                · exact away B.p3 B.xp3 B.p3a3
              have hb_nw : b ≠ B.w := by
                rintro rfl
                -- q ∈ N(w)  {r} = {a1, a2, a3}, z ~ a ~ r and z ~ q: C8!
                have hq_mem : q ∈ M.neighborFinset B.w := (M.mem_neighborFinset _ _).mpr bq
                rw [B.Nw] at hq_mem; simp only [mem_insert, mem_singleton] at hq_mem
                have h8 : ∀ (ai aj pj : V), M.Adj ai B.w → M.Adj aj B.w → M.Adj x pj → M.Adj pj aj →
                    ai ≠ aj → B.r ≠ pj → B.r ≠ ai → B.r ≠ aj → q = ai → False := by
                  intro ai aj pj aiw ajw xpj pjaj haiaj hrpj hrai hraj hqai
                  subst q
                  have hpj_w : pj ≠ B.w := fun e => B.nxw R (e ▸ xpj)
                  have haj_x : aj ≠ x := fun e => B.nxw R (e ▸ ajw)
                  have hzw : z ≠ B.w := fun e => R.tri B.r B.w a B.rw_ (e ▸ az.symm) pa.symm
                  have hqa' : ai ≠ a := fun e => R.tri B.r B.w ai B.rw_ aiw.symm (e ▸ pa.symm)
                  -- 8-cycle: ai - w - aj - pj - x - r - a - z - ai
                  exact aslan433820_eight R aiw ajw.symm pjaj.symm xpj.symm B.xr pa az qz.symm
                    haiaj hpj_w.symm haj_x hrpj.symm ax.symm zp.symm hqa'.symm hzw
                rcases hq_mem with rfl | rfl | rfl | rfl
                · exact hqz_ne_p rfl
                · exact h8 B.a1 B.a2 B.p2 B.a1w B.a2w B.xp2 B.p2a2 B.a1a2 B.rp2 B.ra1 B.ra2 rfl
                · exact h8 B.a2 B.a1 B.p1 B.a2w B.a1w B.xp1 B.p1a1 B.a1a2.symm B.rp1 B.ra2 B.ra1 rfl
                · exact h8 B.a3 B.a1 B.p1 B.a3w B.a1w B.xp1 B.p1a1 B.a1a3.symm B.rp1 B.ra3 B.ra1 rfl
              have ha_b : a = b1 ∨ a = b2 := by
                rcases ha_mem with rfl | rfl | rfl | rfl
                · exact (ax rfl).elim
                · exact (ha_nw rfl).elim
                · exact .inl rfl
                · exact .inr rfl
              have hb_b : b = b1 ∨ b = b2 := by
                rcases hb_mem with rfl | rfl | rfl | rfl
                · exact (hbx rfl).elim
                · exact (hb_nw rfl).elim
                · exact .inl rfl
                · exact .inr rfl
              have hz_m : z ∈ matchVerts M E F := by
                rcases ha_b with rfl | rfl <;> rcases hb_b with rfl | rfl
                · exact (hab rfl).elim
                · exact mem_union_left _ (mem_image.mpr ⟨(z, q), mem_filter.mpr ⟨mem_product.mpr
                    ⟨mem_erase.mpr ⟨zp, (M.mem_neighborFinset _ _).mpr az⟩,
                     mem_erase.mpr ⟨hqz_ne_p, (M.mem_neighborFinset _ _).mpr bq⟩⟩, qz.symm⟩, rfl⟩)
                · exact mem_union_right _ (mem_image.mpr ⟨(q, z), mem_filter.mpr ⟨mem_product.mpr
                    ⟨mem_erase.mpr ⟨hqz_ne_p, (M.mem_neighborFinset _ _).mpr bq⟩,
                     mem_erase.mpr ⟨zp, (M.mem_neighborFinset _ _).mpr az⟩⟩, qz⟩, rfl⟩)
                · exact (hab rfl).elim
              exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hz_m)))
            · rcases harm_rev B.p1 B.a1 B.p2 B.a2 u11 u12 B.xp1 B.p1a1 B.a1w B.xp2 B.p2a2 B.a2w B.rp1 B.rp2 B.p1p2 B.a1a2 B.ra1 B.ra2 hNp1 hu1 rfl with hY | hM
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hY))))))
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hM))
            · rcases harm_rev B.p2 B.a2 B.p1 B.a1 u21 u22 B.xp2 B.p2a2 B.a2w B.xp1 B.p1a1 B.a1w B.rp2 B.rp1 B.p1p2.symm B.a1a2.symm B.ra2 B.ra1 hNp2 hu2 rfl with hY | hM
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hY)))))
              · exact mem_union_left _ (mem_union_right _ hM)
            · rcases harm_rev B.p3 B.a3 B.p1 B.a1 u31 u32 B.xp3 B.p3a3 B.a3w B.xp1 B.p1a1 B.a1w B.rp3 B.rp1 B.p1p3.symm B.a1a3.symm B.ra3 B.ra1 hNp3 hu3 rfl with hY | hM
              · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hY))))
              · exact mem_union_right _ hM
          · by_cases haq : a = q
            · subst haq
              -- 5-cycle x - r' - b - a - p - x => a ∈ {w, a1, a2, a3}
              have ha_t := aslan433820_pent_at_x_target R B xr' r'b bq pa.symm xp.symm
              simp only [mem_insert, mem_singleton] at ha_t
              rcases ha_t with rfl | rfl | rfl | rfl
              · have hz_mem : z ∈ M.neighborFinset B.w := (M.mem_neighborFinset _ _).mpr az
                rw [B.Nw] at hz_mem; simp only [mem_insert, mem_singleton] at hz_mem
                rcases hz_mem with rfl | rfl | rfl | rfl
                · exact (nxz B.xr).elim
                · exact (away B.p1 B.xp1 B.p1a1).elim
                · exact (away B.p2 B.xp2 B.p2a2).elim
                · exact (away B.p3 B.xp3 B.p3a3).elim
              · have hzY : z ∈ Y1 := mem_erase.mpr ⟨fun e => away B.r B.xr (e ▸ B.rw_),
                  mem_erase.mpr ⟨fun e => nxz (e ▸ B.xp1), (M.mem_neighborFinset _ _).mpr az⟩⟩
                exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hzY))))))
              · have hzY : z ∈ Y2 := mem_erase.mpr ⟨fun e => away B.r B.xr (e ▸ B.rw_),
                  mem_erase.mpr ⟨fun e => nxz (e ▸ B.xp2), (M.mem_neighborFinset _ _).mpr az⟩⟩
                exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hzY)))))
              · have hzY : z ∈ Y3 := mem_erase.mpr ⟨fun e => away B.r B.xr (e ▸ B.rw_),
                  mem_erase.mpr ⟨fun e => nxz (e ▸ B.xp3), (M.mem_neighborFinset _ _).mpr az⟩⟩
                exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hzY))))
            · -- 7-cycle: x - p - a - z - q - b - r' - x
              have hzb : z ≠ b := fun e => away r' xr' (e ▸ r'b)
              have hqr' : q ≠ r' := fun e => away r' xr' (e ▸ qz)
              have hbx : b ≠ x := fun e => away q (e ▸ bq) qz
              exact (seven R xp pa az qz.symm bq.symm r'b.symm xr'.symm
                ax.symm zp.symm haq hzb hqr' hbx (Ne.symm hpr)).elim
  have hT : T.card ≤ 14 + 2 * ((matchSet M E F).card + (matchSet M C1 D1).card +
      (matchSet M C2 D2).card + (matchSet M C3 D3).card) := by
    have hNx : (M.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, reg x]
    have h4 : ({B.w, B.a1, B.a2, B.a3} : Finset V).card ≤ 4 := by
      have h1 := card_insert_le B.w {B.a1, B.a2, B.a3}
      have h2 := card_insert_le B.a1 {B.a2, B.a3}
      have h3 := card_insert_le B.a2 {B.a3}
      have h0 : ({B.a3} : Finset V).card = 1 := card_singleton _
      omega
    have hm0 := aslan433820_matchVerts_card (M := M) E F
    have hm1 := aslan433820_matchVerts_card (M := M) C1 D1
    have hm2 := aslan433820_matchVerts_card (M := M) C2 D2
    have hm3 := aslan433820_matchVerts_card (M := M) C3 D3
    have hu1 := card_union_le (M.neighborFinset x ∪ {B.w, B.a1, B.a2, B.a3} ∪ Y1 ∪ Y2 ∪ Y3 ∪
      matchVerts M E F ∪ matchVerts M C1 D1 ∪ matchVerts M C2 D2) (matchVerts M C3 D3)
    have hu2 := card_union_le (M.neighborFinset x ∪ {B.w, B.a1, B.a2, B.a3} ∪ Y1 ∪ Y2 ∪ Y3 ∪
      matchVerts M E F ∪ matchVerts M C1 D1) (matchVerts M C2 D2)
    have hu3 := card_union_le (M.neighborFinset x ∪ {B.w, B.a1, B.a2, B.a3} ∪ Y1 ∪ Y2 ∪ Y3 ∪
      matchVerts M E F) (matchVerts M C1 D1)
    have hu4 := card_union_le (M.neighborFinset x ∪ {B.w, B.a1, B.a2, B.a3} ∪ Y1 ∪ Y2 ∪ Y3) (matchVerts M E F)
    have hu5 := card_union_le (M.neighborFinset x ∪ {B.w, B.a1, B.a2, B.a3} ∪ Y1 ∪ Y2) Y3
    have hu6 := card_union_le (M.neighborFinset x ∪ {B.w, B.a1, B.a2, B.a3} ∪ Y1) Y2
    have hu7 := card_union_le (M.neighborFinset x ∪ {B.w, B.a1, B.a2, B.a3}) Y1
    have hu8 := card_union_le (M.neighborFinset x) {B.w, B.a1, B.a2, B.a3}
    dsimp only [T]; omega
  exact le_trans (card_le_card hsub) hT

/- ### Step 3: Center bound `s(r) + 4·k0 ≤ 12` -/

private lemma aslan433820_center_bound (R : Rules M) (reg : M.IsRegularOfDegree 4)
    {x : V} (B : Bundle M x)
    {b1 b2 : V} (hNr : M.neighborFinset B.r = {x, B.w, b1, b2})
    (hb1x : x ≠ b1) (hb2x : x ≠ b2) (hb1w : B.w ≠ b1) (hb2w : B.w ≠ b2) (hb12 : b1 ≠ b2) :
    let E := (M.neighborFinset b1).erase B.r
    let F := (M.neighborFinset b2).erase B.r
    (triples M B.r).card + 4 * (matchSet M E F).card ≤ 12 := by
  intro E F
  have rb1 : M.Adj B.r b1 := (M.mem_neighborFinset _ _).mp (hNr.symm ▸ by simp)
  have rb2 : M.Adj B.r b2 := (M.mem_neighborFinset _ _).mp (hNr.symm ▸ by simp)
  have hdisEF : Disjoint E F := by
    refine disjoint_left.mpr fun z hzE hzF => ?_
    exact apart R.no4 rb1 rb2 ((M.mem_neighborFinset _ _).mp (mem_erase.mp hzE).2)
      ((M.mem_neighborFinset _ _).mp (mem_erase.mp hzF).2) hb12 (mem_erase.mp hzE).1 rfl
  -- Every triple (v1, v2, z) ∈ triples M r must have v1 ∈ E ∪ F and v2 ∈ E ∪ F
  have hEF_mem : ∀ v1 v2 z, (v1, v2, z) ∈ triples M B.r →
      (v1 ∈ E ∧ v2 ∈ F) ∨ (v1 ∈ F ∧ v2 ∈ E) := by
    intro v1 v2 z ht
    obtain ⟨_, hne, hv1r, hv2r, nrz, ⟨q1, rq1, q1v1⟩, ⟨q2, rq2, q2v2⟩, v1z, v2z⟩ := mem_filter.mp ht
    have hq12 : q1 ≠ q2 := by
      rintro rfl
      exact R.no4 (shortSquare q1v1 v1z v2z.symm q2v2.symm (fun e => nrz (e ▸ rq1)) hne)
    have hq1_m : q1 ∈ M.neighborFinset B.r := (M.mem_neighborFinset _ _).mpr rq1
    have hq2_m : q2 ∈ M.neighborFinset B.r := (M.mem_neighborFinset _ _).mpr rq2
    rw [hNr] at hq1_m hq2_m
    simp only [mem_insert, mem_singleton] at hq1_m hq2_m
    -- Helper: q1 = x or q1 = w is impossible!
    have hno_xw : ∀ (v1' v2' q1' q2' : V), v1' ≠ v2' → v1' ≠ B.r → v2' ≠ B.r →
        M.Adj B.r q1' → M.Adj q1' v1' → M.Adj B.r q2' → M.Adj q2' v2' →
        M.Adj v1' z → M.Adj v2' z → q1' ≠ q2' →
        (q1' = x ∨ q1' = B.w) →
        (q2' = x ∨ q2' = B.w ∨ q2' = b1 ∨ q2' = b2) → False := by
      intro v1' v2' q1' q2' hne' hv1r' hv2r' rq1' q1v1' rq2' q2v2' v1z' v2z' hq12' h1 h2
      rcases h1 with hq1_eq | hq1_eq
      · subst q1'
        -- q1' = x => v1' ∈ {p1, p2, p3}
        have hv1_m : v1' ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr q1v1'
        rw [B.Nx] at hv1_m; simp only [mem_insert, mem_singleton] at hv1_m
        have hp_case : ∀ (p0 ai : V), M.Adj x p0 → M.Adj p0 ai → M.Adj ai B.w →
            B.r ≠ p0 → B.r ≠ ai → v1' = p0 → False := by
          intro p0 ai xp0 p0ai aiw hrp0 hrai hv1p0
          subst v1'
          rcases h2 with hq2_eq | hq2_eq | hq2_eq | hq2_eq
          · subst q2'; exact hq12' rfl
          · subst q2'
            -- q2' = w => v2' ∈ {a1, a2, a3}
            have hv2_m : v2' ∈ M.neighborFinset B.w := (M.mem_neighborFinset _ _).mpr q2v2'
            rw [B.Nw] at hv2_m; simp only [mem_insert, mem_singleton] at hv2_m
            have ha_case : ∀ (pj aj : V), M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
                v2' = aj → False := by
              intro pj aj xpj pjaj ajw hv2aj
              subst v2'
              by_cases hja : aj = ai
              · subst aj; exact R.tri p0 ai z p0ai v2z' v1z'.symm
              · -- 8-cycle: ai - p0 - z - aj - pj - x - r - w - ai
                have hzai : z ≠ ai := fun e => R.tri B.w aj ai ajw.symm (e ▸ v2z') aiw
                have hzpj : z ≠ pj := fun e => R.tri x p0 pj xp0 (e ▸ v1z') xpj.symm
                have hajx : aj ≠ x := fun e => B.nxw R (e ▸ ajw)
                have hpjr : pj ≠ B.r := fun e => R.tri B.r B.w aj B.rw_ ajw.symm (e ▸ pjaj.symm)
                have hp0_w : p0 ≠ B.w := fun e => B.nxw R (e ▸ xp0)
                exact aslan433820_eight R p0ai.symm v1z' v2z'.symm pjaj.symm xpj.symm B.xr B.rw_ aiw.symm
                  hzai.symm hne' hzpj hajx hpjr B.wx.symm hrai hp0_w.symm
            rcases hv2_m with rfl | rfl | rfl | rfl
            · exact hv2r' rfl
            · exact ha_case B.p1 B.a1 B.xp1 B.p1a1 B.a1w rfl
            · exact ha_case B.p2 B.a2 B.xp2 B.p2a2 B.a2w rfl
            · exact ha_case B.p3 B.a3 B.xp3 B.p3a3 B.a3w rfl
          · subst q2'
            -- q2' = b1: 7-cycle ai - p0 - z - v2' - b1 - r - w - ai
            have hzb1 : z ≠ b1 := fun e => nrz (e ▸ rb1)
            have hza : z ≠ ai := fun e => R.tri B.r b1 v2' rb1 q2v2' (by
              -- wait: if z = ai then ai ~ v2' ~ b1 ~ r ~ w ~ ai -> 5-cycle? No, z = ai gives p0 ~ ai ~ v2' ~ b1 ~ r ~ x ~ p0 (6), wait we need z ≠ ai for 7-cycle!
              -- Actually if z = ai, then v2' ~ ai, so 8-cycle ai - w - aj - pj - x - r - b1 - v2' - ai!
              exfalso
              have h8 : ∀ (pj aj : V), M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
                  B.r ≠ pj → ai ≠ aj → B.r ≠ aj → False := by
                intro pj aj xpj pjaj ajw hrpj haiaj hraj
                have hpj_w : pj ≠ B.w := fun e => B.nxw R (e ▸ xpj)
                have haj_x : aj ≠ x := fun e => B.nxw R (e ▸ ajw)
                have hv2_r : v2' ≠ B.r := hv2r'
                have hv2_w : v2' ≠ B.w := fun e => R.tri B.r b1 B.w rb1 (e ▸ q2v2') B.rw_.symm
                have hai_b1 : ai ≠ b1 := fun e => R.tri B.r b1 B.w rb1 (e ▸ aiw) B.rw_.symm
                exact aslan433820_eight R aiw ajw.symm pjaj.symm xpj.symm B.xr rb1 q2v2' (e ▸ v2z')
                  haiaj hpj_w.symm haj_x hrpj.symm hb1x hv2_r.symm hai_b1.symm hv2_w
              by_cases h1 : p0 = B.p1
              · subst h1; exact h8 B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 (fun e => B.a1a2 (uniqueCommon R.no4 (B.p1w R) p0ai aiw.symm B.p1a1 B.a1w.symm ▸ e)) B.ra2
              · exact h8 B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 (fun e => (by
                  have : p0 = B.p1 := uniqueCommon R.no4 (B.a1x R) (e ▸ p0ai.symm) xp0 B.p1a1.symm B.xp1
                  exact h1 this)) B.ra1)
            exact seven R p0ai.symm v1z' v2z'.symm q2v2'.symm rb1.symm B.rw_ aiw.symm
              hza.symm hne' hzb1 hv2r' hb1w.symm hrai (fun e => B.nxw R (e ▸ xp0))
          · subst q2'
            -- q2' = b2: same 7-cycle with b2!
            have hzb2 : z ≠ b2 := fun e => nrz (e ▸ rb2)
            have hza : z ≠ ai := by
              intro e
              have h8 : ∀ (pj aj : V), M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
                  B.r ≠ pj → ai ≠ aj → B.r ≠ aj → False := by
                intro pj aj xpj pjaj ajw hrpj haiaj hraj
                have hpj_w : pj ≠ B.w := fun e => B.nxw R (e ▸ xpj)
                have haj_x : aj ≠ x := fun e => B.nxw R (e ▸ ajw)
                have hv2_w : v2' ≠ B.w := fun e => R.tri B.r b2 B.w rb2 (e ▸ q2v2') B.rw_.symm
                have hai_b2 : ai ≠ b2 := fun e => R.tri B.r b2 B.w rb2 (e ▸ aiw) B.rw_.symm
                exact aslan433820_eight R aiw ajw.symm pjaj.symm xpj.symm B.xr rb2 q2v2' (e ▸ v2z')
                  haiaj hpj_w.symm haj_x hrpj.symm hb2x hv2r'.symm hai_b2.symm hv2_w
              by_cases h1 : p0 = B.p1
              · subst h1; exact h8 B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 (fun e => B.a1a2 (uniqueCommon R.no4 (B.p1w R) p0ai aiw.symm B.p1a1 B.a1w.symm ▸ e)) B.ra2
              · exact h8 B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 (fun e => h1 (uniqueCommon R.no4 (B.a1x R) (e ▸ p0ai.symm) xp0 B.p1a1.symm B.xp1)) B.ra1
            exact seven R p0ai.symm v1z' v2z'.symm q2v2'.symm rb2.symm B.rw_ aiw.symm
              hza.symm hne' hzb2 hv2r' hb2w.symm hrai (fun e => B.nxw R (e ▸ xp0))
        rcases hv1_m with rfl | rfl | rfl | rfl
        · exact hv1r' rfl
        · exact hp_case B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 B.ra1 rfl
        · exact hp_case B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 B.ra2 rfl
        · exact hp_case B.p3 B.a3 B.xp3 B.p3a3 B.a3w B.rp3 B.ra3 rfl
      · subst q1'
        -- q1' = w => v1' ∈ {a1, a2, a3}
        have hv1_m : v1' ∈ M.neighborFinset B.w := (M.mem_neighborFinset _ _).mpr q1v1'
        rw [B.Nw] at hv1_m; simp only [mem_insert, mem_singleton] at hv1_m
        have ha_case : ∀ (p0 ai : V), M.Adj x p0 → M.Adj p0 ai → M.Adj ai B.w →
            B.r ≠ p0 → B.r ≠ ai → v1' = ai → False := by
          intro p0 ai xp0 p0ai aiw hrp0 hrai hv1ai
          subst v1'
          rcases h2 with hq2_eq | hq2_eq | hq2_eq | hq2_eq
          · subst q2'
            -- q2' = x: symmetric to above!
            have hv2_m : v2' ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr q2v2'
            rw [B.Nx] at hv2_m; simp only [mem_insert, mem_singleton] at hv2_m
            have hp_case : ∀ (pj aj : V), M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
                B.r ≠ pj → B.r ≠ aj → v2' = pj → False := by
              intro pj aj xpj pjaj ajw hrpj hraj hv2pj
              subst v2'
              by_cases hjp : pj = p0
              · subst pj; exact R.tri p0 ai z p0ai v1z' v2z'.symm
              · have hp0_w : p0 ≠ B.w := fun e => B.nxw R (e ▸ xp0)
                have hai_x : ai ≠ x := fun e => B.nxw R (e ▸ aiw)
                have hzaj : z ≠ aj := fun e => R.tri B.w ai aj aiw.symm (e ▸ v1z') ajw
                have hzp0 : z ≠ p0 := fun e => R.tri x p0 pj xp0 (e ▸ v2z'.symm) xpj.symm
                exact aslan433820_eight R pjaj.symm v2z' v1z'.symm p0ai.symm xp0.symm B.xr B.rw_ ajw.symm
                  hzaj.symm hne'.symm hzp0 hai_x hrp0.symm B.wx.symm hraj (fun e => B.nxw R (e ▸ xpj))
            rcases hv2_m with rfl | rfl | rfl | rfl
            · exact hv2r' rfl
            · exact hp_case B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 B.ra1 rfl
            · exact hp_case B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 B.ra2 rfl
            · exact hp_case B.p3 B.a3 B.xp3 B.p3a3 B.a3w B.rp3 B.ra3 rfl
          · subst q2'; exact hq12' rfl
          · subst q2'
            -- q2' = b1: 7-cycle ai - z - v2' - b1 - r - x - p0 - ai
            have hzb1 : z ≠ b1 := fun e => nrz (e ▸ rb1)
            have hzp0 : z ≠ p0 := by
              intro e
              -- v2' ~ p0: 8-cycle aj - pj - x - p0 - v2' - b1 - r - w - aj? Wait: p0 ~ v2' ~ b1 ~ r ~ w ~ aj ~ pj ~ x ~ p0 is 8!
              have h8 : ∀ (pj aj : V), M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
                  B.r ≠ pj → p0 ≠ pj → B.r ≠ aj → False := by
                intro pj aj xpj pjaj ajw hrpj hp0pj hraj
                have hpj_w : pj ≠ B.w := fun e => B.nxw R (e ▸ xpj)
                have haj_x : aj ≠ x := fun e => B.nxw R (e ▸ ajw)
                have hp0_b1 : p0 ≠ b1 := fun e => R.tri x p0 B.r xp0 (e ▸ rb1.symm) B.xr.symm
                have hv2_x : v2' ≠ x := fun h => R.tri x B.r b1 B.xr rb1 (h ▸ q2v2')
                exact aslan433820_eight R pjaj.symm xpj.symm xp0 (e ▸ v2z'.symm) q2v2'.symm rb1.symm B.rw_ ajw.symm
                  haj_x hp0pj.symm hv2_x.symm hp0_b1 hv2r' hb1w.symm hraj hpj_w.symm
              by_cases h1 : p0 = B.p1
              · subst h1; exact h8 B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 B.p1p2 B.ra2
              · exact h8 B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 h1 B.ra1
            exact seven R v1z' v2z'.symm q2v2'.symm rb1.symm B.xr.symm xp0 p0ai
              hne' hzb1 hv2r' hb1x.symm hrp0 (fun e => B.nxw R (e.symm ▸ aiw)) hzp0.symm
          · subst q2'
            -- q2' = b2: same 7-cycle with b2!
            have hzb2 : z ≠ b2 := fun e => nrz (e ▸ rb2)
            have hzp0 : z ≠ p0 := by
              intro e
              have h8 : ∀ (pj aj : V), M.Adj x pj → M.Adj pj aj → M.Adj aj B.w →
                  B.r ≠ pj → p0 ≠ pj → B.r ≠ aj → False := by
                intro pj aj xpj pjaj ajw hrpj hp0pj hraj
                have hpj_w : pj ≠ B.w := fun e => B.nxw R (e ▸ xpj)
                have haj_x : aj ≠ x := fun e => B.nxw R (e ▸ ajw)
                have hp0_b2 : p0 ≠ b2 := fun e => R.tri x p0 B.r xp0 (e ▸ rb2.symm) B.xr.symm
                have hv2_x : v2' ≠ x := fun h => R.tri x B.r b2 B.xr rb2 (h ▸ q2v2')
                exact aslan433820_eight R pjaj.symm xpj.symm xp0 (e ▸ v2z'.symm) q2v2'.symm rb2.symm B.rw_ ajw.symm
                  haj_x hp0pj.symm hv2_x.symm hp0_b2 hv2r' hb2w.symm hraj hpj_w.symm
              by_cases h1 : p0 = B.p1
              · subst h1; exact h8 B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 B.p1p2 B.ra2
              · exact h8 B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 h1 B.ra1
            exact seven R v1z' v2z'.symm q2v2'.symm rb2.symm B.xr.symm xp0 p0ai
              hne' hzb2 hv2r' hb2x.symm hrp0 (fun e => B.nxw R (e.symm ▸ aiw)) hzp0.symm
        rcases hv1_m with rfl | rfl | rfl | rfl
        · exact hv1r' rfl
        · exact ha_case B.p1 B.a1 B.xp1 B.p1a1 B.a1w B.rp1 B.ra1 rfl
        · exact ha_case B.p2 B.a2 B.xp2 B.p2a2 B.a2w B.rp2 B.ra2 rfl
        · exact ha_case B.p3 B.a3 B.xp3 B.p3a3 B.a3w B.rp3 B.ra3 rfl
    rcases hq1_m with hq1 | hq1 | hq1 | hq1
    · subst q1; exact (hno_xw v1 v2 x q2 hne hv1r hv2r rq1 q1v1 rq2 q2v2 v1z v2z hq12 (.inl rfl) hq2_m).elim
    · subst q1; exact (hno_xw v1 v2 B.w q2 hne hv1r hv2r rq1 q1v1 rq2 q2v2 v1z v2z hq12 (.inr rfl) hq2_m).elim
    · subst q1; rcases hq2_m with hq2 | hq2 | hq2 | hq2
      · subst q2; exact (hno_xw v2 v1 x b1 hne.symm hv2r hv1r rq2 q2v2 rq1 q1v1 v2z v1z hq12.symm (.inl rfl) (.inr (.inr (.inl rfl)))).elim
      · subst q2; exact (hno_xw v2 v1 B.w b1 hne.symm hv2r hv1r rq2 q2v2 rq1 q1v1 v2z v1z hq12.symm (.inr rfl) (.inr (.inr (.inl rfl)))).elim
      · subst q2; exact (hq12 rfl).elim
      · subst q2; exact .inl ⟨mem_erase.mpr ⟨hv1r, (M.mem_neighborFinset _ _).mpr q1v1⟩,
          mem_erase.mpr ⟨hv2r, (M.mem_neighborFinset _ _).mpr q2v2⟩⟩
    · subst q1; rcases hq2_m with hq2 | hq2 | hq2 | hq2
      · subst q2; exact (hno_xw v2 v1 x b2 hne.symm hv2r hv1r rq2 q2v2 rq1 q1v1 v2z v1z hq12.symm (.inl rfl) (.inr (.inr (.inr rfl)))).elim
      · subst q2; exact (hno_xw v2 v1 B.w b2 hne.symm hv2r hv1r rq2 q2v2 rq1 q1v1 v2z v1z hq12.symm (.inr rfl) (.inr (.inr (.inr rfl)))).elim
      · subst q2; exact .inr ⟨mem_erase.mpr ⟨hv1r, (M.mem_neighborFinset _ _).mpr q1v1⟩,
          mem_erase.mpr ⟨hv2r, (M.mem_neighborFinset _ _).mpr q2v2⟩⟩
      · subst q2; exact (hq12 rfl).elim
  -- Count triples M B.r ≤ 2 * (pairSet M B.r E F).card
  have hsub : triples M B.r ⊆
      ((triples M B.r).filter fun t => t.1 ∈ E ∧ t.2.1 ∈ F) ∪
      ((triples M B.r).filter fun t => t.1 ∈ F ∧ t.2.1 ∈ E) := by
    rintro ⟨v1, v2, z⟩ ht
    rcases hEF_mem v1 v2 z ht with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ht, h⟩)
  have hc1 := aslan433820_triples_filter_le R hdisEF (c := B.r)
  have hc2 : ((triples M B.r).filter fun t => t.1 ∈ F ∧ t.2.1 ∈ E).card ≤ (pairSet M B.r E F).card := by
    have hle := aslan433820_triples_filter_le R hdisEF.symm (c := B.r)
    have hsym : (pairSet M B.r F E).card ≤ (pairSet M B.r E F).card := by
      refine card_le_card_of_injOn Prod.swap ?_ (fun _ _ _ _ h => Prod.swap_injective h)
      rintro ⟨f, e⟩ hp
      obtain ⟨hprod, z, nrz, fz, ez⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hprod).2, (mem_product.mp hprod).1⟩, z, nrz, ez, fz⟩
    exact le_trans hle hsym
  have htri : (triples M B.r).card ≤ 2 * (pairSet M B.r E F).card := by
    have := le_trans (card_le_card hsub) (card_union_le _ _)
    omega
  obtain ⟨hk3, hk0, hk1, hk2⟩ := aslan433820_bip_matching_bound R reg rb1 rb2 hb12
  change (matchSet M E F).card ≤ 3 at hk3
  change (matchSet M E F).card = 0 → (pairSet M B.r E F).card ≤ 3 at hk0
  change (matchSet M E F).card = 1 → (pairSet M B.r E F).card ≤ 2 at hk1
  change 2 ≤ (matchSet M E F).card → pairSet M B.r E F = ∅ at hk2
  have hk_eq : (matchSet M E F).card = 0 ∨ (matchSet M E F).card = 1 ∨ 2 ≤ (matchSet M E F).card := by omega
  rcases hk_eq with h0 | h1 | h2
  · have := hk0 h0; omega
  · have := hk1 h1; omega
  · have h := hk2 h2; rw [h, card_empty] at htri; omega

/- ### Step 4: Tripartite Star Combinatorics & Arm Bound `s(p1) + 4·k1 ≤ 16` -/

private lemma aslan433820_star_sub_card_le {A B : Finset V} {H : Finset (V × V)}
    (_hsub : H ⊆ A ×ˢ B)
    (hstar : ∀ p ∈ H, ∀ q ∈ H, p.1 = q.1 ∨ p.2 = q.2) :
    H.card ≤ max (H.image Prod.fst).card (H.image Prod.snd).card := by
  have hsub' : H ⊆ (H.image Prod.fst) ×ˢ (H.image Prod.snd) := by
    intro p hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨p, hp, rfl⟩, mem_image.mpr ⟨p, hp, rfl⟩⟩
  exact aslan433820_star_card_le hsub' hstar

private lemma aslan433820_tripartite_star_bound
    {Y C D : Finset V} {M_CD E_YC E_YD E_CD : Finset (V × V)}
    (hY : Y.card = 2) (hC : C.card = 3) (hD : D.card = 3)
    (hM_sub : M_CD ⊆ C ×ˢ D)
    (hM_inj1 : ∀ p ∈ M_CD, ∀ q ∈ M_CD, p.1 = q.1 → p = q)
    (hM_inj2 : ∀ p ∈ M_CD, ∀ q ∈ M_CD, p.2 = q.2 → p = q)
    (hYC_sub : E_YC ⊆ Y ×ˢ C) (hYD_sub : E_YD ⊆ Y ×ˢ D) (hCD_sub : E_CD ⊆ C ×ˢ D)
    (hYC_star : ∀ p ∈ E_YC, ∀ q ∈ E_YC, p.1 = q.1 ∨ p.2 = q.2)
    (hYD_star : ∀ p ∈ E_YD, ∀ q ∈ E_YD, p.1 = q.1 ∨ p.2 = q.2)
    (hCD_star : ∀ p ∈ E_CD, ∀ q ∈ E_CD, p.1 = q.1 ∨ p.2 = q.2)
    (hCD_excl : ∀ m ∈ M_CD, ∀ p ∈ E_CD, (p.1 = m.1 ∧ p.2 ≠ m.2) ∨ (p.1 ≠ m.1 ∧ p.2 = m.2))
    (hCD_k2 : 2 ≤ M_CD.card → E_CD = ∅)
    (hdis_Y : Disjoint (E_YC.image Prod.fst) (E_YD.image Prod.fst))
    (hdis_C : Disjoint (E_YC.image Prod.snd) (E_CD.image Prod.fst))
    (hdis_D : Disjoint (E_YD.image Prod.snd) (E_CD.image Prod.snd))
    (hdis_MC : Disjoint (E_YC.image Prod.snd) (M_CD.image Prod.fst))
    (hdis_MD : Disjoint (E_YD.image Prod.snd) (M_CD.image Prod.snd)) :
    E_YC.card + E_YD.card + E_CD.card + 2 * M_CD.card ≤ 6 := by
  let Y1 := E_YC.image Prod.fst
  let Y2 := E_YD.image Prod.fst
  let CY := E_YC.image Prod.snd
  let DY := E_YD.image Prod.snd
  let CC := E_CD.image Prod.fst
  let DC := E_CD.image Prod.snd
  let MC := M_CD.image Prod.fst
  let MD := M_CD.image Prod.snd
  have hY1_sub : Y1 ⊆ Y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy; exact (mem_product.mp (hYC_sub hp)).1
  have hY2_sub : Y2 ⊆ Y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy; exact (mem_product.mp (hYD_sub hp)).1
  have hCY_sub : CY ⊆ C := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc; exact (mem_product.mp (hYC_sub hp)).2
  have hDY_sub : DY ⊆ D := fun d hd => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd; exact (mem_product.mp (hYD_sub hp)).2
  have hCC_sub : CC ⊆ C := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc; exact (mem_product.mp (hCD_sub hp)).1
  have hDC_sub : DC ⊆ D := fun d hd => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd; exact (mem_product.mp (hCD_sub hp)).2
  have hMC_sub : MC ⊆ C := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc; exact (mem_product.mp (hM_sub hp)).1
  have hMD_sub : MD ⊆ D := fun d hd => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd; exact (mem_product.mp (hM_sub hp)).2
  have hMC_card : MC.card = M_CD.card := card_image_of_injOn fun p hp q hq h => hM_inj1 p hp q hq h
  have hMD_card : MD.card = M_CD.card := card_image_of_injOn fun p hp q hq h => hM_inj2 p hp q hq h
  have hk_le3 : M_CD.card ≤ 3 := by
    have := card_le_card hMC_sub; omega
  have hY12 : Y1.card + Y2.card ≤ 2 := by
    have := card_le_card (union_subset hY1_sub hY2_sub)
    rw [card_union_of_disjoint hdis_Y, hY] at this
    exact this
  have hCY_MC : CY.card + M_CD.card ≤ 3 := by
    have := card_le_card (union_subset hCY_sub hMC_sub)
    rw [card_union_of_disjoint hdis_MC, hMC_card, hC] at this
    exact this
  have hDY_MD : DY.card + M_CD.card ≤ 3 := by
    have := card_le_card (union_subset hDY_sub hMD_sub)
    rw [card_union_of_disjoint hdis_MD, hMD_card, hD] at this
    exact this
  have hCY_CC : CY.card + CC.card ≤ 3 := by
    have := card_le_card (union_subset hCY_sub hCC_sub)
    rw [card_union_of_disjoint hdis_C, hC] at this
    exact this
  have hDY_DC : DY.card + DC.card ≤ 3 := by
    have := card_le_card (union_subset hDY_sub hDC_sub)
    rw [card_union_of_disjoint hdis_D, hD] at this
    exact this
  have hYC_le : E_YC.card ≤ Y1.card * CY.card := by
    have hsub : E_YC ⊆ Y1 ×ˢ CY := fun p hp =>
      mem_product.mpr ⟨mem_image.mpr ⟨p, hp, rfl⟩, mem_image.mpr ⟨p, hp, rfl⟩⟩
    exact le_trans (card_le_card hsub) (by rw [card_product])
  have hYD_le : E_YD.card ≤ Y2.card * DY.card := by
    have hsub : E_YD ⊆ Y2 ×ˢ DY := fun p hp =>
      mem_product.mpr ⟨mem_image.mpr ⟨p, hp, rfl⟩, mem_image.mpr ⟨p, hp, rfl⟩⟩
    exact le_trans (card_le_card hsub) (by rw [card_product])
  have hYC_star_le : E_YC.card ≤ max Y1.card CY.card := aslan433820_star_sub_card_le hYC_sub hYC_star
  have hYD_star_le : E_YD.card ≤ max Y2.card DY.card := aslan433820_star_sub_card_le hYD_sub hYD_star
  -- Helper: when E_YC and E_YD are bounded by star sizes and CY, DY bounds
  have hY1_zero : Y1.card = 0 → E_YC.card = 0 := fun h => by rw [h, zero_mul] at hYC_le; omega
  have hY2_zero : Y2.card = 0 → E_YD.card = 0 := fun h => by rw [h, zero_mul] at hYD_le; omega
  have hCY_zero : CY.card = 0 → E_YC.card = 0 := fun h => by rw [h, mul_zero] at hYC_le; omega
  have hDY_zero : DY.card = 0 → E_YD.card = 0 := fun h => by rw [h, mul_zero] at hYD_le; omega
  -- Case split on M_CD.card ∈ {0, 1, 2, 3}
  have hk_cases : M_CD.card = 0 ∨ M_CD.card = 1 ∨ 2 ≤ M_CD.card := by omega
  rcases hk_cases with hk0 | hk1 | hk2
  · -- k = 0
    by_cases hCD_ne : E_CD.Nonempty
    · rcases aslan433820_star_cases hCD_sub hCD_star hCD_ne with ⟨c0, _, hall⟩ | ⟨d0, _, hall⟩
      · have hCC1 : CC.card = 1 := by
          have : CC = {c0} := by
            ext c; simp only [CC, mem_image, mem_singleton]
            exact ⟨fun ⟨p, hp, hpc⟩ => hpc ▸ hall p hp,
              fun hc => by obtain ⟨p, hp⟩ := hCD_ne; exact ⟨p, hp, (hall p hp).trans hc.symm⟩⟩
          rw [this, card_singleton]
        have hDC_eq : DC.card = E_CD.card := by
          refine card_image_of_injOn fun p hp q hq h2 => Prod.ext ((hall p hp).trans (hall q hq).symm) h2
        -- Now CY.card ≤ 2 and DY.card + E_CD.card ≤ 3, E_CD.card ≥ 1
        have hCD_pos : 1 ≤ E_CD.card := card_pos.mpr hCD_ne
        have hY1_cases : Y1.card = 0 ∨ Y1.card = 1 ∨ Y1.card = 2 := by omega
        rcases hY1_cases with hy0 | hy1 | hy2
        · have h1 := hY1_zero hy0
          by_cases hdy0 : DY.card = 0
          · have h2 := hDY_zero hdy0; omega
          · omega
        · by_cases hy2_0 : Y2.card = 0
          · have h2 := hY2_zero hy2_0; rw [hy1, one_mul] at hYC_le; omega
          · have hy2_1 : Y2.card = 1 := by omega
            rw [hy1, one_mul] at hYC_le; rw [hy2_1, one_mul] at hYD_le; omega
        · have hy2_0 : Y2.card = 0 := by omega
          have h2 := hY2_zero hy2_0; omega
      · -- Symmetric: all p ∈ E_CD have p.2 = d0
        have hDC1 : DC.card = 1 := by
          have : DC = {d0} := by
            ext d; simp only [DC, mem_image, mem_singleton]
            exact ⟨fun ⟨p, hp, hpd⟩ => hpd ▸ hall p hp,
              fun hd => by obtain ⟨p, hp⟩ := hCD_ne; exact ⟨p, hp, (hall p hp).trans hd.symm⟩⟩
          rw [this, card_singleton]
        have hCC_eq : CC.card = E_CD.card := by
          refine card_image_of_injOn fun p hp q hq h1 => Prod.ext h1 ((hall p hp).trans (hall q hq).symm)
        have hCD_pos : 1 ≤ E_CD.card := card_pos.mpr hCD_ne
        have hY2_cases : Y2.card = 0 ∨ Y2.card = 1 ∨ Y2.card = 2 := by omega
        rcases hY2_cases with hy0 | hy1 | hy2
        · have h2 := hY2_zero hy0
          by_cases hcy0 : CY.card = 0
          · have h1 := hCY_zero hcy0; omega
          · omega
        · by_cases hy1_0 : Y1.card = 0
          · have h1 := hY1_zero hy1_0; rw [hy1, one_mul] at hYD_le; omega
          · have hy1_1 : Y1.card = 1 := by omega
            rw [hy1, one_mul] at hYD_le; rw [hy1_1, one_mul] at hYC_le; omega
        · have hy1_0 : Y1.card = 0 := by omega
          have h1 := hY1_zero hy1_0; omega
    · rw [not_nonempty_iff_eq_empty.mp hCD_ne, card_empty]
      have hY1_cases : Y1.card = 0 ∨ Y1.card = 1 ∨ Y1.card = 2 := by omega
      rcases hY1_cases with hy0 | hy1 | hy2
      · have h1 := hY1_zero hy0; omega
      · by_cases hy2_0 : Y2.card = 0
        · have h2 := hY2_zero hy2_0; rw [hy1, one_mul] at hYC_le; omega
        · have hy2_1 : Y2.card = 1 := by omega
          rw [hy1, one_mul] at hYC_le; rw [hy2_1, one_mul] at hYD_le; omega
      · have hy2_0 : Y2.card = 0 := by omega
        have h2 := hY2_zero hy2_0; omega
  · -- k = 1
    obtain ⟨m, hm_eq⟩ := card_eq_one.mp hk1
    have hm : m ∈ M_CD := hm_eq.symm ▸ mem_singleton_self m
    have hm1_C : m.1 ∈ C := (mem_product.mp (hM_sub hm)).1
    have hm2_D : m.2 ∈ D := (mem_product.mp (hM_sub hm)).2
    by_cases hCD_ne : E_CD.Nonempty
    · rcases aslan433820_star_cases hCD_sub hCD_star hCD_ne with ⟨c0, _, hall⟩ | ⟨d0, _, hall⟩
      · by_cases hcm : c0 = m.1
        · -- Every p ∈ E_CD has p.1 = m.1 and p.2 ≠ m.2, so DC ⊆ D  {m.2} is disjoint from MD = {m.2} and from DY!
          have hDC_eq : DC.card = E_CD.card :=
            card_image_of_injOn fun p hp q hq h2 => Prod.ext ((hall p hp).trans (hall q hq).symm) h2
          have hDC_dis_MD : Disjoint DC MD := by
            refine disjoint_left.mpr fun d hdDC hdMD => ?_
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hdDC
            obtain ⟨q, hq, hqd⟩ := mem_image.mp hdMD
            have hqm : q = m := by rw [hm_eq, mem_singleton] at hq; exact hq
            subst q
            rcases hCD_excl m hm p hp with ⟨_, hne2⟩ | ⟨hne1, _⟩
            · exact hne2 hqd.symm
            · exact hne1 ((hall p hp).trans hcm)
          have hDY_DC_MD : DY.card + DC.card + 1 ≤ 3 := by
            have h1 := card_le_card (union_subset (union_subset hDY_sub hDC_sub) hMD_sub)
            have hdis1 : Disjoint (DY ∪ DC) MD := disjoint_union_left.mpr ⟨hdis_MD, hDC_dis_MD⟩
            rw [card_union_of_disjoint hdis1, card_union_of_disjoint hdis_D, hMD_card, hk1, hD] at h1
            exact h1
          have hY1_cases : Y1.card = 0 ∨ Y1.card = 1 ∨ Y1.card = 2 := by omega
          rcases hY1_cases with hy0 | hy1 | hy2
          · have h1 := hY1_zero hy0
            by_cases hdy0 : DY.card = 0
            · have h2 := hDY_zero hdy0; omega
            · omega
          · by_cases hy2_0 : Y2.card = 0
            · have h2 := hY2_zero hy2_0; rw [hy1, one_mul] at hYC_le; omega
            · have hy2_1 : Y2.card = 1 := by omega
              rw [hy1, one_mul] at hYC_le; rw [hy2_1, one_mul] at hYD_le; omega
          · have hy2_0 : Y2.card = 0 := by omega
            have h2 := hY2_zero hy2_0; omega
        · -- c0 ≠ m.1 => every p ∈ E_CD has p = (c0, m.2), so E_CD.card = 1 and c0 ∈ CC  MC => CY.card + 1 + 1 ≤ 3!
          have hCD1 : E_CD = {(c0, m.2)} := by
            ext p; simp only [mem_singleton]
            constructor
            · intro hp
              have h1 := hall p hp
              have h2 := ((hCD_excl m hm p hp).resolve_left (fun h => hcm (h1.symm.trans h.1))).2
              exact Prod.ext h1 h2
            · rintro rfl
              obtain ⟨q, hq⟩ := hCD_ne
              have h1 := hall q hq
              have h2 := ((hCD_excl m hm q hq).resolve_left (fun h => hcm (h1.symm.trans h.1))).2
              have hqe : q = (c0, m.2) := Prod.ext h1 h2
              exact hqe ▸ hq
          have hCD_card : E_CD.card = 1 := by rw [hCD1, card_singleton]
          have hCC_dis_MC : Disjoint CC MC := by
            refine disjoint_left.mpr fun c hcCC hcMC => ?_
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hcCC
            obtain ⟨q, hq, hqc⟩ := mem_image.mp hcMC
            have hqm : q = m := by rw [hm_eq, mem_singleton] at hq; exact hq
            subst q
            exact hcm ((hall p hp).symm.trans hqc.symm)
          have hCC1 : CC.card = 1 := by rw [show CC = {c0} by simp [CC, hCD1], card_singleton]
          have hCY_CC_MC : CY.card + 2 ≤ 3 := by
            have h1 := card_le_card (union_subset (union_subset hCY_sub hCC_sub) hMC_sub)
            have hdis1 : Disjoint (CY ∪ CC) MC := disjoint_union_left.mpr ⟨hdis_MC, hCC_dis_MC⟩
            rw [card_union_of_disjoint hdis1, card_union_of_disjoint hdis_C, hMC_card, hk1, hCC1, hC] at h1
            exact h1
          have hY1_cases : Y1.card = 0 ∨ Y1.card = 1 ∨ Y1.card = 2 := by omega
          rcases hY1_cases with hy0 | hy1 | hy2
          · have h1 := hY1_zero hy0; omega
          · by_cases hy2_0 : Y2.card = 0
            · have h2 := hY2_zero hy2_0; rw [hy1, one_mul] at hYC_le; omega
            · have hy2_1 : Y2.card = 1 := by omega
              rw [hy1, one_mul] at hYC_le; rw [hy2_1, one_mul] at hYD_le; omega
          · have hy2_0 : Y2.card = 0 := by omega
            have h2 := hY2_zero hy2_0; omega
      · -- Symmetric: all p ∈ E_CD have p.2 = d0
        by_cases hdm : d0 = m.2
        · have hCC_eq : CC.card = E_CD.card :=
            card_image_of_injOn fun p hp q hq h1 => Prod.ext h1 ((hall p hp).trans (hall q hq).symm)
          have hCC_dis_MC : Disjoint CC MC := by
            refine disjoint_left.mpr fun c hcCC hcMC => ?_
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hcCC
            obtain ⟨q, hq, hqc⟩ := mem_image.mp hcMC
            have hqm : q = m := by rw [hm_eq, mem_singleton] at hq; exact hq
            subst q
            rcases hCD_excl m hm p hp with ⟨_, hne2⟩ | ⟨hne1, _⟩
            · exact hne2 ((hall p hp).trans hdm)
            · exact hne1 hqc.symm
          have hCY_CC_MC : CY.card + CC.card + 1 ≤ 3 := by
            have h1 := card_le_card (union_subset (union_subset hCY_sub hCC_sub) hMC_sub)
            have hdis1 : Disjoint (CY ∪ CC) MC := disjoint_union_left.mpr ⟨hdis_MC, hCC_dis_MC⟩
            rw [card_union_of_disjoint hdis1, card_union_of_disjoint hdis_C, hMC_card, hk1, hC] at h1
            exact h1
          have hY2_cases : Y2.card = 0 ∨ Y2.card = 1 ∨ Y2.card = 2 := by omega
          rcases hY2_cases with hy0 | hy1 | hy2
          · have h2 := hY2_zero hy0
            by_cases hcy0 : CY.card = 0
            · have h1 := hCY_zero hcy0; omega
            · omega
          · by_cases hy1_0 : Y1.card = 0
            · have h1 := hY1_zero hy1_0; rw [hy1, one_mul] at hYD_le; omega
            · have hy1_1 : Y1.card = 1 := by omega
              rw [hy1, one_mul] at hYD_le; rw [hy1_1, one_mul] at hYC_le; omega
          · have hy1_0 : Y1.card = 0 := by omega
            have h1 := hY1_zero hy1_0; omega
        · have hCD1 : E_CD = {(m.1, d0)} := by
            ext p; simp only [mem_singleton]
            constructor
            · intro hp
              have h2 := hall p hp
              have h1 := ((hCD_excl m hm p hp).resolve_right (fun h => hdm (h2.symm.trans h.2))).1
              exact Prod.ext h1 h2
            · rintro rfl
              obtain ⟨q, hq⟩ := hCD_ne
              have h2 := hall q hq
              have h1 := ((hCD_excl m hm q hq).resolve_right (fun h => hdm (h2.symm.trans h.2))).1
              have hqe : q = (m.1, d0) := Prod.ext h1 h2
              exact hqe ▸ hq
          have hCD_card : E_CD.card = 1 := by rw [hCD1, card_singleton]
          have hDC_dis_MD : Disjoint DC MD := by
            refine disjoint_left.mpr fun d hdDC hdMD => ?_
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hdDC
            obtain ⟨q, hq, hqd⟩ := mem_image.mp hdMD
            have hqm : q = m := by rw [hm_eq, mem_singleton] at hq; exact hq
            subst q
            exact hdm ((hall p hp).symm.trans hqd.symm)
          have hDC1 : DC.card = 1 := by rw [show DC = {d0} by simp [DC, hCD1], card_singleton]
          have hDY_DC_MD : DY.card + 2 ≤ 3 := by
            have h1 := card_le_card (union_subset (union_subset hDY_sub hDC_sub) hMD_sub)
            have hdis1 : Disjoint (DY ∪ DC) MD := disjoint_union_left.mpr ⟨hdis_MD, hDC_dis_MD⟩
            rw [card_union_of_disjoint hdis1, card_union_of_disjoint hdis_D, hMD_card, hk1, hDC1, hD] at h1
            exact h1
          have hY2_cases : Y2.card = 0 ∨ Y2.card = 1 ∨ Y2.card = 2 := by omega
          rcases hY2_cases with hy0 | hy1 | hy2
          · have h2 := hY2_zero hy0; omega
          · by_cases hy1_0 : Y1.card = 0
            · have h1 := hY1_zero hy1_0; rw [hy1, one_mul] at hYD_le; omega
            · have hy1_1 : Y1.card = 1 := by omega
              rw [hy1, one_mul] at hYD_le; rw [hy1_1, one_mul] at hYC_le; omega
          · have hy1_0 : Y1.card = 0 := by omega
            have h1 := hY1_zero hy1_0; omega
    · rw [not_nonempty_iff_eq_empty.mp hCD_ne, card_empty]
      have hY1_cases : Y1.card = 0 ∨ Y1.card = 1 ∨ Y1.card = 2 := by omega
      rcases hY1_cases with hy0 | hy1 | hy2
      · have h1 := hY1_zero hy0; omega
      · by_cases hy2_0 : Y2.card = 0
        · have h2 := hY2_zero hy2_0; rw [hy1, one_mul] at hYC_le; omega
        · have hy2_1 : Y2.card = 1 := by omega
          rw [hy1, one_mul] at hYC_le; rw [hy2_1, one_mul] at hYD_le; omega
      · have hy2_0 : Y2.card = 0 := by omega
        have h2 := hY2_zero hy2_0; omega
  · -- k ≥ 2
    rw [hCD_k2 hk2, card_empty]
    have hk23 : M_CD.card = 2 ∨ M_CD.card = 3 := by omega
    rcases hk23 with hk2' | hk3'
    · have hY1_cases : Y1.card = 0 ∨ Y1.card = 1 ∨ Y1.card = 2 := by omega
      rcases hY1_cases with hy0 | hy1 | hy2
      · have h1 := hY1_zero hy0
        have : E_YD.card ≤ 2 * 1 := by
          have : Y2.card ≤ 2 := by omega
          have : DY.card ≤ 1 := by omega
          exact le_trans hYD_le (Nat.mul_le_mul ‹_› ‹_›)
        omega
      · by_cases hy2_0 : Y2.card = 0
        · have h2 := hY2_zero hy2_0; rw [hy1, one_mul] at hYC_le; omega
        · have hy2_1 : Y2.card = 1 := by omega
          rw [hy1, one_mul] at hYC_le; rw [hy2_1, one_mul] at hYD_le; omega
      · have hy2_0 : Y2.card = 0 := by omega
        have h2 := hY2_zero hy2_0
        have : E_YC.card ≤ 2 * 1 := by
          have : CY.card ≤ 1 := by omega
          exact le_trans hYC_le (Nat.mul_le_mul (by omega) ‹_›)
        omega
    · have hcy0 : CY.card = 0 := by omega
      have hdy0 : DY.card = 0 := by omega
      have h1 := hCY_zero hcy0
      have h2 := hDY_zero hdy0
      omega

private lemma aslan433820_arm_bound (R : Rules M) (reg : M.IsRegularOfDegree 4)
    {x : V} (B : Bundle M x)
    {u1 u2 : V} (hNp1 : M.neighborFinset B.p1 = {x, B.a1, u1, u2})
    (hu1x : x ≠ u1) (hu2x : x ≠ u2) (hu1a : B.a1 ≠ u1) (hu2a : B.a1 ≠ u2) (hu12 : u1 ≠ u2) :
    let C1 := (M.neighborFinset u1).erase B.p1
    let D1 := (M.neighborFinset u2).erase B.p1
    (triples M B.p1).card + 4 * (matchSet M C1 D1).card ≤ 16 := by
  intro C1 D1
  have p1u1 : M.Adj B.p1 u1 := (M.mem_neighborFinset _ _).mp (hNp1.symm ▸ by simp)
  have p1u2 : M.Adj B.p1 u2 := (M.mem_neighborFinset _ _).mp (hNp1.symm ▸ by simp)
  let Y1 := ((M.neighborFinset B.a1).erase B.p1).erase B.w
  have hY1_card : Y1.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨(B.p1w R).symm, (M.mem_neighborFinset _ _).mpr B.a1w⟩),
      card_erase_of_mem ((M.mem_neighborFinset _ _).mpr B.p1a1.symm),
      card_neighborFinset_eq_degree, reg B.a1]
  have hC1_card : C1.card = 3 := aslan433820_erase_card3 reg p1u1
  have hD1_card : D1.card = 3 := aslan433820_erase_card3 reg p1u2
  have hdis_YC : Disjoint Y1 C1 := by
    refine disjoint_left.mpr fun v hvY hvC => ?_
    exact apart R.no4 B.p1a1 p1u1 ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hvY).2).2)
      ((M.mem_neighborFinset _ _).mp (mem_erase.mp hvC).2) hu1a (mem_erase.mp (mem_erase.mp hvY).2).1 rfl
  have hdis_YD : Disjoint Y1 D1 := by
    refine disjoint_left.mpr fun v hvY hvD => ?_
    exact apart R.no4 B.p1a1 p1u2 ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hvY).2).2)
      ((M.mem_neighborFinset _ _).mp (mem_erase.mp hvD).2) hu2a (mem_erase.mp (mem_erase.mp hvY).2).1 rfl
  have hdis_CD : Disjoint C1 D1 := by
    refine disjoint_left.mpr fun v hvC hvD => ?_
    exact apart R.no4 p1u1 p1u2 ((M.mem_neighborFinset _ _).mp (mem_erase.mp hvC).2)
      ((M.mem_neighborFinset _ _).mp (mem_erase.mp hvD).2) hu12 (mem_erase.mp hvC).1 rfl
  -- Helper: a2 (resp. a3) is not adjacent to any c ∈ C1 ∪ D1
  have ha2_not_adj_cd : ∀ (u c : V), M.Adj B.p1 u → u ≠ x → u ≠ B.a1 →
      M.Adj u c → c ≠ B.p1 → ¬ M.Adj B.a2 c := by
    intro u c p1u hux hua uc hcp1 a2c
    -- 8-cycle: a2 - c - u - p1 - x - p3 - a3 - w - a2
    have hcu : c ≠ B.p1 := hcp1
    have ha2u' : B.a2 ≠ u := fun e => R.tri x B.p1 B.p2 B.xp1 (by
      -- if a2 = u then p1 ~ a2, so x - p1 - a2 - p2 - x is C4!
      exfalso; exact R.no4 (shortSquare B.xp1 (e ▸ p1u) B.p2a2.symm B.xp2.symm (B.a2x R).symm B.p1p2)) B.xp2.symm
    have hcw : c ≠ B.w := fun e => apart R.no4 p1u B.p1a1 uc B.a1w hua hcp1 e
    exact aslan433820_eight R a2c uc.symm p1u.symm B.xp1.symm B.xp3 B.p3a3 B.a3w B.a2w.symm
      ha2u' hcp1 hux B.p1p3 (B.a3x R).symm (B.p3w R) B.a2a3.symm hcw.symm
  have ha3_not_adj_cd : ∀ (u c : V), M.Adj B.p1 u → u ≠ x → u ≠ B.a1 →
      M.Adj u c → c ≠ B.p1 → ¬ M.Adj B.a3 c := by
    intro u c p1u hux hua uc hcp1 a3c
    have ha3u : B.a3 ≠ u := fun e => R.no4 (shortSquare B.xp1 (e ▸ p1u) B.p3a3.symm B.xp3.symm (B.a3x R).symm B.p1p3)
    have hcw : c ≠ B.w := fun e => apart R.no4 p1u B.p1a1 uc B.a1w hua hcp1 e
    exact aslan433820_eight R a3c uc.symm p1u.symm B.xp1.symm B.xp2 B.p2a2 B.a2w B.a3w.symm
      ha3u hcp1 hux B.p1p2 (B.a2x R).symm (B.p2w R) B.a2a3 hcw.symm
  let F4 : Finset (V × V × V) :=
    {(B.p2, B.w, B.a2), (B.w, B.p2, B.a2), (B.p3, B.w, B.a3), (B.w, B.p3, B.a3)}
  have hF4_card : F4.card ≤ 4 := by
    have h1 := card_insert_le (B.p2, B.w, B.a2) {(B.w, B.p2, B.a2), (B.p3, B.w, B.a3), (B.w, B.p3, B.a3)}
    have h2 := card_insert_le (B.w, B.p2, B.a2) {(B.p3, B.w, B.a3), (B.w, B.p3, B.a3)}
    have h3 := card_insert_le (B.p3, B.w, B.a3) {(B.w, B.p3, B.a3)}
    have h4 : ({(B.w, B.p3, B.a3)} : Finset _).card = 1 := card_singleton _
    dsimp only [F4]
    omega
  -- Classify every triple at p1: either in F4 or both coords in Y1 ∪ C1 ∪ D1
  have hclass : ∀ v1 v2 z, (v1, v2, z) ∈ triples M B.p1 →
      (v1, v2, z) ∈ F4 ∨ (v1 ∈ Y1 ∪ C1 ∪ D1 ∧ v2 ∈ Y1 ∪ C1 ∪ D1) := by
    intro v1 v2 z ht
    obtain ⟨_, hne, hv1p1, hv2p1, np1z, ⟨q1, p1q1, q1v1⟩, ⟨q2, p1q2, q2v2⟩, v1z, v2z⟩ := mem_filter.mp ht
    have hq12 : q1 ≠ q2 := by
      rintro rfl
      exact R.no4 (shortSquare q1v1 v1z v2z.symm q2v2.symm (fun e => np1z (e ▸ p1q1)) hne)
    -- Helper: if (v1', v2') has v1' ∈ {r, p2, p3, w}, then either (v1', v2', z) ∈ F4 or False!
    have hbad : ∀ (v1' v2' q1' q2' : V), v1' ≠ v2' → v1' ≠ B.p1 → v2' ≠ B.p1 →
        M.Adj B.p1 q1' → M.Adj q1' v1' → M.Adj B.p1 q2' → M.Adj q2' v2' →
        M.Adj v1' z → M.Adj v2' z → q1' ≠ q2' →
        (v1' = B.r ∨ v1' = B.p2 ∨ v1' = B.p3 ∨ v1' = B.w) →
        (v1', v2', z) ∈ F4 ∨ (v2', v1', z) ∈ F4 := by
      intro v1' v2' q1' q2' hne' hv1p hv2p p1q1' q1v1' p1q2' q2v2' v1z' v2z' hq12' hv1
      have hq2_m : q2' ∈ M.neighborFinset B.p1 := (M.mem_neighborFinset _ _).mpr p1q2'
      rw [hNp1] at hq2_m; simp only [mem_insert, mem_singleton] at hq2_m
      have hq1_m : q1' ∈ M.neighborFinset B.p1 := (M.mem_neighborFinset _ _).mpr p1q1'
      rw [hNp1] at hq1_m; simp only [mem_insert, mem_singleton] at hq1_m
      -- Rule out each of r, p2, p3, w against non-F4 partners
      rcases hv1 with rfl | rfl | rfl | rfl
      · -- v1' = r, so q1' = x
        have hq1x : q1' = x := uniqueCommon R.no4 B.rp1.symm p1q1' q1v1'.symm B.xp1.symm B.xr.symm
        subst q1'
        rcases hq2_m with hq2_eq | hq2_eq | hq2_eq | hq2_eq
        · subst q2'; exact (hq12' rfl).elim
        · subst q2'
          -- q2' = a1: v2' = w (C3) or v2' ∈ Y1 (C8 a1 - v2' - z - r - x - p3 - a3 - w - a1)
          by_cases hv2w : v2' = B.w
          · subst hv2w; exact (R.tri B.r B.w z B.rw_ v2z' v1z'.symm).elim
          · have hza1 : z ≠ B.a1 := fun e => np1z (e ▸ B.p1a1)
            have hzx : z ≠ x := fun e => np1z (e ▸ B.xp1.symm)
            have hzw : z ≠ B.w := fun e => R.tri B.a1 v2' B.w q2v2' (e ▸ v2z') B.a1w.symm
            -- 8-cycle: a1 - v2' - z - r - x - p3 - a3 - w - a1
            exact (aslan433820_eight R q2v2' v2z' v1z'.symm B.xr.symm B.xp3 B.p3a3 B.a3w B.a1w.symm
              hza1.symm hne'.symm hzx B.rp3 (B.a3x R).symm (B.p3w R) B.a1a3.symm (Ne.symm hv2w)).elim
        · subst q2'
          -- q2' = u1: 7-cycle a1 - w - r - z - v2' - u1 - p1 - a1
          -- wait: if v2' = a2 then u1 ~ a2, so x - p1 - u1 - a2 - p2 - x? No, a2 ~ u1 ~ p1 ~ x ~ p2 ~ a2 (5-cycle) -> wait, let's check directly:
          -- if v2' = a2, then u1 ~ a2, so 7-cycle a3 - p3 - x - p1 - u1 - a2 - w - a3!!
          have hzw''' : z ≠ B.w := by
            rintro rfl
            have hm : v2' ∈ M.neighborFinset B.w := (M.mem_neighborFinset _ _).mpr v2z'.symm
            rw [B.Nw] at hm; simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact hne' rfl
            · exact R.tri B.p1 u1 B.a1 p1u1 q2v2' B.p1a1.symm
            · exact seven R B.p3a3.symm B.xp3.symm B.xp1 p1u1 q2v2' B.a2w B.a3w.symm
                (B.a3x R) B.p1p3.symm hu1x (B.p1a2 R) (fun e => R.no4 (shortSquare B.xp1 (e ▸ p1u1) B.rw_.symm B.xr.symm B.wx.symm B.rp1.symm)) B.a2a3 (B.p3w R).symm
            · exact seven R B.p2a2.symm B.xp2.symm B.xp1 p1u1 q2v2' B.a3w B.a2w.symm
                (B.a2x R) B.p1p2.symm hu1x (B.p1a3 R) (fun e => R.no4 (shortSquare B.xp1 (e ▸ p1u1) B.rw_.symm B.xr.symm B.wx.symm B.rp1.symm)) B.a2a3.symm (B.p2w R).symm
          have hzu1 : z ≠ u1 := fun e => np1z (e ▸ p1u1)
          have hza1 : z ≠ B.a1 := fun e => np1z (e ▸ B.p1a1)
          exact (seven R B.a1w B.rw_.symm v1z' v2z'.symm q2v2'.symm p1u1.symm B.p1a1
            B.ra1.symm hzw'''.symm hne' hzu1 hv2p hu1a.symm (B.p1w R)).elim
        · subst q2'
          -- q2' = u2: identical 7-cycle with u2!
          have hzw''' : z ≠ B.w := by
            rintro rfl
            have hm : v2' ∈ M.neighborFinset B.w := (M.mem_neighborFinset _ _).mpr v2z'.symm
            rw [B.Nw] at hm; simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact hne' rfl
            · exact R.tri B.p1 u2 B.a1 p1u2 q2v2' B.p1a1.symm
            · exact seven R B.p3a3.symm B.xp3.symm B.xp1 p1u2 q2v2' B.a2w B.a3w.symm
                (B.a3x R) B.p1p3.symm hu2x (B.p1a2 R) (fun e => R.no4 (shortSquare B.xp1 (e ▸ p1u2) B.rw_.symm B.xr.symm B.wx.symm B.rp1.symm)) B.a2a3 (B.p3w R).symm
            · exact seven R B.p2a2.symm B.xp2.symm B.xp1 p1u2 q2v2' B.a3w B.a2w.symm
                (B.a2x R) B.p1p2.symm hu2x (B.p1a3 R) (fun e => R.no4 (shortSquare B.xp1 (e ▸ p1u2) B.rw_.symm B.xr.symm B.wx.symm B.rp1.symm)) B.a2a3.symm (B.p2w R).symm
          have hzu2 : z ≠ u2 := fun e => np1z (e ▸ p1u2)
          exact (seven R B.a1w B.rw_.symm v1z' v2z'.symm q2v2'.symm p1u2.symm B.p1a1
            B.ra1.symm hzw'''.symm hne' hzu2 hv2p hu2a.symm (B.p1w R)).elim
      · -- v1' = p2, so q1' = x
        have hq1x : q1' = x := uniqueCommon R.no4 B.p1p2 p1q1' q1v1'.symm B.xp1.symm B.xp2.symm
        subst q1'
        rcases hq2_m with hq2_eq | hq2_eq | hq2_eq | hq2_eq
        · subst q2'; exact (hq12' rfl).elim
        · subst q2'
          -- q2' = a1: v2' = w (gives (p2, w, a2) ∈ F4) or v2' ∈ Y1 (C8 a1 - v2' - z - p2 - x - p3 - a3 - w - a1)
          by_cases hv2w : v2' = B.w
          · subst hv2w
            have hza2 : z = B.a2 := uniqueCommon R.no4 (B.p2w R) v1z' v2z' B.p2a2 B.a2w.symm
            subst hza2; left; simp [F4]
          · have hza1 : z ≠ B.a1 := fun e => np1z (e ▸ B.p1a1)
            have hzx : z ≠ x := fun e => np1z (e ▸ B.xp1.symm)
            exact (aslan433820_eight R q2v2' v2z' v1z'.symm B.xp2.symm B.xp3 B.p3a3 B.a3w B.a1w.symm
              hza1.symm hne'.symm hzx B.p2p3 (B.a3x R).symm (B.p3w R) B.a1a3.symm (Ne.symm hv2w)).elim
        · subst q2'
          -- q2' = u1: 8-cycle a1 - w - a2 - p2 - z - v2' - u1 - p1 - a1
          have hza2 : z ≠ B.a2 := fun e => ha2_not_adj_cd u1 v2' p1u1 hu1x.symm hu1a.symm q2v2' hv2p (e ▸ v2z'.symm)
          have hzu1 : z ≠ u1 := fun e => np1z (e ▸ p1u1)
          exact (aslan433820_eight R B.a1w B.a2w.symm B.p2a2.symm v1z' v2z'.symm q2v2'.symm p1u1.symm B.p1a1
            B.a1a2 (B.p2w R).symm hza2.symm hne' hzu1 hv2p hu1a.symm (B.p1w R)).elim
        · subst q2'
          -- q2' = u2: identical 8-cycle with u2!
          have hza2 : z ≠ B.a2 := fun e => ha2_not_adj_cd u2 v2' p1u2 hu2x.symm hu2a.symm q2v2' hv2p (e ▸ v2z'.symm)
          have hzu2 : z ≠ u2 := fun e => np1z (e ▸ p1u2)
          exact (aslan433820_eight R B.a1w B.a2w.symm B.p2a2.symm v1z' v2z'.symm q2v2'.symm p1u2.symm B.p1a1
            B.a1a2 (B.p2w R).symm hza2.symm hne' hzu2 hv2p hu2a.symm (B.p1w R)).elim
      · -- v1' = p3, so q1' = x (mirror of p2)
        have hq1x : q1' = x := uniqueCommon R.no4 B.p1p3 p1q1' q1v1'.symm B.xp1.symm B.xp3.symm
        subst q1'
        rcases hq2_m with hq2_eq | hq2_eq | hq2_eq | hq2_eq
        · subst q2'; exact (hq12' rfl).elim
        · subst q2'
          by_cases hv2w : v2' = B.w
          · subst hv2w
            have hza3 : z = B.a3 := uniqueCommon R.no4 (B.p3w R) v1z' v2z' B.p3a3 B.a3w.symm
            subst hza3; left; simp [F4]
          · have hza1 : z ≠ B.a1 := fun e => np1z (e ▸ B.p1a1)
            have hzx : z ≠ x := fun e => np1z (e ▸ B.xp1.symm)
            exact (aslan433820_eight R q2v2' v2z' v1z'.symm B.xp3.symm B.xp2 B.p2a2 B.a2w B.a1w.symm
              hza1.symm hne'.symm hzx B.p2p3.symm (B.a2x R).symm (B.p2w R) B.a1a2.symm (Ne.symm hv2w)).elim
        · subst q2'
          have hza3 : z ≠ B.a3 := fun e => ha3_not_adj_cd u1 v2' p1u1 hu1x.symm hu1a.symm q2v2' hv2p (e ▸ v2z'.symm)
          have hzu1 : z ≠ u1 := fun e => np1z (e ▸ p1u1)
          exact (aslan433820_eight R B.a1w B.a3w.symm B.p3a3.symm v1z' v2z'.symm q2v2'.symm p1u1.symm B.p1a1
            B.a1a3 (B.p3w R).symm hza3.symm hne' hzu1 hv2p hu1a.symm (B.p1w R)).elim
        · subst q2'
          have hza3 : z ≠ B.a3 := fun e => ha3_not_adj_cd u2 v2' p1u2 hu2x.symm hu2a.symm q2v2' hv2p (e ▸ v2z'.symm)
          have hzu2 : z ≠ u2 := fun e => np1z (e ▸ p1u2)
          exact (aslan433820_eight R B.a1w B.a3w.symm B.p3a3.symm v1z' v2z'.symm q2v2'.symm p1u2.symm B.p1a1
            B.a1a3 (B.p3w R).symm hza3.symm hne' hzu2 hv2p hu2a.symm (B.p1w R)).elim
      · -- v1' = w, so q1' = a1
        have hq1a : q1' = B.a1 := uniqueCommon R.no4 (B.p1w R) p1q1' q1v1'.symm B.p1a1 B.a1w.symm
        subst q1'
        rcases hq2_m with hq2_eq | hq2_eq | hq2_eq | hq2_eq
        · subst q2'
          -- q2' = x: v2' ∈ {r, p2, p3}
          have hv2_m : v2' ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr q2v2'
          rw [B.Nx] at hv2_m; simp only [mem_insert, mem_singleton] at hv2_m
          rcases hv2_m with rfl | rfl | rfl | rfl
          · exact (R.tri B.r B.w z B.rw_ v1z' v2z'.symm).elim
          · exact (hv2p rfl).elim
          · have hza2 : z = B.a2 := uniqueCommon R.no4 (B.p2w R) v2z' v1z' B.p2a2 B.a2w.symm
            subst hza2; left; simp [F4]
          · have hza3 : z = B.a3 := uniqueCommon R.no4 (B.p3w R) v2z' v1z' B.p3a3 B.a3w.symm
            subst hza3; left; simp [F4]
        · subst q2'; exact (hq12' rfl).elim
        · subst q2'
          -- q2' = u1: 8-cycle a2 - p2 - x - p1 - u1 - v2' - z - w - a2
          have hza2 : z ≠ B.a2 := fun e => ha2_not_adj_cd u1 v2' p1u1 hu1x.symm hu1a.symm q2v2' hv2p (e ▸ v2z'.symm)
          have hzu1 : z ≠ u1 := fun e => np1z (e ▸ p1u1)
          exact (aslan433820_eight R B.p2a2.symm B.xp2.symm B.xp1 p1u1 q2v2' v2z' v1z'.symm B.a2w.symm
            (B.a2x R) B.p1p2.symm hu1x hv2p.symm hzu1.symm hne'.symm hza2 (B.p2w R).symm).elim
        · subst q2'
          -- q2' = u2: identical 8-cycle with u2!
          have hza2 : z ≠ B.a2 := fun e => ha2_not_adj_cd u2 v2' p1u2 hu2x.symm hu2a.symm q2v2' hv2p (e ▸ v2z'.symm)
          have hzu2 : z ≠ u2 := fun e => np1z (e ▸ p1u2)
          exact (aslan433820_eight R B.p2a2.symm B.xp2.symm B.xp1 p1u2 q2v2' v2z' v1z'.symm B.a2w.symm
            (B.a2x R) B.p1p2.symm hu2x hv2p.symm hzu2.symm hne'.symm hza2 (B.p2w R).symm).elim
    have hmem_of : ∀ (v q : V), v ≠ B.p1 → M.Adj B.p1 q → M.Adj q v →
        (v = B.r ∨ v = B.p2 ∨ v = B.p3 ∨ v = B.w) ∨ v ∈ Y1 ∪ C1 ∪ D1 := by
      intro v q hvp p1q qv
      have hqm : q ∈ M.neighborFinset B.p1 := (M.mem_neighborFinset _ _).mpr p1q
      rw [hNp1] at hqm; simp only [mem_insert, mem_singleton] at hqm
      rcases hqm with hq | hq | hq | hq
      · subst q; have hvm : v ∈ M.neighborFinset x := (M.mem_neighborFinset _ _).mpr qv
        rw [B.Nx] at hvm; simp only [mem_insert, mem_singleton] at hvm
        rcases hvm with rfl | rfl | rfl | rfl
        · exact .inl (.inl rfl)
        · exact (hvp rfl).elim
        · exact .inl (.inr (.inl rfl))
        · exact .inl (.inr (.inr (.inl rfl)))
      · subst q; by_cases hvw : v = B.w
        · exact .inl (.inr (.inr (.inr hvw)))
        · exact .inr (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hvw, mem_erase.mpr ⟨hvp, (M.mem_neighborFinset _ _).mpr qv⟩⟩)))
      · subst q; exact .inr (mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hvp, (M.mem_neighborFinset _ _).mpr qv⟩)))
      · subst q; exact .inr (mem_union_right _ (mem_erase.mpr ⟨hvp, (M.mem_neighborFinset _ _).mpr qv⟩))
    rcases hmem_of v1 q1 hv1p1 p1q1 q1v1 with h1 | h1
    · rcases hbad v1 v2 q1 q2 hne hv1p1 hv2p1 p1q1 q1v1 p1q2 q2v2 v1z v2z hq12 h1 with h | h
      · exact .inl h
      · left; simp only [F4, mem_insert, mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> simp [h]
    · rcases hmem_of v2 q2 hv2p1 p1q2 q2v2 with h2 | h2
      · rcases hbad v2 v1 q2 q1 hne.symm hv2p1 hv1p1 p1q2 q2v2 p1q1 q1v1 v2z v1z hq12.symm h2 with h | h
        · left; simp only [F4, mem_insert, mem_singleton] at h ⊢; rcases h with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> simp [h]
        · exact .inl h
      · exact .inr ⟨h1, h2⟩
  -- Split triples M B.p1 into F4 and T' on Y1 ∪ C1 ∪ D1
  let T' := (triples M B.p1).filter fun t => t.1 ∈ Y1 ∪ C1 ∪ D1 ∧ t.2.1 ∈ Y1 ∪ C1 ∪ D1
  have hsplit : (triples M B.p1).card ≤ 4 + T'.card := by
    have hsub : triples M B.p1 ⊆ F4 ∪ T' := by
      rintro ⟨v1, v2, z⟩ ht
      rcases hclass v1 v2 z ht with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, h⟩)
    have := le_trans (card_le_card hsub) (card_union_le F4 T')
    omega
  -- Now split on whether some z hits all three of Y1, C1, D1
  by_cases h3 : ∃ z y c d, y ∈ Y1 ∧ c ∈ C1 ∧ d ∈ D1 ∧ ¬ M.Adj B.p1 z ∧ M.Adj y z ∧ M.Adj c z ∧ M.Adj d z
  · -- Case 1: heavy z at p1 => matchSet M C1 D1 = ∅ and T'.card ≤ 6
    obtain ⟨z0, y0, c0, d0, hy0, hc0, hd0, np1z0, y0z0, c0z0, d0z0⟩ := h3
    have a1y0 : M.Adj B.a1 y0 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hy0).2).2
    have y0p1 : y0 ≠ B.p1 := (mem_erase.mp (mem_erase.mp hy0).2).1
    have u1c0 : M.Adj u1 c0 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc0).2
    have c0p1 : c0 ≠ B.p1 := (mem_erase.mp hc0).1
    have u2d0 : M.Adj u2 d0 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hd0).2
    have d0p1 : d0 ≠ B.p1 := (mem_erase.mp hd0).1
    have z0a1 : z0 ≠ B.a1 := fun e => np1z0 (e ▸ B.p1a1)
    have z0u1 : z0 ≠ u1 := fun e => np1z0 (e ▸ p1u1)
    have z0u2 : z0 ≠ u2 := fun e => np1z0 (e ▸ p1u2)
    have y0c0 : y0 ≠ c0 := fun e => disjoint_left.mp hdis_YC hy0 (e ▸ hc0)
    have y0d0 : y0 ≠ d0 := fun e => disjoint_left.mp hdis_YD hy0 (e ▸ hd0)
    have c0d0 : c0 ≠ d0 := fun e => disjoint_left.mp hdis_CD hc0 (e ▸ hd0)
    -- 1a. matchSet M C1 D1 = ∅
    have hm_empty : matchSet M C1 D1 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨c', d'⟩ hm
      obtain ⟨hprod, c'd'⟩ := mem_filter.mp hm
      have hc' : c' ∈ C1 := (mem_product.mp hprod).1
      have hd' : d' ∈ D1 := (mem_product.mp hprod).2
      have u1c' : M.Adj u1 c' := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc').2
      have c'p1 : c' ≠ B.p1 := (mem_erase.mp hc').1
      have u2d' : M.Adj u2 d' := (M.mem_neighborFinset _ _).mp (mem_erase.mp hd').2
      have d'p1 : d' ≠ B.p1 := (mem_erase.mp hd').1
      by_cases hcc : c' = c0
      · subst c'
        by_cases hdd : d' = d0
        · subst d'; exact R.tri c0 d0 z0 c'd' d0z0 c0z0.symm
        · -- 7-cycle: a1 - y0 - z0 - c0 - d' - u2 - p1 - a1
          exact seven R a1y0 y0z0 c0z0.symm c'd' u2d'.symm p1u2.symm B.p1a1
            z0a1.symm y0c0 (fun e => R.tri u2 d0 z0 u2d0 d0z0 (e ▸ u2d'.symm))
            (fun e => R.tri B.p1 u1 u2 p1u1 (e ▸ u1c0) p1u2.symm) d'p1 hu2a.symm y0p1.symm
      · by_cases hdd : d' = d0
        · subst d'
          -- 7-cycle: a1 - y0 - z0 - d0 - c' - u1 - p1 - a1
          have hc'z0 : c' ≠ z0 := fun e => R.tri u1 c0 z0 u1c0 c0z0 (e ▸ u1c'.symm)
          have hd0u1 : d0 ≠ u1 := fun e => R.tri B.p1 u1 u2 p1u1 (e ▸ u2d0.symm) p1u2.symm
          exact seven R a1y0 y0z0 d0z0.symm c'd'.symm u1c'.symm p1u1.symm B.p1a1
            z0a1.symm y0d0 hc'z0.symm hd0u1 c'p1 hu1a.symm y0p1.symm
        · -- 7-cycle: c0 - z0 - d0 - u2 - d' - c' - u1 - c0
          have hc'd0 : c' ≠ d0 := fun e => disjoint_left.mp hdis_CD hc' (e ▸ hd0)
          have hd'u1 : d' ≠ u1 := fun e => R.tri B.p1 u1 u2 p1u1 (e ▸ u2d'.symm) p1u2.symm
          have hc'u2 : c' ≠ u2 := fun e => R.tri B.p1 u1 u2 p1u1 (e ▸ u1c') p1u2.symm
          exact seven R c0z0 d0z0.symm u2d0.symm u2d' c'd'.symm u1c'.symm u1c0
            c0d0 z0u2 (Ne.symm hdd) hc'u2.symm hd'u1 hcc z0u1.symm
    -- 1b. Every (v1, v2, z2) ∈ T' has z2 = z0
    have hz_eq : ∀ v1 v2 z2, (v1, v2, z2) ∈ T' → z2 = z0 := by
      intro v1 v2 z2 ht'
      by_contra hzz
      obtain ⟨ht, hv1, hv2⟩ := mem_filter.mp ht'
      obtain ⟨_, hne, hv1p1, hv2p1, np1z2, _, _, v1z2, v2z2⟩ := mem_filter.mp ht
      have z2a1 : z2 ≠ B.a1 := fun e => np1z2 (e ▸ B.p1a1)
      have z2u1 : z2 ≠ u1 := fun e => np1z2 (e ▸ p1u1)
      have z2u2 : z2 ≠ u2 := fun e => np1z2 (e ▸ p1u2)
      -- Helper for (y', c') ∈ Y1 × C1 with z2 ≠ z0:
      have hYC : ∀ y' c', y' ∈ Y1 → c' ∈ C1 → M.Adj y' z2 → M.Adj c' z2 → False := by
        intro y' c' hy' hc' y'z2 c'z2
        have a1y' : M.Adj B.a1 y' := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hy').2).2
        have y'p1 : y' ≠ B.p1 := (mem_erase.mp (mem_erase.mp hy').2).1
        have u1c' : M.Adj u1 c' := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc').2
        have c'p1 : c' ≠ B.p1 := (mem_erase.mp hc').1
        have y'c' : y' ≠ c' := fun e => disjoint_left.mp hdis_YC hy' (e ▸ hc')
        by_cases hyy : y' = y0
        · subst hyy
          have hcc : c' ≠ c0 := fun e => hzz (uniqueCommon R.no4 y0c0 y'z2 (e ▸ c'z2) y0z0 c0z0)
          -- 8-cycle: c' - z2 - y0 - z0 - d0 - u2 - p1 - u1 - c'
          exact aslan433820_eight R c'z2 y'z2.symm y0z0 d0z0.symm u2d0.symm p1u2.symm p1u1 u1c'
            y'c'.symm hzz y0d0 z0u2 d0p1 hu12.symm c'p1.symm z2u1.symm
        · by_cases hcc : c' = c0
          · subst hcc
            -- 8-cycle: y' - z2 - c0 - z0 - d0 - u2 - p1 - a1 - y'
            exact aslan433820_eight R y'z2 c'z2.symm c0z0 d0z0.symm u2d0.symm p1u2.symm B.p1a1 a1y'
              y'c' hzz c0d0 z0u2 d0p1 hu2a.symm y'p1.symm z2a1.symm
          · -- 8-cycle: a1 - y0 - z0 - c0 - u1 - c' - z2 - y' - a1
            exact aslan433820_eight R a1y0 y0z0 c0z0.symm u1c0.symm u1c' c'z2 y'z2.symm a1y'.symm
              z0a1.symm y0c0 z0u1 (Ne.symm hcc) z2u1.symm y'c'.symm z2a1 hyy
      -- Helper for (y', d') ∈ Y1 × D1 with z2 ≠ z0:
      have hYD : ∀ y' d', y' ∈ Y1 → d' ∈ D1 → M.Adj y' z2 → M.Adj d' z2 → False := by
        intro y' d' hy' hd' y'z2 d'z2
        have a1y' : M.Adj B.a1 y' := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hy').2).2
        have y'p1 : y' ≠ B.p1 := (mem_erase.mp (mem_erase.mp hy').2).1
        have u2d' : M.Adj u2 d' := (M.mem_neighborFinset _ _).mp (mem_erase.mp hd').2
        have d'p1 : d' ≠ B.p1 := (mem_erase.mp hd').1
        have y'd' : y' ≠ d' := fun e => disjoint_left.mp hdis_YD hy' (e ▸ hd')
        by_cases hyy : y' = y0
        · subst hyy
          -- 8-cycle: d' - z2 - y0 - z0 - c0 - u1 - p1 - u2 - d'
          exact aslan433820_eight R d'z2 y'z2.symm y0z0 c0z0.symm u1c0.symm p1u1.symm p1u2 u2d'
            y'd'.symm hzz y0c0 z0u1 c0p1 hu12 d'p1.symm z2u2.symm
        · by_cases hdd : d' = d0
          · subst hdd
            -- 8-cycle: y' - z2 - d0 - z0 - c0 - u1 - p1 - a1 - y'
            exact aslan433820_eight R y'z2 d'z2.symm d0z0 c0z0.symm u1c0.symm p1u1.symm B.p1a1 a1y'
              y'd' hzz c0d0.symm z0u1 c0p1 hu1a.symm y'p1.symm z2a1.symm
          · -- 8-cycle: a1 - y0 - z0 - d0 - u2 - d' - z2 - y' - a1
            exact aslan433820_eight R a1y0 y0z0 d0z0.symm u2d0.symm u2d' d'z2 y'z2.symm a1y'.symm
              z0a1.symm y0d0 z0u2 (Ne.symm hdd) z2u2.symm y'd'.symm z2a1 hyy
      -- Helper for (c', d') ∈ C1 × D1 with z2 ≠ z0:
      have hCD : ∀ c' d', c' ∈ C1 → d' ∈ D1 → M.Adj c' z2 → M.Adj d' z2 → False := by
        intro c' d' hc' hd' c'z2 d'z2
        have u1c' : M.Adj u1 c' := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc').2
        have c'p1 : c' ≠ B.p1 := (mem_erase.mp hc').1
        have u2d' : M.Adj u2 d' := (M.mem_neighborFinset _ _).mp (mem_erase.mp hd').2
        have d'p1 : d' ≠ B.p1 := (mem_erase.mp hd').1
        have c'd' : c' ≠ d' := fun e => disjoint_left.mp hdis_CD hc' (e ▸ hd')
        by_cases hcc : c' = c0
        · subst hcc
          -- 8-cycle: d' - z2 - c0 - z0 - y0 - a1 - p1 - u2 - d'
          exact aslan433820_eight R d'z2 c'z2.symm c0z0 y0z0.symm a1y0.symm B.p1a1.symm p1u2 u2d'
            c'd'.symm hzz y0c0.symm z0a1 y0p1 hu2a d'p1.symm z2u2.symm
        · by_cases hdd : d' = d0
          · subst hdd
            -- 8-cycle: c' - z2 - d0 - z0 - y0 - a1 - p1 - u1 - c'
            exact aslan433820_eight R c'z2 d'z2.symm d0z0 y0z0.symm a1y0.symm B.p1a1.symm p1u1 u1c'
              c'd' hzz y0d0.symm z0a1 y0p1 hu1a c'p1.symm z2u1.symm
          · -- 8-cycle: c0 - z0 - d0 - u2 - d' - z2 - c' - u1 - c0
            exact aslan433820_eight R c0z0 d0z0.symm u2d0.symm u2d' d'z2 c'z2.symm u1c'.symm u1c0
              c0d0 z0u2 (Ne.symm hdd) z2u2.symm c'd'.symm z2u1 hcc z0u1.symm
      -- Dispatch on which of Y1, C1, D1 contain v1 and v2
      rcases mem_union.mp hv1 with hv1' | hv1D <;> rcases mem_union.mp hv2 with hv2' | hv2D
      · rcases mem_union.mp hv1' with hv1Y | hv1C <;> rcases mem_union.mp hv2' with hv2Y | hv2C
        · exact R.no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hv1Y).2).2) v1z2 v2z2.symm
            ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hv2Y).2).2).symm z2a1.symm hne)
        · exact hYC v1 v2 hv1Y hv2C v1z2 v2z2
        · exact hYC v2 v1 hv2Y hv1C v2z2 v1z2
        · exact R.no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp hv1C).2) v1z2 v2z2.symm
            ((M.mem_neighborFinset _ _).mp (mem_erase.mp hv2C).2).symm z2u1.symm hne)
      · rcases mem_union.mp hv1' with hv1Y | hv1C
        · exact hYD v1 v2 hv1Y hv2D v1z2 v2z2
        · exact hCD v1 v2 hv1C hv2D v1z2 v2z2
      · rcases mem_union.mp hv2' with hv2Y | hv2C
        · exact hYD v2 v1 hv2Y hv1D v2z2 v1z2
        · exact hCD v2 v1 hv2C hv1D v2z2 v1z2
      · exact R.no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp hv1D).2) v1z2 v2z2.symm
          ((M.mem_neighborFinset _ _).mp (mem_erase.mp hv2D).2).symm z2u2.symm hne)
    -- 1c. Every (v1, v2, z2) ∈ T' has v1, v2 ∈ {y0, c0, d0} and z2 = z0 => T'.card ≤ 6
    have hT'_sub : T' ⊆ ({y0, c0, d0} : Finset V).offDiag.image fun p => (p.1, p.2, z0) := by
      rintro ⟨v1, v2, z2⟩ ht'
      have hz2 := hz_eq v1 v2 z2 ht'
      subst z2
      obtain ⟨ht, hv1, hv2⟩ := mem_filter.mp ht'
      obtain ⟨_, hne, _, _, _, _, _, v1z0, v2z0⟩ := mem_filter.mp ht
      have hin : ∀ v, v ∈ Y1 ∪ C1 ∪ D1 → M.Adj v z0 → v ∈ ({y0, c0, d0} : Finset V) := by
        intro v hv vz0
        rcases mem_union.mp hv with hv' | hvD
        · rcases mem_union.mp hv' with hvY | hvC
          · have : v = y0 := uniqueCommon R.no4 z0a1.symm ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hvY).2).2) vz0.symm a1y0 y0z0.symm
            subst this; simp
          · have : v = c0 := uniqueCommon R.no4 z0u1.symm ((M.mem_neighborFinset _ _).mp (mem_erase.mp hvC).2) vz0.symm u1c0 c0z0.symm
            subst this; simp
        · have : v = d0 := uniqueCommon R.no4 z0u2.symm ((M.mem_neighborFinset _ _).mp (mem_erase.mp hvD).2) vz0.symm u2d0 d0z0.symm
          subst this; simp
      exact mem_image.mpr ⟨(v1, v2), mem_offDiag.mpr ⟨hin v1 hv1 v1z0, hin v2 hv2 v2z0, hne⟩, rfl⟩
    have hT'_le : T'.card ≤ 6 := by
      calc T'.card ≤ (({y0, c0, d0} : Finset V).offDiag.image fun p => (p.1, p.2, z0)).card := card_le_card hT'_sub
        _ ≤ ({y0, c0, d0} : Finset V).offDiag.card := card_image_le
        _ = ({y0, c0, d0} : Finset V).card * ({y0, c0, d0} : Finset V).card - ({y0, c0, d0} : Finset V).card := offDiag_card _
        _ ≤ 6 := by
          have hc : ({y0, c0, d0} : Finset V).card = 3 := by simp [y0c0, y0d0, c0d0]
          rw [hc]
    rw [hm_empty, card_empty]
    omega
  · -- Case 2: No z hits all three of Y1, C1, D1 => tripartite star bound!
    push Not at h3
    let E_YC := pairSet M B.p1 Y1 C1
    let E_YD := pairSet M B.p1 Y1 D1
    let E_CD := pairSet M B.p1 C1 D1
    let M_CD := matchSet M C1 D1
    -- Bound T'.card ≤ 2 * (E_YC.card + E_YD.card + E_CD.card)
    have hT'_le : T'.card ≤ 2 * (E_YC.card + E_YD.card + E_CD.card) := by
      have hsub : T' ⊆
          ((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ C1) ∪
          ((triples M B.p1).filter fun t => t.1 ∈ C1 ∧ t.2.1 ∈ Y1) ∪
          ((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ D1) ∪
          ((triples M B.p1).filter fun t => t.1 ∈ D1 ∧ t.2.1 ∈ Y1) ∪
          ((triples M B.p1).filter fun t => t.1 ∈ C1 ∧ t.2.1 ∈ D1) ∪
          ((triples M B.p1).filter fun t => t.1 ∈ D1 ∧ t.2.1 ∈ C1) := by
        rintro ⟨v1, v2, z⟩ ht'
        obtain ⟨ht, hv1, hv2⟩ := mem_filter.mp ht'
        obtain ⟨_, hne, _, _, np1z, _, _, v1z, v2z⟩ := mem_filter.mp ht
        have za1 : z ≠ B.a1 := fun e => np1z (e ▸ B.p1a1)
        have zu1 : z ≠ u1 := fun e => np1z (e ▸ p1u1)
        have zu2 : z ≠ u2 := fun e => np1z (e ▸ p1u2)
        rcases mem_union.mp hv1 with hv1' | hv1D <;> rcases mem_union.mp hv2 with hv2' | hv2D
        · rcases mem_union.mp hv1' with hv1Y | hv1C <;> rcases mem_union.mp hv2' with hv2Y | hv2C
          · exact (R.no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hv1Y).2).2) v1z v2z.symm
              ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hv2Y).2).2).symm za1.symm hne)).elim
          · simp only [mem_union, mem_filter]; exact .inl (.inl (.inl (.inl (.inl ⟨ht, hv1Y, hv2C⟩))))
          · simp only [mem_union, mem_filter]; exact .inl (.inl (.inl (.inl (.inr ⟨ht, hv1C, hv2Y⟩))))
          · exact (R.no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp hv1C).2) v1z v2z.symm
              ((M.mem_neighborFinset _ _).mp (mem_erase.mp hv2C).2).symm zu1.symm hne)).elim
        · rcases mem_union.mp hv1' with hv1Y | hv1C
          · simp only [mem_union, mem_filter]; exact .inl (.inl (.inl (.inr ⟨ht, hv1Y, hv2D⟩)))
          · simp only [mem_union, mem_filter]; exact .inl (.inr ⟨ht, hv1C, hv2D⟩)
        · rcases mem_union.mp hv2' with hv2Y | hv2C
          · simp only [mem_union, mem_filter]; exact .inl (.inl (.inr ⟨ht, hv1D, hv2Y⟩))
          · simp only [mem_union, mem_filter]; exact .inr ⟨ht, hv1D, hv2C⟩
        · exact (R.no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp hv1D).2) v1z v2z.symm
            ((M.mem_neighborFinset _ _).mp (mem_erase.mp hv2D).2).symm zu2.symm hne)).elim
      have hswap : ∀ {S1 S2 : Finset V}, Disjoint S1 S2 →
          ((triples M B.p1).filter fun t => t.1 ∈ S2 ∧ t.2.1 ∈ S1).card ≤ (pairSet M B.p1 S1 S2).card := by
        intro S1 S2 hdis
        refine le_trans (aslan433820_triples_filter_le R hdis.symm (c := B.p1)) ?_
        refine card_le_card_of_injOn Prod.swap ?_ (fun _ _ _ _ h => Prod.swap_injective h)
        rintro ⟨b, a⟩ hp
        obtain ⟨hprod, z, np1z, bz, az⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hprod).2, (mem_product.mp hprod).1⟩, z, np1z, az, bz⟩
      have cYC1 := aslan433820_triples_filter_le R hdis_YC (c := B.p1)
      have cYC2 := hswap hdis_YC
      have cYD1 := aslan433820_triples_filter_le R hdis_YD (c := B.p1)
      have cYD2 := hswap hdis_YD
      have cCD1 := aslan433820_triples_filter_le R hdis_CD (c := B.p1)
      have cCD2 := hswap hdis_CD
      have hle := card_le_card hsub
      have cu1 := card_union_le (((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ C1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ C1 ∧ t.2.1 ∈ Y1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ D1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ D1 ∧ t.2.1 ∈ Y1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ C1 ∧ t.2.1 ∈ D1))
        ((triples M B.p1).filter fun t => t.1 ∈ D1 ∧ t.2.1 ∈ C1)
      have cu2 := card_union_le (((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ C1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ C1 ∧ t.2.1 ∈ Y1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ D1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ D1 ∧ t.2.1 ∈ Y1))
        ((triples M B.p1).filter fun t => t.1 ∈ C1 ∧ t.2.1 ∈ D1)
      have cu3 := card_union_le (((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ C1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ C1 ∧ t.2.1 ∈ Y1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ D1))
        ((triples M B.p1).filter fun t => t.1 ∈ D1 ∧ t.2.1 ∈ Y1)
      have cu4 := card_union_le (((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ C1) ∪
        ((triples M B.p1).filter fun t => t.1 ∈ C1 ∧ t.2.1 ∈ Y1))
        ((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ D1)
      have cu5 := card_union_le ((triples M B.p1).filter fun t => t.1 ∈ Y1 ∧ t.2.1 ∈ C1)
        ((triples M B.p1).filter fun t => t.1 ∈ C1 ∧ t.2.1 ∈ Y1)
      dsimp only [E_YC, E_YD, E_CD]
      omega
    -- Verify star properties (from aslan433820_between_star)
    have hY1_sub_A1 : Y1 ⊆ (M.neighborFinset B.a1).erase B.p1 := erase_subset _ _
    have hYC_star : ∀ p ∈ E_YC, ∀ q ∈ E_YC, p.1 = q.1 ∨ p.2 = q.2 := fun p hp q hq =>
      aslan433820_between_star R B.p1a1 p1u1 hu1a p
        (mem_filter.mpr ⟨mem_product.mpr ⟨hY1_sub_A1 (mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩) q
        (mem_filter.mpr ⟨mem_product.mpr ⟨hY1_sub_A1 (mem_product.mp (mem_filter.mp hq).1).1, (mem_product.mp (mem_filter.mp hq).1).2⟩, (mem_filter.mp hq).2⟩)
    have hYD_star : ∀ p ∈ E_YD, ∀ q ∈ E_YD, p.1 = q.1 ∨ p.2 = q.2 := fun p hp q hq =>
      aslan433820_between_star R B.p1a1 p1u2 hu2a p
        (mem_filter.mpr ⟨mem_product.mpr ⟨hY1_sub_A1 (mem_product.mp (mem_filter.mp hp).1).1, (mem_product.mp (mem_filter.mp hp).1).2⟩, (mem_filter.mp hp).2⟩) q
        (mem_filter.mpr ⟨mem_product.mpr ⟨hY1_sub_A1 (mem_product.mp (mem_filter.mp hq).1).1, (mem_product.mp (mem_filter.mp hq).1).2⟩, (mem_filter.mp hq).2⟩)
    have hCD_star := aslan433820_between_star R p1u1 p1u2 hu12
    obtain ⟨hM_inj1, hM_inj2⟩ := aslan433820_match_inj R p1u1 p1u2 hu12
    obtain ⟨hCD_excl, _⟩ := aslan433820_matching_excl R p1u1 p1u2 hu12
    obtain ⟨_, _, _, hCD_k2⟩ := aslan433820_bip_matching_bound R reg p1u1 p1u2 hu12
    -- Disjointness (A) from C8 + h3:
    have hdis_Y : Disjoint (E_YC.image Prod.fst) (E_YD.image Prod.fst) := by
      refine disjoint_left.mpr fun y hy1 hy2 => ?_
      obtain ⟨⟨y1, c⟩, h1, rfl⟩ := mem_image.mp hy1
      obtain ⟨⟨y2, d⟩, h2, hy2_eq⟩ := mem_image.mp hy2
      dsimp at hy2_eq; subst y2
      obtain ⟨hp1, z1, np1z1, yz1, cz1⟩ := mem_filter.mp h1
      obtain ⟨hp2, z2, np1z2, yz2, dz2⟩ := mem_filter.mp h2
      have hy : y1 ∈ Y1 := (mem_product.mp hp1).1
      have hc : c ∈ C1 := (mem_product.mp hp1).2
      have hd : d ∈ D1 := (mem_product.mp hp2).2
      have hz12 : z1 ≠ z2 := fun e => h3 z1 y1 c d hy hc hd np1z1 yz1 cz1 (e ▸ dz2)
      have u1c : M.Adj u1 c := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc).2
      have u2d : M.Adj u2 d := (M.mem_neighborFinset _ _).mp (mem_erase.mp hd).2
      have cp1 : c ≠ B.p1 := (mem_erase.mp hc).1
      have dp1 : d ≠ B.p1 := (mem_erase.mp hd).1
      have yc : y1 ≠ c := fun e => disjoint_left.mp hdis_YC hy (e ▸ hc)
      have yd : y1 ≠ d := fun e => disjoint_left.mp hdis_YD hy (e ▸ hd)
      -- 8-cycle: c - u1 - p1 - u2 - d - z2 - y1 - z1 - c
      exact aslan433820_eight R u1c.symm p1u1.symm p1u2 u2d dz2 yz2.symm yz1 cz1.symm
        cp1 hu12 dp1.symm (fun e => np1z2 (e ▸ p1u2)) yd.symm hz12.symm yc (fun e => np1z1 (e ▸ p1u1))
    have hdis_C : Disjoint (E_YC.image Prod.snd) (E_CD.image Prod.fst) := by
      refine disjoint_left.mpr fun c hc1 hc2 => ?_
      obtain ⟨⟨y, c1⟩, h1, rfl⟩ := mem_image.mp hc1
      obtain ⟨⟨c2, d⟩, h2, hc2_eq⟩ := mem_image.mp hc2
      dsimp at hc2_eq; subst c2
      obtain ⟨hp1, z1, np1z1, yz1, cz1⟩ := mem_filter.mp h1
      obtain ⟨hp2, z2, np1z2, cz2, dz2⟩ := mem_filter.mp h2
      have hy : y ∈ Y1 := (mem_product.mp hp1).1
      have hc : c1 ∈ C1 := (mem_product.mp hp1).2
      have hd : d ∈ D1 := (mem_product.mp hp2).2
      have hz12 : z1 ≠ z2 := fun e => h3 z1 y c1 d hy hc hd np1z1 yz1 cz1 (e ▸ dz2)
      have a1y : M.Adj B.a1 y := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hy).2).2
      have yp1 : y ≠ B.p1 := (mem_erase.mp (mem_erase.mp hy).2).1
      have u2d : M.Adj u2 d := (M.mem_neighborFinset _ _).mp (mem_erase.mp hd).2
      have dp1 : d ≠ B.p1 := (mem_erase.mp hd).1
      have yc : y ≠ c1 := fun e => disjoint_left.mp hdis_YC hy (e ▸ hc)
      have cd : c1 ≠ d := fun e => disjoint_left.mp hdis_CD hc (e ▸ hd)
      -- 8-cycle: a1 - p1 - u2 - d - z2 - c1 - z1 - y - a1
      exact aslan433820_eight R B.p1a1.symm p1u2 u2d dz2 cz2.symm cz1 yz1.symm a1y.symm
        hu2a dp1.symm (fun e => np1z2 (e ▸ p1u2)) cd.symm hz12.symm yc.symm (fun e => np1z1 (e ▸ B.p1a1)) yp1
    have hdis_D : Disjoint (E_YD.image Prod.snd) (E_CD.image Prod.snd) := by
      refine disjoint_left.mpr fun d hd1 hd2 => ?_
      obtain ⟨⟨y, d1⟩, h1, rfl⟩ := mem_image.mp hd1
      obtain ⟨⟨c, d2⟩, h2, hd2_eq⟩ := mem_image.mp hd2
      dsimp at hd2_eq; subst d2
      obtain ⟨hp1, z1, np1z1, yz1, dz1⟩ := mem_filter.mp h1
      obtain ⟨hp2, z2, np1z2, cz2, dz2⟩ := mem_filter.mp h2
      have hy : y ∈ Y1 := (mem_product.mp hp1).1
      have hc : c ∈ C1 := (mem_product.mp hp2).1
      have hd : d1 ∈ D1 := (mem_product.mp hp1).2
      have hz12 : z1 ≠ z2 := fun e => h3 z1 y c d1 hy hc hd np1z1 yz1 (e ▸ cz2) dz1
      have a1y : M.Adj B.a1 y := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hy).2).2
      have yp1 : y ≠ B.p1 := (mem_erase.mp (mem_erase.mp hy).2).1
      have u1c : M.Adj u1 c := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc).2
      have cp1 : c ≠ B.p1 := (mem_erase.mp hc).1
      have yd : y ≠ d1 := fun e => disjoint_left.mp hdis_YD hy (e ▸ hd)
      have cd : c ≠ d1 := fun e => disjoint_left.mp hdis_CD hc (e ▸ hd)
      -- 8-cycle: a1 - p1 - u1 - c - z2 - d1 - z1 - y - a1
      exact aslan433820_eight R B.p1a1.symm p1u1 u1c cz2 dz2.symm dz1 yz1.symm a1y.symm
        hu1a cp1.symm (fun e => np1z2 (e ▸ p1u1)) cd hz12.symm yd.symm (fun e => np1z1 (e ▸ B.p1a1)) yp1
    -- Matching exclusions (C') from C7:
    have hdis_MC : Disjoint (E_YC.image Prod.snd) (M_CD.image Prod.fst) := by
      refine disjoint_left.mpr fun c hc1 hc2 => ?_
      obtain ⟨⟨y, c1⟩, h1, rfl⟩ := mem_image.mp hc1
      obtain ⟨⟨c2, d⟩, h2, hc2_eq⟩ := mem_image.mp hc2
      dsimp at hc2_eq; subst c2
      obtain ⟨hp1, z, np1z, yz, cz⟩ := mem_filter.mp h1
      obtain ⟨hp2, cd⟩ := mem_filter.mp h2
      have hy : y ∈ Y1 := (mem_product.mp hp1).1
      have hc : c1 ∈ C1 := (mem_product.mp hp1).2
      have hd : d ∈ D1 := (mem_product.mp hp2).2
      have a1y : M.Adj B.a1 y := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hy).2).2
      have yp1 : y ≠ B.p1 := (mem_erase.mp (mem_erase.mp hy).2).1
      have u2d : M.Adj u2 d := (M.mem_neighborFinset _ _).mp (mem_erase.mp hd).2
      have dp1 : d ≠ B.p1 := (mem_erase.mp hd).1
      have yc : y ≠ c1 := fun e => disjoint_left.mp hdis_YC hy (e ▸ hc)
      have u2c : u2 ≠ c1 := fun e => R.tri B.p1 u1 u2 p1u1 (e ▸ ((M.mem_neighborFinset _ _).mp (mem_erase.mp hc).2)) p1u2.symm
      -- 7-cycle: a1 - p1 - u2 - d - c1 - z - y - a1
      exact seven R B.p1a1.symm p1u2 u2d cd.symm cz yz.symm a1y.symm
        hu2a dp1.symm u2c (fun e => aslan433820_eight R a1y (e ▸ yz) u2d.symm p1u2.symm B.xp1.symm B.xr B.rw_ B.a1w.symm (fun h => R.tri B.p1 B.a1 u2 B.p1a1 (h ▸ u2d.symm) p1u2.symm) (fun h => R.tri B.p1 B.a1 u2 B.p1a1 (h ▸ a1y) p1u2.symm) dp1 hu2x.symm B.rp1.symm B.wx.symm B.ra1 (mem_erase.mp hy).1.symm) yc.symm (fun e => np1z (e ▸ B.p1a1)) yp1
    have hdis_MD : Disjoint (E_YD.image Prod.snd) (M_CD.image Prod.snd) := by
      refine disjoint_left.mpr fun d hd1 hd2 => ?_
      obtain ⟨⟨y, d1⟩, h1, rfl⟩ := mem_image.mp hd1
      obtain ⟨⟨c, d2⟩, h2, hd2_eq⟩ := mem_image.mp hd2
      dsimp at hd2_eq; subst d2
      obtain ⟨hp1, z, np1z, yz, dz⟩ := mem_filter.mp h1
      obtain ⟨hp2, cd⟩ := mem_filter.mp h2
      have hy : y ∈ Y1 := (mem_product.mp hp1).1
      have hc : c ∈ C1 := (mem_product.mp hp2).1
      have hd : d1 ∈ D1 := (mem_product.mp hp1).2
      have a1y : M.Adj B.a1 y := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hy).2).2
      have yp1 : y ≠ B.p1 := (mem_erase.mp (mem_erase.mp hy).2).1
      have u1c : M.Adj u1 c := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc).2
      have cp1 : c ≠ B.p1 := (mem_erase.mp hc).1
      have yd : y ≠ d1 := fun e => disjoint_left.mp hdis_YD hy (e ▸ hd)
      have u1d : u1 ≠ d1 := fun e => R.tri B.p1 u2 u1 p1u2 (e ▸ ((M.mem_neighborFinset _ _).mp (mem_erase.mp hd).2)) p1u1.symm
      -- 7-cycle: a1 - p1 - u1 - c - d1 - z - y - a1
      exact seven R B.p1a1.symm p1u1 u1c cd dz yz.symm a1y.symm
        hu1a cp1.symm u1d (fun e => aslan433820_eight R a1y (e ▸ yz) u1c.symm p1u1.symm B.xp1.symm B.xr B.rw_ B.a1w.symm (fun h => R.tri B.p1 B.a1 u1 B.p1a1 (h ▸ u1c.symm) p1u1.symm) (fun h => R.tri B.p1 B.a1 u1 B.p1a1 (h ▸ a1y) p1u1.symm) cp1 hu1x.symm B.rp1.symm B.wx.symm B.ra1 (mem_erase.mp hy).1.symm) yd.symm (fun e => np1z (e ▸ B.p1a1)) yp1
    have htri := aslan433820_tripartite_star_bound hY1_card hC1_card hD1_card
      (filter_subset _ _) hM_inj1 hM_inj2
      (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
      hYC_star hYD_star hCD_star hCD_excl hCD_k2
      hdis_Y hdis_C hdis_D hdis_MC hdis_MD
    change (pairSet M B.p1 Y1 C1).card + (pairSet M B.p1 Y1 D1).card + (pairSet M B.p1 C1 D1).card + 2 * (matchSet M C1 D1).card ≤ 6 at htri
    change T'.card ≤ 2 * ((pairSet M B.p1 Y1 C1).card + (pairSet M B.p1 Y1 D1).card + (pairSet M B.p1 C1 D1).card) at hT'_le
    omega

/- ### Step 5: Pointwise `A(x) ≤ 106 ≤ 126 + D(x)` at every `x ∈ L`, and H2 -/

private lemma aslan433820_h2_pointwise (R : Rules M) (reg : M.IsRegularOfDegree 4)
    {x : V} (hx : ∃ w ∈ N2 M x, (D M x w).card = 3) :
    3 * (triples M x).card +
      2 * (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card +
      ∑ v ∈ M.neighborFinset x, (triples M v).card ≤ 106 := by
  obtain ⟨B⟩ := aslan433820_bundle R reg hx
  have hNr_c : (M.neighborFinset B.r).card = 4 := by rw [card_neighborFinset_eq_degree, reg B.r]
  obtain ⟨b1, b2, hNr, hb1x, hb2x, hb1w, hb2w, hb12⟩ :=
    aslan433820_card4_two hNr_c ((M.mem_neighborFinset _ _).mpr B.xr.symm)
      ((M.mem_neighborFinset _ _).mpr B.rw_) B.wx.symm
  have hNp1_c : (M.neighborFinset B.p1).card = 4 := by rw [card_neighborFinset_eq_degree, reg B.p1]
  obtain ⟨u11, u12, hNp1, hu11x, hu12x, hu11a, hu12a, hu1⟩ :=
    aslan433820_card4_two hNp1_c ((M.mem_neighborFinset _ _).mpr B.xp1.symm)
      ((M.mem_neighborFinset _ _).mpr B.p1a1) (B.a1x R).symm
  have hNp2_c : (M.neighborFinset B.p2).card = 4 := by rw [card_neighborFinset_eq_degree, reg B.p2]
  obtain ⟨u21, u22, hNp2, hu21x, hu22x, hu21a, hu22a, hu2⟩ :=
    aslan433820_card4_two hNp2_c ((M.mem_neighborFinset _ _).mpr B.xp2.symm)
      ((M.mem_neighborFinset _ _).mpr B.p2a2) (B.a2x R).symm
  have hNp3_c : (M.neighborFinset B.p3).card = 4 := by rw [card_neighborFinset_eq_degree, reg B.p3]
  obtain ⟨u31, u32, hNp3, hu31x, hu32x, hu31a, hu32a, hu3⟩ :=
    aslan433820_card4_two hNp3_c ((M.mem_neighborFinset _ _).mpr B.xp3.symm)
      ((M.mem_neighborFinset _ _).mpr B.p3a3) (B.a3x R).symm
  have hsx := aslan433820_s_le_six_of_mem_L R B
  have hOx := aslan433820_O_le_fourteen_add_two_k R reg B hNr hb1x hb2x hb1w hb2w hb12
    hNp1 hu11x hu12x hu11a hu12a hu1 hNp2 hu21x hu22x hu21a hu22a hu2 hNp3 hu31x hu32x hu31a hu32a hu3
  have hsr := aslan433820_center_bound R reg B hNr hb1x hb2x hb1w hb2w hb12
  have hsp1 := aslan433820_arm_bound R reg B hNp1 hu11x hu12x hu11a hu12a hu1
  have hsp2 := aslan433820_arm_bound R reg B.rot12 hNp2 hu21x hu22x hu21a hu22a hu2
  have hsp3 := aslan433820_arm_bound R reg B.rot12.rot12 hNp3 hu31x hu32x hu31a hu32a hu3
  have hsum : ∑ v ∈ M.neighborFinset x, (triples M v).card =
      (triples M B.r).card + (triples M B.p1).card + (triples M B.p2).card + (triples M B.p3).card := by
    rw [B.Nx]
    simp [B.rp1, B.rp2, B.rp3, B.p1p2, B.p1p3, B.p2p3, add_assoc]
  dsimp only [Bundle.rot12] at hsp2 hsp3
  rw [hsum]
  omega

end Counting

private theorem aslan433820_main :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro V _ M _ n B d s L h O A D' reg no4 no8 tri no7 _matching _small
  have R : Rules M := ⟨tri, no4, no7, no8⟩
  have hper : ∀ x ∈ L, A x ≤ 126 + D' x := by
    intro x hx
    have hxL : ∃ w ∈ N2 M x, (D M x w).card = 3 := (mem_filter.mp hx).2
    have hpt := aslan433820_h2_pointwise R reg hxL
    have hO : (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card = O x :=
      jay433820_O_eq no4 x
    change 3 * (triples M x).card + 2 * O x + ∑ v ∈ M.neighborFinset x, (triples M v).card ≤
      126 + D' x
    omega
  calc ∑ x ∈ L, A x ≤ ∑ x ∈ L, (126 + D' x) := sum_le_sum hper
    _ = 126 * L.card + ∑ x ∈ L, D' x := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]

end aslan433820H2

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 :=
  aslan433820H2.aslan433820_main

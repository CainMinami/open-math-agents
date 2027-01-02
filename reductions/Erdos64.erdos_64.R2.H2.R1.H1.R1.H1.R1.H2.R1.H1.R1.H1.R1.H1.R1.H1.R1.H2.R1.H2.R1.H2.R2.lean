import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
-- Credit: @Qwert-ly
/-!
Count four-step walks outside the root and its twelve second neighbours.
For fixed endpoints every possible first edge can be paired with every
possible last edge. Indeed, two walks differing at both ends give a
forbidden eight-step trace. Counting in both directions gives a lower
bound on even reach with a correction for each ordered pair having at
least three non-returning three-step paths.

The distance layers, trace lemmas and pentagon charges are adapted from
the earlier reductions in this branch. Combining the two counts gives
  n (121 - n) + 8 T ≤ 3 S6,
  322 n + 18 T ≤ 2 n² + 7 S6 + 12 S5,
where T counts the ordered pairs above and S5 counts oriented rooted
pentagons. Without such a pair the first-coordinate projection of the
six-cycle triples is injective, forcing n ≥ 85. The other child retains
the multiplicity correction.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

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

private lemma x_not_mem_N3 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (x : V) :
    x ∉ N3 M x := by
  intro hx
  obtain ⟨z, hz2, zx, _⟩ := (mem_filter.mp hx).2
  obtain ⟨_, p, xp, pz⟩ := (mem_N2_iff x z).mp hz2
  exact tri x p z xp pz zx

private lemma sum_D_eq_36 (reg : M.IsRegularOfDegree 4)
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    ∑ w ∈ N3 M x, (D M x w).card = 36 := by
  have hrel : ∀ w ∈ N3 M x, (D M x w).card = ((N2 M x).bipartiteBelow M.Adj w).card := by
    intro w _
    congr 1; ext z
    simp [D, Finset.bipartiteBelow, M.mem_neighborFinset, adj_comm, and_comm]
  rw [sum_congr rfl hrel, ← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow M.Adj]
  have hdeg : ∀ z ∈ N2 M x, ((N3 M x).bipartiteAbove M.Adj z).card = 3 := by
    intro z hz
    obtain ⟨zx, p, xp, pz⟩ := (mem_N2_iff x z).mp hz
    have heq : (N3 M x).bipartiteAbove M.Adj z = (M.neighborFinset z).erase p := by
      ext w
      simp only [Finset.bipartiteAbove, mem_filter, mem_erase, M.mem_neighborFinset]
      constructor
      · rintro ⟨hw3, zw⟩
        refine ⟨?_, zw⟩
        intro rfl
        exact (disjoint_left.mp (N3_disjoint_N1 no4 x) hw3) ((M.mem_neighborFinset _ _).mpr xp)
      · rintro ⟨wp, zw⟩
        refine ⟨mem_filter.mpr ⟨mem_univ _, z, hz, zw, fun q xq qz => ?_⟩, zw⟩
        have : q = p := uniqueCommon no4 zx.symm xq qz.symm xp pz.symm
        exact this ▸ wp
    rw [heq, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr pz.symm),
      card_neighborFinset_eq_degree, reg z]
  rw [sum_const_nat hdeg, N2_card reg no4 x]

/-- Ordered edges inside N2(x) (each corresponds to an oriented C5 through x). -/
private noncomputable def E2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset (V × V) :=
  (univ ×ˢ univ).filter fun p : V × V =>
    (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
    (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
    M.Adj p.1 p.2

private lemma mem_E2_iff (x : V) (p : V × V) :
    p ∈ E2 M x ↔ p.1 ∈ N2 M x ∧ p.2 ∈ N2 M x ∧ M.Adj p.1 p.2 := by
  simp only [E2, mem_filter, mem_product, mem_univ, true_and, mem_N2_iff]
  constructor
  · rintro ⟨⟨u1, xu1, u1p1, h1⟩, ⟨u2, xu2, u2p2, h2⟩, hadj⟩
    exact ⟨⟨h1, u1, xu1, u1p1⟩, ⟨h2, u2, xu2, u2p2⟩, hadj⟩
  · rintro ⟨⟨h1, u1, xu1, u1p1⟩, ⟨h2, u2, xu2, u2p2⟩, hadj⟩
    exact ⟨⟨u1, xu1, u1p1, h1⟩, ⟨u2, xu2, u2p2, h2⟩, hadj⟩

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

/-- Type 1 bound: |evenReach M x ∩ N1(x)| ≤ |E2 M x|. -/
private lemma card_N1_inter_evenReach_le_E2
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (evenReach M x ∩ M.neighborFinset x).card ≤ (E2 M x).card := by
  have hex : ∀ w ∈ evenReach M x ∩ M.neighborFinset x, ∃ e ∈ E2 M x, M.Adj w e.2 := by
    intro w hw
    obtain ⟨hwE, hw1⟩ := mem_inter.mp hw
    have xw : M.Adj x w := (M.mem_neighborFinset _ _).mp hw1
    rcases (mem_filter.mp hwE).2 with hwx | ⟨p, z, q, xp, pz, zq, qw⟩
    · exact (xw.ne hwx.symm).elim
    · have zx : z ≠ x := fun h => tri x q w (h ▸ zq) qw xw.symm
      have qx : q ≠ x := fun h => tri x p z xp pz (h ▸ zq)
      refine ⟨(z, q), (mem_E2_iff x (z, q)).mpr ⟨?_, ?_, zq⟩, qw.symm⟩
      · exact (mem_N2_iff x z).mpr ⟨zx, p, xp, pz⟩
      · exact (mem_N2_iff x q).mpr ⟨qx, w, xw, qw.symm⟩
  let f : V → V × V := fun w =>
    if h : w ∈ evenReach M x ∩ M.neighborFinset x then (hex w h).choose else (x, x)
  have hf_mem : ∀ w ∈ evenReach M x ∩ M.neighborFinset x, f w ∈ E2 M x := by
    intro w hw; simp only [f, dif_pos hw]; exact (hex w hw).choose_spec.1
  have hf_adj : ∀ w ∈ evenReach M x ∩ M.neighborFinset x, M.Adj w (f w).2 := by
    intro w hw; simp only [f, dif_pos hw]; exact (hex w hw).choose_spec.2
  have hf_inj : Set.InjOn f ↑(evenReach M x ∩ M.neighborFinset x) := by
    intro w1 hw1 w2 hw2 heq
    have xw1 : M.Adj x w1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).2
    have xw2 : M.Adj x w2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hw2).2
    have hq2 : (f w1).2 ∈ N2 M x := ((mem_E2_iff x (f w1)).mp (hf_mem w1 hw1)).2.1
    have hqx : (f w1).2 ≠ x := ((mem_N2_iff x (f w1).2).mp hq2).1
    have w1q : M.Adj w1 (f w1).2 := hf_adj w1 hw1
    have w2q : M.Adj w2 (f w1).2 := heq ▸ hf_adj w2 hw2
    by_contra hne
    exact no4 (shortSquare xw1 w1q w2q.symm xw2.symm hqx.symm hne)
  exact card_le_card_of_injOn f hf_mem hf_inj

/-- Type 2 cover set: vertices in N3(x) equal to or adjacent to an endpoint of an E2(x)-edge. -/
private noncomputable def T2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (E2 M x).biUnion fun e => insert e.1 ((M.neighborFinset e.1 ∩ N3 M x).erase e.2)

private lemma card_T2_le (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (T2 M x).card ≤ 3 * (E2 M x).card := by
  calc
    (T2 M x).card ≤ ∑ e ∈ E2 M x, (insert e.1 ((M.neighborFinset e.1 ∩ N3 M x).erase e.2)).card :=
      card_biUnion_le
    _ ≤ ∑ _e ∈ E2 M x, (3 : ℕ) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨h1, h2, h12⟩ := (mem_E2_iff x e).mp he
      obtain ⟨_, p, xp, pe1⟩ := (mem_N2_iff x e.1).mp h1
      have hp_not_N3 : p ∉ N3 M x :=
        disjoint_right.mp (N3_disjoint_N1 no4 x) ((M.mem_neighborFinset _ _).mpr xp)
      have hp_ne_e2 : p ≠ e.2 := by
        intro hpe2
        obtain ⟨_, u, xu, ue2⟩ := (mem_N2_iff x e.2).mp h2
        exact tri x u e.2 xu ue2 (hpe2 ▸ xp).symm
      have hsub : (M.neighborFinset e.1 ∩ N3 M x).erase e.2 ⊆
          ((M.neighborFinset e.1).erase p).erase e.2 := by
        intro w hw
        obtain ⟨hne2, hw_in⟩ := mem_erase.mp hw
        obtain ⟨hwN, hw3⟩ := mem_inter.mp hw_in
        refine mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨?_, hwN⟩⟩
        intro hwp; exact hp_not_N3 (hwp ▸ hw3)
      have hpm : p ∈ M.neighborFinset e.1 := (M.mem_neighborFinset _ _).mpr pe1.symm
      have he2m : e.2 ∈ (M.neighborFinset e.1).erase p :=
        mem_erase.mpr ⟨hp_ne_e2.symm, (M.mem_neighborFinset _ _).mpr h12⟩
      have hcard_er : (((M.neighborFinset e.1).erase p).erase e.2).card = 2 := by
        rw [card_erase_of_mem he2m, card_erase_of_mem hpm, card_neighborFinset_eq_degree, reg e.1]
      exact (card_insert_le _ _).trans (by have := card_le_card hsub; omega)
    _ = 3 * (E2 M x).card := by simp [mul_comm]

/-- Type 3 cover set: vertices w ∈ N3(x) forming a C5 through a neighbor p ∈ N1(x) avoiding x. -/
private noncomputable def T3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (M.neighborFinset x).biUnion fun p =>
    ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).image Prod.fst

private lemma sum_card_T3_le (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) :
    ∑ x : V, (T3 M x).card ≤ 2 * ∑ p : V, (E2 M p).card := by
  have hper : ∀ x : V, (T3 M x).card ≤
      ∑ p ∈ M.neighborFinset x, ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card := by
    intro x
    calc
      (T3 M x).card ≤ ∑ p ∈ M.neighborFinset x,
          (((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).image Prod.fst).card :=
        card_biUnion_le
      _ ≤ ∑ p ∈ M.neighborFinset x,
          ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card :=
        sum_le_sum fun p _ => card_image_le
  have hstep1 : ∑ x : V, (T3 M x).card ≤
      ∑ p : V, ∑ x ∈ M.neighborFinset p,
        ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card := by
    calc
      ∑ x : V, (T3 M x).card ≤ ∑ x : V, ∑ p ∈ M.neighborFinset x,
          ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card :=
        sum_le_sum fun x _ => hper x
      _ = ∑ x : V, ∑ p : V,
          if M.Adj x p then ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter]; congr 1; ext p; simp [M.mem_neighborFinset]
      _ = ∑ p : V, ∑ x : V,
          if M.Adj x p then ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card else 0 :=
        sum_comm
      _ = ∑ p : V, ∑ x ∈ M.neighborFinset p,
          ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter]; congr 1; ext x; simp [M.mem_neighborFinset, M.adj_comm]
  have hper_p : ∀ p : V,
      ∑ x ∈ M.neighborFinset p, ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card ≤
        2 * (E2 M p).card := by
    intro p
    calc
      ∑ x ∈ M.neighborFinset p, ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card
          = ∑ x ∈ M.neighborFinset p, ∑ e ∈ E2 M p,
              if ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2 then (1 : ℕ) else 0 := by
            refine sum_congr rfl fun x _ => ?_; rw [card_filter]
      _ = ∑ e ∈ E2 M p, ∑ x ∈ M.neighborFinset p,
              if ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2 then (1 : ℕ) else 0 := sum_comm
      _ = ∑ e ∈ E2 M p, ((M.neighborFinset p).filter fun x => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card := by
            refine sum_congr rfl fun e _ => ?_; rw [card_filter]
      _ ≤ ∑ _e ∈ E2 M p, (2 : ℕ) := by
            refine sum_le_sum fun e he => ?_
            obtain ⟨h1, h2, h12⟩ := (mem_E2_iff p e).mp he
            obtain ⟨_, u1, pu1, u1e1⟩ := (mem_N2_iff p e.1).mp h1
            obtain ⟨_, u2, pu2, u2e2⟩ := (mem_N2_iff p e.2).mp h2
            have hu12 : u1 ≠ u2 := by
              intro h; exact tri u1 e.1 e.2 u1e1 h12 (h ▸ u2e2).symm
            have hsub : (M.neighborFinset p).filter (fun x => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2) ⊆
                ((M.neighborFinset p).erase u1).erase u2 := by
              intro x hx
              obtain ⟨hxN, hnx1, hnx2⟩ := mem_filter.mp hx
              refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hxN⟩⟩
              · intro h; exact hnx2 (h ▸ u2e2)
              · intro h; exact hnx1 (h ▸ u1e1)
            have hu1m : u1 ∈ M.neighborFinset p := (M.mem_neighborFinset _ _).mpr pu1
            have hu2m : u2 ∈ (M.neighborFinset p).erase u1 :=
              mem_erase.mpr ⟨hu12.symm, (M.mem_neighborFinset _ _).mpr pu2⟩
            have hcard_er : (((M.neighborFinset p).erase u1).erase u2).card = 2 := by
              rw [card_erase_of_mem hu2m, card_erase_of_mem hu1m, card_neighborFinset_eq_degree, reg p]
            exact (card_le_card hsub).trans hcard_er.le
      _ = 2 * (E2 M p).card := by simp [mul_comm]
  calc
    ∑ x : V, (T3 M x).card ≤ ∑ p : V, ∑ x ∈ M.neighborFinset p,
        ((E2 M p).filter fun e => ¬ M.Adj x e.1 ∧ ¬ M.Adj x e.2).card := hstep1
    _ ≤ ∑ p : V, 2 * (E2 M p).card := sum_le_sum fun p _ => hper_p p
    _ = 2 * ∑ p : V, (E2 M p).card := by rw [← mul_sum]

/-- Every vertex in evenReach M x ∩ N3(x) lies in T2(x) ∪ T3(x) when no C3, C4, C7 exist. -/
private lemma N3_inter_evenReach_subset
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (x : V) :
    evenReach M x ∩ N3 M x ⊆ T2 M x ∪ T3 M x := by
  intro w hw
  obtain ⟨hwE, hw3⟩ := mem_inter.mp hw
  have hwx : w ≠ x := fun h => x_not_mem_N3 tri x (h ▸ hw3)
  have hnxw : ¬ M.Adj x w := fun h =>
    disjoint_right.mp (N3_disjoint_N1 no4 x) ((M.mem_neighborFinset _ _).mpr h) hw3
  obtain ⟨z1, hz1_N2, z1w, hne_p⟩ := (mem_filter.mp hw3).2
  obtain ⟨hz1x, p1, xp1, p1z1⟩ := (mem_N2_iff x z1).mp hz1_N2
  have hwp1 : w ≠ p1 := hne_p p1 xp1 p1z1
  have hw_in_T2_of_N2 : w ∈ N2 M x → w ∈ T2 M x := by
    intro hwN2
    refine mem_biUnion.mpr ⟨(w, z1), (mem_E2_iff x (w, z1)).mpr ⟨hwN2, hz1_N2, z1w.symm⟩, ?_⟩
    exact mem_insert_self w _
  rcases (mem_filter.mp hwE).2 with hwx' | ⟨p2, z2, q2, xp2, p2z2, z2q2, q2w⟩
  · exact (hwx hwx').elim
  by_cases hz2x : z2 = x
  · exact mem_union_left _ (hw_in_T2_of_N2 ((mem_N2_iff x w).mpr ⟨hwx, q2, hz2x ▸ z2q2, q2w⟩))
  by_cases hq2p2 : q2 = p2
  · exact mem_union_left _ (hw_in_T2_of_N2 ((mem_N2_iff x w).mpr ⟨hwx, p2, xp2, hq2p2 ▸ q2w⟩))
  by_cases hq2x : q2 = x
  · exact (hnxw (hq2x ▸ q2w)).elim
  by_cases hwz2 : w = z2
  · exact mem_union_left _ (hw_in_T2_of_N2 ((mem_N2_iff x w).mpr ⟨hwx, p2, xp2, hwz2 ▸ p2z2⟩))
  by_cases hwp2 : w = p2
  · exact (hnxw (hwp2 ▸ xp2)).elim
  by_cases hp12 : p1 = p2
  · by_cases hxq2 : M.Adj x q2
    · exact mem_union_left _ (hw_in_T2_of_N2 ((mem_N2_iff x w).mpr ⟨hwx, q2, hxq2, q2w⟩))
    · refine mem_union_right _ (mem_biUnion.mpr ⟨p1, (M.mem_neighborFinset _ _).mpr xp1, ?_⟩)
      refine mem_image.mpr ⟨(w, q2), mem_filter.mpr ⟨?_, hnxw, hxq2⟩, rfl⟩
      exact (mem_E2_iff p1 (w, q2)).mpr
        ⟨(mem_N2_iff p1 w).mpr ⟨hwp1, z1, p1z1, z1w⟩,
         (mem_N2_iff p1 q2).mpr ⟨hp12 ▸ hq2p2, z2, hp12 ▸ p2z2, z2q2⟩, q2w.symm⟩
  by_cases hp1z2 : p1 = z2
  · exact (tri x p2 p1 xp2 (hp1z2 ▸ p2z2) xp1.symm).elim
  by_cases hp1q2 : p1 = q2
  · exact (no4 (shortSquare xp2 p2z2 (hp1q2 ▸ z2q2) xp1.symm (Ne.symm hz2x) (Ne.symm hp12))).elim
  by_cases hz1p2 : z1 = p2
  · exact (tri x p1 z1 xp1 p1z1 (hz1p2 ▸ xp2).symm).elim
  by_cases hz1z2 : z1 = z2
  · exact (tri z1 w q2 z1w q2w.symm (hz1z2 ▸ z2q2).symm).elim
  by_cases hz1q2 : z1 = q2
  · refine mem_union_left _ (mem_biUnion.mpr ⟨(z1, z2), ?_, ?_⟩)
    · exact (mem_E2_iff x (z1, z2)).mpr
        ⟨hz1_N2, (mem_N2_iff x z2).mpr ⟨hz2x, p2, xp2, p2z2⟩, (hz1q2 ▸ z2q2).symm⟩
    · refine mem_insert_of_mem (mem_erase.mpr ⟨hwz2, mem_inter.mpr ⟨?_, hw3⟩⟩)
      exact (M.mem_neighborFinset _ _).mpr z1w
  exfalso
  exact no7 (cycle7_of_vertices xp1 p1z1 z1w q2w.symm z2q2.symm p2z2.symm xp2.symm
    hz1x.symm hwx.symm (Ne.symm hq2x) (Ne.symm hz2x)
    hwp1.symm hp1q2 hp1z2 hp12
    hz1q2 hz1z2 hz1p2
    hwz2 hwp2 hq2p2)

/-- Global C5-charging bound: ∑ x, |evenReach M x ∩ (N1(x) ∪ N3 M x)| ≤ 6 * ∑ x, |E2 M x|. -/
private lemma sum_O13_le_6_sum_E2 (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) :
    ∑ x : V, (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card ≤ 6 * ∑ x : V, (E2 M x).card := by
  have hper : ∀ x : V, (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card ≤
      (E2 M x).card + 3 * (E2 M x).card + (T3 M x).card := by
    intro x
    have hsplit : evenReach M x ∩ (M.neighborFinset x ∪ N3 M x) ⊆
        (evenReach M x ∩ M.neighborFinset x) ∪ (evenReach M x ∩ N3 M x) := by
      intro w hw
      obtain ⟨hE, hU⟩ := mem_inter.mp hw
      rcases mem_union.mp hU with h1 | h3
      · exact mem_union_left _ (mem_inter.mpr ⟨hE, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hE, h3⟩)
    have h1 := card_N1_inter_evenReach_le_E2 tri no4 x
    have h2 := card_T2_le reg tri no4 x
    have h3 : (evenReach M x ∩ N3 M x).card ≤ (T2 M x).card + (T3 M x).card :=
      (card_le_card (N3_inter_evenReach_subset tri no4 no7 x)).trans (card_union_le _ _)
    have h4 := (card_le_card hsplit).trans (card_union_le _ _)
    omega
  have hT3 := sum_card_T3_le reg tri
  have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hper x)
  simp only [sum_add_distrib, ← mul_sum] at hs
  omega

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

private lemma triple_count (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (triples M x).card = c6Ord M x := by
  let F := fun w : V => ((D M x w).offDiag).image fun p => (p.1, p.2, w)
  have eq : triples M x = (N3 M x).biUnion F := by
    ext ⟨a, b, w⟩
    rw [triple_iff no4]
    constructor
    · rintro ⟨hw, hp⟩
      exact mem_biUnion.mpr ⟨w, hw, mem_image.mpr ⟨(a,b), hp, rfl⟩⟩
    · intro h
      obtain ⟨v, hv, hf⟩ := mem_biUnion.mp h
      obtain ⟨⟨c,d⟩, hp, he⟩ := mem_image.mp hf
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨hv, hp⟩
  have disj : (N3 M x : Set V).PairwiseDisjoint F := by
    intro v _ w _ ne
    refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨p, _, rfl⟩ := mem_image.mp ht
    obtain ⟨q, _, h⟩ := mem_image.mp hu
    exact ne (congrArg (fun u => u.2.2) h).symm
  rw [eq, card_biUnion disj, c6Ord]
  refine sum_congr rfl fun w _ => ?_
  dsimp only [F]
  rw [card_image_of_injective _ (fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
  rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private lemma three_lower (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    72 + 2 * (heavy M x).card ≤ 2 * (N3 M x).card + (triples M x).card := by
  have eq : heavy M x = (N3 M x).filter fun w => 3 ≤ (D M x w).card := by
    ext w
    simp only [heavy, mem_filter, mem_univ, true_and, mem_three no4]
    constructor
    · rintro ⟨hn, hd⟩
      exact ⟨⟨hn, card_pos.mp (by omega)⟩, hd⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  have hpt : ∀ w ∈ N3 M x, 2 * (D M x w).card +
      2 * (if 3 ≤ (D M x w).card then 1 else 0) ≤
      2 + (D M x w).card * ((D M x w).card - 1) := by
    intro w _
    have h : (D M x w).card ≤ 4 :=
      (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg w])
    generalize (D M x w).card = d at *
    interval_cases d <;> decide
  have hs := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_D_eq_36 reg no4,
    sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl)] at hs
  rw [eq, card_filter, triple_count no4, c6Ord]
  omega

-- Last edges of walks terminating outside the second layer.
private noncomputable def exits (M : SimpleGraph V) [DecidableRel M.Adj] (x q : V) :=
  M.neighborFinset q \ N2 M x

private noncomputable def lasts (M : SimpleGraph V) [DecidableRel M.Adj] (x y : V) :=
  (N3 M x).filter fun q => y ∈ exits M x q

private lemma route_data (no4 : ¬ cycleGraph 4 ⊑ M) {x y q : V}
    (h : q ∈ lasts M x y) :
    ∃ p a, M.Adj x p ∧ M.Adj p a ∧ M.Adj a q ∧ M.Adj q y ∧
      x ≠ a ∧ p ≠ q ∧ a ≠ y := by
  obtain ⟨hq, hy⟩ := mem_filter.mp h
  obtain ⟨qy, yn⟩ := mem_sdiff.mp hy
  obtain ⟨hn, a, ha⟩ := (mem_three no4 x q).mp hq
  obtain ⟨qa, a2⟩ := mem_inter.mp ha
  obtain ⟨ax, p, xp, pa⟩ := (mem_N2_iff x a).mp a2
  exact ⟨p, a, xp, pa, ((M.mem_neighborFinset _ _).mp qa).symm,
    (M.mem_neighborFinset _ _).mp qy, ax.symm, fun e => hn (e ▸ xp),
    fun e => yn (e ▸ a2)⟩

private lemma reverse_route (no4 : ¬ cycleGraph 4 ⊑ M) {x y q : V}
    (h : q ∈ lasts M x y) : (lasts M y x).Nonempty := by
  obtain ⟨p, a, xp, pa, aq, qy, xa, pq, ay⟩ := route_data no4 h
  have hn : x ∉ N2 M y := by
    intro hx
    obtain ⟨xy, z, yz, zx⟩ := (mem_N2_iff y x).mp hx
    exact (mem_sdiff.mp (mem_filter.mp h).2).2
      ((mem_N2_iff x y).mpr ⟨xy.symm, z, zx.symm, yz.symm⟩)
  refine ⟨p, mem_filter.mpr ⟨?_, mem_sdiff.mpr
    ⟨(M.mem_neighborFinset _ _).mpr xp.symm, hn⟩⟩⟩
  exact mem_filter.mpr ⟨mem_univ _, a, (mem_N2_iff y a).mpr ⟨ay, q, qy.symm, aq.symm⟩,
    pa.symm, fun z yz za e => pq (e.trans (uniqueCommon no4 ay.symm yz za.symm qy.symm aq))⟩

-- Fixing the last edge still permits every possible first edge.
private lemma first_le (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x y q : V} (hq : q ∈ lasts M x y) :
    (lasts M y x).card ≤ (D M x q).card := by
  obtain ⟨p, a, xp, pa, aq, qy, xa, pq, ay⟩ := route_data no4 hq
  have hex : ∀ r ∈ lasts M y x, ∃ z ∈ D M x q, M.Adj r z ∧ M.Adj x r := by
    intro r hr
    obtain ⟨s, b, ys, sb, br, rx, yb, sr, bx⟩ := route_data no4 hr
    by_cases eq : r = p
    · subst r
      exact ⟨a, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr aq.symm,
        (mem_N2_iff _ _).mpr ⟨xa.symm, p, xp, pa⟩⟩, pa, xp⟩
    have qs : q = s := by
      by_contra h
      exact noTrace tri no4 no8 xp pa aq qy ys sb br rx xa pq ay h yb sr bx eq
    subst s
    exact ⟨b, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr sb,
      (mem_N2_iff _ _).mpr ⟨bx, r, rx.symm, br.symm⟩⟩, br.symm, rx.symm⟩
  let _ : Nonempty V := ⟨x⟩
  choose! f hf using hex
  refine card_le_card_of_injOn f (fun r hr => (hf r hr).1) ?_
  intro r hr s hs e
  obtain ⟨h, rz, xr⟩ := hf r hr
  obtain ⟨_, sz, xs⟩ := hf s hs
  rw [← e] at sz
  exact uniqueCommon no4 ((mem_N2_iff x (f r)).mp (mem_inter.mp h).2).1.symm
    xr rz.symm xs sz.symm

private noncomputable def outer (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  (evenReach M x).erase x \ N2 M x

private lemma pair_bound (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x y : V) :
    (lasts M x y).card + (lasts M y x).card ≤
      (if y ∈ outer M x then 1 else 0) + ∑ q ∈ lasts M x y, (D M x q).card := by
  by_cases h : (lasts M x y).Nonempty
  · obtain ⟨q, hq⟩ := h
    obtain ⟨p, a, xp, pa, aq, qy, xa, pq, _⟩ := route_data no4 hq
    have hmem : y ∈ outer M x := by
      have yx : y ≠ x := by
        intro e
        subst y
        exact no4 (shortSquare xp pa aq qy xa pq)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨yx, mem_filter.mpr
        ⟨mem_univ _, .inr ⟨p, a, q, xp, pa, aq, qy⟩⟩⟩, (mem_sdiff.mp (mem_filter.mp hq).2).2⟩
    have hrest : ∑ _ ∈ (lasts M x y).erase q, (1 : ℕ) ≤
        ∑ r ∈ (lasts M x y).erase q, (D M x r).card := by
      refine sum_le_sum fun r hr => ?_
      exact card_pos.mpr ((mem_three no4 x r).mp (mem_filter.mp (mem_erase.mp hr).2).1).2
    rw [sum_const_nat (m := 1) (fun _ _ => rfl), mul_one, card_erase_of_mem hq] at hrest
    have hf := first_le tri no4 no8 hq
    rw [if_pos hmem, ← sum_erase_add _ _ hq]
    omega
  · have h' : ¬ (lasts M y x).Nonempty := fun ⟨_, hr⟩ => h (reverse_route no4 hr)
    rw [not_nonempty_iff_eq_empty.mp h, not_nonempty_iff_eq_empty.mp h']
    simp

private lemma outer_card (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (outer M x).card + 13 = (evenReach M x).card := by
  have sub : N2 M x ⊆ (evenReach M x).erase x := by
    intro z hz
    obtain ⟨zx, p, xp, pz⟩ := (mem_N2_iff x z).mp hz
    exact mem_erase.mpr ⟨zx, mem_filter.mpr ⟨mem_univ _, .inr ⟨p, x, p, xp, xp.symm, xp, pz⟩⟩⟩
  have h := card_sdiff_add_card_inter ((evenReach M x).erase x) (N2 M x)
  have hx : x ∈ evenReach M x := mem_filter.mpr ⟨mem_univ _, .inl rfl⟩
  rw [inter_eq_right.mpr sub, N2_card reg no4 x, card_erase_of_mem hx] at h
  unfold outer
  omega

private lemma sum_lasts (x : V) (f : V → ℕ) :
    (∑ y : V, ∑ q ∈ lasts M x y, f q) =
      ∑ q ∈ N3 M x, (exits M x q).card * f q := by
  simp only [lasts, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, show univ.filter (fun y => y ∈ exits M x q) = exits M x q by ext; simp,
    sum_const, smul_eq_mul]

private lemma exit_card (reg : M.IsRegularOfDegree 4) (x q : V) :
    (exits M x q).card + (D M x q).card = 4 := by
  unfold exits D
  rw [card_sdiff_add_card_inter, card_neighborFinset_eq_degree, reg q]

private lemma lasts_counts (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    ((∑ y : V, (lasts M x y).card) + 36 = 4 * (N3 M x).card) ∧
    ((∑ y : V, ∑ q ∈ lasts M x y, (D M x q).card) + (triples M x).card = 108) := by
  constructor
  · have h := sum_lasts (M := M) x (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at h
    rw [h, ← sum_D_eq_36 reg no4 x, ← sum_add_distrib,
      sum_const_nat (m := 4) (fun q _ => exit_card reg x q), mul_comm]
  · rw [sum_lasts, triple_count no4, c6Ord, ← sum_add_distrib]
    have step : ∀ q ∈ N3 M x, (exits M x q).card * (D M x q).card +
        (D M x q).card * ((D M x q).card - 1) = 3 * (D M x q).card := by
      intro q hq
      have hd := card_pos.mpr ((mem_three no4 x q).mp hq).2
      have he := exit_card reg x q
      rw [mul_comm (D M x q).card, ← add_mul,
        show (exits M x q).card + ((D M x q).card - 1) = 3 by omega]
    rw [sum_congr rfl step, ← mul_sum, sum_D_eq_36 reg no4 x]
    norm_num

private lemma even_lower (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) :
    121 * Fintype.card V + 8 * (∑ x : V, (heavy M x).card) ≤
      (∑ x : V, (evenReach M x).card) + 3 * ∑ x : V, (triples M x).card := by
  have local_bound : ∀ x : V, 121 + 8 * (heavy M x).card + (∑ y : V, (lasts M y x).card) ≤
      (evenReach M x).card + 3 * (triples M x).card + (∑ y : V, (lasts M x y).card) := by
    intro x
    have hs := sum_le_sum (fun y (_ : y ∈ (univ : Finset V)) => pair_bound tri no4 no8 x y)
    rw [sum_add_distrib, sum_add_distrib, ← card_filter,
      show univ.filter (fun y => y ∈ outer M x) = outer M x by ext; simp] at hs
    obtain ⟨ha, hb⟩ := lasts_counts reg no4 x
    have hc := outer_card reg no4 x
    have hd := three_lower reg no4 x
    omega
  have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => local_bound x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hs
  have eq : (∑ x : V, ∑ y : V, (lasts M y x).card) =
      ∑ y : V, ∑ x : V, (lasts M y x).card := sum_comm
  omega

omit [Fintype V] [DecidableRel M.Adj] in
private lemma two_only {s : Finset V} (hs : s.card ≤ 2) {a b c : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (ab : a ≠ b) (ac : a ≠ c) : b = c := by
  have h := card_erase_of_mem ha
  exact card_le_one.mp (show (s.erase a).card ≤ 1 by omega)
    b (mem_erase.mpr ⟨ab.symm, hb⟩) c (mem_erase.mpr ⟨ac.symm, hc⟩)

private lemma cap_without_heavy (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 2) (x : V) :
    (triples M x).card ≤ 12 := by
  rw [← N2_card reg no4 x]
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · rintro ⟨a,b,w⟩ ht
    exact (mem_inter.mp (mem_offDiag.mp ((triple_iff no4 x a b w).mp ht).2).1).2
  rintro ⟨a,b,w⟩ ht ⟨a',c,v⟩ hu eq
  change a = a' at eq
  subst a'
  obtain ⟨_, ab, ax, bx, nxw, ⟨u, xu, ua⟩, ⟨p, xp, pb⟩, aw, bw⟩ := mem_filter.mp ht
  obtain ⟨_, ac, _, cx, nxv, _, ⟨r, xr, rc⟩, av, cv⟩ := mem_filter.mp hu
  change a ≠ b at ab
  change a ≠ c at ac
  by_cases e : w = v
  · subst v
    obtain ⟨ha, hb, _⟩ := mem_offDiag.mp ((triple_iff no4 x a b w).mp ht).2
    have hc := (mem_offDiag.mp ((triple_iff no4 x a c w).mp hu).2).2.1
    have bc : b = c := two_only (small x w nxw) ha hb hc ab ac
    rw [bc]
  have pw : p ≠ w := fun h => nxw (h ▸ xp)
  have rv : r ≠ v := fun h => nxv (h ▸ xr)
  have pr : p = r := by
    by_contra h
    exact noTrace tri no4 no8 xp pb bw aw.symm av cv.symm rc.symm xr.symm
      bx.symm pw ab.symm e ac rv.symm cx (Ne.symm h)
  subst r
  have nap : ¬ M.Adj a p := fun ap => no4 (shortSquare ap pb bw aw.symm ab pw)
  have hx : x ∈ D M a p := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr xp.symm,
    (mem_N2_iff _ _).mpr ⟨ax.symm, u, ua.symm, xu.symm⟩⟩
  have hb : b ∈ D M a p := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr pb,
    (mem_N2_iff _ _).mpr ⟨ab.symm, w, aw, bw.symm⟩⟩
  have hc : c ∈ D M a p := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr rc,
    (mem_N2_iff _ _).mpr ⟨ac.symm, v, av, cv.symm⟩⟩
  have bc : b = c := two_only (small a p nap) hx hb hc bx.symm cx.symm
  subst c
  exact (e (uniqueCommon no4 ab aw bw av cv)).elim

private lemma dense_bounds (hi : Fintype.card V ≤ 100) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) :
    Fintype.card V * (121 - Fintype.card V) + 8 * (∑ x, (heavy M x).card) ≤
      3 * (∑ x, (triples M x).card) ∧
    322 * Fintype.card V + 18 * (∑ x, (heavy M x).card) ≤
      2 * (Fintype.card V * Fintype.card V) + 7 * (∑ x, (triples M x).card) +
        12 * (∑ x, (E2 M x).card) := by
  have he := even_lower reg tri no4 no8
  constructor
  · have hu := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => card_le_univ (evenReach M x))
    rw [sum_const, card_univ, smul_eq_mul] at hu
    rw [Nat.mul_sub_left_distrib]
    have hn := Nat.mul_le_mul_left (Fintype.card V) (show Fintype.card V ≤ 121 by omega)
    omega
  · have per : ∀ x : V, (evenReach M x).card + 4 + (N3 M x).card ≤
        Fintype.card V + (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card := by
      intro x
      have hU : (M.neighborFinset x ∪ N3 M x).card = 4 + (N3 M x).card := by
        rw [card_union_of_disjoint (N3_disjoint_N1 no4 x).symm,
          card_neighborFinset_eq_degree, reg x]
      have h₁ := card_le_univ (evenReach M x ∪ (M.neighborFinset x ∪ N3 M x))
      have h₂ := card_union_add_card_inter (evenReach M x) (M.neighborFinset x ∪ N3 M x)
      omega
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
    have ht := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => three_lower reg no4 x)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hs ht
    have ho := sum_O13_le_6_sum_E2 reg tri no4 no7
    omega

private lemma floor_of_cap (hi : Fintype.card V ≤ 100) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (lo : 73 ≤ Fintype.card V) (cap : ∀ x, (triples M x).card ≤ 12) :
    85 ≤ Fintype.card V := by
  have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => cap x)
  rw [sum_const, card_univ, smul_eq_mul] at hs
  have hb := (dense_bounds hi reg tri no4 no7 no8).1
  by_contra h
  have := Nat.mul_le_mul_left (Fintype.card V) (show 37 ≤ 121 - Fintype.card V by omega)
  omega

end Counting

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let n := Fintype.card V
    let B := fun x => (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x
    let d := fun x w => (M.neighborFinset w ∩ B x).card
    let s := fun x => (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
    let S6 := ∑ x, s x
    let e := fun x => ((univ ×ˢ univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧ M.Adj p.1 p.2).card
    let S5 := ∑ x, e x
    85 ≤ n → n ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
    n * (104 - n) ≤ 6 * S5 → (∀ x, e x ≤ 12) →
    (∃ x a b c, a ∈ B x ∧ b ∈ B x ∧ c ∈ B x ∧ M.Adj a b ∧ M.Adj a c ∧ b ≠ c) →
    (∀ x w, ¬ M.Adj x w → d x w ≤ 2) → (∀ x, s x ≤ 12) →
    n * (121 - n) ≤ 3 * S6 →
    322 * n ≤ 2 * (n * n) + 7 * S6 + 12 * S5 →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    let n := Fintype.card V
    let B := fun x => (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x
    let d := fun x w => (M.neighborFinset w ∩ B x).card
    let s := fun x => (univ.filter fun t : V × V × V =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
      (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
      M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2).card
    let S6 := ∑ x, s x
    let e := fun x => ((univ ×ˢ univ).filter fun p : V × V =>
      (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
      (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧ M.Adj p.1 p.2).card
    let S5 := ∑ x, e x
    let T := ∑ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card
    73 ≤ n → n ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
    n * (104 - n) ≤ 6 * S5 → (∀ x, e x ≤ 12) →
    (∃ x a b c, a ∈ B x ∧ b ∈ B x ∧ c ∈ B x ∧ M.Adj a b ∧ M.Adj a c ∧ b ≠ c) →
    (∃ x w, ¬ M.Adj x w ∧ 3 ≤ d x w) →
    n * (121 - n) + 8 * T ≤ 3 * S6 →
    322 * n + 18 * T ≤ 2 * (n * n) + 7 * S6 + 12 * S5 →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ M _ _S6 lo hi reg no4 no8 nb tri c6 c5 no7 h5 e12 theta _dense
  obtain ⟨x, a, b, c, ⟨p, xp, pa, ax⟩, ⟨q, xq, qb, bx⟩, ⟨r, xr, rc, cx⟩,
    ab, ac, bc⟩ := theta
  have th : ∃ y u v w, u ∈ N2 M y ∧ v ∈ N2 M y ∧ w ∈ N2 M y ∧
      M.Adj u v ∧ M.Adj u w ∧ v ≠ w :=
    ⟨x, a, b, c, (mem_N2_iff x a).mpr ⟨ax, p, xp, pa⟩,
      (mem_N2_iff x b).mpr ⟨bx, q, xq, qb⟩, (mem_N2_iff x c).mpr ⟨cx, r, xr, rc⟩,
      ab, ac, bc⟩
  obtain ⟨h₆, h₅₆⟩ := dense_bounds hi reg tri no4 no7 no8
  by_cases large : ∃ y w, ¬ M.Adj y w ∧ 3 ≤ (D M y w).card
  · exact h2 V M lo hi reg no4 no8 nb tri c6 c5 no7 h5 e12 th large h₆ h₅₆
  · have small : ∀ y w, ¬ M.Adj y w → (D M y w).card ≤ 2 := by
      intro y w hn
      by_contra h
      exact large ⟨y, w, hn, by omega⟩
    have cap := cap_without_heavy reg tri no4 no8 small
    have floor85 := floor_of_cap hi reg tri no4 no7 no8 lo cap
    exact h1 V M floor85 hi reg no4 no8 nb tri c6 c5 no7 h5 e12 th small cap
      ((Nat.le_add_right _ _).trans h₆) ((Nat.le_add_right _ _).trans h₅₆)

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

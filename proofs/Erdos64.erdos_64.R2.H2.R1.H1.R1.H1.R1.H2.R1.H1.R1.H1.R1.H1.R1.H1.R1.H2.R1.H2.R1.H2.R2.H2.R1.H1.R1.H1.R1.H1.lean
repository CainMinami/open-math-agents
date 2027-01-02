import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1
-- Credit: proof of the child by the Route A counting argument (Sevro), building on the n = 97 proof fa357ffc, on Qwert-ly reductions from PR #433820 and the n = 97 split 42d85c14.
namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

section Counting

private theorem sevro_n97_h1_squareOfCommonNeighbors {V : Type*} {G : SimpleGraph V} {x y p q : V}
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

private lemma sevro_n97_h1_shortSquare {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  obtain ⟨p, hp, hl⟩ := sevro_n97_h1_squareOfCommonNeighbors ac bd ab bc.symm da.symm cd
  exact (cycleGraph_isContained_iff (by decide : 2 < 4)).mpr ⟨a, p, hp, hl⟩

private theorem sevro_n97_h1_eightOfTrace {V : Type} {G : SimpleGraph V}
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
    exact .inl (sevro_n97_h1_shortSquare (edge i) (h1 ▸ edge (i + 1)) (h2 ▸ edge (i + 2))
      (opp ▸ h3 ▸ edge (i + 3)) (turn i) (h4 ▸ turn (i + 1)))

private theorem sevro_n97_h1_eightWithoutTriangles {V : Type} {G : SimpleGraph V}
    (v : Fin 8 → V) (edge : ∀ i, G.Adj (v i) (v (i + 1)))
    (turn : ∀ i, v i ≠ v (i + 2))
    (tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  apply sevro_n97_h1_eightOfTrace v edge turn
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

private lemma sevro_n97_h1_noTrace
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
  exact (sevro_n97_h1_eightWithoutTriangles v step turn tri).elim no4 no8

private lemma sevro_n97_h1_apart (no4 : ¬ cycleGraph 4 ⊑ M) {x p q a b : V}
    (xp : M.Adj x p) (xq : M.Adj x q) (pa : M.Adj p a) (qb : M.Adj q b)
    (pq : p ≠ q) (ax : a ≠ x) : a ≠ b := by
  rintro rfl
  exact no4 (sevro_n97_h1_shortSquare xp pa qb.symm xq.symm ax.symm pq)

private lemma sevro_n97_h1_uniqueCommon (no4 : ¬ cycleGraph 4 ⊑ M) {a b p q : V}
    (hab : a ≠ b) (ap : M.Adj a p) (bp : M.Adj b p) (aq : M.Adj a q) (bq : M.Adj b q) :
    p = q := by
  by_contra hpq
  exact no4 (sevro_n97_h1_shortSquare ap bp.symm bq aq.symm hab hpq)

variable [Fintype V] [DecidableRel M.Adj]
-- Canonical distance layers around x
private noncomputable def sevro_n97_h1_N2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (M.neighborFinset x).biUnion fun p => (M.neighborFinset p).erase x

private noncomputable def sevro_n97_h1_N3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun w => ∃ z ∈ sevro_n97_h1_N2 M x, M.Adj z w ∧ ∀ p, M.Adj x p → M.Adj p z → w ≠ p

private noncomputable def sevro_n97_h1_D (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : Finset V :=
  (M.neighborFinset w) ∩ (sevro_n97_h1_N2 M x)

private noncomputable def sevro_n97_h1_c6Ord (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ w ∈ sevro_n97_h1_N3 M x, (sevro_n97_h1_D M x w).card * ((sevro_n97_h1_D M x w).card - 1)

private noncomputable def sevro_n97_h1_evenReach (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  univ.filter fun w => w = x ∨ ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w

private lemma sevro_n97_h1_mem_N2_iff (x z : V) :
    z ∈ sevro_n97_h1_N2 M x ↔ z ≠ x ∧ ∃ p, M.Adj x p ∧ M.Adj p z := by
  simp only [sevro_n97_h1_N2, mem_biUnion, mem_erase, M.mem_neighborFinset]
  constructor
  · rintro ⟨p, xp, zx, pz⟩; exact ⟨zx, p, xp, pz⟩
  · rintro ⟨zx, p, xp, pz⟩; exact ⟨p, xp, zx, pz⟩

private lemma sevro_n97_h1_N2_card (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (sevro_n97_h1_N2 M x).card = 12 := by
  let next (p : V) := (M.neighborFinset p).erase x
  have d : ((M.neighborFinset x : Finset V) : Set V).PairwiseDisjoint next := by
    intro a ha b hb hab
    refine disjoint_left.mpr fun z haz hbz => ?_
    obtain ⟨hzx, haz⟩ := mem_erase.mp haz
    have hbz := (mem_erase.mp hbz).2
    exact sevro_n97_h1_apart no4 ((M.mem_neighborFinset x a).mp ha) ((M.mem_neighborFinset x b).mp hb)
      ((M.mem_neighborFinset a z).mp haz) ((M.mem_neighborFinset b z).mp hbz) hab hzx rfl
  have size : ∀ p ∈ M.neighborFinset x, (next p).card = 3 := by
    intro p hp
    have hx := (M.mem_neighborFinset p x).mpr ((M.mem_neighborFinset x p).mp hp).symm
    rw [show next p = _ from rfl, card_erase_of_mem hx, card_neighborFinset_eq_degree, reg p]
  rw [sevro_n97_h1_N2, card_biUnion d, sum_const_nat size, card_neighborFinset_eq_degree, reg x]

private lemma sevro_n97_h1_N3_disjoint_N1 (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    Disjoint (sevro_n97_h1_N3 M x) (M.neighborFinset x) := by
  refine disjoint_left.mpr fun w hw3 hw1 => ?_
  obtain ⟨z, hz2, zw, hne⟩ := (mem_filter.mp hw3).2
  obtain ⟨zx, p, xp, pz⟩ := (sevro_n97_h1_mem_N2_iff x z).mp hz2
  have xw : M.Adj x w := (M.mem_neighborFinset _ _).mp hw1
  exact no4 (sevro_n97_h1_shortSquare xp pz zw xw.symm zx.symm (hne p xp pz).symm)

private lemma sevro_n97_h1_x_not_mem_N3 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (x : V) :
    x ∉ sevro_n97_h1_N3 M x := by
  intro hx
  obtain ⟨z, hz2, zx, _⟩ := (mem_filter.mp hx).2
  obtain ⟨_, p, xp, pz⟩ := (sevro_n97_h1_mem_N2_iff x z).mp hz2
  exact tri x p z xp pz zx

private lemma sevro_n97_h1_sum_D_eq_36 (reg : M.IsRegularOfDegree 4)
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    ∑ w ∈ sevro_n97_h1_N3 M x, (sevro_n97_h1_D M x w).card = 36 := by
  have hrel : ∀ w ∈ sevro_n97_h1_N3 M x, (sevro_n97_h1_D M x w).card = ((sevro_n97_h1_N2 M x).bipartiteBelow M.Adj w).card := by
    intro w _
    congr 1; ext z
    simp [sevro_n97_h1_D, Finset.bipartiteBelow, M.mem_neighborFinset, adj_comm, and_comm]
  rw [sum_congr rfl hrel, ← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow M.Adj]
  have hdeg : ∀ z ∈ sevro_n97_h1_N2 M x, ((sevro_n97_h1_N3 M x).bipartiteAbove M.Adj z).card = 3 := by
    intro z hz
    obtain ⟨zx, p, xp, pz⟩ := (sevro_n97_h1_mem_N2_iff x z).mp hz
    have heq : (sevro_n97_h1_N3 M x).bipartiteAbove M.Adj z = (M.neighborFinset z).erase p := by
      ext w
      simp only [Finset.bipartiteAbove, mem_filter, mem_erase, M.mem_neighborFinset]
      constructor
      · rintro ⟨hw3, zw⟩
        refine ⟨?_, zw⟩
        intro rfl
        exact (disjoint_left.mp (sevro_n97_h1_N3_disjoint_N1 no4 x) hw3) ((M.mem_neighborFinset _ _).mpr xp)
      · rintro ⟨wp, zw⟩
        refine ⟨mem_filter.mpr ⟨mem_univ _, z, hz, zw, fun q xq qz => ?_⟩, zw⟩
        have : q = p := sevro_n97_h1_uniqueCommon no4 zx.symm xq qz.symm xp pz.symm
        exact this ▸ wp
    rw [heq, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr pz.symm),
      card_neighborFinset_eq_degree, reg z]
  rw [sum_const_nat hdeg, sevro_n97_h1_N2_card reg no4 x]

/-- Ordered edges inside sevro_n97_h1_N2(x) (each corresponds to an oriented C5 through x). -/
private noncomputable def sevro_n97_h1_E2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset (V × V) :=
  (univ ×ˢ univ).filter fun p : V × V =>
    (∃ u, M.Adj x u ∧ M.Adj u p.1 ∧ p.1 ≠ x) ∧
    (∃ u, M.Adj x u ∧ M.Adj u p.2 ∧ p.2 ≠ x) ∧
    M.Adj p.1 p.2

omit [Fintype V] [DecidableRel M.Adj] in
/-- Build cycleGraph 7 ⊑ M from 7 pairwise distinct vertices forming a 7-cycle. -/
private lemma sevro_n97_h1_cycle7_of_vertices {v0 v1 v2 v3 v4 v5 v6 : V}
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

private noncomputable def sevro_n97_h1_triples (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  univ.filter fun t : V × V × V =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ x ∧ t.2.1 ≠ x ∧ ¬ M.Adj x t.2.2 ∧
    (∃ p, M.Adj x p ∧ M.Adj p t.1) ∧ (∃ p, M.Adj x p ∧ M.Adj p t.2.1) ∧
    M.Adj t.1 t.2.2 ∧ M.Adj t.2.1 t.2.2

private noncomputable def sevro_n97_h1_heavy (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ (sevro_n97_h1_D M x w).card

private lemma sevro_n97_h1_mem_three (no4 : ¬ cycleGraph 4 ⊑ M) (x w : V) :
    w ∈ sevro_n97_h1_N3 M x ↔ ¬ M.Adj x w ∧ (sevro_n97_h1_D M x w).Nonempty := by
  constructor
  · intro h
    obtain ⟨z, hz, zw, _⟩ := (mem_filter.mp h).2
    exact ⟨fun e => disjoint_left.mp (sevro_n97_h1_N3_disjoint_N1 no4 x) h
      ((M.mem_neighborFinset _ _).mpr e),
      z, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr zw.symm, hz⟩⟩
  · rintro ⟨hn, z, hz⟩
    obtain ⟨hw, h2⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, z, h2, ((M.mem_neighborFinset _ _).mp hw).symm,
      fun p xp _ eq => hn (eq.symm ▸ xp)⟩

private lemma sevro_n97_h1_triple_iff (no4 : ¬ cycleGraph 4 ⊑ M) (x a b w : V) :
    (a, b, w) ∈ sevro_n97_h1_triples M x ↔ w ∈ sevro_n97_h1_N3 M x ∧ (a, b) ∈ (sevro_n97_h1_D M x w).offDiag := by
  constructor
  · intro h
    obtain ⟨_, hab, ha, hb, hn, pa, pb, aw, bw⟩ := mem_filter.mp h
    have h₁ : a ∈ sevro_n97_h1_D M x w := mem_inter.mpr
      ⟨(M.mem_neighborFinset _ _).mpr aw.symm, (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨ha, pa⟩⟩
    have h₂ : b ∈ sevro_n97_h1_D M x w := mem_inter.mpr
      ⟨(M.mem_neighborFinset _ _).mpr bw.symm, (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨hb, pb⟩⟩
    exact ⟨(sevro_n97_h1_mem_three no4 x w).mpr ⟨hn, a, h₁⟩, mem_offDiag.mpr ⟨h₁, h₂, hab⟩⟩
  · rintro ⟨hw, hp⟩
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
    obtain ⟨wa, a2⟩ := mem_inter.mp ha
    obtain ⟨wb, b2⟩ := mem_inter.mp hb
    obtain ⟨ax, pa⟩ := (sevro_n97_h1_mem_N2_iff _ _).mp a2
    obtain ⟨bx, pb⟩ := (sevro_n97_h1_mem_N2_iff _ _).mp b2
    exact mem_filter.mpr ⟨mem_univ _, hab, ax, bx, ((sevro_n97_h1_mem_three no4 x w).mp hw).1,
      pa, pb, ((M.mem_neighborFinset _ _).mp wa).symm,
      ((M.mem_neighborFinset _ _).mp wb).symm⟩

private lemma sevro_n97_h1_triple_count (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (sevro_n97_h1_triples M x).card = sevro_n97_h1_c6Ord M x := by
  let F := fun w : V => ((sevro_n97_h1_D M x w).offDiag).image fun p => (p.1, p.2, w)
  have eq : sevro_n97_h1_triples M x = (sevro_n97_h1_N3 M x).biUnion F := by
    ext ⟨a, b, w⟩
    rw [sevro_n97_h1_triple_iff no4]
    constructor
    · rintro ⟨hw, hp⟩
      exact mem_biUnion.mpr ⟨w, hw, mem_image.mpr ⟨(a,b), hp, rfl⟩⟩
    · intro h
      obtain ⟨v, hv, hf⟩ := mem_biUnion.mp h
      obtain ⟨⟨c,d⟩, hp, he⟩ := mem_image.mp hf
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨hv, hp⟩
  have disj : (sevro_n97_h1_N3 M x : Set V).PairwiseDisjoint F := by
    intro v _ w _ ne
    refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨p, _, rfl⟩ := mem_image.mp ht
    obtain ⟨q, _, h⟩ := mem_image.mp hu
    exact ne (congrArg (fun u => u.2.2) h).symm
  rw [eq, card_biUnion disj, sevro_n97_h1_c6Ord]
  refine sum_congr rfl fun w _ => ?_
  dsimp only [F]
  rw [card_image_of_injective _ (fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
  rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private noncomputable def sevro_n97_h1_full (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  univ.filter fun w => ¬ M.Adj x w ∧ 4 ≤ (sevro_n97_h1_D M x w).card

private lemma sevro_n97_h1_cuts (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    sevro_n97_h1_heavy M x = (sevro_n97_h1_N3 M x).filter (fun w => 3 ≤ (sevro_n97_h1_D M x w).card) ∧
    sevro_n97_h1_full M x = (sevro_n97_h1_N3 M x).filter (fun w => 4 ≤ (sevro_n97_h1_D M x w).card) := by
  constructor
  · ext w
    simp only [sevro_n97_h1_heavy, mem_filter, mem_univ, true_and, sevro_n97_h1_mem_three no4]
    constructor
    · rintro ⟨hn, hd⟩
      exact ⟨⟨hn, card_pos.mp (by omega)⟩, hd⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  · ext w
    simp only [sevro_n97_h1_full, mem_filter, mem_univ, true_and, sevro_n97_h1_mem_three no4]
    constructor
    · rintro ⟨hn, hd⟩
      exact ⟨⟨hn, card_pos.mp (by omega)⟩, hd⟩
    · exact fun h => ⟨h.1.1, h.2⟩

private lemma sevro_n97_h1_three_lower (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    72 + 2 * (sevro_n97_h1_heavy M x).card + 4 * (sevro_n97_h1_full M x).card ≤ 2 * (sevro_n97_h1_N3 M x).card + (sevro_n97_h1_triples M x).card := by
  obtain ⟨eq, eq'⟩ := sevro_n97_h1_cuts no4 x
  have hpt : ∀ w ∈ sevro_n97_h1_N3 M x, 2 * (sevro_n97_h1_D M x w).card +
      2 * (if 3 ≤ (sevro_n97_h1_D M x w).card then 1 else 0) +
      4 * (if 4 ≤ (sevro_n97_h1_D M x w).card then 1 else 0) ≤
      2 + (sevro_n97_h1_D M x w).card * ((sevro_n97_h1_D M x w).card - 1) := by
    intro w _
    have h : (sevro_n97_h1_D M x w).card ≤ 4 :=
      (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg w])
    generalize (sevro_n97_h1_D M x w).card = d at *
    interval_cases d <;> decide
  have hs := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sevro_n97_h1_sum_D_eq_36 reg no4,
    sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl)] at hs
  rw [eq, eq', card_filter, card_filter, sevro_n97_h1_triple_count no4, sevro_n97_h1_c6Ord]
  omega

-- Last edges of walks terminating outside the second layer.
private noncomputable def sevro_n97_h1_exits (M : SimpleGraph V) [DecidableRel M.Adj] (x q : V) :=
  M.neighborFinset q \ sevro_n97_h1_N2 M x

private noncomputable def sevro_n97_h1_lasts (M : SimpleGraph V) [DecidableRel M.Adj] (x y : V) :=
  (sevro_n97_h1_N3 M x).filter fun q => y ∈ sevro_n97_h1_exits M x q

private lemma sevro_n97_h1_route_data (no4 : ¬ cycleGraph 4 ⊑ M) {x y q : V}
    (h : q ∈ sevro_n97_h1_lasts M x y) :
    ∃ p a, M.Adj x p ∧ M.Adj p a ∧ M.Adj a q ∧ M.Adj q y ∧
      x ≠ a ∧ p ≠ q ∧ a ≠ y := by
  obtain ⟨hq, hy⟩ := mem_filter.mp h
  obtain ⟨qy, yn⟩ := mem_sdiff.mp hy
  obtain ⟨hn, a, ha⟩ := (sevro_n97_h1_mem_three no4 x q).mp hq
  obtain ⟨qa, a2⟩ := mem_inter.mp ha
  obtain ⟨ax, p, xp, pa⟩ := (sevro_n97_h1_mem_N2_iff x a).mp a2
  exact ⟨p, a, xp, pa, ((M.mem_neighborFinset _ _).mp qa).symm,
    (M.mem_neighborFinset _ _).mp qy, ax.symm, fun e => hn (e ▸ xp),
    fun e => yn (e ▸ a2)⟩

private lemma sevro_n97_h1_reverse_route (no4 : ¬ cycleGraph 4 ⊑ M) {x y q : V}
    (h : q ∈ sevro_n97_h1_lasts M x y) : (sevro_n97_h1_lasts M y x).Nonempty := by
  obtain ⟨p, a, xp, pa, aq, qy, xa, pq, ay⟩ := sevro_n97_h1_route_data no4 h
  have hn : x ∉ sevro_n97_h1_N2 M y := by
    intro hx
    obtain ⟨xy, z, yz, zx⟩ := (sevro_n97_h1_mem_N2_iff y x).mp hx
    exact (mem_sdiff.mp (mem_filter.mp h).2).2
      ((sevro_n97_h1_mem_N2_iff x y).mpr ⟨xy.symm, z, zx.symm, yz.symm⟩)
  refine ⟨p, mem_filter.mpr ⟨?_, mem_sdiff.mpr
    ⟨(M.mem_neighborFinset _ _).mpr xp.symm, hn⟩⟩⟩
  exact mem_filter.mpr ⟨mem_univ _, a, (sevro_n97_h1_mem_N2_iff y a).mpr ⟨ay, q, qy.symm, aq.symm⟩,
    pa.symm, fun z yz za e => pq (e.trans (sevro_n97_h1_uniqueCommon no4 ay.symm yz za.symm qy.symm aq))⟩

-- Fixing the last edge still permits every possible first edge.
private lemma sevro_n97_h1_first_le (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x y q : V} (hq : q ∈ sevro_n97_h1_lasts M x y) :
    (sevro_n97_h1_lasts M y x).card ≤ (sevro_n97_h1_D M x q).card := by
  obtain ⟨p, a, xp, pa, aq, qy, xa, pq, ay⟩ := sevro_n97_h1_route_data no4 hq
  have hex : ∀ r ∈ sevro_n97_h1_lasts M y x, ∃ z ∈ sevro_n97_h1_D M x q, M.Adj r z ∧ M.Adj x r := by
    intro r hr
    obtain ⟨s, b, ys, sb, br, rx, yb, sr, bx⟩ := sevro_n97_h1_route_data no4 hr
    by_cases eq : r = p
    · subst r
      exact ⟨a, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr aq.symm,
        (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨xa.symm, p, xp, pa⟩⟩, pa, xp⟩
    have qs : q = s := by
      by_contra h
      exact sevro_n97_h1_noTrace tri no4 no8 xp pa aq qy ys sb br rx xa pq ay h yb sr bx eq
    subst s
    exact ⟨b, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr sb,
      (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨bx, r, rx.symm, br.symm⟩⟩, br.symm, rx.symm⟩
  let _ : Nonempty V := ⟨x⟩
  choose! f hf using hex
  refine card_le_card_of_injOn f (fun r hr => (hf r hr).1) ?_
  intro r hr s hs e
  obtain ⟨h, rz, xr⟩ := hf r hr
  obtain ⟨_, sz, xs⟩ := hf s hs
  rw [← e] at sz
  exact sevro_n97_h1_uniqueCommon no4 ((sevro_n97_h1_mem_N2_iff x (f r)).mp (mem_inter.mp h).2).1.symm
    xr rz.symm xs sz.symm

private noncomputable def sevro_n97_h1_outer (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  (sevro_n97_h1_evenReach M x).erase x \ sevro_n97_h1_N2 M x

private lemma sevro_n97_h1_pair_bound (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x y : V) :
    (sevro_n97_h1_lasts M x y).card + (sevro_n97_h1_lasts M y x).card ≤
      (if y ∈ sevro_n97_h1_outer M x then 1 else 0) + ∑ q ∈ sevro_n97_h1_lasts M x y, (sevro_n97_h1_D M x q).card := by
  by_cases h : (sevro_n97_h1_lasts M x y).Nonempty
  · obtain ⟨q, hq⟩ := h
    obtain ⟨p, a, xp, pa, aq, qy, xa, pq, _⟩ := sevro_n97_h1_route_data no4 hq
    have hmem : y ∈ sevro_n97_h1_outer M x := by
      have yx : y ≠ x := by
        intro e
        subst y
        exact no4 (sevro_n97_h1_shortSquare xp pa aq qy xa pq)
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨yx, mem_filter.mpr
        ⟨mem_univ _, .inr ⟨p, a, q, xp, pa, aq, qy⟩⟩⟩, (mem_sdiff.mp (mem_filter.mp hq).2).2⟩
    have hrest : ∑ _ ∈ (sevro_n97_h1_lasts M x y).erase q, (1 : ℕ) ≤
        ∑ r ∈ (sevro_n97_h1_lasts M x y).erase q, (sevro_n97_h1_D M x r).card := by
      refine sum_le_sum fun r hr => ?_
      exact card_pos.mpr ((sevro_n97_h1_mem_three no4 x r).mp (mem_filter.mp (mem_erase.mp hr).2).1).2
    rw [sum_const_nat (m := 1) (fun _ _ => rfl), mul_one, card_erase_of_mem hq] at hrest
    have hf := sevro_n97_h1_first_le tri no4 no8 hq
    rw [if_pos hmem, ← sum_erase_add _ _ hq]
    omega
  · have h' : ¬ (sevro_n97_h1_lasts M y x).Nonempty := fun ⟨_, hr⟩ => h (sevro_n97_h1_reverse_route no4 hr)
    rw [not_nonempty_iff_eq_empty.mp h, not_nonempty_iff_eq_empty.mp h']
    simp

private lemma sevro_n97_h1_outer_card (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (sevro_n97_h1_outer M x).card + 13 = (sevro_n97_h1_evenReach M x).card := by
  have sub : sevro_n97_h1_N2 M x ⊆ (sevro_n97_h1_evenReach M x).erase x := by
    intro z hz
    obtain ⟨zx, p, xp, pz⟩ := (sevro_n97_h1_mem_N2_iff x z).mp hz
    exact mem_erase.mpr ⟨zx, mem_filter.mpr ⟨mem_univ _, .inr ⟨p, x, p, xp, xp.symm, xp, pz⟩⟩⟩
  have h := card_sdiff_add_card_inter ((sevro_n97_h1_evenReach M x).erase x) (sevro_n97_h1_N2 M x)
  have hx : x ∈ sevro_n97_h1_evenReach M x := mem_filter.mpr ⟨mem_univ _, .inl rfl⟩
  rw [inter_eq_right.mpr sub, sevro_n97_h1_N2_card reg no4 x, card_erase_of_mem hx] at h
  unfold sevro_n97_h1_outer
  omega

private lemma sevro_n97_h1_sum_lasts (x : V) (f : V → ℕ) :
    (∑ y : V, ∑ q ∈ sevro_n97_h1_lasts M x y, f q) =
      ∑ q ∈ sevro_n97_h1_N3 M x, (sevro_n97_h1_exits M x q).card * f q := by
  simp only [sevro_n97_h1_lasts, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, show univ.filter (fun y => y ∈ sevro_n97_h1_exits M x q) = sevro_n97_h1_exits M x q by ext; simp,
    sum_const, smul_eq_mul]

private lemma sevro_n97_h1_exit_card (reg : M.IsRegularOfDegree 4) (x q : V) :
    (sevro_n97_h1_exits M x q).card + (sevro_n97_h1_D M x q).card = 4 := by
  unfold sevro_n97_h1_exits sevro_n97_h1_D
  rw [card_sdiff_add_card_inter, card_neighborFinset_eq_degree, reg q]

private lemma sevro_n97_h1_lasts_counts (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    ((∑ y : V, (sevro_n97_h1_lasts M x y).card) + 36 = 4 * (sevro_n97_h1_N3 M x).card) ∧
    ((∑ y : V, ∑ q ∈ sevro_n97_h1_lasts M x y, (sevro_n97_h1_D M x q).card) + (sevro_n97_h1_triples M x).card = 108) := by
  constructor
  · have h := sevro_n97_h1_sum_lasts (M := M) x (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one] at h
    rw [h, ← sevro_n97_h1_sum_D_eq_36 reg no4 x, ← sum_add_distrib,
      sum_const_nat (m := 4) (fun q _ => sevro_n97_h1_exit_card reg x q), mul_comm]
  · rw [sevro_n97_h1_sum_lasts, sevro_n97_h1_triple_count no4, sevro_n97_h1_c6Ord, ← sum_add_distrib]
    have step : ∀ q ∈ sevro_n97_h1_N3 M x, (sevro_n97_h1_exits M x q).card * (sevro_n97_h1_D M x q).card +
        (sevro_n97_h1_D M x q).card * ((sevro_n97_h1_D M x q).card - 1) = 3 * (sevro_n97_h1_D M x q).card := by
      intro q hq
      have hd := card_pos.mpr ((sevro_n97_h1_mem_three no4 x q).mp hq).2
      have he := sevro_n97_h1_exit_card reg x q
      rw [mul_comm (sevro_n97_h1_D M x q).card, ← add_mul,
        show (sevro_n97_h1_exits M x q).card + ((sevro_n97_h1_D M x q).card - 1) = 3 by omega]
    rw [sum_congr rfl step, ← mul_sum, sevro_n97_h1_sum_D_eq_36 reg no4 x]
    norm_num

private lemma sevro_n97_h1_even_lower (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) :
    121 * Fintype.card V + 8 * (∑ x : V, (sevro_n97_h1_heavy M x).card) +
      16 * (∑ x : V, (sevro_n97_h1_full M x).card) ≤
      (∑ x : V, (sevro_n97_h1_evenReach M x).card) + 3 * ∑ x : V, (sevro_n97_h1_triples M x).card := by
  have local_bound : ∀ x : V, 121 + 8 * (sevro_n97_h1_heavy M x).card + 16 * (sevro_n97_h1_full M x).card + (∑ y : V, (sevro_n97_h1_lasts M y x).card) ≤
      (sevro_n97_h1_evenReach M x).card + 3 * (sevro_n97_h1_triples M x).card + (∑ y : V, (sevro_n97_h1_lasts M x y).card) := by
    intro x
    have hs := sum_le_sum (fun y (_ : y ∈ (univ : Finset V)) => sevro_n97_h1_pair_bound tri no4 no8 x y)
    rw [sum_add_distrib, sum_add_distrib, ← card_filter,
      show univ.filter (fun y => y ∈ sevro_n97_h1_outer M x) = sevro_n97_h1_outer M x by ext; simp] at hs
    obtain ⟨ha, hb⟩ := sevro_n97_h1_lasts_counts reg no4 x
    have hc := sevro_n97_h1_outer_card reg no4 x
    have hd := sevro_n97_h1_three_lower reg no4 x
    omega
  have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => local_bound x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hs
  have eq : (∑ x : V, ∑ y : V, (sevro_n97_h1_lasts M y x).card) =
      ∑ y : V, ∑ x : V, (sevro_n97_h1_lasts M y x).card := sum_comm
  omega

private lemma sevro_n97_h1_dense_overlap (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) :
    322 * Fintype.card V + 18 * (∑ x, (sevro_n97_h1_heavy M x).card) ≤
      2 * (Fintype.card V * Fintype.card V) + 7 * (∑ x, (sevro_n97_h1_triples M x).card) +
        2 * ∑ x, (sevro_n97_h1_evenReach M x ∩ (M.neighborFinset x ∪ sevro_n97_h1_N3 M x)).card := by
  have he := sevro_n97_h1_even_lower reg tri no4 no8
  have per : ∀ x : V, (sevro_n97_h1_evenReach M x).card + 4 + (sevro_n97_h1_N3 M x).card ≤
      Fintype.card V + (sevro_n97_h1_evenReach M x ∩ (M.neighborFinset x ∪ sevro_n97_h1_N3 M x)).card := by
    intro x
    have hU : (M.neighborFinset x ∪ sevro_n97_h1_N3 M x).card = 4 + (sevro_n97_h1_N3 M x).card := by
      rw [card_union_of_disjoint (sevro_n97_h1_N3_disjoint_N1 no4 x).symm,
        card_neighborFinset_eq_degree, reg x]
    have h₁ := card_le_univ (sevro_n97_h1_evenReach M x ∪ (M.neighborFinset x ∪ sevro_n97_h1_N3 M x))
    have h₂ := card_union_add_card_inter (sevro_n97_h1_evenReach M x) (M.neighborFinset x ∪ sevro_n97_h1_N3 M x)
    omega
  have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  have ht := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => sevro_n97_h1_three_lower reg no4 x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hs ht
  omega

end Counting

section Packing

variable {V : Type} {M : SimpleGraph V}

private structure sevro_n97_h1_Rules (M : SimpleGraph V) : Prop where
  tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a
  no4 : ¬ cycleGraph 4 ⊑ M
  no7 : ¬ cycleGraph 7 ⊑ M
  no8 : ¬ cycleGraph 8 ⊑ M

private lemma sevro_n97_h1_far (R : sevro_n97_h1_Rules M) {a b c d : V} (ab : M.Adj a b) (bc : M.Adj b c)
    (cd : M.Adj c d) : a ≠ d := by
  rintro rfl
  exact R.tri _ _ _ ab bc cd

private lemma sevro_n97_h1_seven (R : sevro_n97_h1_Rules M) {a b c d e f g : V}
    (ab : M.Adj a b) (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e)
    (ef : M.Adj e f) (fg : M.Adj f g) (ga : M.Adj g a)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f)
    (eg : e ≠ g) (fa : f ≠ a) (gb : g ≠ b) : False :=
  R.no7 (sevro_n97_h1_cycle7_of_vertices ab bc cd de ef fg ga ac (sevro_n97_h1_far R ab bc cd)
    (sevro_n97_h1_far R ef fg ga).symm fa.symm bd (sevro_n97_h1_far R bc cd de) (sevro_n97_h1_far R fg ga ab).symm gb.symm
    ce (sevro_n97_h1_far R cd de ef) (sevro_n97_h1_far R ga ab bc).symm df (sevro_n97_h1_far R de ef fg) eg)

private structure sevro_n97_h1_Pent (M : SimpleGraph V) where
  a : V
  b : V
  c : V
  d : V
  e : V
  ab : M.Adj a b
  bc : M.Adj b c
  cd : M.Adj c d
  de : M.Adj d e
  ea : M.Adj e a
  ac : a ≠ c
  bd : b ≠ d
  ce : c ≠ e
  da : d ≠ a
  eb : e ≠ b

private lemma sevro_n97_h1_pent_eq {f g : sevro_n97_h1_Pent M} (a : f.a = g.a) (b : f.b = g.b) (c : f.c = g.c)
    (d : f.d = g.d) (e : f.e = g.e) : f = g := by
  cases f
  cases g
  dsimp only at a b c d e
  subst_vars
  rfl

private noncomputable abbrev sevro_n97_h1_pentFinite (M : SimpleGraph V) [Fintype V] : Fintype (sevro_n97_h1_Pent M) :=
  Fintype.ofInjective (fun f : sevro_n97_h1_Pent M => (f.a, f.b, f.c, f.d, f.e)) (by
    intro f g h
    simp only [Prod.mk.injEq] at h
    exact sevro_n97_h1_pent_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

private def sevro_n97_h1_rot : sevro_n97_h1_Pent M ≃ sevro_n97_h1_Pent M where
  toFun f := ⟨f.b, f.c, f.d, f.e, f.a, f.bc, f.cd, f.de, f.ea, f.ab,
    f.bd, f.ce, f.da, f.eb, f.ac⟩
  invFun f := ⟨f.e, f.a, f.b, f.c, f.d, f.ea, f.ab, f.bc, f.cd, f.de,
    f.eb, f.ac, f.bd, f.ce, f.da⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sevro_n97_h1_front (f : sevro_n97_h1_Pent M) := (f.a, f.c)

private def sevro_n97_h1_shared (f : sevro_n97_h1_Pent M) : Prop :=
  ∃ u v, M.Adj f.c u ∧ M.Adj u v ∧ M.Adj v f.a ∧ u ≠ f.d ∧ v ≠ f.e

private lemma sevro_n97_h1_next_excl (R : sevro_n97_h1_Rules M) (f : sevro_n97_h1_Pent M) (h : sevro_n97_h1_shared f) :
    ¬ sevro_n97_h1_shared (sevro_n97_h1_rot f) := by
  obtain ⟨u, v, cu, uv, va, ud, _⟩ := h
  rintro ⟨i, j, di, ij, jb, _, ja⟩
  exact sevro_n97_h1_noTrace R.tri R.no4 R.no8 va.symm uv.symm cu.symm f.cd di ij jb f.ab.symm
    (sevro_n97_h1_far R f.ab f.bc cu) (sevro_n97_h1_far R va f.ab f.bc) ud
    (sevro_n97_h1_far R f.bc.symm jb.symm ij.symm) (sevro_n97_h1_far R f.cd.symm f.bc.symm jb.symm)
    (sevro_n97_h1_far R di.symm f.cd.symm f.bc.symm) ja (sevro_n97_h1_far R f.bc cu uv)

private lemma sevro_n97_h1_second_excl (R : sevro_n97_h1_Rules M) (f : sevro_n97_h1_Pent M) (h : sevro_n97_h1_shared f) :
    ¬ sevro_n97_h1_shared (sevro_n97_h1_rot (sevro_n97_h1_rot f)) := by
  obtain ⟨u, v, cu, uv, va, _, ve⟩ := h
  rintro ⟨i, j, ei, ij, jc, ia, _⟩
  change M.Adj f.e i at ei
  change M.Adj j f.c at jc
  have cv := sevro_n97_h1_far R f.bc.symm f.ab.symm va.symm
  have ua := sevro_n97_h1_far R cu.symm f.bc.symm f.ab.symm
  have ej := sevro_n97_h1_far R f.de.symm f.cd.symm jc.symm
  have ic := sevro_n97_h1_far R ei.symm f.de.symm f.cd.symm
  by_cases eq : j = u
  · subst j
    exact sevro_n97_h1_noTrace R.tri R.no4 R.no8 f.bc.symm f.ab.symm va.symm uv.symm ij.symm
      ei.symm f.de.symm f.cd.symm f.ac.symm (sevro_n97_h1_far R f.bc cu uv) ua.symm
      (sevro_n97_h1_far R va f.ea.symm ei) ej.symm (sevro_n97_h1_far R ij cu.symm f.cd) f.ce.symm f.bd.symm
  exact sevro_n97_h1_seven R cu uv va f.ea.symm ei ij jc cv ua ve ia.symm ej ic eq

-- A sevro_n97_h1_shared turn is the only one of its kind on this pentagon.
private noncomputable def sevro_n97_h1_mark (f : sevro_n97_h1_Pent M) : ℕ := if sevro_n97_h1_shared f then 1 else 0

private lemma sevro_n97_h1_incompatible {f g : sevro_n97_h1_Pent M} (h : sevro_n97_h1_shared f → ¬ sevro_n97_h1_shared g) :
    sevro_n97_h1_mark f + sevro_n97_h1_mark g ≤ 1 := by
  unfold sevro_n97_h1_mark
  by_cases hf : sevro_n97_h1_shared f
  · simp [hf, h hf]
  · rw [if_neg hf]
    split <;> decide

private lemma sevro_n97_h1_five_numbers {a b c d e : ℕ}
    (ab : a + b ≤ 1) (ac : a + c ≤ 1) (bc : b + c ≤ 1)
    (bd : b + d ≤ 1) (cd : c + d ≤ 1) (ce : c + e ≤ 1)
    (de : d + e ≤ 1) (da : d + a ≤ 1) (ea : e + a ≤ 1) (eb : e + b ≤ 1) :
    a + b + c + d + e ≤ 1 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0 <;> omega
    · omega
  · omega

private lemma sevro_n97_h1_one_mark (R : sevro_n97_h1_Rules M) (f : sevro_n97_h1_Pent M) :
    sevro_n97_h1_mark f + sevro_n97_h1_mark (sevro_n97_h1_rot f) + sevro_n97_h1_mark (sevro_n97_h1_rot (sevro_n97_h1_rot f)) + sevro_n97_h1_mark (sevro_n97_h1_rot.symm (sevro_n97_h1_rot.symm f)) +
      sevro_n97_h1_mark (sevro_n97_h1_rot.symm f) ≤ 1 := by
  apply sevro_n97_h1_five_numbers
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_next_excl R f)
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_second_excl R f)
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_next_excl R (sevro_n97_h1_rot f))
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_second_excl R (sevro_n97_h1_rot f))
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_next_excl R (sevro_n97_h1_rot (sevro_n97_h1_rot f)))
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_second_excl R (sevro_n97_h1_rot (sevro_n97_h1_rot f)))
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_next_excl R (sevro_n97_h1_rot.symm (sevro_n97_h1_rot.symm f)))
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_second_excl R (sevro_n97_h1_rot.symm (sevro_n97_h1_rot.symm f)))
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_next_excl R (sevro_n97_h1_rot.symm f))
  · exact sevro_n97_h1_incompatible (sevro_n97_h1_second_excl R (sevro_n97_h1_rot.symm f))

private lemma sevro_n97_h1_shift_sum [Fintype (sevro_n97_h1_Pent M)] (g : sevro_n97_h1_Pent M → ℕ) :
    (∑ f : sevro_n97_h1_Pent M, g (sevro_n97_h1_rot f)) = ∑ f : sevro_n97_h1_Pent M, g f :=
  Equiv.sum_comp sevro_n97_h1_rot g

private lemma sevro_n97_h1_back_sum [Fintype (sevro_n97_h1_Pent M)] (g : sevro_n97_h1_Pent M → ℕ) :
    (∑ f : sevro_n97_h1_Pent M, g (sevro_n97_h1_rot.symm f)) = ∑ f : sevro_n97_h1_Pent M, g f :=
  Equiv.sum_comp sevro_n97_h1_rot.symm g

private lemma sevro_n97_h1_marks_bound [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) :
    5 * (∑ f : sevro_n97_h1_Pent M, sevro_n97_h1_mark f) ≤ Fintype.card (sevro_n97_h1_Pent M) := by
  have h := sum_le_sum (fun f (_ : f ∈ (univ : Finset (sevro_n97_h1_Pent M))) => sevro_n97_h1_one_mark R f)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at h
  rw [sevro_n97_h1_shift_sum (fun f : sevro_n97_h1_Pent M => sevro_n97_h1_mark (sevro_n97_h1_rot f)), sevro_n97_h1_back_sum (fun f : sevro_n97_h1_Pent M => sevro_n97_h1_mark (sevro_n97_h1_rot.symm f)),
    sevro_n97_h1_shift_sum (M := M) sevro_n97_h1_mark, sevro_n97_h1_back_sum (M := M) sevro_n97_h1_mark] at h
  omega

private lemma sevro_n97_h1_count_by {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (p : α → β)
    (hp : ∀ x ∈ s, p x ∈ t) :
    (∑ y ∈ t, (s.filter fun x => p x = y).card) = s.card := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ s, (1 : ℕ) := by
      refine sum_congr rfl fun x hx => ?_
      simp [hp x hx]
    _ = _ := by simp

private lemma sevro_n97_h1_same_turn (R : sevro_n97_h1_Rules M) {f g : sevro_n97_h1_Pent M} (h : sevro_n97_h1_front f = sevro_n97_h1_front g)
    (ne : f ≠ g) : f.d ≠ g.d ∧ sevro_n97_h1_shared f := by
  have a : f.a = g.a := congrArg Prod.fst h
  have c : f.c = g.c := congrArg Prod.snd h
  have b := sevro_n97_h1_uniqueCommon R.no4 f.ac f.ab f.bc.symm (a.symm ▸ g.ab) (c.symm ▸ g.bc.symm)
  have dd : f.d ≠ g.d := by
    intro d
    have e := sevro_n97_h1_uniqueCommon R.no4 f.da f.de f.ea.symm (d.symm ▸ g.de) (a.symm ▸ g.ea.symm)
    exact ne (sevro_n97_h1_pent_eq a b c d e)
  have ee : f.e ≠ g.e := by
    intro e
    exact dd (sevro_n97_h1_uniqueCommon R.no4 f.ce f.cd f.de.symm (c.symm ▸ g.cd) (e.symm ▸ g.de.symm))
  exact ⟨dd, g.d, g.e, c.symm ▸ g.cd, g.de, a.symm ▸ g.ea, dd.symm, ee.symm⟩

private noncomputable def sevro_n97_h1_turns (M : SimpleGraph V) [Fintype (sevro_n97_h1_Pent M)] : Finset (V × V) :=
  univ.image (sevro_n97_h1_front (M := M))

-- If two sevro_n97_h1_turns at b have the same first edge, the two pentagons
-- must agree one step further back, or their union contains an octagon.
private lemma sevro_n97_h1_fork (R : sevro_n97_h1_Rules M) {f g : sevro_n97_h1_Pent M}
    (a : f.a = g.a) (b : f.b = g.b) (c : f.c ≠ g.c) :
    f.e = g.e ∧ sevro_n97_h1_shared (sevro_n97_h1_rot.symm f) := by
  have av : M.Adj f.a g.e := a.symm ▸ g.ea.symm
  have zb : M.Adj g.c f.b := b.symm ▸ g.bc.symm
  have e : f.e = g.e := by
    by_contra ne
    exact sevro_n97_h1_noTrace R.tri R.no4 R.no8 f.bc f.cd f.de f.ea av g.de.symm g.cd.symm zb
      f.bd f.ce f.da ne (a.symm ▸ g.da.symm) g.ce.symm (b.symm ▸ g.bd.symm) c.symm
  have d : f.d ≠ g.d := by
    intro eq
    exact c (sevro_n97_h1_uniqueCommon R.no4 f.bd f.bc f.cd.symm zb.symm (eq.symm ▸ g.cd.symm))
  exact ⟨e, g.c, g.d, zb.symm, g.cd, (show M.Adj g.d f.e from e.symm ▸ g.de), c.symm, d.symm⟩

private lemma sevro_n97_h1_other_arm {s : Finset V} (hs : 3 ≤ s.card) (p q : V) :
    ∃ r ∈ s, r ≠ p ∧ r ≠ q := by
  by_contra! h
  have sub : s ⊆ {p, q} := by
    intro r hr
    by_cases e : r = p
    · exact mem_insert.mpr (.inl e)
    · exact mem_insert.mpr (.inr (mem_singleton.mpr (h r hr e)))
  have hle := (card_le_card sub).trans (card_insert_le p {q})
  rw [card_singleton] at hle
  omega

variable [Fintype V] [DecidableRel M.Adj]

private lemma sevro_n97_h1_pent_at [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) (x : V) :
    (sevro_n97_h1_E2 M x).card ≤ (univ.filter fun f : sevro_n97_h1_Pent M => f.a = x).card := by
  let s := univ.filter fun f : sevro_n97_h1_Pent M => f.a = x
  have sub : sevro_n97_h1_E2 M x ⊆ s.image (fun f => (f.c, f.d)) := by
    rintro ⟨c, d⟩ h
    obtain ⟨_, ⟨b, xb, bc, cx⟩, ⟨e, xe, ed, dx⟩, cd⟩ := mem_filter.mp h
    have bd : b ≠ d := sevro_n97_h1_far R xb.symm xe ed
    have ce : c ≠ e := sevro_n97_h1_far R bc.symm xb.symm xe
    have eb : e ≠ b := fun eq => R.tri b c d bc cd (eq ▸ ed).symm
    let f : sevro_n97_h1_Pent M := ⟨x, b, c, d, e, xb, bc, cd, ed.symm, xe.symm, cx.symm, bd, ce, dx, eb⟩
    exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  exact (card_le_card sub).trans card_image_le

private lemma sevro_n97_h1_pent_lower [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) :
    (∑ x, (sevro_n97_h1_E2 M x).card) ≤ Fintype.card (sevro_n97_h1_Pent M) := by
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => sevro_n97_h1_pent_at R x)
  rw [sevro_n97_h1_count_by univ univ (fun f : sevro_n97_h1_Pent M => f.a) (fun _ _ => mem_univ _), card_univ] at h
  exact h

private noncomputable def sevro_n97_h1_hexTurns (M : SimpleGraph V) [DecidableRel M.Adj] :=
  univ.filter fun y : V × V => ∃ z w, (y.2, z, w) ∈ sevro_n97_h1_triples M y.1

private lemma sevro_n97_h1_reverse_size (R : sevro_n97_h1_Rules M) {x w : V} (hn : ¬ M.Adj x w) :
    (sevro_n97_h1_D M x w).card ≤ (sevro_n97_h1_D M w x).card := by
  have path (a : V) (ha : a ∈ sevro_n97_h1_D M x w) : ∃ p ∈ sevro_n97_h1_D M w x, M.Adj p a := by
    obtain ⟨wa, h⟩ := mem_inter.mp ha
    obtain ⟨_, p, xp, pa⟩ := (sevro_n97_h1_mem_N2_iff _ _).mp h
    exact ⟨p, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr xp,
      (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨fun e => hn (e ▸ xp), a,
        (M.mem_neighborFinset _ _).mp wa, pa.symm⟩⟩, pa⟩
  let _ : Nonempty V := ⟨x⟩
  choose! f hf using path
  refine card_le_card_of_injOn f (fun a ha => (hf a ha).1) ?_
  intro a ha b hb eq
  have pw := ((sevro_n97_h1_mem_N2_iff _ _).mp (mem_inter.mp (hf a ha).1).2).1
  exact sevro_n97_h1_uniqueCommon R.no4 pw (hf a ha).2
    ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1)
    (eq.symm ▸ (hf b hb).2) ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1)

private lemma sevro_n97_h1_arm {x w p : V} (h : p ∈ sevro_n97_h1_D M w x) :
    M.Adj x p ∧ p ≠ w ∧ ∃ a, M.Adj p a ∧ M.Adj a w := by
  obtain ⟨xp, h2⟩ := mem_inter.mp h
  obtain ⟨pw, a, wa, ap⟩ := (sevro_n97_h1_mem_N2_iff _ _).mp h2
  exact ⟨(M.mem_neighborFinset _ _).mp xp, pw, a, ap.symm, wa.symm⟩

private lemma sevro_n97_h1_short_side (R : sevro_n97_h1_Rules M) (f : sevro_n97_h1_Pent M) {w : V}
    (nw : ¬ M.Adj f.a w) (sw : 3 ≤ (sevro_n97_h1_D M w f.a).card)
    (he : f.e ∈ sevro_n97_h1_D M w f.a) (cw : M.Adj f.c w) : False := by
  obtain ⟨t, ht, tb, te⟩ := sevro_n97_h1_other_arm sw f.b f.e
  obtain ⟨xt, tw, u, tu, uw⟩ := sevro_n97_h1_arm ht
  obtain ⟨_, _, z, ez, zw⟩ := sevro_n97_h1_arm he
  have wd : w ≠ f.d := fun e => R.tri _ _ _ ez zw (e.symm ▸ f.de)
  exact sevro_n97_h1_seven R xt tu uw cw.symm f.cd f.de f.ea (fun e => nw (e.symm ▸ uw)) tw
    (sevro_n97_h1_apart R.no4 f.ab xt f.bc tu tb.symm f.ac.symm).symm wd f.ce f.da te.symm

private lemma sevro_n97_h1_blocked (R : sevro_n97_h1_Rules M) (f : sevro_n97_h1_Pent M) {w : V}
    (nw : ¬ M.Adj f.a w) (three : 3 ≤ (sevro_n97_h1_D M w f.a).card)
    (hb : f.b ∈ sevro_n97_h1_D M w f.a) (he : f.e ∈ sevro_n97_h1_D M w f.a) : False := by
  obtain ⟨_, bw, u, bu, uw⟩ := sevro_n97_h1_arm hb
  obtain ⟨_, ew, v, ev, vw⟩ := sevro_n97_h1_arm he
  have cu : f.c ≠ u := fun e => sevro_n97_h1_short_side R f nw three he (e.symm ▸ uw)
  let g : sevro_n97_h1_Pent M := ⟨f.a, f.e, f.d, f.c, f.b, f.ea.symm, f.de.symm, f.cd.symm,
    f.bc.symm, f.ab.symm, f.da.symm, f.ce.symm, f.bd.symm, f.ac.symm, f.eb.symm⟩
  have dv : f.d ≠ v := fun e => sevro_n97_h1_short_side R g nw three hb (by dsimp [g]; rw [e]; exact vw)
  exact sevro_n97_h1_seven R f.bc f.cd f.de ev vw uw.symm bu.symm f.bd f.ce dv ew
    (sevro_n97_h1_apart R.no4 f.ea.symm f.ab ev bu f.eb (fun e => nw (e ▸ vw))) bw.symm cu.symm

-- A projection with at most three preimages pays for its repetitions
-- whenever every member of a nonsingleton fibre has positive weight.
private lemma sevro_n97_h1_project_bound {α β : Type} [Fintype α] [DecidableEq β]
    (t : Finset β) (p : α → β) (wt : α → ℕ) (mem : ∀ f, p f ∈ t)
    (small : ∀ s : Finset α, (∀ f ∈ s, ∀ g ∈ s, p f = p g) → s.card ≤ 3)
    (pay : ∀ f g, p f = p g → f ≠ g → 1 ≤ wt f) :
    3 * Fintype.card α ≤ 3 * t.card + 2 * (∑ f, wt f) := by
  have per (y : β) : 3 * (univ.filter fun f => p f = y).card ≤
      3 + 2 * (∑ f ∈ univ.filter (fun f => p f = y), wt f) := by
    let s := univ.filter fun f => p f = y
    change 3 * s.card ≤ 3 + 2 * ∑ f ∈ s, wt f
    by_cases h : s.card ≤ 1
    · omega
    have eq : ∀ f ∈ s, ∀ g ∈ s, p f = p g :=
      fun _ hf _ hg => (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    have le := small s eq
    have hwt : ∑ _f ∈ s, (1 : ℕ) ≤ ∑ f ∈ s, wt f := by
      refine sum_le_sum fun f hf => ?_
      have he := card_erase_of_mem hf
      obtain ⟨g, hg⟩ := card_pos.mp (show 0 < (s.erase f).card by omega)
      exact pay f g (eq f hf g (mem_erase.mp hg).2) (mem_erase.mp hg).1.symm
    rw [sum_const, smul_eq_mul, mul_one] at hwt
    omega
  have total : (∑ y ∈ t, ∑ f ∈ univ.filter (fun f => p f = y), wt f) = ∑ f, wt f := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun f _ => by simp [mem f]
  have hs := sum_le_sum (fun y (_ : y ∈ t) => per y)
  rw [← mul_sum, sevro_n97_h1_count_by univ t p (fun f _ => mem f), card_univ, sum_add_distrib,
    sum_const, smul_eq_mul, ← mul_sum, total] at hs
  omega

private lemma sevro_n97_h1_turn_small (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (s : Finset (sevro_n97_h1_Pent M)) (eq : ∀ f ∈ s, ∀ g ∈ s, sevro_n97_h1_front f = sevro_n97_h1_front g) :
    s.card ≤ 3 := by
  by_cases h : s.Nonempty
  · obtain ⟨f, hf⟩ := h
    have size : ((M.neighborFinset f.c).erase f.b).card = 3 := by
      rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr f.bc.symm),
        card_neighborFinset_eq_degree, reg f.c]
    rw [← size]
    refine card_le_card_of_injOn sevro_n97_h1_Pent.d ?_ ?_
    · intro g hg
      have e := eq f hf g hg
      have a : f.a = g.a := congrArg Prod.fst e
      have c : f.c = g.c := congrArg Prod.snd e
      have b := sevro_n97_h1_uniqueCommon R.no4 f.ac f.ab f.bc.symm (a.symm ▸ g.ab) (c.symm ▸ g.bc.symm)
      rw [b, c]
      exact mem_erase.mpr ⟨g.bd.symm, (M.mem_neighborFinset _ _).mpr g.cd⟩
    intro g hg k hk d
    by_contra ne
    exact (sevro_n97_h1_same_turn R (eq g hg k hk) ne).1 d
  rw [not_nonempty_iff_eq_empty.mp h, card_empty]
  decide

private def sevro_n97_h1_firstEdge (f : sevro_n97_h1_Pent M) := (f.a, f.b)

private lemma sevro_n97_h1_edge_small (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (s : Finset (sevro_n97_h1_Pent M)) (eq : ∀ f ∈ s, ∀ g ∈ s, sevro_n97_h1_firstEdge f = sevro_n97_h1_firstEdge g) :
    s.card ≤ 3 := by
  have a (f : sevro_n97_h1_Pent M) (hf : f ∈ s) (g : sevro_n97_h1_Pent M) (hg : g ∈ s) : f.a = g.a := congrArg Prod.fst (eq f hf g hg)
  have b (f : sevro_n97_h1_Pent M) (hf : f ∈ s) (g : sevro_n97_h1_Pent M) (hg : g ∈ s) : f.b = g.b := congrArg Prod.snd (eq f hf g hg)
  by_cases h : ∃ f ∈ s, ∃ g ∈ s, f.c ≠ g.c
  · obtain ⟨f, hf, g, hg, fg⟩ := h
    have size : ((M.neighborFinset f.b).erase f.a).card = 3 := by
      rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr f.ab.symm),
        card_neighborFinset_eq_degree, reg f.b]
    rw [← size]
    refine card_le_card_of_injOn sevro_n97_h1_Pent.c ?_ ?_
    · intro k hk
      rw [a f hf k hk, b f hf k hk]
      exact mem_erase.mpr ⟨k.ac.symm, (M.mem_neighborFinset _ _).mpr k.bc⟩
    intro k hk l hl c
    by_contra ne
    have sharedBack : sevro_n97_h1_shared (sevro_n97_h1_rot.symm k) := by
      by_cases e : k.c = f.c
      · exact (sevro_n97_h1_fork R (a k hk g hg) (b k hk g hg) (fun d => fg (e.symm.trans d))).2
      exact (sevro_n97_h1_fork R (a k hk f hf) (b k hk f hf) e).2
    exact sevro_n97_h1_next_excl R (sevro_n97_h1_rot.symm k) sharedBack
      (sevro_n97_h1_same_turn R (Prod.ext (a k hk l hl) c : sevro_n97_h1_front k = sevro_n97_h1_front l) ne).2
  refine sevro_n97_h1_turn_small R reg s fun f hf g hg => Prod.ext (a f hf g hg) ?_
  by_contra ne
  exact h ⟨f, hf, g, hg, ne⟩

section PentCount
variable [Fintype (sevro_n97_h1_Pent M)]

private lemma sevro_n97_h1_turn_estimate (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4) :
    3 * Fintype.card (sevro_n97_h1_Pent M) ≤ 3 * (sevro_n97_h1_turns M).card + 2 * ∑ f : sevro_n97_h1_Pent M, sevro_n97_h1_mark f := by
  refine sevro_n97_h1_project_bound (sevro_n97_h1_turns M) sevro_n97_h1_front sevro_n97_h1_mark (fun f => mem_image.mpr ⟨f, mem_univ _, rfl⟩)
    (sevro_n97_h1_turn_small R reg) ?_
  intro f g e ne
  exact le_of_eq (by rw [sevro_n97_h1_mark, if_pos (sevro_n97_h1_same_turn R e ne).2])

private noncomputable def sevro_n97_h1_used (M : SimpleGraph V) [Fintype (sevro_n97_h1_Pent M)] :=
  univ.image (sevro_n97_h1_firstEdge (M := M))

private lemma sevro_n97_h1_edge_bound (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4) :
    3 * Fintype.card (sevro_n97_h1_Pent M) ≤
      3 * (sevro_n97_h1_used M).card + 4 * ∑ f : sevro_n97_h1_Pent M, sevro_n97_h1_mark f := by
  let t := univ.image (sevro_n97_h1_firstEdge (M := M))
  have pay (f g : sevro_n97_h1_Pent M) (e : sevro_n97_h1_firstEdge f = sevro_n97_h1_firstEdge g) (ne : f ≠ g) :
      1 ≤ sevro_n97_h1_mark f + sevro_n97_h1_mark (sevro_n97_h1_rot.symm f) := by
    have a : f.a = g.a := congrArg Prod.fst e
    have b : f.b = g.b := congrArg Prod.snd e
    unfold sevro_n97_h1_mark
    by_cases c : f.c = g.c
    · rw [if_pos (sevro_n97_h1_same_turn R (Prod.ext a c : sevro_n97_h1_front f = sevro_n97_h1_front g) ne).2]
      omega
    rw [if_pos (sevro_n97_h1_fork R a b c).2]
    omega
  have bound := sevro_n97_h1_project_bound t sevro_n97_h1_firstEdge (fun f => sevro_n97_h1_mark f + sevro_n97_h1_mark (sevro_n97_h1_rot.symm f))
    (fun f => mem_image.mpr ⟨f, mem_univ _, rfl⟩) (sevro_n97_h1_edge_small R reg) pay
  rw [sum_add_distrib, sevro_n97_h1_back_sum (M := M) sevro_n97_h1_mark] at bound
  change 3 * Fintype.card (sevro_n97_h1_Pent M) ≤ 3 * t.card + 4 * ∑ f : sevro_n97_h1_Pent M, sevro_n97_h1_mark f
  omega

end PentCount

private noncomputable def sevro_n97_h1_fee (M : SimpleGraph V) [DecidableRel M.Adj] (x a : V) :=
  ∑ w ∈ sevro_n97_h1_N3 M x, if a ∈ sevro_n97_h1_D M x w then (sevro_n97_h1_D M x w).card - 2 else 0

private lemma sevro_n97_h1_fee_bound (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4) (x : V) :
    (∑ a : V, sevro_n97_h1_fee M x a) ≤ 3 * (sevro_n97_h1_heavy M x).card + 5 * (sevro_n97_h1_full M x).card := by
  obtain ⟨h, u⟩ := sevro_n97_h1_cuts R.no4 x
  unfold sevro_n97_h1_fee
  rw [sum_comm, h, u, card_filter, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [← sum_filter, show univ.filter (fun a => a ∈ sevro_n97_h1_D M x w) = sevro_n97_h1_D M x w by ext; simp,
    sum_const, smul_eq_mul]
  have hd : (sevro_n97_h1_D M x w).card ≤ 4 :=
    (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg w])
  generalize (sevro_n97_h1_D M x w).card = d at hd ⊢
  interval_cases d <;> decide

private lemma sevro_n97_h1_fee_covers (R : sevro_n97_h1_Rules M) {x a w : V} (nw : ¬ M.Adj x w)
    (ha : a ∈ sevro_n97_h1_D M x w) : ((sevro_n97_h1_D M x w).erase a).card ≤ 1 + sevro_n97_h1_fee M x a := by
  have hw := (sevro_n97_h1_mem_three R.no4 x w).mpr ⟨nw, a, ha⟩
  have le : (if a ∈ sevro_n97_h1_D M x w then (sevro_n97_h1_D M x w).card - 2 else 0) ≤ sevro_n97_h1_fee M x a :=
    single_le_sum (f := fun z => if a ∈ sevro_n97_h1_D M x z then (sevro_n97_h1_D M x z).card - 2 else 0)
      (fun _ _ => Nat.zero_le _) hw
  rw [if_pos ha] at le
  rw [card_erase_of_mem ha]
  omega

private lemma sevro_n97_h1_same_extension (R : sevro_n97_h1_Rules M) {x a b c w v p r : V}
    (ht : (a,b,w) ∈ sevro_n97_h1_triples M x) (hu : (a,c,v) ∈ sevro_n97_h1_triples M x)
    (xp : M.Adj x p) (pb : M.Adj p b) (xr : M.Adj x r) (rc : M.Adj r c)
    (e : w ≠ v) : p = r := by
  obtain ⟨_, ab, _, bx, nxw, _, _, aw, bw⟩ := mem_filter.mp ht
  obtain ⟨_, ac, _, cx, nxv, _, _, av, cv⟩ := mem_filter.mp hu
  have pw : p ≠ w := fun h => nxw (h ▸ xp)
  have rv : r ≠ v := fun h => nxv (h ▸ xr)
  by_contra h
  exact sevro_n97_h1_noTrace R.tri R.no4 R.no8 xp pb bw aw.symm av cv.symm rc.symm xr.symm
    bx.symm pw ab.symm e ac rv.symm cx (Ne.symm h)

private lemma sevro_n97_h1_hex_fiber (R : sevro_n97_h1_Rules M) (x a : V) :
    ((sevro_n97_h1_triples M x).filter fun t => t.1 = a).card ≤
      (if (x,a) ∈ sevro_n97_h1_hexTurns M then 1 else 0) + sevro_n97_h1_fee M x a + sevro_n97_h1_fee M a x := by
  let s := (sevro_n97_h1_triples M x).filter fun t => t.1 = a
  by_cases hh : (x,a) ∈ sevro_n97_h1_hexTurns M
  · rw [if_pos hh]
    obtain ⟨b, w, ht⟩ := (mem_filter.mp hh).2
    change (a,b,w) ∈ sevro_n97_h1_triples M x at ht
    obtain ⟨_, ab, ax, _, nxw, ⟨u, xu, ua⟩, ⟨p, xp, pb⟩, aw, bw⟩ := mem_filter.mp ht
    change ¬ M.Adj x w at nxw
    change a ≠ b at ab
    have inj : Set.InjOn (fun t : V × V × V => t.2.1) (s : Set (V × V × V)) := by
      rintro ⟨i,j,k⟩ hi ⟨l,m,n⟩ hl eq
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      obtain ⟨hl, el⟩ := mem_filter.mp hl
      change i = a at ei
      change l = a at el
      change j = m at eq
      subst i l m
      obtain ⟨_, aj, _, _, _, _, _, ak, jk⟩ := mem_filter.mp hi
      obtain ⟨_, _, _, _, _, _, _, an, jn⟩ := mem_filter.mp hl
      have kn : k = n := sevro_n97_h1_uniqueCommon R.no4 aj ak jk an jn
      rw [kn]
    by_cases diff : ∃ c v, (a,c,v) ∈ sevro_n97_h1_triples M x ∧ w ≠ v
    · obtain ⟨c, v, hu, wv⟩ := diff
      obtain ⟨_, _, _, _, _, _, ⟨r, xr, rc⟩, _⟩ := mem_filter.mp hu
      have pr := sevro_n97_h1_same_extension R ht hu xp pb xr rc wv
      subst r
      have nap : ¬ M.Adj a p := fun ap => R.no4
        (sevro_n97_h1_shortSquare ap pb bw aw.symm ab (fun e => nxw (by dsimp at e; rw [← e]; exact xp)))
      have hx : x ∈ sevro_n97_h1_D M a p := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr xp.symm,
        (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨ax.symm, u, ua.symm, xu.symm⟩⟩
      have sub : s.card ≤ ((sevro_n97_h1_D M a p).erase x).card := by
        refine card_le_card_of_injOn (fun t : V × V × V => t.2.1) ?_ inj
        rintro ⟨i,j,k⟩ hi
        obtain ⟨hi, ei⟩ := mem_filter.mp hi
        change i = a at ei
        subst i
        obtain ⟨_, aj, _, jx, _, _, ⟨q, xq, qj⟩, ak, jk⟩ := mem_filter.mp hi
        have pq : p = q := by
          by_cases e : w = k
          · exact sevro_n97_h1_same_extension R hu hi xp rc xq qj (fun d => wv (e.trans d.symm))
          exact sevro_n97_h1_same_extension R ht hi xp pb xq qj e
        subst q
        exact mem_erase.mpr ⟨jx, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr qj,
          (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨aj.symm, k, ak, jk.symm⟩⟩⟩
      exact (sub.trans (sevro_n97_h1_fee_covers R nap hx)).trans (by omega)
    have ha := (mem_offDiag.mp ((sevro_n97_h1_triple_iff R.no4 x a b w).mp ht).2).1
    have sub : s.card ≤ ((sevro_n97_h1_D M x w).erase a).card := by
      refine card_le_card_of_injOn (fun t : V × V × V => t.2.1) ?_ inj
      rintro ⟨i,j,k⟩ hi
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      change i = a at ei
      subst i
      have wk : w = k := by
        by_contra ne
        exact diff ⟨j, k, hi, ne⟩
      subst k
      obtain ⟨_, hj, aj⟩ := mem_offDiag.mp ((sevro_n97_h1_triple_iff R.no4 x a j w).mp hi).2
      exact mem_erase.mpr ⟨aj.symm, hj⟩
    exact (sub.trans (sevro_n97_h1_fee_covers R nxw ha)).trans (Nat.le_add_right _ _)
  have empty : ¬ s.Nonempty := by
    rintro ⟨⟨i,j,k⟩, hi⟩
    obtain ⟨hi, ei⟩ := mem_filter.mp hi
    change i = a at ei
    subst i
    exact hh (mem_filter.mpr ⟨mem_univ _, j, k, hi⟩)
  have hzero : s.card = 0 := by rw [not_nonempty_iff_eq_empty.mp empty, card_empty]
  exact hzero.le.trans (Nat.zero_le _)

private lemma sevro_n97_h1_hex_total (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4) :
    (∑ x, (sevro_n97_h1_triples M x).card) ≤ (sevro_n97_h1_hexTurns M).card +
      6 * (∑ x, (sevro_n97_h1_heavy M x).card) + 10 * (∑ x, (sevro_n97_h1_full M x).card) := by
  have per (x : V) := sum_le_sum (fun a (_ : a ∈ (univ : Finset V)) => sevro_n97_h1_hex_fiber R x a)
  have count (x : V) :
      (∑ a : V, ((sevro_n97_h1_triples M x).filter fun t => t.1 = a).card) = (sevro_n97_h1_triples M x).card :=
    sevro_n97_h1_count_by (sevro_n97_h1_triples M x) univ Prod.fst (fun _ _ => mem_univ _)
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  simp only [count, sum_add_distrib] at h
  have ht : (∑ x : V, ∑ a : V, if (x,a) ∈ sevro_n97_h1_hexTurns M then 1 else 0) =
      (sevro_n97_h1_hexTurns M).card := by
    calc
      _ = ∑ y ∈ univ ×ˢ univ, if y ∈ sevro_n97_h1_hexTurns M then 1 else 0 := by rw [sum_product]
      _ = _ := by
        rw [← card_filter,
          show (univ ×ˢ univ).filter (fun y => y ∈ sevro_n97_h1_hexTurns M) = sevro_n97_h1_hexTurns M by ext; simp]
  have hr : (∑ x : V, ∑ a : V, sevro_n97_h1_fee M a x) = ∑ a : V, ∑ x : V, sevro_n97_h1_fee M a x := sum_comm
  have hf := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => sevro_n97_h1_fee_bound R reg x)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hf
  omega

private lemma sevro_n97_h1_overlap (R : sevro_n97_h1_Rules M) (f : sevro_n97_h1_Pent M) (h : sevro_n97_h1_front f ∈ sevro_n97_h1_hexTurns M) :
    sevro_n97_h1_shared (sevro_n97_h1_rot (sevro_n97_h1_rot f)) ∨ sevro_n97_h1_shared (sevro_n97_h1_rot.symm (sevro_n97_h1_rot.symm f)) := by
  obtain ⟨z, w, hw⟩ := (mem_filter.mp h).2
  change (f.c, z, w) ∈ sevro_n97_h1_triples M f.a at hw
  obtain ⟨_, cz, _, za, naw, _, ⟨q, aq, qz⟩, cw, zw⟩ := mem_filter.mp hw
  change f.c ≠ z at cz
  change z ≠ f.a at za
  change ¬ M.Adj f.a w at naw
  have wb : w ≠ f.b := fun e => naw (e.symm ▸ f.ab)
  have qw : q ≠ w := fun e => naw (e ▸ aq)
  by_cases eq : q = f.e
  · subst q
    exact .inl ⟨z, w, qz, zw, cw.symm, za, wb⟩
  by_cases ed : f.d = w
  · have qb : q ≠ f.b := by
      intro e
      exact R.no4 (sevro_n97_h1_shortSquare (e.symm ▸ f.bc) cw zw.symm qz.symm qw cz)
    exact .inr ⟨q, z, aq, qz, (show M.Adj z f.d from ed.symm ▸ zw), qb, cz.symm⟩
  exact (sevro_n97_h1_seven R f.cd f.de f.ea aq qz zw cw.symm f.ce f.da (Ne.symm eq) za.symm qw cz.symm
    (Ne.symm ed)).elim

section Intersection
variable [Fintype (sevro_n97_h1_Pent M)]

private lemma sevro_n97_h1_overlap_bound (R : sevro_n97_h1_Rules M) :
    (sevro_n97_h1_turns M ∩ sevro_n97_h1_hexTurns M).card ≤ 2 * ∑ f : sevro_n97_h1_Pent M, sevro_n97_h1_mark f := by
  let s := univ.filter fun f : sevro_n97_h1_Pent M => sevro_n97_h1_front f ∈ sevro_n97_h1_hexTurns M
  have sub : sevro_n97_h1_turns M ∩ sevro_n97_h1_hexTurns M ⊆ s.image sevro_n97_h1_front := by
    intro y hy
    obtain ⟨ht, hh⟩ := mem_inter.mp hy
    obtain ⟨f, _, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩
  refine ((card_le_card sub).trans card_image_le).trans ?_
  have per (f : sevro_n97_h1_Pent M) : (if sevro_n97_h1_front f ∈ sevro_n97_h1_hexTurns M then 1 else 0) ≤
      sevro_n97_h1_mark (sevro_n97_h1_rot (sevro_n97_h1_rot f)) + sevro_n97_h1_mark (sevro_n97_h1_rot.symm (sevro_n97_h1_rot.symm f)) := by
    split
    next h =>
      rcases sevro_n97_h1_overlap R f h with he | he
      · unfold sevro_n97_h1_mark
        rw [if_pos he]
        omega
      · unfold sevro_n97_h1_mark
        rw [if_pos he]
        omega
    next => exact Nat.zero_le _
  have h := sum_le_sum (fun f (_ : f ∈ (univ : Finset (sevro_n97_h1_Pent M))) => per f)
  rw [← card_filter, sum_add_distrib, sevro_n97_h1_shift_sum (fun f : sevro_n97_h1_Pent M => sevro_n97_h1_mark (sevro_n97_h1_rot f)),
    sevro_n97_h1_back_sum (fun f : sevro_n97_h1_Pent M => sevro_n97_h1_mark (sevro_n97_h1_rot.symm f)), sevro_n97_h1_shift_sum (M := M) sevro_n97_h1_mark, sevro_n97_h1_back_sum (M := M) sevro_n97_h1_mark,
    ← two_mul] at h
  exact h

private lemma sevro_n97_h1_union_bound (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4) :
    (sevro_n97_h1_turns M ∪ sevro_n97_h1_hexTurns M).card ≤ 12 * Fintype.card V := by
  let s := sevro_n97_h1_turns M ∪ sevro_n97_h1_hexTurns M
  have per (x : V) : (s.filter fun y => y.1 = x).card ≤ 12 := by
    rw [← sevro_n97_h1_N2_card reg R.no4 x]
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨a, c⟩ h
      obtain ⟨hm, hx⟩ := mem_filter.mp h
      change a = x at hx
      subst a
      apply (sevro_n97_h1_mem_N2_iff _ _).mpr
      rcases mem_union.mp hm with ht | hh
      · obtain ⟨f, _, he⟩ := mem_image.mp ht
        change (f.a, f.c) = (x, c) at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨f.ac.symm, f.b, f.ab, f.bc⟩
      · obtain ⟨z, w, hw⟩ := (mem_filter.mp hh).2
        obtain ⟨_, _, cx, _, _, path, _⟩ := mem_filter.mp hw
        exact ⟨cx, path⟩
    intro y hy z hz he
    exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) he
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  rw [sevro_n97_h1_count_by s univ Prod.fst (fun _ _ => mem_univ _), sum_const, card_univ,
    smul_eq_mul, mul_comm] at h
  exact h

end Intersection

section Improved

private def sevro_n97_h1_flipPent (f : sevro_n97_h1_Pent M) : sevro_n97_h1_Pent M :=
  ⟨f.a, f.e, f.d, f.c, f.b, f.ea.symm, f.de.symm, f.cd.symm,
    f.bc.symm, f.ab.symm, f.da.symm, f.ce.symm, f.bd.symm, f.ac.symm, f.eb.symm⟩

private lemma sevro_n97_h1_spare (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ sevro_n97_h1_heavy M x) :
    ∃ r : V, ∀ f : sevro_n97_h1_Pent M, f.a = x → f.b = r ∨ f.e = r := by
  obtain ⟨nw, dw⟩ := (mem_filter.mp hw).2
  have three := dw.trans (sevro_n97_h1_reverse_size R nw)
  have sub : sevro_n97_h1_D M w x ⊆ M.neighborFinset x := inter_subset_left
  have size : (M.neighborFinset x \ sevro_n97_h1_D M w x).card = 1 := by
    rw [card_sdiff_of_subset sub, card_neighborFinset_eq_degree, reg x]
    have le := small w x (fun h => nw h.symm)
    omega
  obtain ⟨r, hr⟩ := card_eq_one.mp size
  refine ⟨r, fun f hx => ?_⟩
  subst x
  have inside (v : V) (hv : M.Adj f.a v) (ne : v ≠ r) : v ∈ sevro_n97_h1_D M w f.a := by
    by_contra h
    have hm : v ∈ M.neighborFinset f.a \ sevro_n97_h1_D M w f.a :=
      mem_sdiff.mpr ⟨(M.mem_neighborFinset _ _).mpr hv, h⟩
    rw [hr] at hm
    exact ne (mem_singleton.mp hm)
  by_cases b : f.b = r
  · exact .inl b
  refine .inr ?_
  by_contra e
  exact sevro_n97_h1_blocked R f nw three (inside _ f.ab b) (inside _ f.ea.symm e)

variable [Fintype (sevro_n97_h1_Pent M)]

-- A large set of first edges forces a repeated turn along the sevro_n97_h1_spare edge.
omit [Fintype V] [DecidableRel M.Adj] in
private lemma sevro_n97_h1_spare_count (R : sevro_n97_h1_Rules M) (x r : V)
    (hr : ∀ f : sevro_n97_h1_Pent M, f.a = x → f.b = r ∨ f.e = r) :
    ((sevro_n97_h1_used M).filter fun y => y.1 = x).card + ((sevro_n97_h1_turns M).filter fun y => y.1 = x).card ≤
      2 + (univ.filter fun f : sevro_n97_h1_Pent M => f.a = x).card := by
  let s := univ.filter fun f : sevro_n97_h1_Pent M => f.a = x
  let t := s.filter fun f => f.b = r
  let p := (sevro_n97_h1_used M).filter fun y => y.1 = x
  let q := (sevro_n97_h1_turns M).filter fun y => y.1 = x
  have hs : q ⊆ s.image sevro_n97_h1_front := by
    intro y hy
    obtain ⟨hu, hx⟩ := mem_filter.mp hy
    obtain ⟨f, _, rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have hp : p ⊆ insert (x,r) (t.image fun f => (x,f.e)) := by
    intro y hy
    obtain ⟨hu, hx⟩ := mem_filter.mp hy
    obtain ⟨f, _, rfl⟩ := mem_image.mp hu
    change f.a = x at hx
    rcases hr f hx with b | e
    · exact mem_insert.mpr (.inl (Prod.ext hx b : sevro_n97_h1_firstEdge f = (x,r)))
    · exact mem_insert_of_mem (mem_image.mpr ⟨sevro_n97_h1_flipPent f,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, e⟩,
        (Prod.ext (Eq.symm hx) rfl : (x,f.b) = sevro_n97_h1_firstEdge f)⟩)
  have hq := (card_le_card hs).trans card_image_le
  change p.card + q.card ≤ 2 + s.card
  by_cases h : p.card ≤ 2
  · omega
  have hpt := (card_le_card hp).trans (card_insert_le _ _)
  have ht : (t.image fun f => (x,f.e)).card ≤ t.card := card_image_le
  have same : (t.image sevro_n97_h1_front).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
    have a (u : sevro_n97_h1_Pent M) (hu : u ∈ t) : u.a = x := (mem_filter.mp (mem_filter.mp hu).1).2
    have b (u : sevro_n97_h1_Pent M) (hu : u ∈ t) : u.b = r := (mem_filter.mp hu).2
    refine Prod.ext ((a f hf).trans (a g hg).symm) ?_
    change f.c = g.c
    by_contra ne
    have eq (u : sevro_n97_h1_Pent M) (hu : u ∈ t) : u.e = f.e := by
      by_cases c : u.c = f.c
      · have eg := (sevro_n97_h1_fork R ((a f hf).trans (a g hg).symm)
          ((b f hf).trans (b g hg).symm) ne).1
        exact (sevro_n97_h1_fork R ((a u hu).trans (a g hg).symm)
          ((b u hu).trans (b g hg).symm) (fun d => ne (c.symm.trans d))).1.trans eg.symm
      exact (sevro_n97_h1_fork R ((a u hu).trans (a f hf).symm) ((b u hu).trans (b f hf).symm) c).1
    have one : (t.image fun u => (x,u.e)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
      exact Prod.ext rfl ((eq u hu).trans (eq v hv).symm)
    omega
  have sub : t ⊆ s := filter_subset _ _
  have hu : q ⊆ t.image sevro_n97_h1_front ∪ (s \ t).image sevro_n97_h1_front := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := mem_image.mp (hs hy)
    by_cases e : f ∈ t
    · exact mem_union_left _ (mem_image.mpr ⟨f, e, rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨f, mem_sdiff.mpr ⟨hf, e⟩, rfl⟩)
  have le := (card_le_card hu).trans (card_union_le _ _)
  have rest : ((s \ t).image sevro_n97_h1_front).card ≤ (s \ t).card := card_image_le
  rw [card_sdiff_of_subset sub] at rest
  have := card_le_card sub
  omega

private lemma sevro_n97_h1_joint (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (sevro_n97_h1_heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3) :
    (sevro_n97_h1_used M).card + (sevro_n97_h1_turns M).card + 2 * (∑ x, (sevro_n97_h1_heavy M x).card) ≤
      4 * Fintype.card V + Fintype.card (sevro_n97_h1_Pent M) := by
  have per (x : V) : ((sevro_n97_h1_used M).filter fun y => y.1 = x).card +
      ((sevro_n97_h1_turns M).filter fun y => y.1 = x).card + 2 * (sevro_n97_h1_heavy M x).card ≤
      4 + (univ.filter fun f : sevro_n97_h1_Pent M => f.a = x).card := by
    by_cases h : (sevro_n97_h1_heavy M x).Nonempty
    · obtain ⟨w, hw⟩ := h
      obtain ⟨r, hr⟩ := sevro_n97_h1_spare R reg small hw
      have := sevro_n97_h1_spare_count R x r hr
      have hm := matching x
      omega
    have hp : ((sevro_n97_h1_used M).filter fun y => y.1 = x).card ≤ 4 := by
      have size : (M.neighborFinset x).card = 4 := by
        rw [card_neighborFinset_eq_degree, reg x]
      rw [← size]
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro y hy
        obtain ⟨hy, hx⟩ := mem_filter.mp hy
        obtain ⟨f, _, rfl⟩ := mem_image.mp hy
        change f.a = x at hx
        rw [← hx]
        exact (M.mem_neighborFinset _ _).mpr f.ab
      intro y hy z hz e
      exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) e
    have sub : (sevro_n97_h1_turns M).filter (fun y => y.1 = x) ⊆
        (univ.filter fun f : sevro_n97_h1_Pent M => f.a = x).image sevro_n97_h1_front := by
      intro y hy
      obtain ⟨hy, hx⟩ := mem_filter.mp hy
      obtain ⟨f, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    have hq := (card_le_card sub).trans card_image_le
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    omega
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at h
  rw [sevro_n97_h1_count_by (sevro_n97_h1_used M) univ Prod.fst (fun _ _ => mem_univ _),
    sevro_n97_h1_count_by (sevro_n97_h1_turns M) univ Prod.fst (fun _ _ => mem_univ _),
    sevro_n97_h1_count_by univ univ (fun f : sevro_n97_h1_Pent M => f.a) (fun _ _ => mem_univ _),
    card_univ] at h
  omega

private noncomputable def sevro_n97_h1_beyond (M : SimpleGraph V) [DecidableRel M.Adj] (y : V × V) :=
  (M.neighborFinset y.2).filter fun w => w ≠ y.1 ∧ ¬ M.Adj y.1 w ∧ w ∉ sevro_n97_h1_N2 M y.1

private noncomputable def sevro_n97_h1_extended (M : SimpleGraph V) [DecidableRel M.Adj]
    [Fintype (sevro_n97_h1_Pent M)] :=
  (sevro_n97_h1_turns M).biUnion fun y => (sevro_n97_h1_beyond M y).image fun w => (y.1, w)

private lemma sevro_n97_h1_turn_cost (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4) (y : V × V)
    (hy : y ∈ sevro_n97_h1_turns M) :
    (sevro_n97_h1_beyond M y).card + (univ.filter fun f : sevro_n97_h1_Pent M => sevro_n97_h1_front f = y).card ≤ 3 ∧
    2 + (∑ f ∈ univ.filter (fun f : sevro_n97_h1_Pent M => sevro_n97_h1_front f = y), sevro_n97_h1_mark f) ≤
      2 * (univ.filter fun f : sevro_n97_h1_Pent M => sevro_n97_h1_front f = y).card := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp hy
  let s := univ.filter fun g : sevro_n97_h1_Pent M => sevro_n97_h1_front g = sevro_n97_h1_front f
  have hf : f ∈ s := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have a (g : sevro_n97_h1_Pent M) (hg : g ∈ s) : f.a = g.a := congrArg Prod.fst (mem_filter.mp hg).2.symm
  have c (g : sevro_n97_h1_Pent M) (hg : g ∈ s) : f.c = g.c := congrArg Prod.snd (mem_filter.mp hg).2.symm
  constructor
  · let t := (M.neighborFinset f.c).erase f.b
    have ht : t.card = 3 := by
      unfold t
      rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr f.bc.symm),
        card_neighborFinset_eq_degree, reg f.c]
    have hi : s.card ≤ (s.image sevro_n97_h1_Pent.d).card := by
      refine card_le_card_of_injOn sevro_n97_h1_Pent.d (fun g hg => mem_image.mpr ⟨g, hg, rfl⟩) ?_
      intro g hg k hk e
      by_contra ne
      exact (sevro_n97_h1_same_turn R ((mem_filter.mp hg).2.trans (mem_filter.mp hk).2.symm) ne).1 e
    have sub : sevro_n97_h1_beyond M (sevro_n97_h1_front f) ∪ s.image sevro_n97_h1_Pent.d ⊆ t := by
      intro w hw
      rcases mem_union.mp hw with h | h
      · obtain ⟨hm, _, hn, _⟩ := mem_filter.mp h
        refine mem_erase.mpr ⟨?_, hm⟩
        rintro rfl
        exact hn f.ab
      obtain ⟨g, hg, rfl⟩ := mem_image.mp h
      have b := sevro_n97_h1_uniqueCommon (q := g.b) R.no4 f.ac f.ab f.bc.symm
        (by rw [a g hg]; exact g.ab) (by rw [c g hg]; exact g.bc.symm)
      refine mem_erase.mpr ⟨?_, (M.mem_neighborFinset _ _).mpr ?_⟩
      · rw [b]
        exact g.bd.symm
      rw [c g hg]
      exact g.cd
    have dis : Disjoint (sevro_n97_h1_beyond M (sevro_n97_h1_front f)) (s.image sevro_n97_h1_Pent.d) := by
      refine disjoint_left.mpr ?_
      intro w hw h
      obtain ⟨g, hg, rfl⟩ := mem_image.mp h
      have hn : g.d ∉ sevro_n97_h1_N2 M f.a := (mem_filter.mp hw).2.2.2
      rw [a g hg] at hn
      exact hn ((sevro_n97_h1_mem_N2_iff _ _).mpr ⟨g.da, g.e, g.ea.symm, g.de.symm⟩)
    have le := card_le_card sub
    rw [card_union_of_disjoint dis, ht] at le
    change (sevro_n97_h1_beyond M (sevro_n97_h1_front f)).card + s.card ≤ 3
    omega
  · change 2 + (∑ g ∈ s, sevro_n97_h1_mark g) ≤ 2 * s.card
    by_cases h : 1 < s.card
    · have le : (∑ g ∈ s, sevro_n97_h1_mark g) ≤ ∑ _g ∈ s, (1 : ℕ) := by
        refine sum_le_sum fun g _ => ?_
        unfold sevro_n97_h1_mark
        split <;> decide
      rw [sum_const, smul_eq_mul, mul_one] at le
      omega
    have ns : ¬ sevro_n97_h1_shared f := by
      rintro ⟨u, v, cu, uv, va, ud, _⟩
      let g : sevro_n97_h1_Pent M := ⟨f.a, f.b, f.c, u, v, f.ab, f.bc, cu, uv, va, f.ac,
        sevro_n97_h1_far R f.ab.symm va.symm uv.symm, sevro_n97_h1_far R f.bc.symm f.ab.symm va.symm,
        sevro_n97_h1_far R cu.symm f.bc.symm f.ab.symm, sevro_n97_h1_far R uv.symm cu.symm f.bc.symm⟩
      have hg : g ∈ s := mem_filter.mpr ⟨mem_univ _, rfl⟩
      exact ud (congrArg sevro_n97_h1_Pent.d (card_le_one.mp (by omega : s.card ≤ 1) g hg f hf))
    have eq : s = {f} := by
      ext g
      exact ⟨fun hg => mem_singleton.mpr (card_le_one.mp (by omega : s.card ≤ 1) g hg f hf),
        fun hg => by rw [mem_singleton.mp hg]; exact hf⟩
    simp [eq, sevro_n97_h1_mark, ns]

private lemma sevro_n97_h1_exit_total (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4) :
    (sevro_n97_h1_extended M).card + Fintype.card (sevro_n97_h1_Pent M) ≤ 3 * (sevro_n97_h1_turns M).card ∧
    2 * (sevro_n97_h1_turns M).card + (∑ f : sevro_n97_h1_Pent M, sevro_n97_h1_mark f) ≤ 2 * Fintype.card (sevro_n97_h1_Pent M) := by
  have he : (sevro_n97_h1_extended M).card ≤ ∑ y ∈ sevro_n97_h1_turns M, (sevro_n97_h1_beyond M y).card := by
    unfold sevro_n97_h1_extended
    calc
      _ ≤ ∑ y ∈ sevro_n97_h1_turns M, ((sevro_n97_h1_beyond M y).image fun w => (y.1, w)).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun _ _ => card_image_le
  have mem (f : sevro_n97_h1_Pent M) : sevro_n97_h1_front f ∈ sevro_n97_h1_turns M := mem_image.mpr ⟨f, mem_univ _, rfl⟩
  have total : (∑ y ∈ sevro_n97_h1_turns M, ∑ f ∈ univ.filter (fun f : sevro_n97_h1_Pent M => sevro_n97_h1_front f = y), sevro_n97_h1_mark f) =
      ∑ f : sevro_n97_h1_Pent M, sevro_n97_h1_mark f := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun f _ => by simp [mem f]
  have h₁ := sum_le_sum (fun y (hy : y ∈ sevro_n97_h1_turns M) => (sevro_n97_h1_turn_cost R reg y hy).1)
  have h₂ := sum_le_sum (fun y (hy : y ∈ sevro_n97_h1_turns M) => (sevro_n97_h1_turn_cost R reg y hy).2)
  have count := sevro_n97_h1_count_by univ (sevro_n97_h1_turns M) sevro_n97_h1_front (fun f _ => mem f)
  rw [sum_add_distrib, count, card_univ, sum_const, smul_eq_mul] at h₁
  rw [sum_add_distrib, total, sum_const, smul_eq_mul, ← mul_sum, count, card_univ] at h₂
  constructor <;> omega

omit [Fintype V] [DecidableRel M.Adj] in
private lemma sevro_n97_h1_close_five (R : sevro_n97_h1_Rules M) {a b c d e : V} (ab : M.Adj a b)
    (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e) (ea : M.Adj e a) :
    (a,b) ∈ sevro_n97_h1_used M ∧ (a,c) ∈ sevro_n97_h1_turns M := by
  let f : sevro_n97_h1_Pent M := ⟨a,b,c,d,e,ab,bc,cd,de,ea,(sevro_n97_h1_far R cd de ea).symm,
    (sevro_n97_h1_far R de ea ab).symm,(sevro_n97_h1_far R ea ab bc).symm,(sevro_n97_h1_far R ab bc cd).symm,
    (sevro_n97_h1_far R bc cd de).symm⟩
  exact ⟨mem_image.mpr ⟨f, mem_univ _, rfl⟩, mem_image.mpr ⟨f, mem_univ _, rfl⟩⟩

private lemma sevro_n97_h1_cover_pair (R : sevro_n97_h1_Rules M) (x w : V)
    (hw : w ∈ sevro_n97_h1_evenReach M x ∩ (M.neighborFinset x ∪ sevro_n97_h1_N3 M x)) :
    (x,w) ∈ sevro_n97_h1_used M ∨ (x,w) ∈ sevro_n97_h1_turns M ∨ (x,w) ∈ sevro_n97_h1_extended M ∨ (w,x) ∈ sevro_n97_h1_extended M := by
  obtain ⟨he, ho⟩ := mem_inter.mp hw
  rcases mem_union.mp ho with h | h
  · have xw := (M.mem_neighborFinset _ _).mp h
    rcases (mem_filter.mp he).2 with eq | ⟨p, z, q, xp, pz, zq, qw⟩
    · exact (xw.ne eq.symm).elim
    exact .inl (sevro_n97_h1_close_five R xw qw.symm zq.symm pz.symm xp.symm).1
  right
  have wx : w ≠ x := by
    rintro rfl
    exact sevro_n97_h1_x_not_mem_N3 R.tri _ h
  have nxw := ((sevro_n97_h1_mem_three R.no4 x w).mp h).1
  obtain ⟨a, ha, aw, back⟩ := (mem_filter.mp h).2
  obtain ⟨ax, p, xp, pa⟩ := (sevro_n97_h1_mem_N2_iff _ _).mp ha
  have wp := back p xp pa
  by_cases h2 : w ∈ sevro_n97_h1_N2 M x
  · obtain ⟨_, u, xu, uw⟩ := (sevro_n97_h1_mem_N2_iff _ _).mp h2
    exact .inl (sevro_n97_h1_close_five R xu uw aw.symm pa.symm xp.symm).2
  have away (u : V) (xu : M.Adj x u) (uw : M.Adj u w) : False :=
    h2 ((sevro_n97_h1_mem_N2_iff _ _).mpr ⟨wx, u, xu, uw⟩)
  rcases (mem_filter.mp he).2 with e | ⟨r, b, q, xr, rb, bq, qw⟩
  · exact (wx e).elim
  by_cases pr : p = r
  · subst r
    have ht' := (sevro_n97_h1_close_five R aw.symm pa.symm rb bq qw).2
    refine .inr (.inr (mem_biUnion.mpr ⟨(w,p), ht', mem_image.mpr ⟨x, ?_, rfl⟩⟩))
    refine mem_filter.mpr ⟨(M.mem_neighborFinset _ _).mpr xp.symm, wx.symm,
      fun e => nxw e.symm, ?_⟩
    intro hx
    obtain ⟨_, u, wu, ux⟩ := (sevro_n97_h1_mem_N2_iff _ _).mp hx
    exact away u ux.symm wu.symm
  by_cases aq : a = q
  · subst q
    have ht := (sevro_n97_h1_close_five R xp pa bq.symm rb.symm xr.symm).2
    exact .inr (.inl (mem_biUnion.mpr ⟨(x,a), ht, mem_image.mpr ⟨w,
      mem_filter.mpr ⟨(M.mem_neighborFinset _ _).mpr aw, wx, nxw, h2⟩, rfl⟩⟩))
  have wb : w ≠ b := by
    rintro rfl
    exact away r xr rb
  have qr : q ≠ r := by
    rintro rfl
    exact away _ xr qw
  have bx : b ≠ x := by
    rintro rfl
    exact away _ bq qw
  exact (sevro_n97_h1_seven R xp pa aw qw.symm bq.symm rb.symm xr.symm
    ax.symm wp.symm aq wb qr bx (Ne.symm pr)).elim

private lemma sevro_n97_h1_cover_total (R : sevro_n97_h1_Rules M) :
    (∑ x, (sevro_n97_h1_evenReach M x ∩ (M.neighborFinset x ∪ sevro_n97_h1_N3 M x)).card) ≤
      (sevro_n97_h1_used M).card + (sevro_n97_h1_turns M).card + (sevro_n97_h1_extended M).card + (sevro_n97_h1_extended M).card := by
  let u := sevro_n97_h1_used M ∪ sevro_n97_h1_turns M ∪ sevro_n97_h1_extended M ∪ (sevro_n97_h1_extended M).image Prod.swap
  have per (x : V) : (sevro_n97_h1_evenReach M x ∩ (M.neighborFinset x ∪ sevro_n97_h1_N3 M x)).card ≤
      (u.filter fun y => y.1 = x).card := by
    refine card_le_card_of_injOn (fun w => (x,w)) ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨?_, rfl⟩
      rcases sevro_n97_h1_cover_pair R x w hw with h | h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_left _ (mem_union_right _ h)
      exact mem_union_right _ (mem_image.mpr ⟨(w,x), h, rfl⟩)
    intro a _ b _ e
    exact congrArg Prod.snd e
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  rw [sevro_n97_h1_count_by u univ Prod.fst (fun _ _ => mem_univ _)] at h
  have h₁ := card_union_le (sevro_n97_h1_used M) (sevro_n97_h1_turns M)
  have h₂ := card_union_le (sevro_n97_h1_used M ∪ sevro_n97_h1_turns M) (sevro_n97_h1_extended M)
  have h₃ := card_union_le (sevro_n97_h1_used M ∪ sevro_n97_h1_turns M ∪ sevro_n97_h1_extended M) ((sevro_n97_h1_extended M).image Prod.swap)
  have h₄ : ((sevro_n97_h1_extended M).image Prod.swap).card ≤ (sevro_n97_h1_extended M).card := card_image_le
  unfold u at h
  omega

end Improved

private lemma sevro_n97_h1_pent_card [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) :
    (∑ x, (sevro_n97_h1_E2 M x).card) = Fintype.card (sevro_n97_h1_Pent M) := by
  refine le_antisymm (sevro_n97_h1_pent_lower R) ?_
  have per (x : V) : (univ.filter fun f : sevro_n97_h1_Pent M => f.a = x).card ≤ (sevro_n97_h1_E2 M x).card := by
    refine card_le_card_of_injOn (fun f : sevro_n97_h1_Pent M => (f.c, f.d)) ?_ ?_
    · intro f hf
      have eq := (mem_filter.mp hf).2
      subst x
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        ⟨f.b, f.ab, f.bc, f.ac.symm⟩, ⟨f.e, f.ea.symm, f.de.symm, f.da⟩, f.cd⟩
    intro f hf g hg h
    have a := (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    obtain ⟨c,d⟩ := Prod.mk.inj h
    have b := sevro_n97_h1_uniqueCommon (q := g.b) R.no4 f.ac f.ab f.bc.symm
      (by rw [a]; exact g.ab) (by rw [c]; exact g.bc.symm)
    have e := sevro_n97_h1_uniqueCommon (q := g.e) R.no4 f.da f.de f.ea.symm
      (by rw [d]; exact g.de) (by rw [a]; exact g.ea.symm)
    exact sevro_n97_h1_pent_eq a b c d e
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  rw [sevro_n97_h1_count_by univ univ (fun f : sevro_n97_h1_Pent M => f.a) (fun _ _ => mem_univ _), card_univ] at h
  exact h

private lemma sevro_n97_h1_combine {n T F S P Q L H O E : ℕ}
    (marks : 5 * L ≤ F) (edges : 3 * F ≤ 3 * P + 4 * L)
    (turn : 3 * F ≤ 3 * Q + 2 * L) (jointBound : P + Q + 2 * T ≤ 4 * n + F)
    (cost : E + F ≤ 3 * Q ∧ 2 * Q + L ≤ 2 * F)
    (cover : O ≤ P + Q + E + E) (both : Q + H ≤ 12 * n + 2 * L)
    (hex : S ≤ H + 6 * T) (dense : 322 * n + 18 * T ≤ 2 * (n * n) + 7 * S + 2 * O) :
    9 * F + 30 * T ≤ 60 * n ∧
    3310 * n + 314 * T ≤ 22 * (n * n) + 77 * S + 74 * F ∧
    2300 * n ≤ 20 * (n * n) + 200 * T + 53 * F ∧
    1090 * n ≤ 10 * (n * n) + 70 * T + 17 * F ∧
    586 * n ≤ 6 * (n * n) + 8 * T := by
  have hq : 3 * Q + 6 * T ≤ 12 * n + 4 * L := by omega
  have hf : F + 2 * T ≤ 4 * n + 2 * L := by omega
  have hl : 3 * L + 2 * T ≤ 4 * n := by omega
  have ho : O + 2 * F ≤ P + 7 * Q := by omega
  clear cover
  have hd : 314 * n + 22 * T + 2 * F ≤ 2 * (n * n) + 7 * S + 12 * Q := by omega
  clear dense ho jointBound edges turn
  have hc : 230 * n + 2 * F ≤ 2 * (n * n) + 20 * T + 5 * Q + 14 * L := by omega
  clear both hex
  have he : 218 * n ≤ 2 * (n * n) + 14 * T + 17 * L := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear cost hd hc he hq hl
    omega
  · clear hc he hf hl marks
    omega
  · clear hd hq he hf hl
    omega
  · clear hd hq hc hf hl cost
    omega
  · clear hd hq hc hf cost marks
    omega

private lemma sevro_n97_h1_sharpen (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (sevro_n97_h1_heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3) :
    let n := Fintype.card V
    let T := ∑ x, (sevro_n97_h1_heavy M x).card
    let F := ∑ x, (sevro_n97_h1_E2 M x).card
    let S := ∑ x, (sevro_n97_h1_triples M x).card
    9 * F + 30 * T ≤ 60 * n ∧
    3310 * n + 314 * T ≤ 22 * (n * n) + 77 * S + 74 * F ∧
    2300 * n ≤ 20 * (n * n) + 200 * T + 53 * F ∧
    1090 * n ≤ 10 * (n * n) + 70 * T + 17 * F ∧
    586 * n ≤ 6 * (n * n) + 8 * T := by
  let _ := sevro_n97_h1_pentFinite M
  have both := Nat.add_le_add (sevro_n97_h1_union_bound R reg) (sevro_n97_h1_overlap_bound R)
  rw [card_union_add_card_inter] at both
  have zero : (∑ x, (sevro_n97_h1_full M x).card) = 0 := by
    apply sum_eq_zero
    intro x _
    have empty : ¬ (sevro_n97_h1_full M x).Nonempty := by
      rintro ⟨w, hw⟩
      obtain ⟨hn, hd⟩ := (mem_filter.mp hw).2
      have := small x w hn
      omega
    rw [not_nonempty_iff_eq_empty.mp empty, card_empty]
  have hex := sevro_n97_h1_hex_total R reg
  rw [zero, mul_zero, add_zero] at hex
  intro n T F S
  unfold F
  rw [sevro_n97_h1_pent_card R]
  exact sevro_n97_h1_combine (sevro_n97_h1_marks_bound R) (sevro_n97_h1_edge_bound R reg) (sevro_n97_h1_turn_estimate R reg)
    (sevro_n97_h1_joint R reg matching small) (sevro_n97_h1_exit_total R reg) (sevro_n97_h1_cover_total R) both hex
    (sevro_n97_h1_dense_overlap reg R.tri R.no4 R.no8)

end Packing

/-!
New material for the n = 97 and n = 98 children (Route A of SKETCH.md).
Heavy vertices are split by whether their sevro_n97_h1_heavy partner lies in sevro_n97_h1_N2.
-/

variable {V : Type} {M : SimpleGraph V}

/-- The neighbour of the first argument through which the second is reached, when it exists. -/
private noncomputable def sevro_n97_h1_link (M : SimpleGraph V) [DecidableRel M.Adj] (p w : V) : V :=
  if h : ∃ a, M.Adj p a ∧ M.Adj a w then h.choose else p

private lemma sevro_n97_h1_link_spec {p w : V} (h : ∃ a, M.Adj p a ∧ M.Adj a w) :
    M.Adj p (sevro_n97_h1_link M p w) ∧ M.Adj (sevro_n97_h1_link M p w) w := by
  unfold sevro_n97_h1_link
  rw [dif_pos h]
  exact h.choose_spec

variable [Fintype V] [DecidableRel M.Adj]

/-- Heavy partners of x that lie in the second layer sevro_n97_h1_N2 M x. -/
private noncomputable def sevro_n97_h1_heavyIn (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (sevro_n97_h1_heavy M x).filter fun w => w ∈ sevro_n97_h1_N2 M x

/-- The non-sevro_n97_h1_arm children of x relative to a sevro_n97_h1_heavy partner w. -/
private noncomputable def sevro_n97_h1_nonArm (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : Finset V :=
  (sevro_n97_h1_D M w x).biUnion fun p => ((M.neighborFinset p).erase x).erase (sevro_n97_h1_link M p w)

private lemma sevro_n97_h1_not_adj_of_mem_N2 (R : sevro_n97_h1_Rules M) {x w : V} (h : w ∈ sevro_n97_h1_N2 M x) : ¬ M.Adj x w := by
  obtain ⟨wx, p, xp, pw⟩ := (sevro_n97_h1_mem_N2_iff x w).mp h
  exact fun xw => R.tri x p w xp pw xw.symm

private lemma sevro_n97_h1_arms_card (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ sevro_n97_h1_heavy M x) : (sevro_n97_h1_D M w x).card = 3 := by
  obtain ⟨nw, dw⟩ := (mem_filter.mp hw).2
  have h1 := sevro_n97_h1_reverse_size R nw
  have h2 := small w x (fun h => nw h.symm)
  omega

private lemma sevro_n97_h1_arm_link (R : sevro_n97_h1_Rules M) {x w p : V} (nw : ¬ M.Adj x w) (hp : p ∈ sevro_n97_h1_D M w x) :
    M.Adj p (sevro_n97_h1_link M p w) ∧ M.Adj (sevro_n97_h1_link M p w) w ∧ sevro_n97_h1_link M p w ≠ x ∧
      sevro_n97_h1_link M p w ∈ sevro_n97_h1_D M x w := by
  obtain ⟨xp, _, a, pa, aw⟩ := sevro_n97_h1_arm hp
  obtain ⟨pl, lw⟩ := sevro_n97_h1_link_spec (M := M) (p := p) (w := w) ⟨a, pa, aw⟩
  have lx : sevro_n97_h1_link M p w ≠ x := fun e => nw (e ▸ lw)
  refine ⟨pl, lw, lx, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr lw.symm, ?_⟩⟩
  exact (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨lx, p, xp, pl⟩

private lemma sevro_n97_h1_link_unique (R : sevro_n97_h1_Rules M) {p u w : V} (pw : p ≠ w) (hu : M.Adj p u) (uw : M.Adj u w) :
    u = sevro_n97_h1_link M p w :=
  sevro_n97_h1_uniqueCommon R.no4 pw hu uw.symm (sevro_n97_h1_link_spec (M := M) ⟨u, hu, uw⟩).1
    (sevro_n97_h1_link_spec (M := M) ⟨u, hu, uw⟩).2.symm

private lemma sevro_n97_h1_children_card (reg : M.IsRegularOfDegree 4) {x p : V} (xp : M.Adj x p) :
    ((M.neighborFinset p).erase x).card = 3 := by
  rw [card_erase_of_mem ((M.mem_neighborFinset p x).mpr xp.symm),
    card_neighborFinset_eq_degree, reg p]

/-- Lemma 1. Two children of two distinct arms of a sevro_n97_h1_heavy partner cannot have a common
neighbour other than the partner itself. -/
private lemma sevro_n97_h1_only_parent_arms (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w p q u v z : V} (hw : w ∈ sevro_n97_h1_heavy M x)
    (hp : p ∈ sevro_n97_h1_D M w x) (hq : q ∈ sevro_n97_h1_D M w x) (hpq : p ≠ q)
    (pu : M.Adj p u) (ux : u ≠ x) (qv : M.Adj q v) (vx : v ≠ x)
    (uz : M.Adj u z) (vz : M.Adj v z) (nxz : ¬ M.Adj x z) (zw : z ≠ w) : False := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  obtain ⟨xp, pw, _⟩ := sevro_n97_h1_arm hp
  obtain ⟨xq, qw, _⟩ := sevro_n97_h1_arm hq
  obtain ⟨p', hp', p'p, p'q⟩ := sevro_n97_h1_other_arm (s := sevro_n97_h1_D M w x) (by rw [sevro_n97_h1_arms_card R reg small hw]) p q
  obtain ⟨xp', p'w, _⟩ := sevro_n97_h1_arm hp'
  obtain ⟨p'l, lw, lx, _⟩ := sevro_n97_h1_arm_link R nw hp'
  obtain ⟨ql, lq, lqx, _⟩ := sevro_n97_h1_arm_link R nw hq
  obtain ⟨pl, lp, lpx, _⟩ := sevro_n97_h1_arm_link R nw hp
  have uv : u ≠ v := sevro_n97_h1_apart R.no4 xp xq pu qv hpq ux
  have zp : z ≠ p := fun e => nxz (e ▸ xp)
  have zq : z ≠ q := fun e => nxz (e ▸ xq)
  have xl : x ≠ sevro_n97_h1_link M p' w := fun e => nw (e ▸ lw)
  by_cases huw : M.Adj u w
  · have qp' : q ≠ p' := fun e => p'q e.symm
    have lu : sevro_n97_h1_link M p' w ≠ u :=
      sevro_n97_h1_apart R.no4 xp' xp p'l pu (fun e => p'p e) lx
    exact sevro_n97_h1_noTrace R.tri R.no4 R.no8 uz vz.symm qv.symm xq.symm xp' p'l lw huw.symm
      uv zq vx qp' xl (fun e => p'w e) lu zw.symm
  by_cases hvw : M.Adj v w
  · have pp' : p ≠ p' := fun e => p'p e.symm
    have lv : sevro_n97_h1_link M p' w ≠ v :=
      sevro_n97_h1_apart R.no4 xp' xq p'l qv (fun e => p'q e) lx
    exact sevro_n97_h1_noTrace R.tri R.no4 R.no8 vz uz.symm pu.symm xp.symm xp' p'l lw hvw.symm
      uv.symm zp ux pp' xl (fun e => p'w e) lv zw.symm
  have va : v ≠ sevro_n97_h1_link M q w := fun e => hvw (e ▸ lq)
  have au : sevro_n97_h1_link M p w ≠ u := fun e => huw (e ▸ lp)
  have aa : sevro_n97_h1_link M q w ≠ sevro_n97_h1_link M p w :=
    sevro_n97_h1_apart R.no4 xq xp ql pl (fun e => hpq e.symm) lqx
  exact sevro_n97_h1_noTrace R.tri R.no4 R.no8 pu uz vz.symm qv.symm ql lq lp.symm pl.symm
    zp.symm uv zq va qw aa pw.symm au

/-- All pentagons starting at x go along the sevro_n97_h1_spare edge r in one direction or the other. -/
private def sevro_n97_h1_SpareAt [Fintype (sevro_n97_h1_Pent M)] (x r : V) : Prop :=
  ∀ f : sevro_n97_h1_Pent M, f.a = x → f.b = r ∨ f.e = r

/-- Forward pentagons at x along the sevro_n97_h1_spare edge r. -/
private noncomputable def sevro_n97_h1_fwd (M : SimpleGraph V) [Fintype (sevro_n97_h1_Pent M)] (x r : V) : Finset (sevro_n97_h1_Pent M) :=
  (univ.filter fun f : sevro_n97_h1_Pent M => f.a = x).filter fun f => f.b = r

/-- Two forward pentagons along the sevro_n97_h1_spare edge have the same second step, once x has at
least three sevro_n97_h1_used edges. This is the argument of "same" inside sevro_n97_h1_spare_count. -/
private lemma sevro_n97_h1_fwd_same_c [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) {x r : V} (hr : sevro_n97_h1_SpareAt (M := M) x r)
    (h3 : 3 ≤ ((sevro_n97_h1_used M).filter fun y => y.1 = x).card)
    {f g : sevro_n97_h1_Pent M} (hf : f ∈ sevro_n97_h1_fwd M x r) (hg : g ∈ sevro_n97_h1_fwd M x r) : f.c = g.c := by
  let t := sevro_n97_h1_fwd M x r
  let p := (sevro_n97_h1_used M).filter fun y => y.1 = x
  have hp : p ⊆ insert (x, r) (t.image fun f => (x, f.e)) := by
    intro y hy
    obtain ⟨hu, hx⟩ := mem_filter.mp hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hu
    change k.a = x at hx
    rcases hr k hx with b | e
    · exact mem_insert.mpr (.inl (Prod.ext hx b : sevro_n97_h1_firstEdge k = (x, r)))
    · exact mem_insert_of_mem (mem_image.mpr ⟨sevro_n97_h1_flipPent k,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, e⟩,
        (Prod.ext (Eq.symm hx) rfl : (x, k.b) = sevro_n97_h1_firstEdge k)⟩)
  have hpt := (card_le_card hp).trans (card_insert_le _ _)
  have ht : (t.image fun f => (x, f.e)).card ≤ t.card := card_image_le
  change 3 ≤ p.card at h3
  have a (u : sevro_n97_h1_Pent M) (hu : u ∈ t) : u.a = x := (mem_filter.mp (mem_filter.mp hu).1).2
  have b (u : sevro_n97_h1_Pent M) (hu : u ∈ t) : u.b = r := (mem_filter.mp hu).2
  by_contra ne
  change f.c ≠ g.c at ne
  have eq (u : sevro_n97_h1_Pent M) (hu : u ∈ t) : u.e = f.e := by
    by_cases c : u.c = f.c
    · have eg := (sevro_n97_h1_fork R ((a f hf).trans (a g hg).symm)
        ((b f hf).trans (b g hg).symm) ne).1
      exact (sevro_n97_h1_fork R ((a u hu).trans (a g hg).symm)
        ((b u hu).trans (b g hg).symm) (fun d => ne (c.symm.trans d))).1.trans eg.symm
    exact (sevro_n97_h1_fork R ((a u hu).trans (a f hf).symm) ((b u hu).trans (b f hf).symm) c).1
  have one : (t.image fun u => (x, u.e)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    exact Prod.ext rfl ((eq u hu).trans (eq v hv).symm)
  omega

/-- The sevro_n97_h1_spare neighbour, with the fact that it is the unique neighbour of x outside the arms. -/
private lemma sevro_n97_h1_spare_data [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ sevro_n97_h1_heavy M x) :
    ∃ r : V, M.Adj x r ∧ r ∉ sevro_n97_h1_D M w x ∧ (∀ v, M.Adj x v → v ≠ r → v ∈ sevro_n97_h1_D M w x) ∧
      sevro_n97_h1_SpareAt (M := M) x r := by
  obtain ⟨nw, dw⟩ := (mem_filter.mp hw).2
  have three := dw.trans (sevro_n97_h1_reverse_size R nw)
  have sub : sevro_n97_h1_D M w x ⊆ M.neighborFinset x := inter_subset_left
  have size : (M.neighborFinset x \ sevro_n97_h1_D M w x).card = 1 := by
    rw [card_sdiff_of_subset sub, card_neighborFinset_eq_degree, reg x]
    have le := small w x (fun h => nw h.symm)
    omega
  obtain ⟨r, hr⟩ := card_eq_one.mp size
  have hrm : r ∈ M.neighborFinset x \ sevro_n97_h1_D M w x := by rw [hr]; exact mem_singleton_self r
  have inside (v : V) (hv : M.Adj x v) (ne : v ≠ r) : v ∈ sevro_n97_h1_D M w x := by
    by_contra h
    have hm : v ∈ M.neighborFinset x \ sevro_n97_h1_D M w x :=
      mem_sdiff.mpr ⟨(M.mem_neighborFinset _ _).mpr hv, h⟩
    rw [hr] at hm
    exact ne (mem_singleton.mp hm)
  refine ⟨r, (M.mem_neighborFinset _ _).mp (mem_sdiff.mp hrm).1, (mem_sdiff.mp hrm).2, inside, ?_⟩
  intro f hx
  subst hx
  by_cases b : f.b = r
  · exact .inl b
  refine .inr ?_
  by_contra e
  exact sevro_n97_h1_blocked R f nw three (inside _ f.ab b) (inside _ f.ea.symm e)

/-- A neighbour of x other than the sevro_n97_h1_spare is an sevro_n97_h1_arm. -/
private lemma sevro_n97_h1_arm_of_ne_spare {x w r v : V}
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ sevro_n97_h1_D M w x) (hv : M.Adj x v) (ne : v ≠ r) :
    v ∈ sevro_n97_h1_D M w x := inside v hv ne

/-- If a pentagon starts at x along r, its last vertex is an sevro_n97_h1_arm, and its fourth vertex is a
child of that sevro_n97_h1_arm. -/
private lemma sevro_n97_h1_fwd_data {x r : V} {f : sevro_n97_h1_Pent M} (ha : f.a = x) (hb : f.b = r)
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ sevro_n97_h1_D M w x) :
    f.e ∈ sevro_n97_h1_D M w x ∧ M.Adj f.e f.d ∧ f.d ≠ x ∧ M.Adj f.d f.c := by
  subst ha
  refine ⟨inside _ f.ea.symm (hb ▸ f.eb), f.de.symm, f.da, f.cd.symm⟩

/-- Lemma 2. If the sevro_n97_h1_heavy partner of x lies outside sevro_n97_h1_N2 M x, then at most two directed
pentagon edges start at x. -/
private lemma sevro_n97_h1_used_le_two_of_heavy_out [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M)
    (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ sevro_n97_h1_heavy M x) (hout : w ∉ sevro_n97_h1_N2 M x) :
    ((sevro_n97_h1_used M).filter fun y => y.1 = x).card ≤ 2 := by
  by_contra hcon
  have h3 : 3 ≤ ((sevro_n97_h1_used M).filter fun y => y.1 = x).card := by omega
  obtain ⟨r, xr, _, inside, hsp⟩ := sevro_n97_h1_spare_data R reg small hw
  let t := sevro_n97_h1_fwd M x r
  let p := (sevro_n97_h1_used M).filter fun y => y.1 = x
  have hp : p ⊆ insert (x, r) (t.image fun f => (x, f.e)) := by
    intro y hy
    obtain ⟨hu, hx⟩ := mem_filter.mp hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hu
    change k.a = x at hx
    rcases hsp k hx with b | e
    · exact mem_insert.mpr (.inl (Prod.ext hx b : sevro_n97_h1_firstEdge k = (x, r)))
    · exact mem_insert_of_mem (mem_image.mpr ⟨sevro_n97_h1_flipPent k,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, e⟩,
        (Prod.ext (Eq.symm hx) rfl : (x, k.b) = sevro_n97_h1_firstEdge k)⟩)
  have hpt := (card_le_card hp).trans (card_insert_le _ _)
  change 3 ≤ p.card at h3
  have himg : 2 ≤ (t.image fun f => (x, f.e)).card := by omega
  obtain ⟨y1, hy1, y2, hy2, hyy⟩ := Finset.one_lt_card.mp (by omega : 1 < (t.image fun f => (x, f.e)).card)
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hy1
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hy2
  have hef : f.e ≠ g.e := fun e => hyy (by rw [e])
  have hfa : f.a = x := (mem_filter.mp (mem_filter.mp hf).1).2
  have hga : g.a = x := (mem_filter.mp (mem_filter.mp hg).1).2
  have hfb : f.b = r := (mem_filter.mp hf).2
  have hgb : g.b = r := (mem_filter.mp hg).2
  have hc : f.c = g.c := sevro_n97_h1_fwd_same_c R hsp h3 hf hg
  obtain ⟨hfe, efd, fdx, dfc⟩ := sevro_n97_h1_fwd_data (w := w) hfa hfb inside
  obtain ⟨hge, egd, gdx, dgc⟩ := sevro_n97_h1_fwd_data (w := w) hga hgb inside
  have nxc : ¬ M.Adj x f.c := by
    intro h
    exact R.tri x r f.c (by rw [← hfb, ← hfa]; exact f.ab) (by rw [← hfb]; exact f.bc) h.symm
  have cw : f.c ≠ w := by
    intro e
    apply hout
    rw [← e]
    exact (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨(by rw [hfa] : f.a = x) ▸ f.ac.symm, r, (by rw [← hfb, ← hfa]; exact f.ab), by rw [← hfb]; exact f.bc⟩
  exact sevro_n97_h1_only_parent_arms R reg small hw hfe hge hef efd fdx egd gdx dfc
    (hc ▸ dgc) nxc cw

/-- Every vertex has at most four sevro_n97_h1_used edges starting at it. -/
private lemma sevro_n97_h1_used_le_four [Fintype (sevro_n97_h1_Pent M)] (reg : M.IsRegularOfDegree 4) (x : V) :
    ((sevro_n97_h1_used M).filter fun y => y.1 = x).card ≤ 4 := by
  have size : (M.neighborFinset x).card = 4 := by
    rw [card_neighborFinset_eq_degree, reg x]
  rw [← size]
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro y hy
    obtain ⟨hy, hx⟩ := mem_filter.mp hy
    obtain ⟨f, _, rfl⟩ := mem_image.mp hy
    change f.a = x at hx
    rw [← hx]
    exact (M.mem_neighborFinset _ _).mpr f.ab
  intro y hy z hz e
  exact Prod.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm) e

/-- sevro_n97_h1_P_new: P + 2 T ≤ 4 n + 2 T_in. -/
private lemma sevro_n97_h1_P_new [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (sevro_n97_h1_heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3) :
    (sevro_n97_h1_used M).card + 2 * (∑ x, (sevro_n97_h1_heavy M x).card) ≤
      4 * Fintype.card V + 2 * ∑ x, (sevro_n97_h1_heavyIn M x).card := by
  have per (x : V) : ((sevro_n97_h1_used M).filter fun y => y.1 = x).card + 2 * (sevro_n97_h1_heavy M x).card ≤
      4 + 2 * (sevro_n97_h1_heavyIn M x).card := by
    have h4 := sevro_n97_h1_used_le_four reg x
    have hm := matching x
    by_cases hin : (sevro_n97_h1_heavyIn M x).Nonempty
    · have hpos := card_pos.mpr hin
      have hsub : (sevro_n97_h1_heavyIn M x).card ≤ (sevro_n97_h1_heavy M x).card := card_filter_le _ _
      omega
    · rw [not_nonempty_iff_eq_empty.mp hin, card_empty]
      by_cases hne : (sevro_n97_h1_heavy M x).Nonempty
      · obtain ⟨w, hw⟩ := hne
        have hout : w ∉ sevro_n97_h1_N2 M x := by
          intro hmem
          have : w ∈ sevro_n97_h1_heavyIn M x := mem_filter.mpr ⟨hw, hmem⟩
          rw [not_nonempty_iff_eq_empty.mp hin] at this
          exact notMem_empty w this
        have h2 := sevro_n97_h1_used_le_two_of_heavy_out R reg small hw hout
        have hpos : 0 < (sevro_n97_h1_heavy M x).card := (Finset.card_pos.mpr ⟨w, hw⟩)
        omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
        omega
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at h
  rw [sevro_n97_h1_count_by (sevro_n97_h1_used M) univ Prod.fst (fun _ _ => mem_univ _)] at h
  linarith [h]

/-- When the sevro_n97_h1_heavy partner lies in sevro_n97_h1_N2, the sevro_n97_h1_spare neighbour is adjacent to it. -/
private lemma sevro_n97_h1_spare_adj_partner (R : sevro_n97_h1_Rules M) {x w r : V}
    (hin : w ∈ sevro_n97_h1_N2 M x) (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ sevro_n97_h1_D M w x) : M.Adj r w := by
  obtain ⟨_, q, xq, qw⟩ := (sevro_n97_h1_mem_N2_iff x w).mp hin
  by_cases hqr : q = r
  · exact hqr ▸ qw
  exfalso
  have hq := inside q xq hqr
  obtain ⟨_, _, a, qa, aw⟩ := sevro_n97_h1_arm hq
  have aq : a ≠ q := qa.ne.symm
  exact R.tri q a w qa aw qw.symm

/-- The sevro_n97_h1_link of an sevro_n97_h1_arm is adjacent to the partner, so the partner's neighbours are r and the links. -/
private lemma sevro_n97_h1_nonArm_card (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ sevro_n97_h1_heavy M x) : (sevro_n97_h1_nonArm M x w).card = 6 := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  have disj : ((sevro_n97_h1_D M w x : Finset V) : Set V).PairwiseDisjoint
      (fun p => ((M.neighborFinset p).erase x).erase (sevro_n97_h1_link M p w)) := by
    intro p hp q hq hpq
    refine disjoint_left.mpr fun u hup huq => ?_
    have hup' := (mem_erase.mp hup).2
    have huq' := (mem_erase.mp huq).2
    obtain ⟨ux, pu⟩ := mem_erase.mp hup'
    obtain ⟨_, qu⟩ := mem_erase.mp huq'
    obtain ⟨xp, _, _⟩ := sevro_n97_h1_arm hp
    obtain ⟨xq, _, _⟩ := sevro_n97_h1_arm hq
    exact sevro_n97_h1_apart R.no4 xp xq ((M.mem_neighborFinset _ _).mp pu)
      ((M.mem_neighborFinset _ _).mp qu) hpq ux rfl
  have each (p : V) (hp : p ∈ sevro_n97_h1_D M w x) :
      (((M.neighborFinset p).erase x).erase (sevro_n97_h1_link M p w)).card = 2 := by
    obtain ⟨xp, _, _⟩ := sevro_n97_h1_arm hp
    obtain ⟨pl, _, lx, _⟩ := sevro_n97_h1_arm_link R nw hp
    rw [card_erase_of_mem (mem_erase.mpr ⟨lx, (M.mem_neighborFinset _ _).mpr pl⟩),
      sevro_n97_h1_children_card reg xp]
  rw [sevro_n97_h1_nonArm, card_biUnion disj, sum_congr rfl each, sum_const, smul_eq_mul,
    sevro_n97_h1_arms_card R reg small hw]

private lemma sevro_n97_h1_nonArm_subset (R : sevro_n97_h1_Rules M) {x w : V} (hw : w ∈ sevro_n97_h1_heavy M x) :
    sevro_n97_h1_nonArm M x w ⊆ sevro_n97_h1_N2 M x := by
  intro u hu
  obtain ⟨p, hp, hup⟩ := mem_biUnion.mp hu
  have hux := (mem_erase.mp (mem_erase.mp hup).2).1
  have pu := (mem_erase.mp (mem_erase.mp hup).2).2
  obtain ⟨xp, _, _⟩ := sevro_n97_h1_arm hp
  exact (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨hux, p, xp, (M.mem_neighborFinset _ _).mp pu⟩

/-- A non-sevro_n97_h1_arm child is not adjacent to the sevro_n97_h1_heavy partner. -/
private lemma sevro_n97_h1_nonArm_not_adj (R : sevro_n97_h1_Rules M) {x w u : V} (hw : w ∈ sevro_n97_h1_heavy M x)
    (hu : u ∈ sevro_n97_h1_nonArm M x w) : ¬ M.Adj u w := by
  intro uw
  obtain ⟨p, hp, hup⟩ := mem_biUnion.mp hu
  have hne := (mem_erase.mp hup).1
  have pu := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hup).2).2
  exact hne (sevro_n97_h1_link_unique R (sevro_n97_h1_arm hp).2.1 pu uw)

private lemma sevro_n97_h1_mem_nonArm_parent {x w u : V} (hu : u ∈ sevro_n97_h1_nonArm M x w) :
    ∃ p ∈ sevro_n97_h1_D M w x, M.Adj p u ∧ u ≠ x := by
  obtain ⟨p, hp, hup⟩ := mem_biUnion.mp hu
  exact ⟨p, hp, (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hup).2).2,
    (mem_erase.mp (mem_erase.mp hup).2).1⟩

/-- Turns and hex sevro_n97_h1_turns starting at x, as a fibre. -/
private lemma sevro_n97_h1_fiber_snd_mem [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) {x : V} {y : V × V}
    (hy : y ∈ (sevro_n97_h1_turns M ∪ sevro_n97_h1_hexTurns M).filter fun y => y.1 = x) : y.2 ∈ sevro_n97_h1_N2 M x := by
  obtain ⟨hm, hx⟩ := mem_filter.mp hy
  obtain ⟨a, c⟩ := y
  change a = x at hx
  subst a
  rcases mem_union.mp hm with ht | hh
  · obtain ⟨f, _, he⟩ := mem_image.mp ht
    change (f.a, f.c) = (x, c) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨f.ac.symm, f.b, f.ab, f.bc⟩
  · obtain ⟨z, w, hw⟩ := (mem_filter.mp hh).2
    obtain ⟨_, _, cx, _, _, path, _⟩ := mem_filter.mp hw
    exact (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨cx, path⟩

/-- The sevro_n97_h1_link of an sevro_n97_h1_arm is not the sevro_n97_h1_spare neighbour: the sevro_n97_h1_link lies in sevro_n97_h1_N2, the sevro_n97_h1_spare is adjacent to x. -/
private lemma sevro_n97_h1_link_ne_spare (R : sevro_n97_h1_Rules M) {x w r p : V} (nw : ¬ M.Adj x w) (xr : M.Adj x r)
    (hp : p ∈ sevro_n97_h1_D M w x) : sevro_n97_h1_link M p w ≠ r := by
  intro e
  obtain ⟨_, _, _, hmem⟩ := sevro_n97_h1_arm_link R nw hp
  exact sevro_n97_h1_not_adj_of_mem_N2 R ((mem_inter.mp hmem).2) (e ▸ xr)

/-- The forward pentagon x - r - w - sevro_n97_h1_link p w - p - x. -/
private noncomputable def sevro_n97_h1_witnessPent (R : sevro_n97_h1_Rules M) {x w r p : V} (xr : M.Adj x r) (rw : M.Adj r w)
    (wx : w ≠ x) (nw : ¬ M.Adj x w) (hp : p ∈ sevro_n97_h1_D M w x) (pr : p ≠ r) : sevro_n97_h1_Pent M :=
  ⟨x, r, w, sevro_n97_h1_link M p w, p, xr, rw, (sevro_n97_h1_arm_link R nw hp).2.1.symm, (sevro_n97_h1_arm_link R nw hp).1.symm,
    ((sevro_n97_h1_arm hp).1).symm, wx.symm, (sevro_n97_h1_link_ne_spare R nw xr hp).symm, (sevro_n97_h1_arm hp).2.1.symm, (sevro_n97_h1_arm_link R nw hp).2.2.1,
    pr⟩

/-- At a vertex whose sevro_n97_h1_heavy partner lies in sevro_n97_h1_N2, the four edges (x, r) and (x, p) for arms p
are all sevro_n97_h1_used, so at least three sevro_n97_h1_used edges start at x. -/
private lemma sevro_n97_h1_used_ge_three_of_heavy_in [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M)
    (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w r : V} (hw : w ∈ sevro_n97_h1_heavy M x) (hin : w ∈ sevro_n97_h1_N2 M x) (xr : M.Adj x r)
    (hr : r ∉ sevro_n97_h1_D M w x) (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ sevro_n97_h1_D M w x) :
    3 ≤ ((sevro_n97_h1_used M).filter fun y => y.1 = x).card := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  have rw := sevro_n97_h1_spare_adj_partner R hin inside
  have wx : w ≠ x := ((sevro_n97_h1_mem_N2_iff x w).mp hin).1
  have hsub : insert (x, r) ((sevro_n97_h1_D M w x).image fun p => (x, p)) ⊆
      (sevro_n97_h1_used M).filter fun y => y.1 = x := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · obtain ⟨p, hp⟩ : (sevro_n97_h1_D M w x).Nonempty :=
        (by have := sevro_n97_h1_arms_card R reg small hw; omega : 0 < (sevro_n97_h1_D M w x).card) |> card_pos.mp
      let g := sevro_n97_h1_witnessPent R xr rw wx nw hp (fun e => hr (e ▸ hp))
      refine mem_filter.mpr ⟨mem_image.mpr ⟨g, mem_univ _, ?_⟩, rfl⟩
      rfl
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      let g := sevro_n97_h1_witnessPent R xr rw wx nw hp (fun e => hr (e ▸ hp))
      refine mem_filter.mpr ⟨mem_image.mpr ⟨sevro_n97_h1_flipPent g, mem_univ _, ?_⟩, rfl⟩
      rfl
  have hcard : (insert (x, r) ((sevro_n97_h1_D M w x).image fun p => (x, p))).card = 4 := by
    have hinj : Set.InjOn (fun p : V => (x, p)) (sevro_n97_h1_D M w x) :=
      fun a _ b _ h => (Prod.mk.inj h).2
    rw [card_insert_of_notMem, card_image_of_injOn hinj, sevro_n97_h1_arms_card R reg small hw]
    intro hmem
    obtain ⟨q, hq, he⟩ := mem_image.mp hmem
    exact hr ((Prod.mk.inj he).2 ▸ hq)
  have := card_le_card hsub
  omega

/-- The second step of every forward pentagon along the sevro_n97_h1_spare edge is the sevro_n97_h1_heavy partner. -/
private lemma sevro_n97_h1_fwd_c_eq [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w r : V} (hw : w ∈ sevro_n97_h1_heavy M x) (hin : w ∈ sevro_n97_h1_N2 M x)
    (xr : M.Adj x r) (hr : r ∉ sevro_n97_h1_D M w x)
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ sevro_n97_h1_D M w x)
    (hsp : sevro_n97_h1_SpareAt (M := M) x r)
    {f : sevro_n97_h1_Pent M} (hf : f ∈ sevro_n97_h1_fwd M x r) : f.c = w := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  have rw := sevro_n97_h1_spare_adj_partner R hin inside
  have wx : w ≠ x := ((sevro_n97_h1_mem_N2_iff x w).mp hin).1
  obtain ⟨p, hp⟩ : (sevro_n97_h1_D M w x).Nonempty :=
    (by have := sevro_n97_h1_arms_card R reg small hw; omega : 0 < (sevro_n97_h1_D M w x).card) |> card_pos.mp
  let g := sevro_n97_h1_witnessPent R xr rw wx nw hp (fun e => hr (e ▸ hp))
  have hg : g ∈ sevro_n97_h1_fwd M x r := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  exact (sevro_n97_h1_fwd_same_c R hsp (sevro_n97_h1_used_ge_three_of_heavy_in R reg small hw hin xr hr inside) hf hg)

/-- No non-sevro_n97_h1_arm child is a turn target of x, when the sevro_n97_h1_heavy partner lies in sevro_n97_h1_N2. -/
private lemma sevro_n97_h1_nonArm_not_turn [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w r u : V} (hw : w ∈ sevro_n97_h1_heavy M x) (hin : w ∈ sevro_n97_h1_N2 M x)
    (xr : M.Adj x r) (hr : r ∉ sevro_n97_h1_D M w x)
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ sevro_n97_h1_D M w x)
    (hsp : sevro_n97_h1_SpareAt (M := M) x r)
    (hu : u ∈ sevro_n97_h1_nonArm M x w) : (x, u) ∉ sevro_n97_h1_turns M := by
  intro ht
  obtain ⟨f, _, hfe⟩ := mem_image.mp ht
  change (f.a, f.c) = (x, u) at hfe
  obtain ⟨hfa, hfc⟩ := Prod.mk.inj hfe
  rcases hsp f hfa with hb | he
  · have hfwd : f ∈ sevro_n97_h1_fwd M x r := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hfa⟩, hb⟩
    have hcw := sevro_n97_h1_fwd_c_eq R reg small hw hin xr hr inside hsp hfwd
    have uw : u = w := hfc.symm.trans hcw
    obtain ⟨p, hp, pu, _⟩ := sevro_n97_h1_mem_nonArm_parent hu
    obtain ⟨_, _, a, pa, aw⟩ := sevro_n97_h1_arm hp
    rw [uw] at pu
    exact R.tri p a w pa aw pu.symm
  · let g := sevro_n97_h1_flipPent f
    have hga : g.a = x := hfa
    have hgb : g.b = r := he
    have hfwd : g ∈ sevro_n97_h1_fwd M x r := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hga⟩, hgb⟩
    have hgw : g.c = w := sevro_n97_h1_fwd_c_eq R reg small hw hin xr hr inside hsp hfwd
    have hdw : f.d = w := hgw
    have huw : M.Adj u w := by
      have := f.cd
      rw [hdw] at this
      rw [← hfc]
      exact this
    exact sevro_n97_h1_nonArm_not_adj R hw hu huw

/-- Every neighbour of the sevro_n97_h1_heavy partner other than the sevro_n97_h1_spare is the sevro_n97_h1_link of an sevro_n97_h1_arm. -/
private lemma sevro_n97_h1_nbr_partner (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w r z : V} (hw : w ∈ sevro_n97_h1_heavy M x) (rw : M.Adj r w) (xr : M.Adj x r)
    (hr : r ∉ sevro_n97_h1_D M w x) (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ sevro_n97_h1_D M w x)
    (zw : M.Adj z w) (zr : z ≠ r) :
    ∃ p ∈ sevro_n97_h1_D M w x, z = sevro_n97_h1_link M p w := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  -- z is not a neighbour of x: otherwise z is an sevro_n97_h1_arm or the sevro_n97_h1_spare
  have nzx : ¬ M.Adj x z := by
    intro xz
    by_cases hzr : z = r
    · exact zr hzr
    have hz := inside z xz hzr
    obtain ⟨_, _, a, za, aw⟩ := sevro_n97_h1_arm hz
    exact R.tri z a w za aw zw.symm
  -- the three links and r are four distinct neighbours of w
  let L := insert r ((sevro_n97_h1_D M w x).image fun p => sevro_n97_h1_link M p w)
  have hsub : L ⊆ M.neighborFinset w := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact (M.mem_neighborFinset _ _).mpr rw.symm
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact (M.mem_neighborFinset _ _).mpr (sevro_n97_h1_arm_link R nw hp).2.1.symm
  have hinj : Set.InjOn (fun p => sevro_n97_h1_link M p w) (sevro_n97_h1_D M w x) := by
    intro p hp q hq he
    by_contra hpq
    obtain ⟨xp, _, _⟩ := sevro_n97_h1_arm hp
    obtain ⟨xq, _, _⟩ := sevro_n97_h1_arm hq
    obtain ⟨pl, _, lx, _⟩ := sevro_n97_h1_arm_link R nw hp
    exact sevro_n97_h1_apart R.no4 xp xq pl (show M.Adj q (sevro_n97_h1_link M p w) by have h := (sevro_n97_h1_arm_link R nw hq).1; have heq : sevro_n97_h1_link M q w = sevro_n97_h1_link M p w := he.symm; rwa [heq] at h) hpq lx rfl
  have hrL : r ∉ (sevro_n97_h1_D M w x).image fun p => sevro_n97_h1_link M p w := by
    intro hmem
    obtain ⟨p, hp, he⟩ := mem_image.mp hmem
    exact sevro_n97_h1_link_ne_spare R nw xr hp he
  have hcard : L.card = 4 := by
    rw [card_insert_of_notMem hrL, card_image_of_injOn hinj, sevro_n97_h1_arms_card R reg small hw]
  have hdeg : (M.neighborFinset w).card = 4 := by
    rw [card_neighborFinset_eq_degree, reg w]
  have hL : L = M.neighborFinset w :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hdeg])
  have hzL : z ∈ L := by rw [hL]; exact (M.mem_neighborFinset _ _).mpr zw.symm
  rcases mem_insert.mp hzL with h | h
  · exact (zr h).elim
  · obtain ⟨p, hp, he⟩ := mem_image.mp h
    exact ⟨p, hp, he.symm⟩

/-- No non-sevro_n97_h1_arm child is a hex-turn target of x, when the sevro_n97_h1_heavy partner lies in sevro_n97_h1_N2. -/
private lemma sevro_n97_h1_nonArm_not_hex [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w r u : V} (hw : w ∈ sevro_n97_h1_heavy M x) (hin : w ∈ sevro_n97_h1_N2 M x)
    (xr : M.Adj x r) (hr : r ∉ sevro_n97_h1_D M w x)
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ sevro_n97_h1_D M w x)
    (hsp : sevro_n97_h1_SpareAt (M := M) x r)
    (hu : u ∈ sevro_n97_h1_nonArm M x w) : (x, u) ∉ sevro_n97_h1_hexTurns M := by
  intro hh
  obtain ⟨b, z, ht⟩ := (mem_filter.mp hh).2
  obtain ⟨_, hub, _, hbx, nxz, _, hpb, uz, bz⟩ := mem_filter.mp ht
  have hub' : u ≠ b := hub
  have hbx' : b ≠ x := hbx
  have nxz' : ¬ M.Adj x z := nxz
  have uz' : M.Adj u z := uz
  have bz' : M.Adj b z := bz
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  have rw := sevro_n97_h1_spare_adj_partner R hin inside
  obtain ⟨p, hp, pu, ux⟩ := sevro_n97_h1_mem_nonArm_parent hu
  obtain ⟨xp, _, _⟩ := sevro_n97_h1_arm hp
  obtain ⟨pl, lw, lx, _⟩ := sevro_n97_h1_arm_link R nw hp
  have zw : z ≠ w := fun e => sevro_n97_h1_nonArm_not_adj R hw hu (e ▸ uz')
  have hbN2 : b ∈ sevro_n97_h1_N2 M x := (sevro_n97_h1_mem_N2_iff _ _).mpr ⟨hbx', hpb⟩
  obtain ⟨_, q, xq, qb⟩ := (sevro_n97_h1_mem_N2_iff x b).mp hbN2
  have hqr : q = r := by
    by_contra hne
    have hq := inside q xq hne
    by_cases hqp : q = p
    · rw [hqp] at xq qb
      have hzq : z ≠ p := fun e => nxz' (e ▸ xp)
      exact R.no4 (sevro_n97_h1_shortSquare pu uz' bz'.symm qb.symm hzq.symm hub')
    · exact sevro_n97_h1_only_parent_arms R reg small hw hp hq (fun e => hqp e.symm) pu ux qb hbx'
        uz' bz' nxz' zw
  rw [hqr] at xq qb
  -- now q is r: x ~ r, r ~ b
  have bw : b ≠ w := by
    intro hbw
    have bzw : M.Adj z w := by rw [← hbw]; exact bz'.symm
    have zr : z ≠ r := fun e => nxz' (e ▸ xr)
    obtain ⟨p', hp', hzp'⟩ := sevro_n97_h1_nbr_partner R reg small hw rw xr hr inside bzw zr
    obtain ⟨xp', _, _⟩ := sevro_n97_h1_arm hp'
    by_cases hpp : p' = p
    · rw [hpp] at hzp'
      have hzu : M.Adj u (sevro_n97_h1_link M p w) := by rw [← hzp']; exact uz'
      exact R.tri p u (sevro_n97_h1_link M p w) pu hzu pl.symm
    · have p'z : M.Adj p' z := by rw [hzp']; exact (sevro_n97_h1_arm_link R nw hp').1
      have zx : z ≠ x := fun e => sevro_n97_h1_not_adj_of_mem_N2 R ((sevro_n97_h1_mem_N2_iff _ _).mpr ⟨ux, p, xp, pu⟩) (by rw [e] at uz'; exact uz'.symm)
      let f : sevro_n97_h1_Pent M := ⟨x, p, u, z, p', xp, pu, uz', p'z.symm, xp'.symm,
        ux.symm, (fun e => nxz' (e ▸ xp)), (fun e => sevro_n97_h1_not_adj_of_mem_N2 R ((sevro_n97_h1_mem_N2_iff _ _).mpr ⟨ux, p, xp, pu⟩) (e ▸ xp')),
        zx, (fun e => hpp e)⟩
      rcases hsp f rfl with h | h
      · exact hr (h ▸ hp)
      · exact hr (h ▸ hp')
  have ul : u ≠ sevro_n97_h1_link M p w := fun e => sevro_n97_h1_nonArm_not_adj R hw hu (by rw [e]; exact lw)
  have pz : p ≠ z := fun e => nxz' (e ▸ xp)
  have zr : z ≠ r := fun e => nxz' (e ▸ xr)
  have rl : r ≠ sevro_n97_h1_link M p w := (sevro_n97_h1_link_ne_spare R nw xr hp).symm
  have wp : w ≠ p := (sevro_n97_h1_arm hp).2.1.symm
  exact sevro_n97_h1_seven R rw lw.symm pl.symm pu uz' bz'.symm qb.symm
    rl wp ul.symm pz hub' zr bw

/-- At a vertex whose sevro_n97_h1_heavy partner lies in sevro_n97_h1_N2, at most six sevro_n97_h1_turns or hex sevro_n97_h1_turns start there. -/
private lemma sevro_n97_h1_union_le_six_of_heavy_in [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M)
    (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ sevro_n97_h1_heavy M x) (hin : w ∈ sevro_n97_h1_N2 M x) :
    (((sevro_n97_h1_turns M ∪ sevro_n97_h1_hexTurns M).filter fun y => y.1 = x).card) ≤ 6 := by
  obtain ⟨r, xr, hr, inside, hsp⟩ := sevro_n97_h1_spare_data R reg small hw
  have hsub : ((sevro_n97_h1_turns M ∪ sevro_n97_h1_hexTurns M).filter fun y => y.1 = x).image Prod.snd ⊆
      sevro_n97_h1_N2 M x \ sevro_n97_h1_nonArm M x w := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    refine mem_sdiff.mpr ⟨sevro_n97_h1_fiber_snd_mem R hy, ?_⟩
    intro hu
    obtain ⟨hm, hx⟩ := mem_filter.mp hy
    have hyx : y = (x, y.2) := Prod.ext hx rfl
    rcases mem_union.mp hm with ht | hh
    · exact sevro_n97_h1_nonArm_not_turn R reg small hw hin xr hr inside hsp hu (hyx ▸ ht)
    · exact sevro_n97_h1_nonArm_not_hex R reg small hw hin xr hr inside hsp hu (hyx ▸ hh)
  have hinj : Set.InjOn Prod.snd
      (((sevro_n97_h1_turns M ∪ sevro_n97_h1_hexTurns M).filter fun y => y.1 = x) : Set (V × V)) := by
    intro a ha b hb e
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  have hcard := card_image_of_injOn hinj
  have hle := card_le_card hsub
  have hU := sevro_n97_h1_nonArm_card R reg small hw
  have hN := sevro_n97_h1_N2_card reg R.no4 x
  have hUs := sevro_n97_h1_nonArm_subset R hw
  rw [card_sdiff_of_subset hUs, hN, hU] at hle
  omega

/-- sevro_n97_h1_both_new: Q + H + 6 T_in ≤ 12 n + 2 L. -/
private lemma sevro_n97_h1_both_new [Fintype (sevro_n97_h1_Pent M)] (R : sevro_n97_h1_Rules M) (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (sevro_n97_h1_heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3) :
    (sevro_n97_h1_turns M).card + (sevro_n97_h1_hexTurns M).card + 6 * (∑ x, (sevro_n97_h1_heavyIn M x).card) ≤
      12 * Fintype.card V + 2 * ∑ f : sevro_n97_h1_Pent M, sevro_n97_h1_mark f := by
  let s := sevro_n97_h1_turns M ∪ sevro_n97_h1_hexTurns M
  have per (x : V) : (s.filter fun y => y.1 = x).card + 6 * (sevro_n97_h1_heavyIn M x).card ≤ 12 := by
    by_cases hin : (sevro_n97_h1_heavyIn M x).Nonempty
    · obtain ⟨w, hw⟩ := hin
      obtain ⟨hwh, hwN⟩ := mem_filter.mp hw
      have h6 := sevro_n97_h1_union_le_six_of_heavy_in R reg small hwh hwN
      have hpos : 0 < (sevro_n97_h1_heavyIn M x).card := card_pos.mpr ⟨w, hw⟩
      have hsub : (sevro_n97_h1_heavyIn M x).card ≤ (sevro_n97_h1_heavy M x).card := card_filter_le _ _
      have hm := matching x
      have : (sevro_n97_h1_heavyIn M x).card = 1 := by omega
      unfold s
      omega
    · rw [not_nonempty_iff_eq_empty.mp hin, card_empty]
      have h12 : (s.filter fun y => y.1 = x).card ≤ 12 := by
        rw [← sevro_n97_h1_N2_card reg R.no4 x]
        refine card_le_card_of_injOn Prod.snd ?_ ?_
        · intro y hy
          unfold s at hy
          exact sevro_n97_h1_fiber_snd_mem R hy
        · intro a ha b hb e
          exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
      omega
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at h
  rw [sevro_n97_h1_count_by s univ Prod.fst (fun _ _ => mem_univ _)] at h
  have hov := sevro_n97_h1_overlap_bound R
  have hsum := card_union_add_card_inter (sevro_n97_h1_turns M) (sevro_n97_h1_hexTurns M)
  change s.card + 6 * _ ≤ _ at h
  linarith [h, hov, hsum]

/-- The linear combination, in integers so that truncated subtraction is avoided. -/
private lemma sevro_n97_h1_combine_int {n T Tin F S P Q L H O E : ℤ}
    (marks : 5 * L ≤ F) (edges : 3 * F ≤ 3 * P + 4 * L)
    (cost1 : E + F ≤ 3 * Q) (cost2 : 2 * Q + L ≤ 2 * F)
    (cover : O ≤ P + Q + E + E) (both : Q + H + 6 * Tin ≤ 12 * n + 2 * L)
    (hex : S ≤ H + 6 * T) (dense : 322 * n + 18 * T ≤ 2 * (n * n) + 7 * S + 2 * O)
    (pnew : P + 2 * T ≤ 4 * n + 2 * Tin) (ht : T ≤ n) :
    4314 * n + 530 * Tin ≤ 44 * (n * n) := by
  linarith

/-- Core contradiction: the hypotheses sevro_n97_h1_shared by the n = 97 and n = 98 leaves rule out n ≤ 98. -/
private lemma sevro_n97_h1_no_small_order (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj]
    (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no7 : ¬ cycleGraph 7 ⊑ M)
    (c5 : cycleGraph 5 ⊑ M)
    (matching : ∀ x, (sevro_n97_h1_heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (sevro_n97_h1_D M x w).card ≤ 3)
    (ht : (∑ x, (sevro_n97_h1_heavy M x).card) ≤ Fintype.card V)
    (hle : Fintype.card V ≤ 98) : False := by
  let _ := sevro_n97_h1_pentFinite M
  let R : sevro_n97_h1_Rules M := ⟨tri, no4, no7, no8⟩
  have hmarks := sevro_n97_h1_marks_bound R (M := M)
  have hedges := sevro_n97_h1_edge_bound R reg
  have hcost := sevro_n97_h1_exit_total R reg
  have hcover := sevro_n97_h1_cover_total R
  have hboth := sevro_n97_h1_both_new R reg matching small
  have hpnew := sevro_n97_h1_P_new R reg matching small
  have zero : (∑ x, (sevro_n97_h1_full M x).card) = 0 := by
    apply sum_eq_zero
    intro x _
    have empty : ¬ (sevro_n97_h1_full M x).Nonempty := by
      rintro ⟨w, hw⟩
      obtain ⟨hn, hd⟩ := (mem_filter.mp hw).2
      have := small x w hn
      omega
    rw [not_nonempty_iff_eq_empty.mp empty, card_empty]
  have hex := sevro_n97_h1_hex_total R reg
  rw [zero, mul_zero, add_zero] at hex
  have hdense := sevro_n97_h1_dense_overlap reg R.tri R.no4 R.no8
  have key := sevro_n97_h1_combine_int
    (n := (Fintype.card V : ℤ)) (T := ((∑ x, (sevro_n97_h1_heavy M x).card : ℕ) : ℤ))
    (Tin := ((∑ x, (sevro_n97_h1_heavyIn M x).card : ℕ) : ℤ))
    (F := (Fintype.card (sevro_n97_h1_Pent M) : ℤ)) (S := ((∑ x, (sevro_n97_h1_triples M x).card : ℕ) : ℤ))
    (P := ((sevro_n97_h1_used M).card : ℤ)) (Q := ((sevro_n97_h1_turns M).card : ℤ))
    (L := ((∑ f : sevro_n97_h1_Pent M, sevro_n97_h1_mark f : ℕ) : ℤ)) (H := ((sevro_n97_h1_hexTurns M).card : ℤ))
    (O := ((∑ x, (sevro_n97_h1_evenReach M x ∩ (M.neighborFinset x ∪ sevro_n97_h1_N3 M x)).card : ℕ) : ℤ))
    (E := ((sevro_n97_h1_extended M).card : ℤ))
    (by exact_mod_cast hmarks) (by exact_mod_cast hedges)
    (by exact_mod_cast hcost.1) (by exact_mod_cast hcost.2)
    (by exact_mod_cast hcover) (by exact_mod_cast hboth)
    (by exact_mod_cast hex) (by exact_mod_cast hdense)
    (by exact_mod_cast hpnew) (by exact_mod_cast ht)
  have hTin : (0 : ℤ) ≤ ((∑ x, (sevro_n97_h1_heavyIn M x).card : ℕ) : ℤ) := Int.natCast_nonneg _
  have hn : (Fintype.card V : ℤ) ≤ 98 := by exact_mod_cast hle
  have h5 : 5 ≤ Fintype.card V := by
    obtain ⟨f⟩ := c5
    simpa using Fintype.card_le_of_injective f f.injective
  have hn5 : (5 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast h5
  have hn0 : (0 : ℤ) ≤ (Fintype.card V : ℤ) := Int.natCast_nonneg _
  have hmul : (Fintype.card V : ℤ) * Fintype.card V ≤ 98 * Fintype.card V :=
    mul_le_mul_of_nonneg_right hn hn0
  linarith



private lemma sevro_n97_h1_recover (t p q : ℕ)
    (a1 : 25 ≤ t) (a2 : t ≤ 48) (a3 : 30 ≤ p) (a4 : p ≤ 48)
    (a5 : 73 ≤ t + p) (a6 : t + p ≤ 80)
    (a7 : 2 * t + p + 2 ≤ q) (a8 : q ≤ 2 * t + p + 7)
    (a9 : 2 * t + 3 * p ≤ 194)
    (a10 : 3492 ≤ 40 * t + 53 * p) (a11 : 1164 ≤ 14 * t + 17 * p)
    (a12 : 28518 + 157 * t ≤ 231 * q + 185 * p)
    (a13 : 18 * q + 7 * p ≤ 1746 + 18 * t)
    (a14 : 97 * (121 - 97) + 8 * (2 * t) ≤ 3 * (12 * q))
    (a15 : 322 * 97 + 18 * (2 * t) ≤ 2 * (97 * 97) + 7 * (12 * q) + 12 * (10 * p)) :
    (3310 * 97 + 314 * (2 * t) ≤ 22 * (97 * 97) + 77 * (12 * q) + 74 * (10 * p)) ∧
    (2300 * 97 ≤ 20 * (97 * 97) + 200 * (2 * t) + 53 * (10 * p)) ∧
    (1090 * 97 ≤ 10 * (97 * 97) + 70 * (2 * t) + 17 * (10 * p)) := by
  interval_cases t <;> interval_cases p <;> omega

private theorem sevro_n97_h1_parent : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro V _ M _ n _B _d _s S6 _e S5 T hn reg no4 no8 nb tri c6 c5 no7
    h5 e12 theta matching large small tlo ht pent pack low dense charge mix cost price
  exfalso
  have hb : Fintype.card V ≤ 98 := by omega
  exact OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.sevro_n97_h1_no_small_order V M reg no4 no8 tri no7 c5 matching small ht hb

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro V _ M _ n B d s S6 e S5 m T hn reg no4 no8 nb tri c6 c5 no7
    h5 e12 theta matching large small pent low dense sym light
    t p q ht_eq hp_eq hq_eq htlo hthi hplo hphi hslo hshi hqlo hqhi
    hbudget hlow1 hlow2 hlow3 hupp hdense
  have sevro_tlo : 49 ≤ T := by omega
  have sevro_ht : T ≤ n := by omega
  have sevro_pack : 15 * S6 + 7 * S5 ≤ 180 * n + 90 * T := by omega
  have sevro_dense : 9 * S5 + 30 * T ≤ 60 * n := by omega
  have sevro_rec := OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.sevro_n97_h1_recover t p q (by omega) (by omega) hplo hphi hslo hshi
    hqlo hqhi hbudget hlow1 hlow2 hlow3 hupp
    (by simpa only [hn, ht_eq, hq_eq] using low)
    (by simpa only [hn, ht_eq, hp_eq, hq_eq] using dense)
  have sevro_charge : 3310 * n + 314 * T ≤ 22 * (n * n) + 77 * S6 + 74 * S5 := by
    simpa only [hn, ht_eq, hp_eq, hq_eq] using sevro_rec.1
  have sevro_mix : 2300 * n ≤ 20 * (n * n) + 200 * T + 53 * S5 := by
    simpa only [hn, ht_eq, hp_eq] using sevro_rec.2.1
  have sevro_cost : 1090 * n ≤ 10 * (n * n) + 70 * T + 17 * S5 := by
    simpa only [hn, ht_eq, hp_eq] using sevro_rec.2.2
  exact OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1.sevro_n97_h1_parent V M hn reg no4 no8 nb tri c6 c5 no7
    h5 e12 theta matching large small sevro_tlo sevro_ht pent sevro_pack
    low dense sevro_dense sevro_charge sevro_mix sevro_cost

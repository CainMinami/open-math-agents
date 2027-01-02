import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1
-- Credit: @Qwert-ly
/-!
At a vertex with three paths to a partner, every pentagon uses the spare edge.
If at least three incident edges occur on pentagons, the pentagons starting
along the spare edge have a common second step. Thus the number P of directed
pentagon edges and Q of directed pentagon turns satisfy P + Q + 2 T ≤ 4 n + F,
where F counts oriented rooted pentagons.

In the overlap of the even and odd layers, count edges and turns just once.
Beyond the second layer a turn with k completions has at most 3 - k exits.
Both orientations together give overlap at most P + 7 Q - 2 F.
Combining these counts with the parent packing argument leaves orders 97 to 100.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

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

private noncomputable def full (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) :=
  univ.filter fun w => ¬ M.Adj x w ∧ 4 ≤ (D M x w).card

private lemma cuts (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    heavy M x = (N3 M x).filter (fun w => 3 ≤ (D M x w).card) ∧
    full M x = (N3 M x).filter (fun w => 4 ≤ (D M x w).card) := by
  constructor
  · ext w
    simp only [heavy, mem_filter, mem_univ, true_and, mem_three no4]
    constructor
    · rintro ⟨hn, hd⟩
      exact ⟨⟨hn, card_pos.mp (by omega)⟩, hd⟩
    · exact fun h => ⟨h.1.1, h.2⟩
  · ext w
    simp only [full, mem_filter, mem_univ, true_and, mem_three no4]
    constructor
    · rintro ⟨hn, hd⟩
      exact ⟨⟨hn, card_pos.mp (by omega)⟩, hd⟩
    · exact fun h => ⟨h.1.1, h.2⟩

private lemma three_lower (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    72 + 2 * (heavy M x).card + 4 * (full M x).card ≤ 2 * (N3 M x).card + (triples M x).card := by
  obtain ⟨eq, eq'⟩ := cuts no4 x
  have hpt : ∀ w ∈ N3 M x, 2 * (D M x w).card +
      2 * (if 3 ≤ (D M x w).card then 1 else 0) +
      4 * (if 4 ≤ (D M x w).card then 1 else 0) ≤
      2 + (D M x w).card * ((D M x w).card - 1) := by
    intro w _
    have h : (D M x w).card ≤ 4 :=
      (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg w])
    generalize (D M x w).card = d at *
    interval_cases d <;> decide
  have hs := sum_le_sum hpt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_D_eq_36 reg no4,
    sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl)] at hs
  rw [eq, eq', card_filter, card_filter, triple_count no4, c6Ord]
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
    121 * Fintype.card V + 8 * (∑ x : V, (heavy M x).card) +
      16 * (∑ x : V, (full M x).card) ≤
      (∑ x : V, (evenReach M x).card) + 3 * ∑ x : V, (triples M x).card := by
  have local_bound : ∀ x : V, 121 + 8 * (heavy M x).card + 16 * (full M x).card + (∑ y : V, (lasts M y x).card) ≤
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

private lemma dense_overlap (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) :
    322 * Fintype.card V + 18 * (∑ x, (heavy M x).card) ≤
      2 * (Fintype.card V * Fintype.card V) + 7 * (∑ x, (triples M x).card) +
        2 * ∑ x, (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card := by
  have he := even_lower reg tri no4 no8
  have per : ∀ x : V, (evenReach M x).card + 4 + (N3 M x).card ≤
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
  omega

end Counting

section Packing

variable {V : Type} {M : SimpleGraph V}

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

private structure Pent (M : SimpleGraph V) where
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

private lemma pent_eq {f g : Pent M} (a : f.a = g.a) (b : f.b = g.b) (c : f.c = g.c)
    (d : f.d = g.d) (e : f.e = g.e) : f = g := by
  cases f
  cases g
  dsimp only at a b c d e
  subst_vars
  rfl

private noncomputable abbrev pentFinite (M : SimpleGraph V) [Fintype V] : Fintype (Pent M) :=
  Fintype.ofInjective (fun f : Pent M => (f.a, f.b, f.c, f.d, f.e)) (by
    intro f g h
    simp only [Prod.mk.injEq] at h
    exact pent_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

private def rot : Pent M ≃ Pent M where
  toFun f := ⟨f.b, f.c, f.d, f.e, f.a, f.bc, f.cd, f.de, f.ea, f.ab,
    f.bd, f.ce, f.da, f.eb, f.ac⟩
  invFun f := ⟨f.e, f.a, f.b, f.c, f.d, f.ea, f.ab, f.bc, f.cd, f.de,
    f.eb, f.ac, f.bd, f.ce, f.da⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def front (f : Pent M) := (f.a, f.c)

private def shared (f : Pent M) : Prop :=
  ∃ u v, M.Adj f.c u ∧ M.Adj u v ∧ M.Adj v f.a ∧ u ≠ f.d ∧ v ≠ f.e

private lemma next_excl (R : Rules M) (f : Pent M) (h : shared f) :
    ¬ shared (rot f) := by
  obtain ⟨u, v, cu, uv, va, ud, _⟩ := h
  rintro ⟨i, j, di, ij, jb, _, ja⟩
  exact noTrace R.tri R.no4 R.no8 va.symm uv.symm cu.symm f.cd di ij jb f.ab.symm
    (far R f.ab f.bc cu) (far R va f.ab f.bc) ud
    (far R f.bc.symm jb.symm ij.symm) (far R f.cd.symm f.bc.symm jb.symm)
    (far R di.symm f.cd.symm f.bc.symm) ja (far R f.bc cu uv)

private lemma second_excl (R : Rules M) (f : Pent M) (h : shared f) :
    ¬ shared (rot (rot f)) := by
  obtain ⟨u, v, cu, uv, va, _, ve⟩ := h
  rintro ⟨i, j, ei, ij, jc, ia, _⟩
  change M.Adj f.e i at ei
  change M.Adj j f.c at jc
  have cv := far R f.bc.symm f.ab.symm va.symm
  have ua := far R cu.symm f.bc.symm f.ab.symm
  have ej := far R f.de.symm f.cd.symm jc.symm
  have ic := far R ei.symm f.de.symm f.cd.symm
  by_cases eq : j = u
  · subst j
    exact noTrace R.tri R.no4 R.no8 f.bc.symm f.ab.symm va.symm uv.symm ij.symm
      ei.symm f.de.symm f.cd.symm f.ac.symm (far R f.bc cu uv) ua.symm
      (far R va f.ea.symm ei) ej.symm (far R ij cu.symm f.cd) f.ce.symm f.bd.symm
  exact seven R cu uv va f.ea.symm ei ij jc cv ua ve ia.symm ej ic eq

-- A shared turn is the only one of its kind on this pentagon.
private noncomputable def mark (f : Pent M) : ℕ := if shared f then 1 else 0

private lemma incompatible {f g : Pent M} (h : shared f → ¬ shared g) :
    mark f + mark g ≤ 1 := by
  unfold mark
  by_cases hf : shared f
  · simp [hf, h hf]
  · rw [if_neg hf]
    split <;> decide

private lemma five_numbers {a b c d e : ℕ}
    (ab : a + b ≤ 1) (ac : a + c ≤ 1) (bc : b + c ≤ 1)
    (bd : b + d ≤ 1) (cd : c + d ≤ 1) (ce : c + e ≤ 1)
    (de : d + e ≤ 1) (da : d + a ≤ 1) (ea : e + a ≤ 1) (eb : e + b ≤ 1) :
    a + b + c + d + e ≤ 1 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0 <;> omega
    · omega
  · omega

private lemma one_mark (R : Rules M) (f : Pent M) :
    mark f + mark (rot f) + mark (rot (rot f)) + mark (rot.symm (rot.symm f)) +
      mark (rot.symm f) ≤ 1 := by
  apply five_numbers
  · exact incompatible (next_excl R f)
  · exact incompatible (second_excl R f)
  · exact incompatible (next_excl R (rot f))
  · exact incompatible (second_excl R (rot f))
  · exact incompatible (next_excl R (rot (rot f)))
  · exact incompatible (second_excl R (rot (rot f)))
  · exact incompatible (next_excl R (rot.symm (rot.symm f)))
  · exact incompatible (second_excl R (rot.symm (rot.symm f)))
  · exact incompatible (next_excl R (rot.symm f))
  · exact incompatible (second_excl R (rot.symm f))

private lemma shift_sum [Fintype (Pent M)] (g : Pent M → ℕ) :
    (∑ f : Pent M, g (rot f)) = ∑ f : Pent M, g f :=
  Equiv.sum_comp rot g

private lemma back_sum [Fintype (Pent M)] (g : Pent M → ℕ) :
    (∑ f : Pent M, g (rot.symm f)) = ∑ f : Pent M, g f :=
  Equiv.sum_comp rot.symm g

private lemma marks_bound [Fintype (Pent M)] (R : Rules M) :
    5 * (∑ f : Pent M, mark f) ≤ Fintype.card (Pent M) := by
  have h := sum_le_sum (fun f (_ : f ∈ (univ : Finset (Pent M))) => one_mark R f)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at h
  rw [shift_sum (fun f : Pent M => mark (rot f)), back_sum (fun f : Pent M => mark (rot.symm f)),
    shift_sum (M := M) mark, back_sum (M := M) mark] at h
  omega

private lemma count_by {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β) (p : α → β)
    (hp : ∀ x ∈ s, p x ∈ t) :
    (∑ y ∈ t, (s.filter fun x => p x = y).card) = s.card := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ s, (1 : ℕ) := by
      refine sum_congr rfl fun x hx => ?_
      simp [hp x hx]
    _ = _ := by simp

private lemma same_turn (R : Rules M) {f g : Pent M} (h : front f = front g)
    (ne : f ≠ g) : f.d ≠ g.d ∧ shared f := by
  have a : f.a = g.a := congrArg Prod.fst h
  have c : f.c = g.c := congrArg Prod.snd h
  have b := uniqueCommon R.no4 f.ac f.ab f.bc.symm (a.symm ▸ g.ab) (c.symm ▸ g.bc.symm)
  have dd : f.d ≠ g.d := by
    intro d
    have e := uniqueCommon R.no4 f.da f.de f.ea.symm (d.symm ▸ g.de) (a.symm ▸ g.ea.symm)
    exact ne (pent_eq a b c d e)
  have ee : f.e ≠ g.e := by
    intro e
    exact dd (uniqueCommon R.no4 f.ce f.cd f.de.symm (c.symm ▸ g.cd) (e.symm ▸ g.de.symm))
  exact ⟨dd, g.d, g.e, c.symm ▸ g.cd, g.de, a.symm ▸ g.ea, dd.symm, ee.symm⟩

private noncomputable def turns (M : SimpleGraph V) [Fintype (Pent M)] : Finset (V × V) :=
  univ.image (front (M := M))

-- If two turns at b have the same first edge, the two pentagons
-- must agree one step further back, or their union contains an octagon.
private lemma fork (R : Rules M) {f g : Pent M}
    (a : f.a = g.a) (b : f.b = g.b) (c : f.c ≠ g.c) :
    f.e = g.e ∧ shared (rot.symm f) := by
  have av : M.Adj f.a g.e := a.symm ▸ g.ea.symm
  have zb : M.Adj g.c f.b := b.symm ▸ g.bc.symm
  have e : f.e = g.e := by
    by_contra ne
    exact noTrace R.tri R.no4 R.no8 f.bc f.cd f.de f.ea av g.de.symm g.cd.symm zb
      f.bd f.ce f.da ne (a.symm ▸ g.da.symm) g.ce.symm (b.symm ▸ g.bd.symm) c.symm
  have d : f.d ≠ g.d := by
    intro eq
    exact c (uniqueCommon R.no4 f.bd f.bc f.cd.symm zb.symm (eq.symm ▸ g.cd.symm))
  exact ⟨e, g.c, g.d, zb.symm, g.cd, (show M.Adj g.d f.e from e.symm ▸ g.de), c.symm, d.symm⟩

private lemma other_arm {s : Finset V} (hs : 3 ≤ s.card) (p q : V) :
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

private lemma pent_at [Fintype (Pent M)] (R : Rules M) (x : V) :
    (E2 M x).card ≤ (univ.filter fun f : Pent M => f.a = x).card := by
  let s := univ.filter fun f : Pent M => f.a = x
  have sub : E2 M x ⊆ s.image (fun f => (f.c, f.d)) := by
    rintro ⟨c, d⟩ h
    obtain ⟨_, ⟨b, xb, bc, cx⟩, ⟨e, xe, ed, dx⟩, cd⟩ := mem_filter.mp h
    have bd : b ≠ d := far R xb.symm xe ed
    have ce : c ≠ e := far R bc.symm xb.symm xe
    have eb : e ≠ b := fun eq => R.tri b c d bc cd (eq ▸ ed).symm
    let f : Pent M := ⟨x, b, c, d, e, xb, bc, cd, ed.symm, xe.symm, cx.symm, bd, ce, dx, eb⟩
    exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  exact (card_le_card sub).trans card_image_le

private lemma pent_lower [Fintype (Pent M)] (R : Rules M) :
    (∑ x, (E2 M x).card) ≤ Fintype.card (Pent M) := by
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => pent_at R x)
  rw [count_by univ univ (fun f : Pent M => f.a) (fun _ _ => mem_univ _), card_univ] at h
  exact h

private noncomputable def hexTurns (M : SimpleGraph V) [DecidableRel M.Adj] :=
  univ.filter fun y : V × V => ∃ z w, (y.2, z, w) ∈ triples M y.1

private lemma reverse_size (R : Rules M) {x w : V} (hn : ¬ M.Adj x w) :
    (D M x w).card ≤ (D M w x).card := by
  have path (a : V) (ha : a ∈ D M x w) : ∃ p ∈ D M w x, M.Adj p a := by
    obtain ⟨wa, h⟩ := mem_inter.mp ha
    obtain ⟨_, p, xp, pa⟩ := (mem_N2_iff _ _).mp h
    exact ⟨p, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr xp,
      (mem_N2_iff _ _).mpr ⟨fun e => hn (e ▸ xp), a,
        (M.mem_neighborFinset _ _).mp wa, pa.symm⟩⟩, pa⟩
  let _ : Nonempty V := ⟨x⟩
  choose! f hf using path
  refine card_le_card_of_injOn f (fun a ha => (hf a ha).1) ?_
  intro a ha b hb eq
  have pw := ((mem_N2_iff _ _).mp (mem_inter.mp (hf a ha).1).2).1
  exact uniqueCommon R.no4 pw (hf a ha).2
    ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1)
    (eq.symm ▸ (hf b hb).2) ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1)

private lemma arm {x w p : V} (h : p ∈ D M w x) :
    M.Adj x p ∧ p ≠ w ∧ ∃ a, M.Adj p a ∧ M.Adj a w := by
  obtain ⟨xp, h2⟩ := mem_inter.mp h
  obtain ⟨pw, a, wa, ap⟩ := (mem_N2_iff _ _).mp h2
  exact ⟨(M.mem_neighborFinset _ _).mp xp, pw, a, ap.symm, wa.symm⟩

private lemma short_side (R : Rules M) (f : Pent M) {w : V}
    (nw : ¬ M.Adj f.a w) (sw : 3 ≤ (D M w f.a).card)
    (he : f.e ∈ D M w f.a) (cw : M.Adj f.c w) : False := by
  obtain ⟨t, ht, tb, te⟩ := other_arm sw f.b f.e
  obtain ⟨xt, tw, u, tu, uw⟩ := arm ht
  obtain ⟨_, _, z, ez, zw⟩ := arm he
  have wd : w ≠ f.d := fun e => R.tri _ _ _ ez zw (e.symm ▸ f.de)
  exact seven R xt tu uw cw.symm f.cd f.de f.ea (fun e => nw (e.symm ▸ uw)) tw
    (apart R.no4 f.ab xt f.bc tu tb.symm f.ac.symm).symm wd f.ce f.da te.symm

private lemma blocked (R : Rules M) (f : Pent M) {w : V}
    (nw : ¬ M.Adj f.a w) (three : 3 ≤ (D M w f.a).card)
    (hb : f.b ∈ D M w f.a) (he : f.e ∈ D M w f.a) : False := by
  obtain ⟨_, bw, u, bu, uw⟩ := arm hb
  obtain ⟨_, ew, v, ev, vw⟩ := arm he
  have cu : f.c ≠ u := fun e => short_side R f nw three he (e.symm ▸ uw)
  let g : Pent M := ⟨f.a, f.e, f.d, f.c, f.b, f.ea.symm, f.de.symm, f.cd.symm,
    f.bc.symm, f.ab.symm, f.da.symm, f.ce.symm, f.bd.symm, f.ac.symm, f.eb.symm⟩
  have dv : f.d ≠ v := fun e => short_side R g nw three hb (by dsimp [g]; rw [e]; exact vw)
  exact seven R f.bc f.cd f.de ev vw uw.symm bu.symm f.bd f.ce dv ew
    (apart R.no4 f.ea.symm f.ab ev bu f.eb (fun e => nw (e ▸ vw))) bw.symm cu.symm

-- A projection with at most three preimages pays for its repetitions
-- whenever every member of a nonsingleton fibre has positive weight.
private lemma project_bound {α β : Type} [Fintype α] [DecidableEq β]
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
  rw [← mul_sum, count_by univ t p (fun f _ => mem f), card_univ, sum_add_distrib,
    sum_const, smul_eq_mul, ← mul_sum, total] at hs
  omega

private lemma turn_small (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (s : Finset (Pent M)) (eq : ∀ f ∈ s, ∀ g ∈ s, front f = front g) :
    s.card ≤ 3 := by
  by_cases h : s.Nonempty
  · obtain ⟨f, hf⟩ := h
    have size : ((M.neighborFinset f.c).erase f.b).card = 3 := by
      rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr f.bc.symm),
        card_neighborFinset_eq_degree, reg f.c]
    rw [← size]
    refine card_le_card_of_injOn Pent.d ?_ ?_
    · intro g hg
      have e := eq f hf g hg
      have a : f.a = g.a := congrArg Prod.fst e
      have c : f.c = g.c := congrArg Prod.snd e
      have b := uniqueCommon R.no4 f.ac f.ab f.bc.symm (a.symm ▸ g.ab) (c.symm ▸ g.bc.symm)
      rw [b, c]
      exact mem_erase.mpr ⟨g.bd.symm, (M.mem_neighborFinset _ _).mpr g.cd⟩
    intro g hg k hk d
    by_contra ne
    exact (same_turn R (eq g hg k hk) ne).1 d
  rw [not_nonempty_iff_eq_empty.mp h, card_empty]
  decide

private def firstEdge (f : Pent M) := (f.a, f.b)

private lemma edge_small (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (s : Finset (Pent M)) (eq : ∀ f ∈ s, ∀ g ∈ s, firstEdge f = firstEdge g) :
    s.card ≤ 3 := by
  have a (f : Pent M) (hf : f ∈ s) (g : Pent M) (hg : g ∈ s) : f.a = g.a := congrArg Prod.fst (eq f hf g hg)
  have b (f : Pent M) (hf : f ∈ s) (g : Pent M) (hg : g ∈ s) : f.b = g.b := congrArg Prod.snd (eq f hf g hg)
  by_cases h : ∃ f ∈ s, ∃ g ∈ s, f.c ≠ g.c
  · obtain ⟨f, hf, g, hg, fg⟩ := h
    have size : ((M.neighborFinset f.b).erase f.a).card = 3 := by
      rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr f.ab.symm),
        card_neighborFinset_eq_degree, reg f.b]
    rw [← size]
    refine card_le_card_of_injOn Pent.c ?_ ?_
    · intro k hk
      rw [a f hf k hk, b f hf k hk]
      exact mem_erase.mpr ⟨k.ac.symm, (M.mem_neighborFinset _ _).mpr k.bc⟩
    intro k hk l hl c
    by_contra ne
    have sharedBack : shared (rot.symm k) := by
      by_cases e : k.c = f.c
      · exact (fork R (a k hk g hg) (b k hk g hg) (fun d => fg (e.symm.trans d))).2
      exact (fork R (a k hk f hf) (b k hk f hf) e).2
    exact next_excl R (rot.symm k) sharedBack
      (same_turn R (Prod.ext (a k hk l hl) c : front k = front l) ne).2
  refine turn_small R reg s fun f hf g hg => Prod.ext (a f hf g hg) ?_
  by_contra ne
  exact h ⟨f, hf, g, hg, ne⟩

section PentCount
variable [Fintype (Pent M)]

private lemma turn_estimate (R : Rules M) (reg : M.IsRegularOfDegree 4) :
    3 * Fintype.card (Pent M) ≤ 3 * (turns M).card + 2 * ∑ f : Pent M, mark f := by
  refine project_bound (turns M) front mark (fun f => mem_image.mpr ⟨f, mem_univ _, rfl⟩)
    (turn_small R reg) ?_
  intro f g e ne
  exact le_of_eq (by rw [mark, if_pos (same_turn R e ne).2])

private noncomputable def used (M : SimpleGraph V) [Fintype (Pent M)] :=
  univ.image (firstEdge (M := M))

private lemma edge_bound (R : Rules M) (reg : M.IsRegularOfDegree 4) :
    3 * Fintype.card (Pent M) ≤
      3 * (used M).card + 4 * ∑ f : Pent M, mark f := by
  let t := univ.image (firstEdge (M := M))
  have pay (f g : Pent M) (e : firstEdge f = firstEdge g) (ne : f ≠ g) :
      1 ≤ mark f + mark (rot.symm f) := by
    have a : f.a = g.a := congrArg Prod.fst e
    have b : f.b = g.b := congrArg Prod.snd e
    unfold mark
    by_cases c : f.c = g.c
    · rw [if_pos (same_turn R (Prod.ext a c : front f = front g) ne).2]
      omega
    rw [if_pos (fork R a b c).2]
    omega
  have bound := project_bound t firstEdge (fun f => mark f + mark (rot.symm f))
    (fun f => mem_image.mpr ⟨f, mem_univ _, rfl⟩) (edge_small R reg) pay
  rw [sum_add_distrib, back_sum (M := M) mark] at bound
  change 3 * Fintype.card (Pent M) ≤ 3 * t.card + 4 * ∑ f : Pent M, mark f
  omega

end PentCount

private noncomputable def fee (M : SimpleGraph V) [DecidableRel M.Adj] (x a : V) :=
  ∑ w ∈ N3 M x, if a ∈ D M x w then (D M x w).card - 2 else 0

private lemma fee_bound (R : Rules M) (reg : M.IsRegularOfDegree 4) (x : V) :
    (∑ a : V, fee M x a) ≤ 3 * (heavy M x).card + 5 * (full M x).card := by
  obtain ⟨h, u⟩ := cuts R.no4 x
  unfold fee
  rw [sum_comm, h, u, card_filter, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [← sum_filter, show univ.filter (fun a => a ∈ D M x w) = D M x w by ext; simp,
    sum_const, smul_eq_mul]
  have hd : (D M x w).card ≤ 4 :=
    (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg w])
  generalize (D M x w).card = d at hd ⊢
  interval_cases d <;> decide

private lemma fee_covers (R : Rules M) {x a w : V} (nw : ¬ M.Adj x w)
    (ha : a ∈ D M x w) : ((D M x w).erase a).card ≤ 1 + fee M x a := by
  have hw := (mem_three R.no4 x w).mpr ⟨nw, a, ha⟩
  have le : (if a ∈ D M x w then (D M x w).card - 2 else 0) ≤ fee M x a :=
    single_le_sum (f := fun z => if a ∈ D M x z then (D M x z).card - 2 else 0)
      (fun _ _ => Nat.zero_le _) hw
  rw [if_pos ha] at le
  rw [card_erase_of_mem ha]
  omega

private lemma same_extension (R : Rules M) {x a b c w v p r : V}
    (ht : (a,b,w) ∈ triples M x) (hu : (a,c,v) ∈ triples M x)
    (xp : M.Adj x p) (pb : M.Adj p b) (xr : M.Adj x r) (rc : M.Adj r c)
    (e : w ≠ v) : p = r := by
  obtain ⟨_, ab, _, bx, nxw, _, _, aw, bw⟩ := mem_filter.mp ht
  obtain ⟨_, ac, _, cx, nxv, _, _, av, cv⟩ := mem_filter.mp hu
  have pw : p ≠ w := fun h => nxw (h ▸ xp)
  have rv : r ≠ v := fun h => nxv (h ▸ xr)
  by_contra h
  exact noTrace R.tri R.no4 R.no8 xp pb bw aw.symm av cv.symm rc.symm xr.symm
    bx.symm pw ab.symm e ac rv.symm cx (Ne.symm h)

private lemma hex_fiber (R : Rules M) (x a : V) :
    ((triples M x).filter fun t => t.1 = a).card ≤
      (if (x,a) ∈ hexTurns M then 1 else 0) + fee M x a + fee M a x := by
  let s := (triples M x).filter fun t => t.1 = a
  by_cases hh : (x,a) ∈ hexTurns M
  · rw [if_pos hh]
    obtain ⟨b, w, ht⟩ := (mem_filter.mp hh).2
    change (a,b,w) ∈ triples M x at ht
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
      have kn : k = n := uniqueCommon R.no4 aj ak jk an jn
      rw [kn]
    by_cases diff : ∃ c v, (a,c,v) ∈ triples M x ∧ w ≠ v
    · obtain ⟨c, v, hu, wv⟩ := diff
      obtain ⟨_, _, _, _, _, _, ⟨r, xr, rc⟩, _⟩ := mem_filter.mp hu
      have pr := same_extension R ht hu xp pb xr rc wv
      subst r
      have nap : ¬ M.Adj a p := fun ap => R.no4
        (shortSquare ap pb bw aw.symm ab (fun e => nxw (by dsimp at e; rw [← e]; exact xp)))
      have hx : x ∈ D M a p := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr xp.symm,
        (mem_N2_iff _ _).mpr ⟨ax.symm, u, ua.symm, xu.symm⟩⟩
      have sub : s.card ≤ ((D M a p).erase x).card := by
        refine card_le_card_of_injOn (fun t : V × V × V => t.2.1) ?_ inj
        rintro ⟨i,j,k⟩ hi
        obtain ⟨hi, ei⟩ := mem_filter.mp hi
        change i = a at ei
        subst i
        obtain ⟨_, aj, _, jx, _, _, ⟨q, xq, qj⟩, ak, jk⟩ := mem_filter.mp hi
        have pq : p = q := by
          by_cases e : w = k
          · exact same_extension R hu hi xp rc xq qj (fun d => wv (e.trans d.symm))
          exact same_extension R ht hi xp pb xq qj e
        subst q
        exact mem_erase.mpr ⟨jx, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr qj,
          (mem_N2_iff _ _).mpr ⟨aj.symm, k, ak, jk.symm⟩⟩⟩
      exact (sub.trans (fee_covers R nap hx)).trans (by omega)
    have ha := (mem_offDiag.mp ((triple_iff R.no4 x a b w).mp ht).2).1
    have sub : s.card ≤ ((D M x w).erase a).card := by
      refine card_le_card_of_injOn (fun t : V × V × V => t.2.1) ?_ inj
      rintro ⟨i,j,k⟩ hi
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      change i = a at ei
      subst i
      have wk : w = k := by
        by_contra ne
        exact diff ⟨j, k, hi, ne⟩
      subst k
      obtain ⟨_, hj, aj⟩ := mem_offDiag.mp ((triple_iff R.no4 x a j w).mp hi).2
      exact mem_erase.mpr ⟨aj.symm, hj⟩
    exact (sub.trans (fee_covers R nxw ha)).trans (Nat.le_add_right _ _)
  have empty : ¬ s.Nonempty := by
    rintro ⟨⟨i,j,k⟩, hi⟩
    obtain ⟨hi, ei⟩ := mem_filter.mp hi
    change i = a at ei
    subst i
    exact hh (mem_filter.mpr ⟨mem_univ _, j, k, hi⟩)
  have hzero : s.card = 0 := by rw [not_nonempty_iff_eq_empty.mp empty, card_empty]
  exact hzero.le.trans (Nat.zero_le _)

private lemma hex_total (R : Rules M) (reg : M.IsRegularOfDegree 4) :
    (∑ x, (triples M x).card) ≤ (hexTurns M).card +
      6 * (∑ x, (heavy M x).card) + 10 * (∑ x, (full M x).card) := by
  have per (x : V) := sum_le_sum (fun a (_ : a ∈ (univ : Finset V)) => hex_fiber R x a)
  have count (x : V) :
      (∑ a : V, ((triples M x).filter fun t => t.1 = a).card) = (triples M x).card :=
    count_by (triples M x) univ Prod.fst (fun _ _ => mem_univ _)
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  simp only [count, sum_add_distrib] at h
  have ht : (∑ x : V, ∑ a : V, if (x,a) ∈ hexTurns M then 1 else 0) =
      (hexTurns M).card := by
    calc
      _ = ∑ y ∈ univ ×ˢ univ, if y ∈ hexTurns M then 1 else 0 := by rw [sum_product]
      _ = _ := by
        rw [← card_filter,
          show (univ ×ˢ univ).filter (fun y => y ∈ hexTurns M) = hexTurns M by ext; simp]
  have hr : (∑ x : V, ∑ a : V, fee M a x) = ∑ a : V, ∑ x : V, fee M a x := sum_comm
  have hf := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => fee_bound R reg x)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hf
  omega

private lemma overlap (R : Rules M) (f : Pent M) (h : front f ∈ hexTurns M) :
    shared (rot (rot f)) ∨ shared (rot.symm (rot.symm f)) := by
  obtain ⟨z, w, hw⟩ := (mem_filter.mp h).2
  change (f.c, z, w) ∈ triples M f.a at hw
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
      exact R.no4 (shortSquare (e.symm ▸ f.bc) cw zw.symm qz.symm qw cz)
    exact .inr ⟨q, z, aq, qz, (show M.Adj z f.d from ed.symm ▸ zw), qb, cz.symm⟩
  exact (seven R f.cd f.de f.ea aq qz zw cw.symm f.ce f.da (Ne.symm eq) za.symm qw cz.symm
    (Ne.symm ed)).elim

section Intersection
variable [Fintype (Pent M)]

private lemma overlap_bound (R : Rules M) :
    (turns M ∩ hexTurns M).card ≤ 2 * ∑ f : Pent M, mark f := by
  let s := univ.filter fun f : Pent M => front f ∈ hexTurns M
  have sub : turns M ∩ hexTurns M ⊆ s.image front := by
    intro y hy
    obtain ⟨ht, hh⟩ := mem_inter.mp hy
    obtain ⟨f, _, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩
  refine ((card_le_card sub).trans card_image_le).trans ?_
  have per (f : Pent M) : (if front f ∈ hexTurns M then 1 else 0) ≤
      mark (rot (rot f)) + mark (rot.symm (rot.symm f)) := by
    split
    next h =>
      rcases overlap R f h with he | he
      · unfold mark
        rw [if_pos he]
        omega
      · unfold mark
        rw [if_pos he]
        omega
    next => exact Nat.zero_le _
  have h := sum_le_sum (fun f (_ : f ∈ (univ : Finset (Pent M))) => per f)
  rw [← card_filter, sum_add_distrib, shift_sum (fun f : Pent M => mark (rot f)),
    back_sum (fun f : Pent M => mark (rot.symm f)), shift_sum (M := M) mark, back_sum (M := M) mark,
    ← two_mul] at h
  exact h

private lemma union_bound (R : Rules M) (reg : M.IsRegularOfDegree 4) :
    (turns M ∪ hexTurns M).card ≤ 12 * Fintype.card V := by
  let s := turns M ∪ hexTurns M
  have per (x : V) : (s.filter fun y => y.1 = x).card ≤ 12 := by
    rw [← N2_card reg R.no4 x]
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨a, c⟩ h
      obtain ⟨hm, hx⟩ := mem_filter.mp h
      change a = x at hx
      subst a
      apply (mem_N2_iff _ _).mpr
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
  rw [count_by s univ Prod.fst (fun _ _ => mem_univ _), sum_const, card_univ,
    smul_eq_mul, mul_comm] at h
  exact h

end Intersection

section Improved

private def flipPent (f : Pent M) : Pent M :=
  ⟨f.a, f.e, f.d, f.c, f.b, f.ea.symm, f.de.symm, f.cd.symm,
    f.bc.symm, f.ab.symm, f.da.symm, f.ce.symm, f.bd.symm, f.ac.symm, f.eb.symm⟩

private lemma spare (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ heavy M x) :
    ∃ r : V, ∀ f : Pent M, f.a = x → f.b = r ∨ f.e = r := by
  obtain ⟨nw, dw⟩ := (mem_filter.mp hw).2
  have three := dw.trans (reverse_size R nw)
  have sub : D M w x ⊆ M.neighborFinset x := inter_subset_left
  have size : (M.neighborFinset x \ D M w x).card = 1 := by
    rw [card_sdiff_of_subset sub, card_neighborFinset_eq_degree, reg x]
    have le := small w x (fun h => nw h.symm)
    omega
  obtain ⟨r, hr⟩ := card_eq_one.mp size
  refine ⟨r, fun f hx => ?_⟩
  subst x
  have inside (v : V) (hv : M.Adj f.a v) (ne : v ≠ r) : v ∈ D M w f.a := by
    by_contra h
    have hm : v ∈ M.neighborFinset f.a \ D M w f.a :=
      mem_sdiff.mpr ⟨(M.mem_neighborFinset _ _).mpr hv, h⟩
    rw [hr] at hm
    exact ne (mem_singleton.mp hm)
  by_cases b : f.b = r
  · exact .inl b
  refine .inr ?_
  by_contra e
  exact blocked R f nw three (inside _ f.ab b) (inside _ f.ea.symm e)

variable [Fintype (Pent M)]

-- A large set of first edges forces a repeated turn along the spare edge.
omit [Fintype V] [DecidableRel M.Adj] in
private lemma spare_count (R : Rules M) (x r : V)
    (hr : ∀ f : Pent M, f.a = x → f.b = r ∨ f.e = r) :
    ((used M).filter fun y => y.1 = x).card + ((turns M).filter fun y => y.1 = x).card ≤
      2 + (univ.filter fun f : Pent M => f.a = x).card := by
  let s := univ.filter fun f : Pent M => f.a = x
  let t := s.filter fun f => f.b = r
  let p := (used M).filter fun y => y.1 = x
  let q := (turns M).filter fun y => y.1 = x
  have hs : q ⊆ s.image front := by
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
    · exact mem_insert.mpr (.inl (Prod.ext hx b : firstEdge f = (x,r)))
    · exact mem_insert_of_mem (mem_image.mpr ⟨flipPent f,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, e⟩,
        (Prod.ext (Eq.symm hx) rfl : (x,f.b) = firstEdge f)⟩)
  have hq := (card_le_card hs).trans card_image_le
  change p.card + q.card ≤ 2 + s.card
  by_cases h : p.card ≤ 2
  · omega
  have hpt := (card_le_card hp).trans (card_insert_le _ _)
  have ht : (t.image fun f => (x,f.e)).card ≤ t.card := card_image_le
  have same : (t.image front).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hy
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
    have a (u : Pent M) (hu : u ∈ t) : u.a = x := (mem_filter.mp (mem_filter.mp hu).1).2
    have b (u : Pent M) (hu : u ∈ t) : u.b = r := (mem_filter.mp hu).2
    refine Prod.ext ((a f hf).trans (a g hg).symm) ?_
    change f.c = g.c
    by_contra ne
    have eq (u : Pent M) (hu : u ∈ t) : u.e = f.e := by
      by_cases c : u.c = f.c
      · have eg := (fork R ((a f hf).trans (a g hg).symm)
          ((b f hf).trans (b g hg).symm) ne).1
        exact (fork R ((a u hu).trans (a g hg).symm)
          ((b u hu).trans (b g hg).symm) (fun d => ne (c.symm.trans d))).1.trans eg.symm
      exact (fork R ((a u hu).trans (a f hf).symm) ((b u hu).trans (b f hf).symm) c).1
    have one : (t.image fun u => (x,u.e)).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
      exact Prod.ext rfl ((eq u hu).trans (eq v hv).symm)
    omega
  have sub : t ⊆ s := filter_subset _ _
  have hu : q ⊆ t.image front ∪ (s \ t).image front := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := mem_image.mp (hs hy)
    by_cases e : f ∈ t
    · exact mem_union_left _ (mem_image.mpr ⟨f, e, rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨f, mem_sdiff.mpr ⟨hf, e⟩, rfl⟩)
  have le := (card_le_card hu).trans (card_union_le _ _)
  have rest : ((s \ t).image front).card ≤ (s \ t).card := card_image_le
  rw [card_sdiff_of_subset sub] at rest
  have := card_le_card sub
  omega

private lemma joint (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3) :
    (used M).card + (turns M).card + 2 * (∑ x, (heavy M x).card) ≤
      4 * Fintype.card V + Fintype.card (Pent M) := by
  have per (x : V) : ((used M).filter fun y => y.1 = x).card +
      ((turns M).filter fun y => y.1 = x).card + 2 * (heavy M x).card ≤
      4 + (univ.filter fun f : Pent M => f.a = x).card := by
    by_cases h : (heavy M x).Nonempty
    · obtain ⟨w, hw⟩ := h
      obtain ⟨r, hr⟩ := spare R reg small hw
      have := spare_count R x r hr
      have hm := matching x
      omega
    have hp : ((used M).filter fun y => y.1 = x).card ≤ 4 := by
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
    have sub : (turns M).filter (fun y => y.1 = x) ⊆
        (univ.filter fun f : Pent M => f.a = x).image front := by
      intro y hy
      obtain ⟨hy, hx⟩ := mem_filter.mp hy
      obtain ⟨f, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    have hq := (card_le_card sub).trans card_image_le
    rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    omega
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at h
  rw [count_by (used M) univ Prod.fst (fun _ _ => mem_univ _),
    count_by (turns M) univ Prod.fst (fun _ _ => mem_univ _),
    count_by univ univ (fun f : Pent M => f.a) (fun _ _ => mem_univ _),
    card_univ] at h
  omega

private noncomputable def beyond (M : SimpleGraph V) [DecidableRel M.Adj] (y : V × V) :=
  (M.neighborFinset y.2).filter fun w => w ≠ y.1 ∧ ¬ M.Adj y.1 w ∧ w ∉ N2 M y.1

private noncomputable def extended (M : SimpleGraph V) [DecidableRel M.Adj]
    [Fintype (Pent M)] :=
  (turns M).biUnion fun y => (beyond M y).image fun w => (y.1, w)

private lemma turn_cost (R : Rules M) (reg : M.IsRegularOfDegree 4) (y : V × V)
    (hy : y ∈ turns M) :
    (beyond M y).card + (univ.filter fun f : Pent M => front f = y).card ≤ 3 ∧
    2 + (∑ f ∈ univ.filter (fun f : Pent M => front f = y), mark f) ≤
      2 * (univ.filter fun f : Pent M => front f = y).card := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp hy
  let s := univ.filter fun g : Pent M => front g = front f
  have hf : f ∈ s := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have a (g : Pent M) (hg : g ∈ s) : f.a = g.a := congrArg Prod.fst (mem_filter.mp hg).2.symm
  have c (g : Pent M) (hg : g ∈ s) : f.c = g.c := congrArg Prod.snd (mem_filter.mp hg).2.symm
  constructor
  · let t := (M.neighborFinset f.c).erase f.b
    have ht : t.card = 3 := by
      unfold t
      rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr f.bc.symm),
        card_neighborFinset_eq_degree, reg f.c]
    have hi : s.card ≤ (s.image Pent.d).card := by
      refine card_le_card_of_injOn Pent.d (fun g hg => mem_image.mpr ⟨g, hg, rfl⟩) ?_
      intro g hg k hk e
      by_contra ne
      exact (same_turn R ((mem_filter.mp hg).2.trans (mem_filter.mp hk).2.symm) ne).1 e
    have sub : beyond M (front f) ∪ s.image Pent.d ⊆ t := by
      intro w hw
      rcases mem_union.mp hw with h | h
      · obtain ⟨hm, _, hn, _⟩ := mem_filter.mp h
        refine mem_erase.mpr ⟨?_, hm⟩
        rintro rfl
        exact hn f.ab
      obtain ⟨g, hg, rfl⟩ := mem_image.mp h
      have b := uniqueCommon (q := g.b) R.no4 f.ac f.ab f.bc.symm
        (by rw [a g hg]; exact g.ab) (by rw [c g hg]; exact g.bc.symm)
      refine mem_erase.mpr ⟨?_, (M.mem_neighborFinset _ _).mpr ?_⟩
      · rw [b]
        exact g.bd.symm
      rw [c g hg]
      exact g.cd
    have dis : Disjoint (beyond M (front f)) (s.image Pent.d) := by
      refine disjoint_left.mpr ?_
      intro w hw h
      obtain ⟨g, hg, rfl⟩ := mem_image.mp h
      have hn : g.d ∉ N2 M f.a := (mem_filter.mp hw).2.2.2
      rw [a g hg] at hn
      exact hn ((mem_N2_iff _ _).mpr ⟨g.da, g.e, g.ea.symm, g.de.symm⟩)
    have le := card_le_card sub
    rw [card_union_of_disjoint dis, ht] at le
    change (beyond M (front f)).card + s.card ≤ 3
    omega
  · change 2 + (∑ g ∈ s, mark g) ≤ 2 * s.card
    by_cases h : 1 < s.card
    · have le : (∑ g ∈ s, mark g) ≤ ∑ _g ∈ s, (1 : ℕ) := by
        refine sum_le_sum fun g _ => ?_
        unfold mark
        split <;> decide
      rw [sum_const, smul_eq_mul, mul_one] at le
      omega
    have ns : ¬ shared f := by
      rintro ⟨u, v, cu, uv, va, ud, _⟩
      let g : Pent M := ⟨f.a, f.b, f.c, u, v, f.ab, f.bc, cu, uv, va, f.ac,
        far R f.ab.symm va.symm uv.symm, far R f.bc.symm f.ab.symm va.symm,
        far R cu.symm f.bc.symm f.ab.symm, far R uv.symm cu.symm f.bc.symm⟩
      have hg : g ∈ s := mem_filter.mpr ⟨mem_univ _, rfl⟩
      exact ud (congrArg Pent.d (card_le_one.mp (by omega : s.card ≤ 1) g hg f hf))
    have eq : s = {f} := by
      ext g
      exact ⟨fun hg => mem_singleton.mpr (card_le_one.mp (by omega : s.card ≤ 1) g hg f hf),
        fun hg => by rw [mem_singleton.mp hg]; exact hf⟩
    simp [eq, mark, ns]

private lemma exit_total (R : Rules M) (reg : M.IsRegularOfDegree 4) :
    (extended M).card + Fintype.card (Pent M) ≤ 3 * (turns M).card ∧
    2 * (turns M).card + (∑ f : Pent M, mark f) ≤ 2 * Fintype.card (Pent M) := by
  have he : (extended M).card ≤ ∑ y ∈ turns M, (beyond M y).card := by
    unfold extended
    calc
      _ ≤ ∑ y ∈ turns M, ((beyond M y).image fun w => (y.1, w)).card := card_biUnion_le
      _ ≤ _ := sum_le_sum fun _ _ => card_image_le
  have mem (f : Pent M) : front f ∈ turns M := mem_image.mpr ⟨f, mem_univ _, rfl⟩
  have total : (∑ y ∈ turns M, ∑ f ∈ univ.filter (fun f : Pent M => front f = y), mark f) =
      ∑ f : Pent M, mark f := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun f _ => by simp [mem f]
  have h₁ := sum_le_sum (fun y (hy : y ∈ turns M) => (turn_cost R reg y hy).1)
  have h₂ := sum_le_sum (fun y (hy : y ∈ turns M) => (turn_cost R reg y hy).2)
  have count := count_by univ (turns M) front (fun f _ => mem f)
  rw [sum_add_distrib, count, card_univ, sum_const, smul_eq_mul] at h₁
  rw [sum_add_distrib, total, sum_const, smul_eq_mul, ← mul_sum, count, card_univ] at h₂
  constructor <;> omega

omit [Fintype V] [DecidableRel M.Adj] in
private lemma close_five (R : Rules M) {a b c d e : V} (ab : M.Adj a b)
    (bc : M.Adj b c) (cd : M.Adj c d) (de : M.Adj d e) (ea : M.Adj e a) :
    (a,b) ∈ used M ∧ (a,c) ∈ turns M := by
  let f : Pent M := ⟨a,b,c,d,e,ab,bc,cd,de,ea,(far R cd de ea).symm,
    (far R de ea ab).symm,(far R ea ab bc).symm,(far R ab bc cd).symm,
    (far R bc cd de).symm⟩
  exact ⟨mem_image.mpr ⟨f, mem_univ _, rfl⟩, mem_image.mpr ⟨f, mem_univ _, rfl⟩⟩

private lemma cover_pair (R : Rules M) (x w : V)
    (hw : w ∈ evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)) :
    (x,w) ∈ used M ∨ (x,w) ∈ turns M ∨ (x,w) ∈ extended M ∨ (w,x) ∈ extended M := by
  obtain ⟨he, ho⟩ := mem_inter.mp hw
  rcases mem_union.mp ho with h | h
  · have xw := (M.mem_neighborFinset _ _).mp h
    rcases (mem_filter.mp he).2 with eq | ⟨p, z, q, xp, pz, zq, qw⟩
    · exact (xw.ne eq.symm).elim
    exact .inl (close_five R xw qw.symm zq.symm pz.symm xp.symm).1
  right
  have wx : w ≠ x := by
    rintro rfl
    exact x_not_mem_N3 R.tri _ h
  have nxw := ((mem_three R.no4 x w).mp h).1
  obtain ⟨a, ha, aw, back⟩ := (mem_filter.mp h).2
  obtain ⟨ax, p, xp, pa⟩ := (mem_N2_iff _ _).mp ha
  have wp := back p xp pa
  by_cases h2 : w ∈ N2 M x
  · obtain ⟨_, u, xu, uw⟩ := (mem_N2_iff _ _).mp h2
    exact .inl (close_five R xu uw aw.symm pa.symm xp.symm).2
  have away (u : V) (xu : M.Adj x u) (uw : M.Adj u w) : False :=
    h2 ((mem_N2_iff _ _).mpr ⟨wx, u, xu, uw⟩)
  rcases (mem_filter.mp he).2 with e | ⟨r, b, q, xr, rb, bq, qw⟩
  · exact (wx e).elim
  by_cases pr : p = r
  · subst r
    have ht' := (close_five R aw.symm pa.symm rb bq qw).2
    refine .inr (.inr (mem_biUnion.mpr ⟨(w,p), ht', mem_image.mpr ⟨x, ?_, rfl⟩⟩))
    refine mem_filter.mpr ⟨(M.mem_neighborFinset _ _).mpr xp.symm, wx.symm,
      fun e => nxw e.symm, ?_⟩
    intro hx
    obtain ⟨_, u, wu, ux⟩ := (mem_N2_iff _ _).mp hx
    exact away u ux.symm wu.symm
  by_cases aq : a = q
  · subst q
    have ht := (close_five R xp pa bq.symm rb.symm xr.symm).2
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
  exact (seven R xp pa aw qw.symm bq.symm rb.symm xr.symm
    ax.symm wp.symm aq wb qr bx (Ne.symm pr)).elim

private lemma cover_total (R : Rules M) :
    (∑ x, (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card) ≤
      (used M).card + (turns M).card + (extended M).card + (extended M).card := by
  let u := used M ∪ turns M ∪ extended M ∪ (extended M).image Prod.swap
  have per (x : V) : (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card ≤
      (u.filter fun y => y.1 = x).card := by
    refine card_le_card_of_injOn (fun w => (x,w)) ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨?_, rfl⟩
      rcases cover_pair R x w hw with h | h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
      · exact mem_union_left _ (mem_union_right _ h)
      exact mem_union_right _ (mem_image.mpr ⟨(w,x), h, rfl⟩)
    intro a _ b _ e
    exact congrArg Prod.snd e
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  rw [count_by u univ Prod.fst (fun _ _ => mem_univ _)] at h
  have h₁ := card_union_le (used M) (turns M)
  have h₂ := card_union_le (used M ∪ turns M) (extended M)
  have h₃ := card_union_le (used M ∪ turns M ∪ extended M) ((extended M).image Prod.swap)
  have h₄ : ((extended M).image Prod.swap).card ≤ (extended M).card := card_image_le
  unfold u at h
  omega

end Improved

private lemma pent_card [Fintype (Pent M)] (R : Rules M) :
    (∑ x, (E2 M x).card) = Fintype.card (Pent M) := by
  refine le_antisymm (pent_lower R) ?_
  have per (x : V) : (univ.filter fun f : Pent M => f.a = x).card ≤ (E2 M x).card := by
    refine card_le_card_of_injOn (fun f : Pent M => (f.c, f.d)) ?_ ?_
    · intro f hf
      have eq := (mem_filter.mp hf).2
      subst x
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
        ⟨f.b, f.ab, f.bc, f.ac.symm⟩, ⟨f.e, f.ea.symm, f.de.symm, f.da⟩, f.cd⟩
    intro f hf g hg h
    have a := (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    obtain ⟨c,d⟩ := Prod.mk.inj h
    have b := uniqueCommon (q := g.b) R.no4 f.ac f.ab f.bc.symm
      (by rw [a]; exact g.ab) (by rw [c]; exact g.bc.symm)
    have e := uniqueCommon (q := g.e) R.no4 f.da f.de f.ea.symm
      (by rw [d]; exact g.de) (by rw [a]; exact g.ea.symm)
    exact pent_eq a b c d e
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  rw [count_by univ univ (fun f : Pent M => f.a) (fun _ _ => mem_univ _), card_univ] at h
  exact h

private lemma combine {n T F S P Q L H O E : ℕ}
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

private lemma sharpen (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3) :
    let n := Fintype.card V
    let T := ∑ x, (heavy M x).card
    let F := ∑ x, (E2 M x).card
    let S := ∑ x, (triples M x).card
    9 * F + 30 * T ≤ 60 * n ∧
    3310 * n + 314 * T ≤ 22 * (n * n) + 77 * S + 74 * F ∧
    2300 * n ≤ 20 * (n * n) + 200 * T + 53 * F ∧
    1090 * n ≤ 10 * (n * n) + 70 * T + 17 * F ∧
    586 * n ≤ 6 * (n * n) + 8 * T := by
  let _ := pentFinite M
  have both := Nat.add_le_add (union_bound R reg) (overlap_bound R)
  rw [card_union_add_card_inter] at both
  have zero : (∑ x, (full M x).card) = 0 := by
    apply sum_eq_zero
    intro x _
    have empty : ¬ (full M x).Nonempty := by
      rintro ⟨w, hw⟩
      obtain ⟨hn, hd⟩ := (mem_filter.mp hw).2
      have := small x w hn
      omega
    rw [not_nonempty_iff_eq_empty.mp empty, card_empty]
  have hex := hex_total R reg
  rw [zero, mul_zero, add_zero] at hex
  intro n T F S
  unfold F
  rw [pent_card R]
  exact combine (marks_bound R) (edge_bound R reg) (turn_estimate R reg)
    (joint R reg matching small) (exit_total R reg) (cover_total R) both hex
    (dense_overlap reg R.tri R.no4 R.no8)

end Packing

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
    let T := ∑ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card
    n = 97 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
    n * (104 - n) ≤ 6 * S5 → (∀ x, e x ≤ 12) →
    (∃ x a b c, a ∈ B x ∧ b ∈ B x ∧ c ∈ B x ∧ M.Adj a b ∧ M.Adj a c ∧ b ≠ c) →
    (∀ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card ≤ 1) →
    (∃ x w, ¬ M.Adj x w ∧ d x w = 3) →
    (∀ x w, ¬ M.Adj x w → d x w ≤ 3) →
    49 ≤ T → T ≤ n →
    11 * S5 ≤ 60 * n →
    15 * S6 + 7 * S5 ≤ 180 * n + 90 * T →
    n * (121 - n) + 8 * T ≤ 3 * S6 →
    322 * n + 18 * T ≤ 2 * (n * n) + 7 * S6 + 12 * S5 →
    9 * S5 + 30 * T ≤ 60 * n →
    3310 * n + 314 * T ≤ 22 * (n * n) + 77 * S6 + 74 * S5 →
    2300 * n ≤ 20 * (n * n) + 200 * T + 53 * S5 →
    1090 * n ≤ 10 * (n * n) + 70 * T + 17 * S5 →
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
    98 ≤ n → n ≤ 100 → M.IsRegularOfDegree 4 →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ M.IsBipartite →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    cycleGraph 6 ⊑ M → cycleGraph 5 ⊑ M → ¬ cycleGraph 7 ⊑ M →
    n * (104 - n) ≤ 6 * S5 → (∀ x, e x ≤ 12) →
    (∃ x a b c, a ∈ B x ∧ b ∈ B x ∧ c ∈ B x ∧ M.Adj a b ∧ M.Adj a c ∧ b ≠ c) →
    (∀ x, (univ.filter fun w => ¬ M.Adj x w ∧ 3 ≤ d x w).card ≤ 1) →
    (∃ x w, ¬ M.Adj x w ∧ d x w = 3) →
    (∀ x w, ¬ M.Adj x w → d x w ≤ 3) →
    2 ≤ T → T ≤ n →
    11 * S5 ≤ 60 * n →
    15 * S6 + 7 * S5 ≤ 180 * n + 90 * T →
    n * (121 - n) + 8 * T ≤ 3 * S6 →
    322 * n + 18 * T ≤ 2 * (n * n) + 7 * S6 + 12 * S5 →
    9 * S5 + 30 * T ≤ 60 * n →
    3310 * n + 314 * T ≤ 22 * (n * n) + 77 * S6 + 74 * S5 →
    2300 * n ≤ 20 * (n * n) + 200 * T + 53 * S5 →
    1090 * n ≤ 10 * (n * n) + 70 * T + 17 * S5 →
    cycleGraph 16 ⊑ M ∨ cycleGraph 32 ⊑ M ∨ cycleGraph 64 ⊑ M

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 V _ M _ n _B _d _s S6 _e S5 T lo hi reg no4 no8 nb tri c6 c5 no7
    h5 e12 theta matching large small two ht pent pack low dense
  let R : Rules M := ⟨tri, no4, no7, no8⟩
  have bounds : 9 * S5 + 30 * T ≤ 60 * n ∧
      3310 * n + 314 * T ≤ 22 * (n * n) + 77 * S6 + 74 * S5 ∧
      2300 * n ≤ 20 * (n * n) + 200 * T + 53 * S5 ∧
      1090 * n ≤ 10 * (n * n) + 70 * T + 17 * S5 ∧
      586 * n ≤ 6 * (n * n) + 8 * T := sharpen R reg matching small
  obtain ⟨charge, mix, cost, price, floor⟩ := bounds
  by_cases h : n ≤ 97
  · have eq : n = 97 := by
      by_contra ne
      have hn := Nat.mul_le_mul_left n (show n ≤ 96 by omega)
      omega
    have many : 49 ≤ T := by
      rw [eq] at floor
      omega
    exact h1 V M eq reg no4 no8 nb tri c6 c5 no7 h5 e12 theta matching large small
      many ht pent pack low dense charge mix cost price
  have big : 98 ≤ n := by omega
  exact h2 V M big hi reg no4 no8 nb tri c6 c5 no7 h5 e12 theta matching large small
    two ht pent pack low dense charge mix cost price

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

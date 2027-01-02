import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
-- PROVENANCE by Marcellus
/-
Proof of helper H3 of Qwert-ly's reduction `10fe301c` (`Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1`).
Reuses verbatim:
- PR #433820 Counting & Packing base (from `Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1.R1.lean`, SHA-256 `e3551113`, L23–1576)
- Sevro's `used_le_two_of_heavy_out` and `used_le_four` (L1580–2277)
- Odysseus's `ody433820_turn_fiber_card` and `ody433820_edges_new` from
  `erdos64/ody_work/433820_lean/ody433820_lemmas.lean` (SHA-256 `604a6ec9`, L2279–2597)
New declarations (`marcellus433820_*`) establish `∑ mark = 2 * K`, `K_spare`
(`k(x) ≥ 1 ⇒ u(x) ≤ 3`), and `K_unique` (`h(x) + k(x) ≤ 1`) when `L = ∅`,
closing all three conjuncts of H3.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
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

/-!
New material for the n = 97 and n = 98 children (Route A of SKETCH.md).
Heavy vertices are split by whether their heavy partner lies in N2.
-/

variable {V : Type} {M : SimpleGraph V}

/-- The neighbour of the first argument through which the second is reached, when it exists. -/
private noncomputable def link (M : SimpleGraph V) [DecidableRel M.Adj] (p w : V) : V :=
  if h : ∃ a, M.Adj p a ∧ M.Adj a w then h.choose else p

private lemma link_spec {p w : V} (h : ∃ a, M.Adj p a ∧ M.Adj a w) :
    M.Adj p (link M p w) ∧ M.Adj (link M p w) w := by
  unfold link
  rw [dif_pos h]
  exact h.choose_spec

variable [Fintype V] [DecidableRel M.Adj]

/-- Heavy partners of x that lie in the second layer N2 M x. -/
private noncomputable def heavyIn (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (heavy M x).filter fun w => w ∈ N2 M x

/-- The non-arm children of x relative to a heavy partner w. -/
private noncomputable def nonArm (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : Finset V :=
  (D M w x).biUnion fun p => ((M.neighborFinset p).erase x).erase (link M p w)

private lemma not_adj_of_mem_N2 (R : Rules M) {x w : V} (h : w ∈ N2 M x) : ¬ M.Adj x w := by
  obtain ⟨wx, p, xp, pw⟩ := (mem_N2_iff x w).mp h
  exact fun xw => R.tri x p w xp pw xw.symm

private lemma arms_card (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ heavy M x) : (D M w x).card = 3 := by
  obtain ⟨nw, dw⟩ := (mem_filter.mp hw).2
  have h1 := reverse_size R nw
  have h2 := small w x (fun h => nw h.symm)
  omega

private lemma arm_link (R : Rules M) {x w p : V} (nw : ¬ M.Adj x w) (hp : p ∈ D M w x) :
    M.Adj p (link M p w) ∧ M.Adj (link M p w) w ∧ link M p w ≠ x ∧
      link M p w ∈ D M x w := by
  obtain ⟨xp, _, a, pa, aw⟩ := arm hp
  obtain ⟨pl, lw⟩ := link_spec (M := M) (p := p) (w := w) ⟨a, pa, aw⟩
  have lx : link M p w ≠ x := fun e => nw (e ▸ lw)
  refine ⟨pl, lw, lx, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr lw.symm, ?_⟩⟩
  exact (mem_N2_iff _ _).mpr ⟨lx, p, xp, pl⟩

private lemma link_unique (R : Rules M) {p u w : V} (pw : p ≠ w) (hu : M.Adj p u) (uw : M.Adj u w) :
    u = link M p w :=
  uniqueCommon R.no4 pw hu uw.symm (link_spec (M := M) ⟨u, hu, uw⟩).1
    (link_spec (M := M) ⟨u, hu, uw⟩).2.symm

private lemma children_card (reg : M.IsRegularOfDegree 4) {x p : V} (xp : M.Adj x p) :
    ((M.neighborFinset p).erase x).card = 3 := by
  rw [card_erase_of_mem ((M.mem_neighborFinset p x).mpr xp.symm),
    card_neighborFinset_eq_degree, reg p]

/-- Lemma 1. Two children of two distinct arms of a heavy partner cannot have a common
neighbour other than the partner itself. -/
private lemma only_parent_arms (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w p q u v z : V} (hw : w ∈ heavy M x)
    (hp : p ∈ D M w x) (hq : q ∈ D M w x) (hpq : p ≠ q)
    (pu : M.Adj p u) (ux : u ≠ x) (qv : M.Adj q v) (vx : v ≠ x)
    (uz : M.Adj u z) (vz : M.Adj v z) (nxz : ¬ M.Adj x z) (zw : z ≠ w) : False := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  obtain ⟨xp, pw, _⟩ := arm hp
  obtain ⟨xq, qw, _⟩ := arm hq
  obtain ⟨p', hp', p'p, p'q⟩ := other_arm (s := D M w x) (by rw [arms_card R reg small hw]) p q
  obtain ⟨xp', p'w, _⟩ := arm hp'
  obtain ⟨p'l, lw, lx, _⟩ := arm_link R nw hp'
  obtain ⟨ql, lq, lqx, _⟩ := arm_link R nw hq
  obtain ⟨pl, lp, lpx, _⟩ := arm_link R nw hp
  have uv : u ≠ v := apart R.no4 xp xq pu qv hpq ux
  have zp : z ≠ p := fun e => nxz (e ▸ xp)
  have zq : z ≠ q := fun e => nxz (e ▸ xq)
  have xl : x ≠ link M p' w := fun e => nw (e ▸ lw)
  by_cases huw : M.Adj u w
  · have qp' : q ≠ p' := fun e => p'q e.symm
    have lu : link M p' w ≠ u :=
      apart R.no4 xp' xp p'l pu (fun e => p'p e) lx
    exact noTrace R.tri R.no4 R.no8 uz vz.symm qv.symm xq.symm xp' p'l lw huw.symm
      uv zq vx qp' xl (fun e => p'w e) lu zw.symm
  by_cases hvw : M.Adj v w
  · have pp' : p ≠ p' := fun e => p'p e.symm
    have lv : link M p' w ≠ v :=
      apart R.no4 xp' xq p'l qv (fun e => p'q e) lx
    exact noTrace R.tri R.no4 R.no8 vz uz.symm pu.symm xp.symm xp' p'l lw hvw.symm
      uv.symm zp ux pp' xl (fun e => p'w e) lv zw.symm
  have va : v ≠ link M q w := fun e => hvw (e ▸ lq)
  have au : link M p w ≠ u := fun e => huw (e ▸ lp)
  have aa : link M q w ≠ link M p w :=
    apart R.no4 xq xp ql pl (fun e => hpq e.symm) lqx
  exact noTrace R.tri R.no4 R.no8 pu uz vz.symm qv.symm ql lq lp.symm pl.symm
    zp.symm uv zq va qw aa pw.symm au

/-- All pentagons starting at x go along the spare edge r in one direction or the other. -/
private def SpareAt [Fintype (Pent M)] (x r : V) : Prop :=
  ∀ f : Pent M, f.a = x → f.b = r ∨ f.e = r

/-- Forward pentagons at x along the spare edge r. -/
private noncomputable def fwd (M : SimpleGraph V) [Fintype (Pent M)] (x r : V) : Finset (Pent M) :=
  (univ.filter fun f : Pent M => f.a = x).filter fun f => f.b = r

/-- Two forward pentagons along the spare edge have the same second step, once x has at
least three used edges. This is the argument of "same" inside spare_count. -/
private lemma fwd_same_c [Fintype (Pent M)] (R : Rules M) {x r : V} (hr : SpareAt (M := M) x r)
    (h3 : 3 ≤ ((used M).filter fun y => y.1 = x).card)
    {f g : Pent M} (hf : f ∈ fwd M x r) (hg : g ∈ fwd M x r) : f.c = g.c := by
  let t := fwd M x r
  let p := (used M).filter fun y => y.1 = x
  have hp : p ⊆ insert (x, r) (t.image fun f => (x, f.e)) := by
    intro y hy
    obtain ⟨hu, hx⟩ := mem_filter.mp hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hu
    change k.a = x at hx
    rcases hr k hx with b | e
    · exact mem_insert.mpr (.inl (Prod.ext hx b : firstEdge k = (x, r)))
    · exact mem_insert_of_mem (mem_image.mpr ⟨flipPent k,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, e⟩,
        (Prod.ext (Eq.symm hx) rfl : (x, k.b) = firstEdge k)⟩)
  have hpt := (card_le_card hp).trans (card_insert_le _ _)
  have ht : (t.image fun f => (x, f.e)).card ≤ t.card := card_image_le
  change 3 ≤ p.card at h3
  have a (u : Pent M) (hu : u ∈ t) : u.a = x := (mem_filter.mp (mem_filter.mp hu).1).2
  have b (u : Pent M) (hu : u ∈ t) : u.b = r := (mem_filter.mp hu).2
  by_contra ne
  change f.c ≠ g.c at ne
  have eq (u : Pent M) (hu : u ∈ t) : u.e = f.e := by
    by_cases c : u.c = f.c
    · have eg := (fork R ((a f hf).trans (a g hg).symm)
        ((b f hf).trans (b g hg).symm) ne).1
      exact (fork R ((a u hu).trans (a g hg).symm)
        ((b u hu).trans (b g hg).symm) (fun d => ne (c.symm.trans d))).1.trans eg.symm
    exact (fork R ((a u hu).trans (a f hf).symm) ((b u hu).trans (b f hf).symm) c).1
  have one : (t.image fun u => (x, u.e)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    exact Prod.ext rfl ((eq u hu).trans (eq v hv).symm)
  omega

/-- The spare neighbour, with the fact that it is the unique neighbour of x outside the arms. -/
private lemma spare_data [Fintype (Pent M)] (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ heavy M x) :
    ∃ r : V, M.Adj x r ∧ r ∉ D M w x ∧ (∀ v, M.Adj x v → v ≠ r → v ∈ D M w x) ∧
      SpareAt (M := M) x r := by
  obtain ⟨nw, dw⟩ := (mem_filter.mp hw).2
  have three := dw.trans (reverse_size R nw)
  have sub : D M w x ⊆ M.neighborFinset x := inter_subset_left
  have size : (M.neighborFinset x \ D M w x).card = 1 := by
    rw [card_sdiff_of_subset sub, card_neighborFinset_eq_degree, reg x]
    have le := small w x (fun h => nw h.symm)
    omega
  obtain ⟨r, hr⟩ := card_eq_one.mp size
  have hrm : r ∈ M.neighborFinset x \ D M w x := by rw [hr]; exact mem_singleton_self r
  have inside (v : V) (hv : M.Adj x v) (ne : v ≠ r) : v ∈ D M w x := by
    by_contra h
    have hm : v ∈ M.neighborFinset x \ D M w x :=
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
  exact blocked R f nw three (inside _ f.ab b) (inside _ f.ea.symm e)

/-- A neighbour of x other than the spare is an arm. -/
private lemma arm_of_ne_spare {x w r v : V}
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ D M w x) (hv : M.Adj x v) (ne : v ≠ r) :
    v ∈ D M w x := inside v hv ne

/-- If a pentagon starts at x along r, its last vertex is an arm, and its fourth vertex is a
child of that arm. -/
private lemma fwd_data {x r : V} {f : Pent M} (ha : f.a = x) (hb : f.b = r)
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ D M w x) :
    f.e ∈ D M w x ∧ M.Adj f.e f.d ∧ f.d ≠ x ∧ M.Adj f.d f.c := by
  subst ha
  refine ⟨inside _ f.ea.symm (hb ▸ f.eb), f.de.symm, f.da, f.cd.symm⟩

/-- Lemma 2. If the heavy partner of x lies outside N2 M x, then at most two directed
pentagon edges start at x. -/
private lemma used_le_two_of_heavy_out [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ heavy M x) (hout : w ∉ N2 M x) :
    ((used M).filter fun y => y.1 = x).card ≤ 2 := by
  by_contra hcon
  have h3 : 3 ≤ ((used M).filter fun y => y.1 = x).card := by omega
  obtain ⟨r, xr, _, inside, hsp⟩ := spare_data R reg small hw
  let t := fwd M x r
  let p := (used M).filter fun y => y.1 = x
  have hp : p ⊆ insert (x, r) (t.image fun f => (x, f.e)) := by
    intro y hy
    obtain ⟨hu, hx⟩ := mem_filter.mp hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hu
    change k.a = x at hx
    rcases hsp k hx with b | e
    · exact mem_insert.mpr (.inl (Prod.ext hx b : firstEdge k = (x, r)))
    · exact mem_insert_of_mem (mem_image.mpr ⟨flipPent k,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, e⟩,
        (Prod.ext (Eq.symm hx) rfl : (x, k.b) = firstEdge k)⟩)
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
  have hc : f.c = g.c := fwd_same_c R hsp h3 hf hg
  obtain ⟨hfe, efd, fdx, dfc⟩ := fwd_data (w := w) hfa hfb inside
  obtain ⟨hge, egd, gdx, dgc⟩ := fwd_data (w := w) hga hgb inside
  have nxc : ¬ M.Adj x f.c := by
    intro h
    exact R.tri x r f.c (by rw [← hfb, ← hfa]; exact f.ab) (by rw [← hfb]; exact f.bc) h.symm
  have cw : f.c ≠ w := by
    intro e
    apply hout
    rw [← e]
    exact (mem_N2_iff _ _).mpr ⟨(by rw [hfa] : f.a = x) ▸ f.ac.symm, r, (by rw [← hfb, ← hfa]; exact f.ab), by rw [← hfb]; exact f.bc⟩
  exact only_parent_arms R reg small hw hfe hge hef efd fdx egd gdx dfc
    (hc ▸ dgc) nxc cw

/-- Every vertex has at most four used edges starting at it. -/
private lemma used_le_four [Fintype (Pent M)] (reg : M.IsRegularOfDegree 4) (x : V) :
    ((used M).filter fun y => y.1 = x).card ≤ 4 := by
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

/-- P_new: P + 2 T ≤ 4 n + 2 T_in. -/
private lemma P_new [Fintype (Pent M)] (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3) :
    (used M).card + 2 * (∑ x, (heavy M x).card) ≤
      4 * Fintype.card V + 2 * ∑ x, (heavyIn M x).card := by
  have per (x : V) : ((used M).filter fun y => y.1 = x).card + 2 * (heavy M x).card ≤
      4 + 2 * (heavyIn M x).card := by
    have h4 := used_le_four reg x
    have hm := matching x
    by_cases hin : (heavyIn M x).Nonempty
    · have hpos := card_pos.mpr hin
      have hsub : (heavyIn M x).card ≤ (heavy M x).card := card_filter_le _ _
      omega
    · rw [not_nonempty_iff_eq_empty.mp hin, card_empty]
      by_cases hne : (heavy M x).Nonempty
      · obtain ⟨w, hw⟩ := hne
        have hout : w ∉ N2 M x := by
          intro hmem
          have : w ∈ heavyIn M x := mem_filter.mpr ⟨hw, hmem⟩
          rw [not_nonempty_iff_eq_empty.mp hin] at this
          exact notMem_empty w this
        have h2 := used_le_two_of_heavy_out R reg small hw hout
        have hpos : 0 < (heavy M x).card := (Finset.card_pos.mpr ⟨w, hw⟩)
        omega
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
        omega
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at h
  rw [count_by (used M) univ Prod.fst (fun _ _ => mem_univ _)] at h
  linarith [h]

/-- When the heavy partner lies in N2, the spare neighbour is adjacent to it. -/
private lemma spare_adj_partner (R : Rules M) {x w r : V}
    (hin : w ∈ N2 M x) (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ D M w x) : M.Adj r w := by
  obtain ⟨_, q, xq, qw⟩ := (mem_N2_iff x w).mp hin
  by_cases hqr : q = r
  · exact hqr ▸ qw
  exfalso
  have hq := inside q xq hqr
  obtain ⟨_, _, a, qa, aw⟩ := arm hq
  have aq : a ≠ q := qa.ne.symm
  exact R.tri q a w qa aw qw.symm

/-- The link of an arm is adjacent to the partner, so the partner's neighbours are r and the links. -/
private lemma nonArm_card (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ heavy M x) : (nonArm M x w).card = 6 := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  have disj : ((D M w x : Finset V) : Set V).PairwiseDisjoint
      (fun p => ((M.neighborFinset p).erase x).erase (link M p w)) := by
    intro p hp q hq hpq
    refine disjoint_left.mpr fun u hup huq => ?_
    have hup' := (mem_erase.mp hup).2
    have huq' := (mem_erase.mp huq).2
    obtain ⟨ux, pu⟩ := mem_erase.mp hup'
    obtain ⟨_, qu⟩ := mem_erase.mp huq'
    obtain ⟨xp, _, _⟩ := arm hp
    obtain ⟨xq, _, _⟩ := arm hq
    exact apart R.no4 xp xq ((M.mem_neighborFinset _ _).mp pu)
      ((M.mem_neighborFinset _ _).mp qu) hpq ux rfl
  have each (p : V) (hp : p ∈ D M w x) :
      (((M.neighborFinset p).erase x).erase (link M p w)).card = 2 := by
    obtain ⟨xp, _, _⟩ := arm hp
    obtain ⟨pl, _, lx, _⟩ := arm_link R nw hp
    rw [card_erase_of_mem (mem_erase.mpr ⟨lx, (M.mem_neighborFinset _ _).mpr pl⟩),
      children_card reg xp]
  rw [nonArm, card_biUnion disj, sum_congr rfl each, sum_const, smul_eq_mul,
    arms_card R reg small hw]

private lemma nonArm_subset (R : Rules M) {x w : V} (hw : w ∈ heavy M x) :
    nonArm M x w ⊆ N2 M x := by
  intro u hu
  obtain ⟨p, hp, hup⟩ := mem_biUnion.mp hu
  have hux := (mem_erase.mp (mem_erase.mp hup).2).1
  have pu := (mem_erase.mp (mem_erase.mp hup).2).2
  obtain ⟨xp, _, _⟩ := arm hp
  exact (mem_N2_iff _ _).mpr ⟨hux, p, xp, (M.mem_neighborFinset _ _).mp pu⟩

/-- A non-arm child is not adjacent to the heavy partner. -/
private lemma nonArm_not_adj (R : Rules M) {x w u : V} (hw : w ∈ heavy M x)
    (hu : u ∈ nonArm M x w) : ¬ M.Adj u w := by
  intro uw
  obtain ⟨p, hp, hup⟩ := mem_biUnion.mp hu
  have hne := (mem_erase.mp hup).1
  have pu := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hup).2).2
  exact hne (link_unique R (arm hp).2.1 pu uw)

private lemma mem_nonArm_parent {x w u : V} (hu : u ∈ nonArm M x w) :
    ∃ p ∈ D M w x, M.Adj p u ∧ u ≠ x := by
  obtain ⟨p, hp, hup⟩ := mem_biUnion.mp hu
  exact ⟨p, hp, (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hup).2).2,
    (mem_erase.mp (mem_erase.mp hup).2).1⟩

/-- Turns and hex turns starting at x, as a fibre. -/
private lemma fiber_snd_mem [Fintype (Pent M)] (R : Rules M) {x : V} {y : V × V}
    (hy : y ∈ (turns M ∪ hexTurns M).filter fun y => y.1 = x) : y.2 ∈ N2 M x := by
  obtain ⟨hm, hx⟩ := mem_filter.mp hy
  obtain ⟨a, c⟩ := y
  change a = x at hx
  subst a
  rcases mem_union.mp hm with ht | hh
  · obtain ⟨f, _, he⟩ := mem_image.mp ht
    change (f.a, f.c) = (x, c) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (mem_N2_iff _ _).mpr ⟨f.ac.symm, f.b, f.ab, f.bc⟩
  · obtain ⟨z, w, hw⟩ := (mem_filter.mp hh).2
    obtain ⟨_, _, cx, _, _, path, _⟩ := mem_filter.mp hw
    exact (mem_N2_iff _ _).mpr ⟨cx, path⟩

/-- The link of an arm is not the spare neighbour: the link lies in N2, the spare is adjacent to x. -/
private lemma link_ne_spare (R : Rules M) {x w r p : V} (nw : ¬ M.Adj x w) (xr : M.Adj x r)
    (hp : p ∈ D M w x) : link M p w ≠ r := by
  intro e
  obtain ⟨_, _, _, hmem⟩ := arm_link R nw hp
  exact not_adj_of_mem_N2 R ((mem_inter.mp hmem).2) (e ▸ xr)

/-- The forward pentagon x - r - w - link p w - p - x. -/
private noncomputable def witnessPent (R : Rules M) {x w r p : V} (xr : M.Adj x r) (rw : M.Adj r w)
    (wx : w ≠ x) (nw : ¬ M.Adj x w) (hp : p ∈ D M w x) (pr : p ≠ r) : Pent M :=
  ⟨x, r, w, link M p w, p, xr, rw, (arm_link R nw hp).2.1.symm, (arm_link R nw hp).1.symm,
    ((arm hp).1).symm, wx.symm, (link_ne_spare R nw xr hp).symm, (arm hp).2.1.symm, (arm_link R nw hp).2.2.1,
    pr⟩

/-- At a vertex whose heavy partner lies in N2, the four edges (x, r) and (x, p) for arms p
are all used, so at least three used edges start at x. -/
private lemma used_ge_three_of_heavy_in [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w r : V} (hw : w ∈ heavy M x) (hin : w ∈ N2 M x) (xr : M.Adj x r)
    (hr : r ∉ D M w x) (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ D M w x) :
    3 ≤ ((used M).filter fun y => y.1 = x).card := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  have rw := spare_adj_partner R hin inside
  have wx : w ≠ x := ((mem_N2_iff x w).mp hin).1
  have hsub : insert (x, r) ((D M w x).image fun p => (x, p)) ⊆
      (used M).filter fun y => y.1 = x := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · obtain ⟨p, hp⟩ : (D M w x).Nonempty :=
        (by have := arms_card R reg small hw; omega : 0 < (D M w x).card) |> card_pos.mp
      let g := witnessPent R xr rw wx nw hp (fun e => hr (e ▸ hp))
      refine mem_filter.mpr ⟨mem_image.mpr ⟨g, mem_univ _, ?_⟩, rfl⟩
      rfl
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      let g := witnessPent R xr rw wx nw hp (fun e => hr (e ▸ hp))
      refine mem_filter.mpr ⟨mem_image.mpr ⟨flipPent g, mem_univ _, ?_⟩, rfl⟩
      rfl
  have hcard : (insert (x, r) ((D M w x).image fun p => (x, p))).card = 4 := by
    have hinj : Set.InjOn (fun p : V => (x, p)) (D M w x) :=
      fun a _ b _ h => (Prod.mk.inj h).2
    rw [card_insert_of_notMem, card_image_of_injOn hinj, arms_card R reg small hw]
    intro hmem
    obtain ⟨q, hq, he⟩ := mem_image.mp hmem
    exact hr ((Prod.mk.inj he).2 ▸ hq)
  have := card_le_card hsub
  omega

/-- The second step of every forward pentagon along the spare edge is the heavy partner. -/
private lemma fwd_c_eq [Fintype (Pent M)] (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w r : V} (hw : w ∈ heavy M x) (hin : w ∈ N2 M x)
    (xr : M.Adj x r) (hr : r ∉ D M w x)
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ D M w x)
    (hsp : SpareAt (M := M) x r)
    {f : Pent M} (hf : f ∈ fwd M x r) : f.c = w := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  have rw := spare_adj_partner R hin inside
  have wx : w ≠ x := ((mem_N2_iff x w).mp hin).1
  obtain ⟨p, hp⟩ : (D M w x).Nonempty :=
    (by have := arms_card R reg small hw; omega : 0 < (D M w x).card) |> card_pos.mp
  let g := witnessPent R xr rw wx nw hp (fun e => hr (e ▸ hp))
  have hg : g ∈ fwd M x r := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  exact (fwd_same_c R hsp (used_ge_three_of_heavy_in R reg small hw hin xr hr inside) hf hg)

/-- No non-arm child is a turn target of x, when the heavy partner lies in N2. -/
private lemma nonArm_not_turn [Fintype (Pent M)] (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w r u : V} (hw : w ∈ heavy M x) (hin : w ∈ N2 M x)
    (xr : M.Adj x r) (hr : r ∉ D M w x)
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ D M w x)
    (hsp : SpareAt (M := M) x r)
    (hu : u ∈ nonArm M x w) : (x, u) ∉ turns M := by
  intro ht
  obtain ⟨f, _, hfe⟩ := mem_image.mp ht
  change (f.a, f.c) = (x, u) at hfe
  obtain ⟨hfa, hfc⟩ := Prod.mk.inj hfe
  rcases hsp f hfa with hb | he
  · have hfwd : f ∈ fwd M x r := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hfa⟩, hb⟩
    have hcw := fwd_c_eq R reg small hw hin xr hr inside hsp hfwd
    have uw : u = w := hfc.symm.trans hcw
    obtain ⟨p, hp, pu, _⟩ := mem_nonArm_parent hu
    obtain ⟨_, _, a, pa, aw⟩ := arm hp
    rw [uw] at pu
    exact R.tri p a w pa aw pu.symm
  · let g := flipPent f
    have hga : g.a = x := hfa
    have hgb : g.b = r := he
    have hfwd : g ∈ fwd M x r := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hga⟩, hgb⟩
    have hgw : g.c = w := fwd_c_eq R reg small hw hin xr hr inside hsp hfwd
    have hdw : f.d = w := hgw
    have huw : M.Adj u w := by
      have := f.cd
      rw [hdw] at this
      rw [← hfc]
      exact this
    exact nonArm_not_adj R hw hu huw

/-- Every neighbour of the heavy partner other than the spare is the link of an arm. -/
private lemma nbr_partner (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w r z : V} (hw : w ∈ heavy M x) (rw : M.Adj r w) (xr : M.Adj x r)
    (hr : r ∉ D M w x) (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ D M w x)
    (zw : M.Adj z w) (zr : z ≠ r) :
    ∃ p ∈ D M w x, z = link M p w := by
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  -- z is not a neighbour of x: otherwise z is an arm or the spare
  have nzx : ¬ M.Adj x z := by
    intro xz
    by_cases hzr : z = r
    · exact zr hzr
    have hz := inside z xz hzr
    obtain ⟨_, _, a, za, aw⟩ := arm hz
    exact R.tri z a w za aw zw.symm
  -- the three links and r are four distinct neighbours of w
  let L := insert r ((D M w x).image fun p => link M p w)
  have hsub : L ⊆ M.neighborFinset w := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact (M.mem_neighborFinset _ _).mpr rw.symm
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact (M.mem_neighborFinset _ _).mpr (arm_link R nw hp).2.1.symm
  have hinj : Set.InjOn (fun p => link M p w) (D M w x) := by
    intro p hp q hq he
    by_contra hpq
    obtain ⟨xp, _, _⟩ := arm hp
    obtain ⟨xq, _, _⟩ := arm hq
    obtain ⟨pl, _, lx, _⟩ := arm_link R nw hp
    exact apart R.no4 xp xq pl (show M.Adj q (link M p w) by have h := (arm_link R nw hq).1; have heq : link M q w = link M p w := he.symm; rwa [heq] at h) hpq lx rfl
  have hrL : r ∉ (D M w x).image fun p => link M p w := by
    intro hmem
    obtain ⟨p, hp, he⟩ := mem_image.mp hmem
    exact link_ne_spare R nw xr hp he
  have hcard : L.card = 4 := by
    rw [card_insert_of_notMem hrL, card_image_of_injOn hinj, arms_card R reg small hw]
  have hdeg : (M.neighborFinset w).card = 4 := by
    rw [card_neighborFinset_eq_degree, reg w]
  have hL : L = M.neighborFinset w :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hdeg])
  have hzL : z ∈ L := by rw [hL]; exact (M.mem_neighborFinset _ _).mpr zw.symm
  rcases mem_insert.mp hzL with h | h
  · exact (zr h).elim
  · obtain ⟨p, hp, he⟩ := mem_image.mp h
    exact ⟨p, hp, he.symm⟩

/-- No non-arm child is a hex-turn target of x, when the heavy partner lies in N2. -/
private lemma nonArm_not_hex [Fintype (Pent M)] (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w r u : V} (hw : w ∈ heavy M x) (hin : w ∈ N2 M x)
    (xr : M.Adj x r) (hr : r ∉ D M w x)
    (inside : ∀ v, M.Adj x v → v ≠ r → v ∈ D M w x)
    (hsp : SpareAt (M := M) x r)
    (hu : u ∈ nonArm M x w) : (x, u) ∉ hexTurns M := by
  intro hh
  obtain ⟨b, z, ht⟩ := (mem_filter.mp hh).2
  obtain ⟨_, hub, _, hbx, nxz, _, hpb, uz, bz⟩ := mem_filter.mp ht
  have hub' : u ≠ b := hub
  have hbx' : b ≠ x := hbx
  have nxz' : ¬ M.Adj x z := nxz
  have uz' : M.Adj u z := uz
  have bz' : M.Adj b z := bz
  have nw : ¬ M.Adj x w := (mem_filter.mp hw).2.1
  have rw := spare_adj_partner R hin inside
  obtain ⟨p, hp, pu, ux⟩ := mem_nonArm_parent hu
  obtain ⟨xp, _, _⟩ := arm hp
  obtain ⟨pl, lw, lx, _⟩ := arm_link R nw hp
  have zw : z ≠ w := fun e => nonArm_not_adj R hw hu (e ▸ uz')
  have hbN2 : b ∈ N2 M x := (mem_N2_iff _ _).mpr ⟨hbx', hpb⟩
  obtain ⟨_, q, xq, qb⟩ := (mem_N2_iff x b).mp hbN2
  have hqr : q = r := by
    by_contra hne
    have hq := inside q xq hne
    by_cases hqp : q = p
    · rw [hqp] at xq qb
      have hzq : z ≠ p := fun e => nxz' (e ▸ xp)
      exact R.no4 (shortSquare pu uz' bz'.symm qb.symm hzq.symm hub')
    · exact only_parent_arms R reg small hw hp hq (fun e => hqp e.symm) pu ux qb hbx'
        uz' bz' nxz' zw
  rw [hqr] at xq qb
  -- now q is r: x ~ r, r ~ b
  have bw : b ≠ w := by
    intro hbw
    have bzw : M.Adj z w := by rw [← hbw]; exact bz'.symm
    have zr : z ≠ r := fun e => nxz' (e ▸ xr)
    obtain ⟨p', hp', hzp'⟩ := nbr_partner R reg small hw rw xr hr inside bzw zr
    obtain ⟨xp', _, _⟩ := arm hp'
    by_cases hpp : p' = p
    · rw [hpp] at hzp'
      have hzu : M.Adj u (link M p w) := by rw [← hzp']; exact uz'
      exact R.tri p u (link M p w) pu hzu pl.symm
    · have p'z : M.Adj p' z := by rw [hzp']; exact (arm_link R nw hp').1
      have zx : z ≠ x := fun e => not_adj_of_mem_N2 R ((mem_N2_iff _ _).mpr ⟨ux, p, xp, pu⟩) (by rw [e] at uz'; exact uz'.symm)
      let f : Pent M := ⟨x, p, u, z, p', xp, pu, uz', p'z.symm, xp'.symm,
        ux.symm, (fun e => nxz' (e ▸ xp)), (fun e => not_adj_of_mem_N2 R ((mem_N2_iff _ _).mpr ⟨ux, p, xp, pu⟩) (e ▸ xp')),
        zx, (fun e => hpp e)⟩
      rcases hsp f rfl with h | h
      · exact hr (h ▸ hp)
      · exact hr (h ▸ hp')
  have ul : u ≠ link M p w := fun e => nonArm_not_adj R hw hu (by rw [e]; exact lw)
  have pz : p ≠ z := fun e => nxz' (e ▸ xp)
  have zr : z ≠ r := fun e => nxz' (e ▸ xr)
  have rl : r ≠ link M p w := (link_ne_spare R nw xr hp).symm
  have wp : w ≠ p := (arm hp).2.1.symm
  exact seven R rw lw.symm pl.symm pu uz' bz'.symm qb.symm
    rl wp ul.symm pz hub' zr bw

/-- At a vertex whose heavy partner lies in N2, at most six turns or hex turns start there. -/
private lemma union_le_six_of_heavy_in [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    {x w : V} (hw : w ∈ heavy M x) (hin : w ∈ N2 M x) :
    (((turns M ∪ hexTurns M).filter fun y => y.1 = x).card) ≤ 6 := by
  obtain ⟨r, xr, hr, inside, hsp⟩ := spare_data R reg small hw
  have hsub : ((turns M ∪ hexTurns M).filter fun y => y.1 = x).image Prod.snd ⊆
      N2 M x \ nonArm M x w := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    refine mem_sdiff.mpr ⟨fiber_snd_mem R hy, ?_⟩
    intro hu
    obtain ⟨hm, hx⟩ := mem_filter.mp hy
    have hyx : y = (x, y.2) := Prod.ext hx rfl
    rcases mem_union.mp hm with ht | hh
    · exact nonArm_not_turn R reg small hw hin xr hr inside hsp hu (hyx ▸ ht)
    · exact nonArm_not_hex R reg small hw hin xr hr inside hsp hu (hyx ▸ hh)
  have hinj : Set.InjOn Prod.snd
      (((turns M ∪ hexTurns M).filter fun y => y.1 = x) : Set (V × V)) := by
    intro a ha b hb e
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  have hcard := card_image_of_injOn hinj
  have hle := card_le_card hsub
  have hU := nonArm_card R reg small hw
  have hN := N2_card reg R.no4 x
  have hUs := nonArm_subset R hw
  rw [card_sdiff_of_subset hUs, hN, hU] at hle
  omega

/-- both_new: Q + H + 6 T_in ≤ 12 n + 2 L. -/
private lemma both_new [Fintype (Pent M)] (R : Rules M) (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3) :
    (turns M).card + (hexTurns M).card + 6 * (∑ x, (heavyIn M x).card) ≤
      12 * Fintype.card V + 2 * ∑ f : Pent M, mark f := by
  let s := turns M ∪ hexTurns M
  have per (x : V) : (s.filter fun y => y.1 = x).card + 6 * (heavyIn M x).card ≤ 12 := by
    by_cases hin : (heavyIn M x).Nonempty
    · obtain ⟨w, hw⟩ := hin
      obtain ⟨hwh, hwN⟩ := mem_filter.mp hw
      have h6 := union_le_six_of_heavy_in R reg small hwh hwN
      have hpos : 0 < (heavyIn M x).card := card_pos.mpr ⟨w, hw⟩
      have hsub : (heavyIn M x).card ≤ (heavy M x).card := card_filter_le _ _
      have hm := matching x
      have : (heavyIn M x).card = 1 := by omega
      unfold s
      omega
    · rw [not_nonempty_iff_eq_empty.mp hin, card_empty]
      have h12 : (s.filter fun y => y.1 = x).card ≤ 12 := by
        rw [← N2_card reg R.no4 x]
        refine card_le_card_of_injOn Prod.snd ?_ ?_
        · intro y hy
          unfold s at hy
          exact fiber_snd_mem R hy
        · intro a ha b hb e
          exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
      omega
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per x)
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at h
  rw [count_by s univ Prod.fst (fun _ _ => mem_univ _)] at h
  have hov := overlap_bound R
  have hsum := card_union_add_card_inter (turns M) (hexTurns M)
  change s.card + 6 * _ ≤ _ at h
  linarith [h, hov, hsum]

/-- The linear combination, in integers so that truncated subtraction is avoided. -/
private lemma combine_int {n T Tin F S P Q L H O E : ℤ}
    (marks : 5 * L ≤ F) (edges : 3 * F ≤ 3 * P + 4 * L)
    (cost1 : E + F ≤ 3 * Q) (cost2 : 2 * Q + L ≤ 2 * F)
    (cover : O ≤ P + Q + E + E) (both : Q + H + 6 * Tin ≤ 12 * n + 2 * L)
    (hex : S ≤ H + 6 * T) (dense : 322 * n + 18 * T ≤ 2 * (n * n) + 7 * S + 2 * O)
    (pnew : P + 2 * T ≤ 4 * n + 2 * Tin) (ht : T ≤ n) :
    4314 * n + 530 * Tin ≤ 44 * (n * n) := by
  linarith

/-- Core contradiction: the hypotheses shared by the n = 97 and n = 98 leaves rule out n ≤ 98. -/
private lemma no_small_order (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj]
    (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no7 : ¬ cycleGraph 7 ⊑ M)
    (c5 : cycleGraph 5 ⊑ M)
    (matching : ∀ x, (heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    (ht : (∑ x, (heavy M x).card) ≤ Fintype.card V)
    (hle : Fintype.card V ≤ 98) : False := by
  let _ := pentFinite M
  let R : Rules M := ⟨tri, no4, no7, no8⟩
  have hmarks := marks_bound R (M := M)
  have hedges := edge_bound R reg
  have hcost := exit_total R reg
  have hcover := cover_total R
  have hboth := both_new R reg matching small
  have hpnew := P_new R reg matching small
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
  have hdense := dense_overlap reg R.tri R.no4 R.no8
  have key := combine_int
    (n := (Fintype.card V : ℤ)) (T := ((∑ x, (heavy M x).card : ℕ) : ℤ))
    (Tin := ((∑ x, (heavyIn M x).card : ℕ) : ℤ))
    (F := (Fintype.card (Pent M) : ℤ)) (S := ((∑ x, (triples M x).card : ℕ) : ℤ))
    (P := ((used M).card : ℤ)) (Q := ((turns M).card : ℤ))
    (L := ((∑ f : Pent M, mark f : ℕ) : ℤ)) (H := ((hexTurns M).card : ℤ))
    (O := ((∑ x, (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card : ℕ) : ℤ))
    (E := ((extended M).card : ℤ))
    (by exact_mod_cast hmarks) (by exact_mod_cast hedges)
    (by exact_mod_cast hcost.1) (by exact_mod_cast hcost.2)
    (by exact_mod_cast hcover) (by exact_mod_cast hboth)
    (by exact_mod_cast hex) (by exact_mod_cast hdense)
    (by exact_mod_cast hpnew) (by exact_mod_cast ht)
  have hTin : (0 : ℤ) ≤ ((∑ x, (heavyIn M x).card : ℕ) : ℤ) := Int.natCast_nonneg _
  have hn : (Fintype.card V : ℤ) ≤ 98 := by exact_mod_cast hle
  have h5 : 5 ≤ Fintype.card V := by
    obtain ⟨f⟩ := c5
    simpa using Fintype.card_le_of_injective f f.injective
  have hn5 : (5 : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast h5
  have hn0 : (0 : ℤ) ≤ (Fintype.card V : ℤ) := Int.natCast_nonneg _
  have hmul : (Fintype.card V : ℤ) * Fintype.card V ≤ 98 * Fintype.card V :=
    mul_le_mul_of_nonneg_right hn hn0
  linarith



/-
### Odysseus lemmas for #433820 (n = 99–100 residual): 7.1, edges_new, turn_new
-/

/-- For a 2-path `a ~ b ~ c` with `a ≠ c`, the pentagons with `front f = (a, c)` are in
bijection with `D M a c = N(c) ∩ N2(a)`. -/
-- PROVENANCE by Odysseus
private lemma ody433820_turn_fiber_card [Fintype (Pent M)]
    (no4 : ¬ cycleGraph 4 ⊑ M)
    (tri : ∀ x y z, M.Adj x y → M.Adj y z → ¬ M.Adj z x)
    {a b c : V} (ab : M.Adj a b) (bc : M.Adj b c) (ac : a ≠ c) :
    (univ.filter fun f : Pent M => front f = (a, c)).card = (D M a c).card := by
  refine Finset.card_bij (fun f _ => f.d) ?_ ?_ ?_
  · intro f hf
    have hfront : front f = (a, c) := (mem_filter.mp hf).2
    have ha : f.a = a := congrArg Prod.fst hfront
    have hc : f.c = c := congrArg Prod.snd hfront
    refine mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr (hc ▸ f.cd), ?_⟩
    exact (mem_N2_iff a f.d).mpr ⟨ha ▸ f.da, f.e, ha ▸ f.ea.symm, f.de.symm⟩
  · intro f hf g hg hd
    have hf' : front f = (a, c) := (mem_filter.mp hf).2
    have hg' : front g = (a, c) := (mem_filter.mp hg).2
    have ha : f.a = g.a := (congrArg Prod.fst hf').trans (congrArg Prod.fst hg').symm
    have hc : f.c = g.c := (congrArg Prod.snd hf').trans (congrArg Prod.snd hg').symm
    have hb : f.b = g.b :=
      uniqueCommon no4 f.ac f.ab f.bc.symm (ha.symm ▸ g.ab) (hc.symm ▸ g.bc.symm)
    have he : f.e = g.e :=
      uniqueCommon no4 f.da f.de f.ea.symm (hd.symm ▸ g.de) (ha.symm ▸ g.ea.symm)
    exact pent_eq ha hb hc hd he
  · intro d hd
    obtain ⟨hcd, hd2⟩ := mem_inter.mp hd
    have cd : M.Adj c d := (M.mem_neighborFinset _ _).mp hcd
    obtain ⟨da, e, ae, ed⟩ := (mem_N2_iff a d).mp hd2
    have bd : b ≠ d := by rintro rfl; exact tri a e b ae ed ab.symm
    have ce : c ≠ e := by rintro rfl; exact tri a b c ab bc ae.symm
    have eb : e ≠ b := by rintro rfl; exact tri _ c d bc cd ed.symm
    refine ⟨⟨a, b, c, d, e, ab, bc, cd, ed.symm, ae.symm, ac, bd, ce, da, eb⟩, ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩

/-- Lemma 7.1: for a 2-path `a ~ b ~ c` (`a ≠ c`), the number of pentagons through `a–b–c`
(equivalently with `front f = (a, c)`) equals 3 iff `c ∈ heavyIn M a`.
Uses only 4-regularity, triangle-freeness, and `¬ C4`. -/
-- PROVENANCE by Odysseus
private lemma ody433820_three_pent_iff_heavyIn [Fintype (Pent M)]
    (reg : M.IsRegularOfDegree 4)
    (no4 : ¬ cycleGraph 4 ⊑ M)
    (tri : ∀ x y z, M.Adj x y → M.Adj y z → ¬ M.Adj z x)
    {a b c : V} (ab : M.Adj a b) (bc : M.Adj b c) (ac : a ≠ c) :
    (univ.filter fun f : Pent M => front f = (a, c)).card = 3 ↔ c ∈ heavyIn M a := by
  rw [ody433820_turn_fiber_card no4 tri ab bc ac]
  have hsub : D M a c ⊆ (M.neighborFinset c).erase b := by
    intro d hd
    obtain ⟨hcd, hd2⟩ := mem_inter.mp hd
    refine mem_erase.mpr ⟨?_, hcd⟩
    rintro rfl
    obtain ⟨_, p, ap, pb⟩ := (mem_N2_iff a _).mp hd2
    exact tri a p _ ap pb ab.symm
  have hle : (D M a c).card ≤ 3 := by
    have hcard : ((M.neighborFinset c).erase b).card = 3 := by
      rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr bc.symm),
        card_neighborFinset_eq_degree, reg c]
    exact (card_le_card hsub).trans (le_of_eq hcard)
  have hcN2 : c ∈ N2 M a := (mem_N2_iff a c).mpr ⟨ac.symm, b, ab, bc⟩
  have hnac : ¬ M.Adj a c := fun hac => tri a b c ab bc hac.symm
  simp only [heavyIn, heavy, mem_filter, mem_univ, true_and]
  constructor
  · intro h3
    exact ⟨⟨hnac, by omega⟩, hcN2⟩
  · rintro ⟨⟨_, hge⟩, _⟩
    omega

/-- Directed pairs `(x, w)` with `w ∈ heavyIn M x`. -/
private noncomputable def ody433820_heavyInPairs (M : SimpleGraph V) [DecidableRel M.Adj] : Finset (V × V) :=
  univ.biUnion fun x => (heavyIn M x).image fun w => (x, w)

/-- The cardinality of `ody433820_heavyInPairs M` equals `∑ x, (heavyIn M x).card`. -/
-- PROVENANCE by Odysseus
private lemma ody433820_heavyInPairs_card :
    (ody433820_heavyInPairs M).card = ∑ x, (heavyIn M x).card := by
  unfold ody433820_heavyInPairs
  rw [card_biUnion]
  · refine sum_congr rfl fun x _ => card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
  · intro x _ y _ hxy
    refine disjoint_left.mpr fun p hpx hpy => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp hpx
    obtain ⟨_, _, h⟩ := mem_image.mp hpy
    exact hxy (congrArg Prod.fst h).symm

omit [Fintype V] [DecidableRel M.Adj] in
/-- Helper: `flipPent` is injective on `Pent M`. -/
private lemma ody433820_flipPent_injective : Function.Injective (flipPent (M := M)) := by
  intro f g h
  have ha := congrArg Pent.a h
  have hb := congrArg Pent.e h
  have hc := congrArg Pent.d h
  have hd := congrArg Pent.c h
  have he := congrArg Pent.b h
  exact pent_eq ha hb hc hd he

/-- Lemma 7.2a (`edges_new`): `F ≤ P + L + T_in`, sharpening `3 * F ≤ 3 * P + 4 * L`
by charging the excess on size-3 directed-edge fibers to `2 * T_in`. -/
-- PROVENANCE by Odysseus
private lemma ody433820_edges_new [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4) :
    Fintype.card (Pent M) ≤
      (used M).card + (∑ f : Pent M, mark f) + ∑ x, (heavyIn M x).card := by
  let s : V × V → Finset (Pent M) := fun y => univ.filter fun f => firstEdge f = y
  let wt : Pent M → ℕ := fun f => mark f + mark (rot.symm f)
  have pay : ∀ f g : Pent M, firstEdge f = firstEdge g → f ≠ g → 1 ≤ wt f := by
    intro f g e ne
    have ha : f.a = g.a := congrArg Prod.fst e
    have hb : f.b = g.b := congrArg Prod.snd e
    show 1 ≤ mark f + mark (rot.symm f)
    unfold mark
    by_cases hc : f.c = g.c
    · rw [if_pos (same_turn R (Prod.ext ha hc : front f = front g) ne).2]
      omega
    · rw [if_pos (fork R ha hb hc).2]
      omega
  have per : ∀ y ∈ used M,
      2 * (s y).card ≤ 2 + (∑ f ∈ s y, wt f) + if (s y).card = 3 then 1 else 0 := by
    intro y _
    have eq : ∀ f ∈ s y, ∀ g ∈ s y, firstEdge f = firstEdge g :=
      fun _ hf _ hg => (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    have hle : (s y).card ≤ 3 := edge_small R reg (s y) eq
    by_cases h1 : (s y).card ≤ 1
    · omega
    have hwt : ∑ _f ∈ s y, (1 : ℕ) ≤ ∑ f ∈ s y, wt f := by
      refine sum_le_sum fun f hf => ?_
      have he := card_erase_of_mem hf
      obtain ⟨g, hg⟩ := card_pos.mp (show 0 < ((s y).erase f).card by omega)
      exact pay f g (eq f hf g (mem_erase.mp hg).2) (mem_erase.mp hg).1.symm
    rw [sum_const, smul_eq_mul, mul_one] at hwt
    split_ifs <;> omega
  have hsum := sum_le_sum per
  have htotal : (∑ y ∈ used M, ∑ f ∈ s y, wt f) = ∑ f : Pent M, wt f := by
    simp only [s, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    have hmem : firstEdge f ∈ used M := mem_image.mpr ⟨f, mem_univ _, rfl⟩
    simp [hmem]
  have hwt_total : (∑ f : Pent M, wt f) = 2 * ∑ f : Pent M, mark f := by
    simp only [wt, sum_add_distrib, back_sum (M := M) mark]
    omega
  rw [← mul_sum, count_by univ (used M) firstEdge (fun f _ => mem_image.mpr ⟨f, mem_univ _, rfl⟩),
    card_univ, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, htotal, hwt_total,
    ← card_filter] at hsum
  let S3 := (used M).filter fun y => (s y).card = 3
  let S3_same := S3.filter fun y => ∀ f ∈ s y, ∀ g ∈ s y, f.c = g.c
  let S3_diff := S3.filter fun y => ¬ ∀ f ∈ s y, ∀ g ∈ s y, f.c = g.c
  have hS3_split : S3.card = S3_same.card + S3_diff.card :=
    (card_filter_add_card_filter_not (s := S3) (p := fun y => ∀ f ∈ s y, ∀ g ∈ s y, f.c = g.c)).symm
  -- Case 1: all 3 pentagons on y = (a, b) share the same c
  let phi1 : V × V → V × V := fun y =>
    if h : (s y).Nonempty then (y.1, h.choose.c) else y
  have h_same : S3_same.card ≤ (ody433820_heavyInPairs M).card := by
    refine card_le_card_of_injOn phi1 ?_ ?_
    · intro y hy
      have hyS3 : y ∈ S3 := (mem_filter.mp hy).1
      have hall : ∀ f ∈ s y, ∀ g ∈ s y, f.c = g.c := (mem_filter.mp hy).2
      have hcard3 : (s y).card = 3 := (mem_filter.mp hyS3).2
      have hne : (s y).Nonempty := card_pos.mp (by omega)
      have hphi : phi1 y = (y.1, hne.choose.c) := dif_pos hne
      rw [hphi]
      set f0 := hne.choose
      have hf0 : f0 ∈ s y := hne.choose_spec
      have hf0e : firstEdge f0 = y := (mem_filter.mp hf0).2
      have ha0 : f0.a = y.1 := congrArg Prod.fst hf0e
      have hsub : s y ⊆ univ.filter fun f : Pent M => front f = (f0.a, f0.c) := by
        intro f hf
        have hfe : firstEdge f = y := (mem_filter.mp hf).2
        refine mem_filter.mpr ⟨mem_univ _, Prod.ext ?_ (hall f hf f0 hf0)⟩
        exact (congrArg Prod.fst hfe).trans ha0.symm
      have hle3 : (univ.filter fun f : Pent M => front f = (f0.a, f0.c)).card ≤ 3 :=
        turn_small R reg _ (fun _ h1 _ h2 => (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
      have heq3 : (univ.filter fun f : Pent M => front f = (f0.a, f0.c)).card = 3 :=
        le_antisymm hle3 (hcard3 ▸ card_le_card hsub)
      have hhi : f0.c ∈ heavyIn M f0.a :=
        (ody433820_three_pent_iff_heavyIn reg R.no4 R.tri f0.ab f0.bc f0.ac).mp heq3
      rw [← ha0]
      exact mem_biUnion.mpr ⟨f0.a, mem_univ _, mem_image.mpr ⟨f0.c, hhi, rfl⟩⟩
    · intro y1 hy1 y2 hy2 hEq
      have hne1 : (s y1).Nonempty := card_pos.mp (by have := (mem_filter.mp (mem_filter.mp hy1).1).2; omega)
      have hne2 : (s y2).Nonempty := card_pos.mp (by have := (mem_filter.mp (mem_filter.mp hy2).1).2; omega)
      dsimp only [phi1] at hEq
      rw [dif_pos hne1, dif_pos hne2] at hEq
      set f1 := hne1.choose
      set f2 := hne2.choose
      have hf1e : firstEdge f1 = y1 := (mem_filter.mp hne1.choose_spec).2
      have hf2e : firstEdge f2 = y2 := (mem_filter.mp hne2.choose_spec).2
      obtain ⟨h1, hc⟩ := Prod.mk.inj hEq
      have ha1 : f1.a = y1.1 := congrArg Prod.fst hf1e
      have hb1 : f1.b = y1.2 := congrArg Prod.snd hf1e
      have ha2 : f2.a = y2.1 := congrArg Prod.fst hf2e
      have hb2 : f2.b = y2.2 := congrArg Prod.snd hf2e
      have h2 : f1.b = f2.b :=
        uniqueCommon R.no4 f1.ac f1.ab f1.bc.symm
          ((ha1.trans (h1.trans ha2.symm)).symm ▸ f2.ab)
          (hc.symm ▸ f2.bc.symm)
      exact Prod.ext h1 (hb1.symm.trans (h2.trans hb2))
  -- Case 2: not all 3 pentagons on y = (a, b) share c; then all 3 share e0 and b ~ a ~ e0 has 3 pentagons
  let phi2 : V × V → V × V := fun y =>
    if h : (s y).Nonempty then (y.2, h.choose.e) else y
  have h_diff : S3_diff.card ≤ (ody433820_heavyInPairs M).card := by
    refine card_le_card_of_injOn phi2 ?_ ?_
    · intro y hy
      have hyS3 : y ∈ S3 := (mem_filter.mp hy).1
      have hnotall : ¬ ∀ f ∈ s y, ∀ g ∈ s y, f.c = g.c := (mem_filter.mp hy).2
      push Not at hnotall
      obtain ⟨f1, hf1, f2, hf2, h12c⟩ := hnotall
      have hcard3 : (s y).card = 3 := (mem_filter.mp hyS3).2
      have hne : (s y).Nonempty := card_pos.mp (by omega)
      have hphi : phi2 y = (y.2, hne.choose.e) := dif_pos hne
      rw [hphi]
      set f0 := hne.choose
      have hf0 : f0 ∈ s y := hne.choose_spec
      have eqy : ∀ f ∈ s y, ∀ g ∈ s y, firstEdge f = firstEdge g :=
        fun _ h1 _ h2 => (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
      have he_all : ∀ f ∈ s y, f.e = f0.e := by
        intro f hf
        by_cases hfeq : f = f0
        · exact congrArg Pent.e hfeq
        · have hfc : f.c ≠ f0.c := by
            intro hc
            have hsharedBack : shared (rot.symm f) := by
              by_cases hff1 : f.c = f1.c
              · exact (fork R (congrArg Prod.fst (eqy f hf f2 hf2))
                  (congrArg Prod.snd (eqy f hf f2 hf2)) (fun h => h12c (hff1.symm.trans h))).2
              · exact (fork R (congrArg Prod.fst (eqy f hf f1 hf1))
                  (congrArg Prod.snd (eqy f hf f1 hf1)) hff1).2
            have hfa : f.a = f0.a := congrArg Prod.fst (eqy f hf f0 hf0)
            have hfront : front f = front f0 := Prod.ext hfa hc
            exact next_excl R (rot.symm f) hsharedBack (same_turn R hfront hfeq).2
          exact (fork R (congrArg Prod.fst (eqy f hf f0 hf0))
            (congrArg Prod.snd (eqy f hf f0 hf0)) hfc).1
      let psi : Pent M → Pent M := fun f => rot.symm (flipPent f)
      have hpsi_inj : Function.Injective psi :=
        rot.symm.injective.comp ody433820_flipPent_injective
      have hsub : (s y).image psi ⊆ univ.filter fun g : Pent M => front g = (f0.b, f0.e) := by
        intro g hg
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
        refine mem_filter.mpr ⟨mem_univ _, Prod.ext ?_ (he_all f hf)⟩
        exact congrArg Prod.snd (eqy f hf f0 hf0)
      have hle3 : (univ.filter fun g : Pent M => front g = (f0.b, f0.e)).card ≤ 3 :=
        turn_small R reg _ (fun _ h1 _ h2 => (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
      have himg3 : ((s y).image psi).card = 3 := by
        rw [card_image_of_injective _ hpsi_inj, hcard3]
      have heq3 : (univ.filter fun g : Pent M => front g = (f0.b, f0.e)).card = 3 :=
        le_antisymm hle3 (himg3 ▸ card_le_card hsub)
      have hhi : f0.e ∈ heavyIn M f0.b :=
        (ody433820_three_pent_iff_heavyIn reg R.no4 R.tri f0.ab.symm f0.ea.symm f0.eb.symm).mp heq3
      have hb0 : f0.b = y.2 := congrArg Prod.snd (mem_filter.mp hf0).2
      rw [← hb0]
      exact mem_biUnion.mpr ⟨f0.b, mem_univ _, mem_image.mpr ⟨f0.e, hhi, rfl⟩⟩
    · intro y1 hy1 y2 hy2 hEq
      have hne1 : (s y1).Nonempty := card_pos.mp (by have := (mem_filter.mp (mem_filter.mp hy1).1).2; omega)
      have hne2 : (s y2).Nonempty := card_pos.mp (by have := (mem_filter.mp (mem_filter.mp hy2).1).2; omega)
      dsimp only [phi2] at hEq
      rw [dif_pos hne1, dif_pos hne2] at hEq
      set f1 := hne1.choose
      set f2 := hne2.choose
      have hf1e : firstEdge f1 = y1 := (mem_filter.mp hne1.choose_spec).2
      have hf2e : firstEdge f2 = y2 := (mem_filter.mp hne2.choose_spec).2
      obtain ⟨h2, he⟩ := Prod.mk.inj hEq
      have ha1 : f1.a = y1.1 := congrArg Prod.fst hf1e
      have hb1 : f1.b = y1.2 := congrArg Prod.snd hf1e
      have ha2 : f2.a = y2.1 := congrArg Prod.fst hf2e
      have hb2 : f2.b = y2.2 := congrArg Prod.snd hf2e
      have h1 : f1.a = f2.a :=
        uniqueCommon R.no4 f1.eb.symm f1.ab.symm f1.ea
          ((hb1.trans (h2.trans hb2.symm)).symm ▸ f2.ab.symm)
          (he.symm ▸ f2.ea)
      exact Prod.ext (ha1.symm.trans (h1.trans ha2)) h2
  have hS3_le : S3.card ≤ 2 * ∑ x, (heavyIn M x).card := by
    rw [hS3_split, ← ody433820_heavyInPairs_card (M := M)]
    omega
  change 2 * Fintype.card (Pent M) ≤ (used M).card * 2 + 2 * (∑ f : Pent M, mark f) + S3.card at hsum
  omega

/-- Lemma 7.2b (`turn_new`): `2 * F ≤ 2 * Q + L + T_in`, sharpening `3 * F ≤ 3 * Q + 2 * L`
by charging the excess on size-3 turn fibers to `T_in`. -/
-- PROVENANCE by Odysseus
private lemma ody433820_turn_new [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4) :
    2 * Fintype.card (Pent M) ≤
      2 * (turns M).card + (∑ f : Pent M, mark f) + ∑ x, (heavyIn M x).card := by
  let s : V × V → Finset (Pent M) := fun y => univ.filter fun f => front f = y
  have per : ∀ y ∈ turns M,
      2 * (s y).card ≤ 2 + (∑ f ∈ s y, mark f) + if (s y).card = 3 then 1 else 0 := by
    intro y _
    have eq : ∀ f ∈ s y, ∀ g ∈ s y, front f = front g :=
      fun _ hf _ hg => (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    have hle : (s y).card ≤ 3 := turn_small R reg (s y) eq
    by_cases h1 : (s y).card ≤ 1
    · omega
    have hwt : ∑ _f ∈ s y, (1 : ℕ) ≤ ∑ f ∈ s y, mark f := by
      refine sum_le_sum fun f hf => ?_
      have he := card_erase_of_mem hf
      obtain ⟨g, hg⟩ := card_pos.mp (show 0 < ((s y).erase f).card by omega)
      exact le_of_eq (by rw [mark, if_pos (same_turn R (eq f hf g (mem_erase.mp hg).2) (mem_erase.mp hg).1.symm).2])
    rw [sum_const, smul_eq_mul, mul_one] at hwt
    split_ifs <;> omega
  have hsum := sum_le_sum per
  have htotal : (∑ y ∈ turns M, ∑ f ∈ s y, mark f) = ∑ f : Pent M, mark f := by
    simp only [s, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    have hmem : front f ∈ turns M := mem_image.mpr ⟨f, mem_univ _, rfl⟩
    simp [hmem]
  rw [← mul_sum, count_by univ (turns M) front (fun f _ => mem_image.mpr ⟨f, mem_univ _, rfl⟩),
    card_univ, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, htotal,
    ← card_filter] at hsum
  let T3 := (turns M).filter fun y => (s y).card = 3
  have hT3_sub : T3 ⊆ ody433820_heavyInPairs M := by
    intro y hy
    have hcard3 : (s y).card = 3 := (mem_filter.mp hy).2
    obtain ⟨f, hf⟩ := card_pos.mp (show 0 < (s y).card by omega)
    have hfy : front f = y := (mem_filter.mp hf).2
    have h3 : (univ.filter fun g : Pent M => front g = (f.a, f.c)).card = 3 := by
      change (s (front f)).card = 3
      rw [hfy]
      exact hcard3
    have hhi : f.c ∈ heavyIn M f.a :=
      (ody433820_three_pent_iff_heavyIn reg R.no4 R.tri f.ab f.bc f.ac).mp h3
    rw [← hfy]
    exact mem_biUnion.mpr ⟨f.a, mem_univ _, mem_image.mpr ⟨f.c, hhi, rfl⟩⟩
  have hT3_le : T3.card ≤ ∑ x, (heavyIn M x).card :=
    (card_le_card hT3_sub).trans (le_of_eq (ody433820_heavyInPairs_card (M := M)))
  change 2 * Fintype.card (Pent M) ≤ (turns M).card * 2 + (∑ f : Pent M, mark f) + T3.card at hsum
  omega


-- === BEGIN marcellus433820 H3 K-lemmas and assembly ===

section MarcellusH3

variable {V : Type} [Fintype V] {M : SimpleGraph V} [DecidableRel M.Adj]

/-- Double-bundle partners of `x` inside `N2 M x`: vertices `w ∈ N2 M x` with `d(x, w) = 2`. -/
private noncomputable def marcellus433820_KSet (M : SimpleGraph V)
    [DecidableRel M.Adj] (x : V) : Finset V :=
  (N2 M x).filter fun w => (D M x w).card = 2

/-- Directed pairs `(x, w)` with `w ∈ N2 M x` and `d(x, w) = 2`. -/
private noncomputable def marcellus433820_KPairs (M : SimpleGraph V)
    [DecidableRel M.Adj] : Finset (V × V) :=
  univ.biUnion fun x => (marcellus433820_KSet M x).image fun w => (x, w)

/-- The cardinality of `marcellus433820_KPairs M` equals `K = ∑ x, (marcellus433820_KSet M x).card`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_KPairs_card :
    (marcellus433820_KPairs M).card = ∑ x, (marcellus433820_KSet M x).card := by
  unfold marcellus433820_KPairs
  rw [card_biUnion]
  · refine sum_congr rfl fun x _ => card_image_of_injective _ fun _ _ h => congrArg Prod.snd h
  · intro x _ y _ hxy
    refine disjoint_left.mpr fun p hpx hpy => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp hpx
    obtain ⟨_, _, h⟩ := mem_image.mp hpy
    exact hxy (congrArg Prod.fst h).symm

/-- When `L = ∅`, every `w ∈ N2 M x` has `d(x, w) ≤ 2`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_d_le_two_of_L_empty
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    (hempty : (univ.filter fun x => ∃ w ∈ N2 M x, (D M x w).card = 3) = ∅)
    {x w : V} (hw : w ∈ N2 M x) : (D M x w).card ≤ 2 := by
  obtain ⟨_, p, xp, pw⟩ := (mem_N2_iff x w).mp hw
  have hna : ¬ M.Adj x w := fun h => tri x p w xp pw h.symm
  have hle3 : (D M x w).card ≤ 3 := small x w hna
  have hne3 : (D M x w).card ≠ 3 := by
    intro h3
    have hx : x ∈ univ.filter (fun x => ∃ w ∈ N2 M x, (D M x w).card = 3) :=
      mem_filter.mpr ⟨mem_univ _, w, hw, h3⟩
    rw [hempty] at hx
    exact notMem_empty x hx
  omega

/-- When `L = ∅`, `heavyIn M x = ∅` for all `x`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_heavyIn_empty
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    (hempty : (univ.filter fun x => ∃ w ∈ N2 M x, (D M x w).card = 3) = ∅) (x : V) :
    heavyIn M x = ∅ := by
  ext w
  simp only [heavyIn, heavy, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
  rintro ⟨⟨_, hge⟩, hw⟩
  have hle := marcellus433820_d_le_two_of_L_empty tri small hempty hw
  omega

/-- For any `y ∈ turns M`, the pentagon fiber over `front f = y` has cardinality `(D M y.1 y.2).card`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_turn_fiber_eq_D [Fintype (Pent M)]
    (no4 : ¬ cycleGraph 4 ⊑ M)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    {y : V × V} (hy : y ∈ turns M) :
    (univ.filter fun f : Pent M => front f = y).card = (D M y.1 y.2).card := by
  obtain ⟨f, _, rfl⟩ := mem_image.mp hy
  exact ody433820_turn_fiber_card no4 tri f.ab f.bc f.ac

/-- `marcellus433820_KPairs M` equals the set of turns with pentagon fiber size 2. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_KPairs_eq_turns_two [Fintype (Pent M)]
    (no4 : ¬ cycleGraph 4 ⊑ M)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) :
    marcellus433820_KPairs M =
      (turns M).filter fun y => (univ.filter fun f : Pent M => front f = y).card = 2 := by
  ext ⟨a, c⟩
  simp only [marcellus433820_KPairs, marcellus433820_KSet, mem_biUnion, mem_univ, true_and,
    mem_image, mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨x, w, ⟨hw, hd2⟩, rfl, rfl⟩
    obtain ⟨ac, b, ab, bc⟩ := (mem_N2_iff x w).mp hw
    have hcard : (univ.filter fun f : Pent M => front f = (x, w)).card = 2 := by
      rw [ody433820_turn_fiber_card no4 tri ab bc ac.symm, hd2]
    obtain ⟨f, hf⟩ := card_pos.mp (by omega : 0 < (univ.filter fun f : Pent M => front f = (x, w)).card)
    have hturn : (x, w) ∈ turns M := mem_image.mpr ⟨f, mem_univ _, (mem_filter.mp hf).2⟩
    exact ⟨hturn, hcard⟩
  · rintro ⟨hturn, hcard⟩
    obtain ⟨f, _, hfeq⟩ := mem_image.mp hturn
    have ha : f.a = a := congrArg Prod.fst hfeq
    have hc : f.c = c := congrArg Prod.snd hfeq
    have hN2 : c ∈ N2 M a := (mem_N2_iff a c).mpr ⟨ha ▸ hc ▸ f.ac.symm, f.b, ha ▸ f.ab, hc ▸ f.bc⟩
    have hd2 : (D M a c).card = 2 := by
      rw [← marcellus433820_turn_fiber_eq_D no4 tri hturn]
      exact hcard
    exact ⟨a, c, ⟨hN2, hd2⟩, rfl, rfl⟩

/-- Identity 2 (`K_id2`): when `L = ∅`, `∑ mark = 2 * K`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_mark_eq_two_K [Fintype (Pent M)] (R : Rules M)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    (hempty : (univ.filter fun x => ∃ w ∈ N2 M x, (D M x w).card = 3) = ∅) :
    (∑ f : Pent M, mark f) = 2 * ∑ x, (marcellus433820_KSet M x).card := by
  let s : V × V → Finset (Pent M) := fun y => univ.filter fun f => front f = y
  have htotal : (∑ f : Pent M, mark f) = ∑ y ∈ turns M, ∑ f ∈ s y, mark f := by
    simp only [s, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    have hmem : front f ∈ turns M := mem_image.mpr ⟨f, mem_univ _, rfl⟩
    simp [hmem]
  have hper : ∀ y ∈ turns M, (∑ f ∈ s y, mark f) = if (s y).card = 2 then 2 else 0 := by
    intro y hy
    obtain ⟨f, _, hfeq⟩ := mem_image.mp hy
    have hf : f ∈ s y := mem_filter.mpr ⟨mem_univ _, hfeq⟩
    have hpos : 0 < (s y).card := card_pos.mpr ⟨f, hf⟩
    have hN2 : y.2 ∈ N2 M y.1 := by
      rw [← hfeq]
      exact (mem_N2_iff f.a f.c).mpr ⟨f.ac.symm, f.b, f.ab, f.bc⟩
    have hle2 : (s y).card ≤ 2 := by
      rw [marcellus433820_turn_fiber_eq_D R.no4 R.tri hy]
      exact marcellus433820_d_le_two_of_L_empty R.tri small hempty hN2
    by_cases h2 : (s y).card = 2
    · rw [if_pos h2]
      have hall : ∀ g ∈ s y, mark g = 1 := by
        intro g hg
        have he := card_erase_of_mem hg
        obtain ⟨h, hh⟩ := card_pos.mp (by omega : 0 < ((s y).erase g).card)
        have hgh : g ≠ h := (mem_erase.mp hh).1.symm
        have hfg : front g = front h :=
          (mem_filter.mp hg).2.trans (mem_filter.mp (mem_erase.mp hh).2).2.symm
        rw [mark, if_pos (same_turn R hfg hgh).2]
      rw [sum_congr rfl hall, sum_const, smul_eq_mul, mul_one, h2]
    · rw [if_neg h2]
      have h1 : (s y).card ≤ 1 := by omega
      have hns : ∀ g ∈ s y, mark g = 0 := by
        intro g hg
        have hnsg : ¬ shared g := by
          rintro ⟨u, v, cu, uv, va, ud, _⟩
          let h : Pent M := ⟨g.a, g.b, g.c, u, v, g.ab, g.bc, cu, uv, va, g.ac,
            far R g.ab.symm va.symm uv.symm, far R g.bc.symm g.ab.symm va.symm,
            far R cu.symm g.bc.symm g.ab.symm, far R uv.symm cu.symm g.bc.symm⟩
          have hh : h ∈ s y := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2⟩
          exact ud (congrArg Pent.d (card_le_one.mp h1 h hh g hg))
        rw [mark, if_neg hnsg]
      rw [sum_congr rfl hns, sum_const_zero]
  rw [htotal, sum_congr rfl hper]
  have hsum_ite : (∑ y ∈ turns M, if (s y).card = 2 then (2 : ℕ) else 0) =
      2 * ((turns M).filter fun y => (s y).card = 2).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rw [hsum_ite, ← marcellus433820_KPairs_eq_turns_two R.no4 R.tri, marcellus433820_KPairs_card]

/-- Extract the two distinct pentagons of a double bundle `w ∈ marcellus433820_KSet M x`,
along with pairwise distinctness of their three neighbors `f1.b, f1.e, f2.e` of `x`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_KSet_bundle [Fintype (Pent M)] (R : Rules M)
    {x w : V} (hw : w ∈ marcellus433820_KSet M x) :
    ∃ f1 f2 : Pent M, f1.a = x ∧ f1.c = w ∧ f2.a = x ∧ f2.c = w ∧
      f1.b = f2.b ∧ f1.d ≠ f2.d ∧ f1.e ≠ f2.e ∧ f1.b ≠ f1.e ∧ f1.b ≠ f2.e := by
  obtain ⟨hN2, hd2⟩ := mem_filter.mp hw
  obtain ⟨wx, p, xp, pw⟩ := (mem_N2_iff x w).mp hN2
  have hcard : (univ.filter fun f : Pent M => front f = (x, w)).card = 2 := by
    rw [ody433820_turn_fiber_card R.no4 R.tri xp pw wx.symm, hd2]
  obtain ⟨f1, hf1, f2, hf2, hne⟩ := one_lt_card.mp (by omega : 1 < (univ.filter fun f : Pent M => front f = (x, w)).card)
  have hfr1 : front f1 = (x, w) := (mem_filter.mp hf1).2
  have hfr2 : front f2 = (x, w) := (mem_filter.mp hf2).2
  have ha1 : f1.a = x := congrArg Prod.fst hfr1
  have hc1 : f1.c = w := congrArg Prod.snd hfr1
  have ha2 : f2.a = x := congrArg Prod.fst hfr2
  have hc2 : f2.c = w := congrArg Prod.snd hfr2
  have hb : f1.b = f2.b :=
    uniqueCommon R.no4 f1.ac f1.ab f1.bc.symm (ha1.trans ha2.symm ▸ f2.ab) (hc1.trans hc2.symm ▸ f2.bc.symm)
  have hd : f1.d ≠ f2.d := (same_turn R (hfr1.trans hfr2.symm) hne).1
  have he : f1.e ≠ f2.e := by
    intro h
    exact hd (uniqueCommon R.no4 f1.ce f1.cd f1.de.symm
      (hc1.trans hc2.symm ▸ f2.cd) (h.symm ▸ f2.de.symm))
  exact ⟨f1, f2, ha1, hc1, ha2, hc2, hb, hd, he, f1.eb.symm, hb ▸ f2.eb.symm⟩

omit [Fintype V] [DecidableRel M.Adj] in
/-- Helper for `K_spare`: if `g` is a pentagon at `x` whose first neighbor `g.b` is disjoint
from `{f1.b, f1.e, f2.e}` and whose last neighbor `g.e` equals `f1.e`, then `False`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_K_spare_side (R : Rules M)
    {x w : V} {f1 f2 g : Pent M}
    (ha1 : f1.a = x) (hc1 : f1.c = w) (ha2 : f2.a = x) (hc2 : f2.c = w)
    (_hb : f1.b = f2.b) (hd : f1.d ≠ f2.d)
    (hag : g.a = x) (hge : g.e = f1.e)
    (hrp : g.b ≠ f1.b) (hre2 : g.b ≠ f2.e) : False := by
  by_cases hvd : g.d = f1.d
  · have huw : g.c ≠ w := by
      intro h
      exact hrp (uniqueCommon R.no4 (ha1 ▸ hc1 ▸ f1.ac) (hag ▸ g.ab) (h ▸ g.bc.symm)
        (ha1 ▸ f1.ab) (hc1 ▸ f1.bc.symm))
    exact seven R (hag ▸ g.ab) g.bc (hvd ▸ g.cd) (hc1 ▸ f1.cd.symm) (hc2 ▸ f2.cd)
      f2.de (ha2 ▸ f2.ea) (hag ▸ g.ac) (hvd ▸ g.bd) huw hd (hc2 ▸ f2.ce)
      (ha2 ▸ f2.da) hre2.symm
  · exact noTrace R.tri R.no4 R.no8 (hag ▸ g.ab) g.bc g.cd (hge ▸ g.de)
      f1.de.symm (hc1 ▸ f1.cd.symm) (hc1 ▸ f1.bc.symm) (ha1 ▸ f1.ab.symm)
      (hag ▸ g.ac) g.bd (hge ▸ g.ce) hvd (hc1 ▸ f1.ce.symm) f1.bd.symm
      (hc1 ▸ ha1 ▸ f1.ac.symm) hrp.symm

/-- Lemma `K_spare`: at a double-bundle endpoint `x` with bundle `(f1, f2)`, every pentagon `g`
starting at `x` must have `g.b ∈ {f1.b, f1.e, f2.e}` (the 4th neighbor of `x` is unused). -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_K_spare_mem [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4)
    {x w : V} (hw : w ∈ marcellus433820_KSet M x)
    {f1 f2 g : Pent M}
    (ha1 : f1.a = x) (hc1 : f1.c = w) (ha2 : f2.a = x) (hc2 : f2.c = w)
    (hb : f1.b = f2.b) (hd : f1.d ≠ f2.d) (he : f1.e ≠ f2.e)
    (hbe1 : f1.b ≠ f1.e) (hbe2 : f1.b ≠ f2.e)
    (hag : g.a = x) :
    g.b = f1.b ∨ g.b = f1.e ∨ g.b = f2.e := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hrp, hre1, hre2⟩ := hnot
  -- {f1.b, f1.e, f2.e, g.b} is a 4-element subset of N(x), hence equals N(x)
  let N4 : Finset V := {f1.b, f1.e, f2.e, g.b}
  have hsub : N4 ⊆ M.neighborFinset x := by
    intro z hz
    simp only [N4, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (M.mem_neighborFinset _ _).mpr (ha1 ▸ f1.ab)
    · exact (M.mem_neighborFinset _ _).mpr (ha1 ▸ f1.ea.symm)
    · exact (M.mem_neighborFinset _ _).mpr (ha2 ▸ f2.ea.symm)
    · exact (M.mem_neighborFinset _ _).mpr (hag ▸ g.ab)
  have hcard4 : N4.card = 4 := by
    dsimp only [N4]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hre2.symm]
    · simp [he, hre1.symm]
    · simp [hbe1, hbe2, hrp.symm]
  have hNx : N4 = M.neighborFinset x :=
    eq_of_subset_of_card_le hsub (by rw [hcard4, card_neighborFinset_eq_degree, reg x])
  have hge_mem : g.e ∈ N4 := by
    rw [hNx]
    exact (M.mem_neighborFinset _ _).mpr (hag ▸ g.ea.symm)
  simp only [N4, mem_insert, mem_singleton] at hge_mem
  rcases hge_mem with hge | hge | hge | hge
  · -- Case g.e = f1.b
    by_cases hvw : g.d = w
    · -- g.c ∈ D M x w, distinct from f1.d and f2.d, giving d(x, w) ≥ 3
      have hgcD : g.c ∈ D M x w := mem_inter.mpr
        ⟨(M.mem_neighborFinset _ _).mpr (hvw ▸ g.cd.symm),
         (mem_N2_iff _ _).mpr ⟨hag ▸ g.ac.symm, g.b, hag ▸ g.ab, g.bc⟩⟩
      have hd1D : f1.d ∈ D M x w := mem_inter.mpr
        ⟨(M.mem_neighborFinset _ _).mpr (hc1 ▸ f1.cd),
         (mem_N2_iff _ _).mpr ⟨ha1 ▸ f1.da, f1.e, ha1 ▸ f1.ea.symm, f1.de.symm⟩⟩
      have hd2D : f2.d ∈ D M x w := mem_inter.mpr
        ⟨(M.mem_neighborFinset _ _).mpr (hc2 ▸ f2.cd),
         (mem_N2_iff _ _).mpr ⟨ha2 ▸ f2.da, f2.e, ha2 ▸ f2.ea.symm, f2.de.symm⟩⟩
      have hcd1 : g.c ≠ f1.d := by
        intro h
        exact hre1 (uniqueCommon R.no4 (hag ▸ g.ac) (hag ▸ g.ab) g.bc.symm
          (ha1 ▸ f1.ea.symm) (h ▸ f1.de))
      have hcd2 : g.c ≠ f2.d := by
        intro h
        exact hre2 (uniqueCommon R.no4 (hag ▸ g.ac) (hag ▸ g.ab) g.bc.symm
          (ha2 ▸ f2.ea.symm) (h ▸ f2.de))
      have h3sub : ({g.c, f1.d, f2.d} : Finset V) ⊆ D M x w := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3card : ({g.c, f1.d, f2.d} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hd]
        · simp [hcd1, hcd2]
      have hle : 3 ≤ (D M x w).card := h3card ▸ card_le_card h3sub
      have hd2 : (D M x w).card = 2 := (mem_filter.mp hw).2
      omega
    · exact noTrace R.tri R.no4 R.no8 (hag ▸ g.ab) g.bc g.cd (hge ▸ g.de)
        (hc1 ▸ f1.bc) (hc1 ▸ f1.cd) f1.de (ha1 ▸ f1.ea)
        (hag ▸ g.ac) g.bd (hge ▸ g.ce) hvw f1.bd (hc1 ▸ f1.ce) (ha1 ▸ f1.da) hre1.symm
  · exact marcellus433820_K_spare_side R ha1 hc1 ha2 hc2 hb hd hag hge hrp hre2
  · exact marcellus433820_K_spare_side R ha2 hc2 ha1 hc1 hb.symm hd.symm hag hge (hb ▸ hrp) hre1
  · exact g.eb hge

/-- Consequence of `K_spare`: if `k(x) ≥ 1`, then at most 3 used edges start at `x`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_used_le_three_of_KSet [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4) {x : V} (hk : (marcellus433820_KSet M x).Nonempty) :
    ((used M).filter fun y => y.1 = x).card ≤ 3 := by
  obtain ⟨w, hw⟩ := hk
  obtain ⟨f1, f2, ha1, hc1, ha2, hc2, hb, hd, he, hbe1, hbe2⟩ := marcellus433820_KSet_bundle R hw
  have hsub : ((used M).filter fun y => y.1 = x) ⊆ {(x, f1.b), (x, f1.e), (x, f2.e)} := by
    intro y hy
    obtain ⟨hyu, hyx⟩ := mem_filter.mp hy
    obtain ⟨g, _, rfl⟩ := mem_image.mp hyu
    change g.a = x at hyx
    have hmem := marcellus433820_K_spare_mem R reg hw ha1 hc1 ha2 hc2 hb hd he hbe1 hbe2 hyx
    simp only [firstEdge, hyx, mem_insert, mem_singleton, Prod.mk.injEq, true_and]
    exact hmem
  exact (card_le_card hsub).trans (by
    refine (card_insert_le _ _).trans ?_
    have h2 := card_insert_le (x, f1.e) {(x, f2.e)}
    rw [card_singleton] at h2
    omega)

/-- At a double-bundle endpoint `x`, at least 3 used edges start at `x`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_used_ge_three_of_KSet [Fintype (Pent M)] (R : Rules M)
    {x : V} (hk : (marcellus433820_KSet M x).Nonempty) :
    3 ≤ ((used M).filter fun y => y.1 = x).card := by
  obtain ⟨w, hw⟩ := hk
  obtain ⟨f1, f2, ha1, _, ha2, _, hb, _, he, hbe1, hbe2⟩ := marcellus433820_KSet_bundle R hw
  have hsub : ({(x, f1.b), (x, f1.e), (x, f2.e)} : Finset (V × V)) ⊆
      (used M).filter fun y => y.1 = x := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨f1, mem_univ _, by simp [firstEdge, ha1]⟩, rfl⟩
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨flipPent f1, mem_univ _, by simp [firstEdge, flipPent, ha1]⟩, rfl⟩
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨flipPent f2, mem_univ _, by simp [firstEdge, flipPent, ha2]⟩, rfl⟩
  have h3 : ({(x, f1.b), (x, f1.e), (x, f2.e)} : Finset (V × V)).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [he]
    · simp [hbe1, hbe2]
  exact h3 ▸ card_le_card hsub

/-- Helper for `K_unique`: two distinct double bundles at `x` with aligned neighbors
`g1.b = f1.e`, `g1.e = f1.b`, `g2.e = f2.e` yield `False`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_K_unique_aligned (R : Rules M)
    {x w1 w2 : V} (hw1 : w1 ∈ marcellus433820_KSet M x)
    {f1 f2 g1 g2 : Pent M}
    (ha1 : f1.a = x) (hc1 : f1.c = w1) (ha2 : f2.a = x) (hc2 : f2.c = w1)
    (hbf : f1.b = f2.b) (hdf : f1.d ≠ f2.d) (hef : f1.e ≠ f2.e) (hbef1 : f1.b ≠ f1.e)
    (hga1 : g1.a = x) (hgc1 : g1.c = w2) (hga2 : g2.a = x) (hgc2 : g2.c = w2)
    (hbg : g1.b = g2.b) (hp2 : g1.b = f1.e) (he3 : g1.e = f1.b) (he4 : g2.e = f2.e) : False := by
  by_cases hd3 : g1.d = w1
  · by_cases hw2d1 : w2 = f1.d
    · by_cases hd24 : f2.d = g2.d
      · exact R.tri w1 f2.d w2 (hc2 ▸ f2.cd) (hd24 ▸ hgc2 ▸ g2.cd.symm) (hd3 ▸ hgc1 ▸ g1.cd)
      · exact noTrace R.tri R.no4 R.no8 (ha2 ▸ f2.ab) (hc2 ▸ f2.bc) (hc2 ▸ f2.cd) f2.de
          (he4 ▸ g2.de.symm) (hgc2 ▸ g2.cd.symm) (hgc2 ▸ g2.bc.symm) (hga2 ▸ g2.ab.symm)
          (ha2 ▸ hc2 ▸ f2.ac) f2.bd (hc2 ▸ f2.ce) hd24 (he4 ▸ hgc2 ▸ g2.ce.symm)
          g2.bd.symm (hga2 ▸ hgc2 ▸ g2.ac.symm) (hbf ▸ hbg ▸ hp2 ▸ hbef1.symm)
    · -- w2 ∈ D M x w1, distinct from f1.d and f2.d, contradicting d(x, w1) = 2
      have hw2D : w2 ∈ D M x w1 := mem_inter.mpr
        ⟨(M.mem_neighborFinset _ _).mpr (hd3 ▸ hgc1 ▸ g1.cd.symm),
         (mem_N2_iff _ _).mpr ⟨hga1 ▸ hgc1 ▸ g1.ac.symm, g1.b, hga1 ▸ g1.ab, hgc1 ▸ g1.bc⟩⟩
      have hd1D : f1.d ∈ D M x w1 := mem_inter.mpr
        ⟨(M.mem_neighborFinset _ _).mpr (hc1 ▸ f1.cd),
         (mem_N2_iff _ _).mpr ⟨ha1 ▸ f1.da, f1.e, ha1 ▸ f1.ea.symm, f1.de.symm⟩⟩
      have hd2D : f2.d ∈ D M x w1 := mem_inter.mpr
        ⟨(M.mem_neighborFinset _ _).mpr (hc2 ▸ f2.cd),
         (mem_N2_iff _ _).mpr ⟨ha2 ▸ f2.da, f2.e, ha2 ▸ f2.ea.symm, f2.de.symm⟩⟩
      have hw2d2 : w2 ≠ f2.d := by
        intro h
        exact hef (hp2 ▸ uniqueCommon R.no4 (hga1 ▸ hgc1 ▸ g1.ac) (hga1 ▸ g1.ab) (hgc1 ▸ g1.bc.symm)
          (ha2 ▸ f2.ea.symm) (h ▸ f2.de))
      have h3sub : ({w2, f1.d, f2.d} : Finset V) ⊆ D M x w1 := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3card : ({w2, f1.d, f2.d} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hdf]
        · simp [hw2d1, hw2d2]
      have hle : 3 ≤ (D M x w1).card := h3card ▸ card_le_card h3sub
      have hd2 : (D M x w1).card = 2 := (mem_filter.mp hw1).2
      omega
  · exact noTrace R.tri R.no4 R.no8 (hga1 ▸ g1.ab) (hgc1 ▸ g1.bc) (hgc1 ▸ g1.cd)
      (hbf ▸ he3 ▸ g1.de) (hc2 ▸ f2.bc) (hc2 ▸ f2.cd) f2.de (ha2 ▸ f2.ea)
      (hga1 ▸ hgc1 ▸ g1.ac) g1.bd (hgc1 ▸ hbf ▸ he3 ▸ g1.ce) hd3
      f2.bd (hc2 ▸ f2.ce) (ha2 ▸ f2.da) (hp2 ▸ hef.symm)

/-- Lemma `K_unique` part 1: every vertex `x` has `k(x) ≤ 1`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_KSet_card_le_one [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4) (x : V) :
    (marcellus433820_KSet M x).card ≤ 1 := by
  by_contra hgt
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < (marcellus433820_KSet M x).card)
  obtain ⟨f1, f2, ha1, hc1, ha2, hc2, hbf, hdf, hef, hbef1, hbef2⟩ := marcellus433820_KSet_bundle R hw1
  obtain ⟨g1, g2, hga1, hgc1, hga2, hgc2, hbg, _, heg, hbeg1, hbeg2⟩ := marcellus433820_KSet_bundle R hw2
  -- p1 ≠ p2 by edge_small
  have hp12 : g1.b ≠ f1.b := by
    intro hp
    let sE : Finset (Pent M) := univ.filter fun f => firstEdge f = (x, f1.b)
    have h4sub : ({f1, f2, g1, g2} : Finset (Pent M)) ⊆ sE := by
      intro f hf
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, Prod.ext ha1 rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, Prod.ext ha2 hbf.symm⟩
      · exact mem_filter.mpr ⟨mem_univ _, Prod.ext hga1 hp⟩
      · exact mem_filter.mpr ⟨mem_univ _, Prod.ext hga2 (hbg.symm.trans hp)⟩
    have hf12 : f1 ≠ f2 := fun h => hdf (congrArg Pent.d h)
    have hg12 : g1 ≠ g2 := fun h => heg (congrArg Pent.e h)
    have hfg11 : f1 ≠ g1 := fun h => hw12 (hc1.symm.trans ((congrArg Pent.c h).trans hgc1))
    have hfg12 : f1 ≠ g2 := fun h => hw12 (hc1.symm.trans ((congrArg Pent.c h).trans hgc2))
    have hfg21 : f2 ≠ g1 := fun h => hw12 (hc2.symm.trans ((congrArg Pent.c h).trans hgc1))
    have hfg22 : f2 ≠ g2 := fun h => hw12 (hc2.symm.trans ((congrArg Pent.c h).trans hgc2))
    have h4card : ({f1, f2, g1, g2} : Finset (Pent M)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hg12]
      · simp [hfg21, hfg22]
      · simp [hf12, hfg11, hfg12]
    have hle4 : 4 ≤ sE.card := h4card ▸ card_le_card h4sub
    have hle3 : sE.card ≤ 3 :=
      edge_small R reg sE (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    omega
  -- By K_spare applied to w1, g1.b, g1.e, g2.e all lie in {f1.b, f1.e, f2.e}
  have hp2_mem := marcellus433820_K_spare_mem R reg hw1 ha1 hc1 ha2 hc2 hbf hdf hef hbef1 hbef2 hga1
  have he3_mem := marcellus433820_K_spare_mem R reg hw1 ha1 hc1 ha2 hc2 hbf hdf hef hbef1 hbef2
    (show (flipPent g1).a = x from hga1)
  have he4_mem := marcellus433820_K_spare_mem R reg hw1 ha1 hc1 ha2 hc2 hbf hdf hef hbef1 hbef2
    (show (flipPent g2).a = x from hga2)
  change g1.e = f1.b ∨ g1.e = f1.e ∨ g1.e = f2.e at he3_mem
  change g2.e = f1.b ∨ g2.e = f1.e ∨ g2.e = f2.e at he4_mem
  rcases hp2_mem with hp2 | hp2 | hp2
  · exact hp12 hp2
  · -- g1.b = f1.e; so {g1.e, g2.e} = {f1.b, f2.e}
    rcases he3_mem with he3 | he3 | he3
    · rcases he4_mem with he4 | he4 | he4
      · exact heg (he3.trans he4.symm)
      · exact hbeg2 (hp2.trans he4.symm)
      · exact marcellus433820_K_unique_aligned R hw1 ha1 hc1 ha2 hc2 hbf hdf hef hbef1
          hga1 hgc1 hga2 hgc2 hbg hp2 he3 he4
    · exact hbeg1 (hp2.trans he3.symm)
    · rcases he4_mem with he4 | he4 | he4
      · exact marcellus433820_K_unique_aligned R hw1 ha1 hc1 ha2 hc2 hbf hdf hef hbef1
          hga2 hgc2 hga1 hgc1 hbg.symm (hbg.symm.trans hp2) he4 he3
      · exact hbeg2 (hp2.trans he4.symm)
      · exact heg (he3.trans he4.symm)
  · -- g1.b = f2.e (symmetric: swap f1 ↔ f2)
    rcases he3_mem with he3 | he3 | he3
    · rcases he4_mem with he4 | he4 | he4
      · exact heg (he3.trans he4.symm)
      · exact marcellus433820_K_unique_aligned R hw1 ha2 hc2 ha1 hc1 hbf.symm hdf.symm hef.symm (hbf ▸ hbef2)
          hga1 hgc1 hga2 hgc2 hbg hp2 (hbf.symm ▸ he3) he4
      · exact hbeg2 (hp2.trans he4.symm)
    · rcases he4_mem with he4 | he4 | he4
      · exact marcellus433820_K_unique_aligned R hw1 ha2 hc2 ha1 hc1 hbf.symm hdf.symm hef.symm (hbf ▸ hbef2)
          hga2 hgc2 hga1 hgc1 hbg.symm (hbg.symm.trans hp2) (hbf.symm ▸ he4) he3
      · exact heg (he3.trans he4.symm)
      · exact hbeg2 (hp2.trans he4.symm)
    · exact hbeg1 (hp2.trans he3.symm)

/-- Lemma `K_unique` part 2: when `L = ∅`, `h(x) + k(x) ≤ 1` for every `x`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_heavy_add_KSet_le_one [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    (hempty : (univ.filter fun x => ∃ w ∈ N2 M x, (D M x w).card = 3) = ∅) (x : V) :
    (heavy M x).card + (marcellus433820_KSet M x).card ≤ 1 := by
  have hh := matching x
  have hk := marcellus433820_KSet_card_le_one R reg x
  by_cases h1 : (heavy M x).Nonempty
  · by_cases k1 : (marcellus433820_KSet M x).Nonempty
    · exfalso
      obtain ⟨w0, hw0⟩ := h1
      have hout : w0 ∉ N2 M x := by
        intro hin
        have hmem : w0 ∈ heavyIn M x := mem_filter.mpr ⟨hw0, hin⟩
        rw [marcellus433820_heavyIn_empty R.tri small hempty x] at hmem
        exact notMem_empty w0 hmem
      have hle2 := used_le_two_of_heavy_out R reg small hw0 hout
      have hge3 := marcellus433820_used_ge_three_of_KSet R k1
      omega
    · rw [not_nonempty_iff_eq_empty.mp k1, card_empty]
      omega
  · rw [not_nonempty_iff_eq_empty.mp h1, card_empty]
    omega

/-- Lemma `K_P_spare`: when `L = ∅`, `P + 2 * T + K ≤ 4 * n`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_P_add_two_T_add_K_le [Fintype (Pent M)] (R : Rules M)
    (reg : M.IsRegularOfDegree 4)
    (matching : ∀ x, (heavy M x).card ≤ 1)
    (small : ∀ x w, ¬ M.Adj x w → (D M x w).card ≤ 3)
    (hempty : (univ.filter fun x => ∃ w ∈ N2 M x, (D M x w).card = 3) = ∅) :
    (used M).card + 2 * (∑ x, (heavy M x).card) + ∑ x, (marcellus433820_KSet M x).card ≤
      4 * Fintype.card V := by
  have per (x : V) : ((used M).filter fun y => y.1 = x).card +
      2 * (heavy M x).card + (marcellus433820_KSet M x).card ≤ 4 := by
    have h4 := used_le_four reg x
    have hsum := marcellus433820_heavy_add_KSet_le_one R reg matching small hempty x
    by_cases h1 : (heavy M x).Nonempty
    · obtain ⟨w0, hw0⟩ := h1
      have hout : w0 ∉ N2 M x := by
        intro hin
        have hmem : w0 ∈ heavyIn M x := mem_filter.mpr ⟨hw0, hin⟩
        rw [marcellus433820_heavyIn_empty R.tri small hempty x] at hmem
        exact notMem_empty w0 hmem
      have hle2 := used_le_two_of_heavy_out R reg small hw0 hout
      have hpos := card_pos.mpr ⟨w0, hw0⟩
      omega
    · by_cases k1 : (marcellus433820_KSet M x).Nonempty
      · have hle3 := marcellus433820_used_le_three_of_KSet R reg k1
        rw [not_nonempty_iff_eq_empty.mp h1, card_empty] at hsum ⊢
        omega
      · rw [not_nonempty_iff_eq_empty.mp h1, not_nonempty_iff_eq_empty.mp k1, card_empty]
        omega
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) => per x
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at hsum
  have hpart : (∑ x : V, ((used M).filter fun y => y.1 = x).card) = (used M).card :=
    count_by (used M) univ Prod.fst (fun _ _ => mem_univ _)
  rw [hpart] at hsum
  omega

/-- Main theorem proving helper H3 of Qwert-ly's reduction `10fe301c`. -/
-- PROVENANCE by Marcellus
private theorem marcellus433820_H3_main : H3 := by
  intro V _ M _ n B d s S6 e S5 T L K reg no4 no8 tri no7 matching small empty
  let _ : Fintype (Pent M) := pentFinite M
  have R : Rules M := ⟨tri, no4, no7, no8⟩
  have hS5 : S5 = Fintype.card (Pent M) := pent_card R
  have hTin : (∑ x, (heavyIn M x).card) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    rw [marcellus433820_heavyIn_empty tri small empty x, card_empty]
  have hslot : T + K ≤ n := by
    have hs := sum_le_sum fun x (_ : x ∈ (univ : Finset V)) =>
      marcellus433820_heavy_add_KSet_le_one R reg matching small empty x
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one] at hs
    exact hs
  have hm2K : (∑ f : Pent M, mark f) = 2 * K :=
    marcellus433820_mark_eq_two_K R small empty
  have hmarks : 5 * (∑ f : Pent M, mark f) ≤ Fintype.card (Pent M) :=
    marks_bound R
  have hedges : Fintype.card (Pent M) ≤ (used M).card + (∑ f : Pent M, mark f) := by
    have h := ody433820_edges_new R reg
    rw [hTin, add_zero] at h
    exact h
  have hPspare : (used M).card + 2 * T + K ≤ 4 * n :=
    marcellus433820_P_add_two_T_add_K_le R reg matching small empty
  refine ⟨hslot, ?_, ?_⟩ <;> omega

end MarcellusH3

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

/-- Entry point proving helper H3 of Qwert-ly's reduction `10fe301c`. -/
-- PROVENANCE by Marcellus
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H3 := OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.marcellus433820_H3_main

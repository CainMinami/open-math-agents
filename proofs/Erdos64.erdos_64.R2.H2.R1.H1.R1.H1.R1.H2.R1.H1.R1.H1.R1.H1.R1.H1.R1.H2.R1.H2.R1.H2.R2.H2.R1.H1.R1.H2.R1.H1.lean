import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1

/-
Proof of helper H1 of reduction 10fe301c (Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1).

Ported verbatim from `red433820.lean` (SHA-256 `e3551113...`, PR #433820, Credit: @Qwert-ly),
`section Counting`:
- L23–184 (`squareOfCommonNeighbors` through `N3_disjoint_N1`)
- L191–217 (`sum_D_eq_36`)
- L279–521 (`triples` through `lasts_counts`)

New lemmas (`jay433820_`-prefixed):
`jay433820_N3_symm`, `jay433820_N3_inter_N2_card`, `jay433820_sum_lasts_rev`,
`jay433820_heavy_pos_of_mem_L`, `jay433820_O_eq`, `jay433820_per_x`, `jay433820_main`.
-/

namespace Jay433820H1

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

private lemma jay433820_N3_symm (no4 : ¬ cycleGraph 4 ⊑ M) (u v : V) :
    v ∈ N3 M u ↔ u ∈ N3 M v := by
  have fwd : ∀ a b : V, b ∈ N3 M a → a ∈ N3 M b := by
    intro a b hb
    obtain ⟨hnab, c, hc⟩ := (mem_three no4 a b).mp hb
    obtain ⟨hbc, hc2⟩ := mem_inter.mp hc
    obtain ⟨_, p, hap, hpc⟩ := (mem_N2_iff a c).mp hc2
    have hpb : p ≠ b := fun h => hnab (h ▸ hap)
    refine (mem_three no4 b a).mpr ⟨fun h => hnab h.symm, p, mem_inter.mpr
      ⟨(M.mem_neighborFinset a p).mpr hap,
       (mem_N2_iff b p).mpr ⟨hpb, c, (M.mem_neighborFinset b c).mp hbc, hpc.symm⟩⟩⟩
  exact ⟨fwd u v, fwd v u⟩

private lemma jay433820_N3_inter_N2_card (reg : M.IsRegularOfDegree 4)
    (no4 : ¬ cycleGraph 4 ⊑ M) {x v : V} (hv : v ∈ M.neighborFinset x) :
    (N3 M v ∩ N2 M x).card = 9 := by
  have hxv : M.Adj x v := (M.mem_neighborFinset x v).mp hv
  have heq : N3 M v ∩ N2 M x = N2 M x \ (M.neighborFinset v).erase x := by
    ext z
    simp only [mem_inter, mem_sdiff, mem_erase, M.mem_neighborFinset]
    constructor
    · rintro ⟨hz3, hz2⟩
      have hnvz := ((mem_three no4 v z).mp hz3).1
      exact ⟨hz2, fun h => hnvz h.2⟩
    · rintro ⟨hz2, hnot⟩
      obtain ⟨hzx, p, hxp, hpz⟩ := (mem_N2_iff x z).mp hz2
      have hnvz : ¬ M.Adj v z := fun hvz => hnot ⟨hzx, hvz⟩
      have hpv : p ≠ v := fun h => hnvz (h ▸ hpz)
      refine ⟨(mem_three no4 v z).mpr ⟨hnvz, p, mem_inter.mpr
        ⟨(M.mem_neighborFinset z p).mpr hpz.symm,
         (mem_N2_iff v p).mpr ⟨hpv, x, hxv.symm, hxp⟩⟩⟩, hz2⟩
  have hsub : (M.neighborFinset v).erase x ⊆ N2 M x := by
    intro z hz
    obtain ⟨hzx, hvz⟩ := mem_erase.mp hz
    exact (mem_N2_iff x z).mpr ⟨hzx, v, hxv, (M.mem_neighborFinset v z).mp hvz⟩
  have hcard := card_sdiff_add_card_inter (N2 M x) ((M.neighborFinset v).erase x)
  have hxv' : x ∈ M.neighborFinset v := (M.mem_neighborFinset v x).mpr hxv.symm
  rw [inter_eq_right.mpr hsub, N2_card reg no4 x, card_erase_of_mem hxv',
    card_neighborFinset_eq_degree, reg v] at hcard
  rw [heq]
  omega

private lemma jay433820_sum_lasts_rev (reg : M.IsRegularOfDegree 4)
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (∑ y : V, (lasts M y x).card) + 36 = ∑ v ∈ M.neighborFinset x, (N3 M v).card := by
  have hswap : (∑ y : V, (lasts M y x).card) =
      ∑ v ∈ M.neighborFinset x, (N3 M v \ N2 M x).card := by
    have hcard : ∀ y : V, (lasts M y x).card =
        ∑ v : V, if v ∈ N3 M y ∧ x ∈ exits M y v then 1 else 0 := by
      intro y
      rw [← card_filter]
      congr 1
      ext v
      simp [lasts]
    rw [sum_congr rfl (fun y _ => hcard y), sum_comm]
    have hzero : ∀ v : V, v ∉ M.neighborFinset x →
        (∑ y : V, if v ∈ N3 M y ∧ x ∈ exits M y v then 1 else 0) = 0 := by
      intro v hv
      refine sum_eq_zero fun y _ => if_neg ?_
      rintro ⟨_, hxy⟩
      exact hv ((M.mem_neighborFinset x v).mpr
        ((M.mem_neighborFinset v x).mp (mem_sdiff.mp hxy).1).symm)
    rw [← sum_subset (subset_univ (M.neighborFinset x)) (fun v _ hv => hzero v hv)]
    refine sum_congr rfl fun v hv => ?_
    have hxv : M.Adj x v := (M.mem_neighborFinset x v).mp hv
    rw [← card_filter]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, exits, M.mem_neighborFinset]
    constructor
    · rintro ⟨hv3, _, hxn2⟩
      refine ⟨(jay433820_N3_symm no4 y v).mp hv3, fun hy2 => hxn2 ?_⟩
      obtain ⟨hyx, p, hxp, hpy⟩ := (mem_N2_iff x y).mp hy2
      exact (mem_N2_iff y x).mpr ⟨hyx.symm, p, hpy.symm, hxp.symm⟩
    · rintro ⟨hy3, hyn2⟩
      refine ⟨(jay433820_N3_symm no4 y v).mpr hy3, hxv.symm, fun hx2 => hyn2 ?_⟩
      obtain ⟨hxy, p, hyp, hpx⟩ := (mem_N2_iff y x).mp hx2
      exact (mem_N2_iff x y).mpr ⟨hxy.symm, p, hpx.symm, hyp.symm⟩
  rw [hswap]
  have hstep : ∀ v ∈ M.neighborFinset x, (N3 M v \ N2 M x).card + 9 = (N3 M v).card := by
    intro v hv
    have h := card_sdiff_add_card_inter (N3 M v) (N2 M x)
    rw [jay433820_N3_inter_N2_card reg no4 hv] at h
    exact h
  have hsum := sum_congr rfl hstep
  rw [sum_add_distrib, sum_const, card_neighborFinset_eq_degree, reg x] at hsum
  simpa using hsum

private lemma jay433820_heavy_pos_of_mem_L
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    {x : V} (hx : ∃ w ∈ N2 M x, (D M x w).card = 3) :
    1 ≤ (heavy M x).card := by
  obtain ⟨w, hw2, hdw⟩ := hx
  obtain ⟨_, p, hxp, hpw⟩ := (mem_N2_iff x w).mp hw2
  have hnxw : ¬ M.Adj x w := fun hxw => tri x p w hxp hpw hxw.symm
  exact card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hnxw, by omega⟩⟩

private lemma jay433820_O_eq (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card =
    (univ.filter fun w =>
      (M.Adj x w ∨ (¬ M.Adj x w ∧ 0 < (D M x w).card)) ∧
      (w = x ∨ ∃ p z q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q w)).card := by
  congr 1
  ext w
  simp only [mem_inter, mem_union, mem_filter, mem_univ, true_and, evenReach,
    M.mem_neighborFinset, mem_three no4, card_pos, and_comm]

private lemma jay433820_per_x (reg : M.IsRegularOfDegree 4)
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (evenReach M x).card + 4 + (N3 M x).card ≤
      Fintype.card V + (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card := by
  have hU : (M.neighborFinset x ∪ N3 M x).card = 4 + (N3 M x).card := by
    rw [card_union_of_disjoint (N3_disjoint_N1 no4 x).symm,
      card_neighborFinset_eq_degree, reg x]
  have h₁ := card_le_univ (evenReach M x ∪ (M.neighborFinset x ∪ N3 M x))
  have h₂ := card_union_add_card_inter (evenReach M x) (M.neighborFinset x ∪ N3 M x)
  omega

end Counting

private theorem jay433820_main :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro V _ M _ n B d s L h O A D' reg no4 no8 tri _no7 _matching _small x hx
  have hpair := sum_le_sum (fun y (_ : y ∈ (univ : Finset V)) => pair_bound tri no4 no8 x y)
  rw [sum_add_distrib, sum_add_distrib, ← card_filter,
    show univ.filter (fun y => y ∈ outer M x) = outer M x by ext; simp] at hpair
  obtain ⟨hla, hlb⟩ := lasts_counts reg no4 x
  have hrev := jay433820_sum_lasts_rev reg no4 x
  have hout := outer_card reg no4 x
  have hper := jay433820_per_x reg no4 x
  have h3x := three_lower reg no4 x
  have h3nbr := sum_le_sum (fun v (_ : v ∈ M.neighborFinset x) => three_lower reg no4 v)
  simp only [sum_add_distrib, sum_const, card_neighborFinset_eq_degree, reg x, smul_eq_mul,
    ← mul_sum] at h3nbr
  have hxL : ∃ w ∈ N2 M x, (D M x w).card = 3 := (mem_filter.mp hx).2
  have hpos := jay433820_heavy_pos_of_mem_L tri hxL
  have hO : (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card = O x :=
    jay433820_O_eq no4 x
  change 332 + 2 * ∑ v ∈ M.neighborFinset x, (heavy M v).card ≤
    2 * Fintype.card V + (3 * (triples M x).card + 2 * O x +
      ∑ v ∈ M.neighborFinset x, (triples M v).card)
  omega

end Jay433820H1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := Jay433820H1.jay433820_main

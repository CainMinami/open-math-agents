import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
Full closure of Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
(Tier C 16 disjoint-C5 child: 4-regular, 92 <= |V| <= 100, no C3/C4/C7/C8, |E2(x)| <= 2 for all x).

Inspired by Odysseus's global C6/N3-overlap balancing framework (818ecbed...3d19, 2026-12-31):
combining sum_evenReach_lower, N3_card_lower, and sum_O13_le_6_sum_E2 without discarding c6Ord(x)
yields 2 * |V|^2 + 12 * sum_x |E2(x)| >= 298 * |V| - 5 * sum_x c6Ord(x).
In the disjoint-C5 regime (|E2(y)| <= 2 for all y), any edge (z1, z2) in E2(x) excludes both z1
and z2 from every w in N3(x) with |D(x, w)| >= 2 (a second D-parent in branch par(z2) would give
|E2(par(z2))| >= 4, and one in a third branch would give a C7). Removing {z1, z2} drops the
C8-free star-decomposition bound from c6Ord(x) <= 18 to c6Ord(x) <= 14 whenever |E2(x)| = 2,
i.e. c6Ord(x) <= 18 - 2 * |E2(x)| for all x. Summing gives |V|^2 + sum_x |E2(x)| >= 104 * |V|,
hence |V| >= 102 > 100.
-/

open SimpleGraph Finset
open scoped Classical

section H3Proof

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

private lemma tripleUnique (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x y w : V} {S T : Finset V} (hs : 3 ≤ S.card) (ht : 3 ≤ T.card)
    (s : ∀ p ∈ S, M.Adj x p ∧ p ≠ y ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z y)
    (t : ∀ p ∈ T, M.Adj x p ∧ p ≠ w ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z w) : y = w := by
  by_contra yw
  have union : (S ∪ T).card ≤ 4 := by
    rw [← reg x, ← card_neighborFinset_eq_degree]
    apply card_le_card
    intro p hp
    apply (M.mem_neighborFinset _ _).mpr
    exact (mem_union.mp hp).elim (fun a => (s _ a).1) (fun a => (t _ a).1)
  have inter : 1 < (S ∩ T).card := by
    have := card_union_add_card_inter S T
    omega
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp inter
  obtain ⟨sp, tp⟩ := mem_inter.mp hp
  obtain ⟨sq, tq⟩ := mem_inter.mp hq
  have diff {i j a : V} (si : i ∈ S) (tj : j ∈ T) (ij : i ≠ j)
      (ax : a ≠ x) (ia : M.Adj i a) (ay : M.Adj a y) (aw : M.Adj a w) : False := by
    have enough : 1 < (S.erase i).card := by rw [card_erase_of_mem si]; omega
    obtain ⟨k, hk, kj⟩ := exists_mem_ne enough j
    obtain ⟨ki, sk⟩ := mem_erase.mp hk
    obtain ⟨xk, ky, b, bx, kb, by'⟩ := s k sk
    obtain ⟨xj, jw, c, cx, jc, cw⟩ := t j tj
    exact noTrace tri no4 no8 xk kb by' ay.symm aw cw.symm jc.symm xj.symm
      bx.symm ky (apart no4 xk (s _ si).1 kb ia ki bx) yw
      (apart no4 (s _ si).1 xj ia jc ij ax) jw.symm cx kj.symm
  obtain ⟨xp, py, a, ax, pa, ay⟩ := s p sp
  obtain ⟨_, pw, b, bx, pb, bw⟩ := t p tp
  obtain ⟨xq, qy, c, cx, qc, cy⟩ := s q sq
  obtain ⟨_, qw, d, dx, qd, dw⟩ := t q tq
  have ab : a ≠ b := fun e => diff sp tq pq ax pa ay (e.symm ▸ bw)
  have cd : c ≠ d := fun e => diff sq tp pq.symm cx qc cy (e.symm ▸ dw)
  exact noTrace tri no4 no8 ay.symm pa.symm pb bw dw.symm qd.symm qc cy
    py.symm ab pw (apart no4 xp xq pb qd pq bx) qw.symm cd.symm qy
    (apart no4 xq xp qc pa pq.symm cx)

private lemma branches (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    (v : V) (I : Finset V) (sub : I ⊆ M.neighborFinset v) :
    ∃ T : Finset V, T.card = I.card * 3 ∧
      ∀ z ∈ T, z ≠ v ∧ ∃ y ∈ I, M.Adj y z := by
  let next (y : V) := (M.neighborFinset y).erase v
  have d : (I : Set V).PairwiseDisjoint next := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hxz hyz => ?_
    obtain ⟨hzv, hxz⟩ := mem_erase.mp hxz
    have hyz := (mem_erase.mp hyz).2
    exact apart no4 ((M.mem_neighborFinset v x).mp (sub hx))
      ((M.mem_neighborFinset v y).mp (sub hy))
      ((M.mem_neighborFinset x z).mp hxz) ((M.mem_neighborFinset y z).mp hyz) hxy hzv rfl
  have size : ∀ y ∈ I, (next y).card = 3 := by
    intro y hy
    have hv := (M.mem_neighborFinset y v).mpr ((M.mem_neighborFinset v y).mp (sub hy)).symm
    rw [show next y = _ from rfl, card_erase_of_mem hv, card_neighborFinset_eq_degree, reg y]
  refine ⟨I.biUnion next, ?_, ?_⟩
  · rw [card_biUnion d, sum_const_nat size]
  · intro z hz
    obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hz
    obtain ⟨hne, hyz⟩ := mem_erase.mp hyz
    exact ⟨hne, y, hy, (M.mem_neighborFinset y z).mp hyz⟩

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

private lemma N3_card_lower (reg : M.IsRegularOfDegree 4)
    (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    72 ≤ 2 * (N3 M x).card + c6Ord M x := by
  have hsum := sum_D_eq_36 reg no4 x
  have hpt : ∀ w ∈ N3 M x, 2 * (D M x w).card ≤ 2 + (D M x w).card * ((D M x w).card - 1) := by
    intro w _
    rcases Nat.eq_zero_or_pos (D M x w).card with h0 | hpos
    · rw [h0]; omega
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
      · omega
      · have h2' : 2 ≤ (D M x w).card := h2
        have hmul : 2 * ((D M x w).card - 1) ≤ (D M x w).card * ((D M x w).card - 1) :=
          Nat.mul_le_mul_right _ h2'
        omega
  have htot := sum_le_sum hpt
  rw [← mul_sum, hsum, sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl)] at htot
  rw [c6Ord]
  omega

/-- Key local theorem: c6Ord M x ≤ 18 (i.e., at most 9 six-cycles through x) in any
4-regular triangle-free C4-free C8-free graph. -/
private lemma c6Ord_le_18 (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x : V) :
    c6Ord M x ≤ 18 := by
  let _ : Nonempty V := ⟨x⟩
  -- Unique parent function par : V → V on N2 M x
  have hex : ∀ z : V, z ∈ N2 M x → ∃ p, M.Adj x p ∧ M.Adj p z := fun z hz =>
    ((mem_N2_iff x z).mp hz).2
  choose! par hpar using hex
  have par_eq : ∀ {z p}, z ∈ N2 M x → M.Adj x p → M.Adj p z → par z = p := by
    intro z p hz xp pz
    have zx := ((mem_N2_iff x z).mp hz).1
    exact uniqueCommon no4 zx.symm (hpar z hz).1 (hpar z hz).2.symm xp pz.symm
  have par_ne_w : ∀ {w}, w ∈ N3 M x → ∀ {a}, a ∈ D M x w → par a ≠ w := by
    intro w hw a ha hEq
    have ha2 := (mem_inter.mp ha).2
    have hxp : M.Adj x w := hEq ▸ (hpar a ha2).1
    exact (disjoint_left.mp (N3_disjoint_N1 no4 x) hw) ((M.mem_neighborFinset _ _).mpr hxp)
  have par_inj : ∀ {w}, w ∈ N3 M x → ∀ {a b}, a ∈ D M x w → b ∈ D M x w → a ≠ b → par a ≠ par b := by
    intro w hw a b ha hb hab hpeq
    have wa := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
    have wb := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
    have pa := (hpar a (mem_inter.mp ha).2).2
    have pb : M.Adj (par a) b := hpeq ▸ (hpar b (mem_inter.mp hb).2).2
    exact no4 (shortSquare pa wa.symm wb pb.symm (par_ne_w hw ha) hab)
  -- Lemma 1 (Type-2 C8): shared vertex b ∈ D w1 ∩ D w2 forces par a = par c
  have type2 : ∀ {w₁ w₂}, w₁ ∈ N3 M x → w₂ ∈ N3 M x → w₁ ≠ w₂ →
      ∀ {a b c}, a ∈ D M x w₁ → b ∈ D M x w₁ → b ∈ D M x w₂ → c ∈ D M x w₂ →
        a ≠ b → c ≠ b → par a = par c := by
    intro w₁ w₂ hw₁ hw₂ hwne a b c ha₁ hb₁ hb₂ hc₂ hab hcb
    by_contra hpac
    have ha2 := (mem_inter.mp ha₁).2
    have hc2 := (mem_inter.mp hc₂).2
    have wa₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha₁).1
    have wb₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₁).1
    have wb₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₂).1
    have wc₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hc₂).1
    exact noTrace tri no4 no8
      (hpar a ha2).1 (hpar a ha2).2 wa₁.symm wb₁ wb₂.symm wc₂ (hpar c hc2).2.symm (hpar c hc2).1.symm
      ((mem_N2_iff x a).mp ha2).1.symm (par_ne_w hw₁ ha₁) hab hwne hcb.symm
      (par_ne_w hw₂ hc₂).symm ((mem_N2_iff x c).mp hc2).1 (Ne.symm hpac)
  -- Lemma 2 (Type-1 C8): w1 ≠ w2 connecting same pair of branches must share an endpoint
  have type1 : ∀ {w₁ w₂}, w₁ ∈ N3 M x → w₂ ∈ N3 M x → w₁ ≠ w₂ →
      ∀ {a₁ b₁ a₂ b₂}, a₁ ∈ D M x w₁ → b₁ ∈ D M x w₁ → a₂ ∈ D M x w₂ → b₂ ∈ D M x w₂ →
        a₁ ≠ b₁ → par a₁ = par a₂ → par b₁ = par b₂ → a₁ = a₂ ∨ b₁ = b₂ := by
    intro w₁ w₂ hw₁ hw₂ hwne a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hab₁ hpa hpb
    by_contra! hne
    obtain ⟨ha_ne, hb_ne⟩ := hne
    have wa₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha₁).1
    have wb₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₁).1
    have wa₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha₂).1
    have wb₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₂).1
    have pa₁ := (hpar a₁ (mem_inter.mp ha₁).2).2
    have pb₁ := (hpar b₁ (mem_inter.mp hb₁).2).2
    have pa₂ : M.Adj (par a₁) a₂ := hpa ▸ (hpar a₂ (mem_inter.mp ha₂).2).2
    have pb₂ : M.Adj (par b₁) b₂ := hpb ▸ (hpar b₂ (mem_inter.mp hb₂).2).2
    have ha₂b₂ : a₂ ≠ b₂ := fun h => par_inj hw₁ ha₁ hb₁ hab₁ (hpa.trans ((congrArg par h).trans hpb.symm))
    exact noTrace tri no4 no8
      pa₁ wa₁.symm wb₁ pb₁.symm pb₂ wb₂.symm wa₂ pa₂.symm
      (par_ne_w hw₁ ha₁) hab₁ (par_ne_w hw₁ hb₁).symm hb_ne
      (hpb ▸ par_ne_w hw₂ hb₂) ha₂b₂.symm (hpa ▸ par_ne_w hw₂ ha₂).symm ha_ne.symm
  -- Lemma 3: If d(w₀) ≥ 3 then D(w₀) is disjoint from D(w₁) for any w₁ ∈ W  {w₀}
  have disj_of_ge3 : ∀ {w₀ w₁}, w₀ ∈ N3 M x → w₁ ∈ N3 M x → w₀ ≠ w₁ →
      3 ≤ (D M x w₀).card → 2 ≤ (D M x w₁).card → Disjoint (D M x w₀) (D M x w₁) := by
    intro w₀ w₁ hw₀ hw₁ hne h3 h2
    refine disjoint_left.mpr fun b hb₀ hb₁ => ?_
    have hpos1 : 0 < ((D M x w₁).erase b).card := by rw [card_erase_of_mem hb₁]; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos1
    obtain ⟨hcb, hc₁⟩ := mem_erase.mp hc
    have h2' : 1 < ((D M x w₀).erase b).card := by rw [card_erase_of_mem hb₀]; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := one_lt_card.mp h2'
    obtain ⟨ha₁b, ha₁₀⟩ := mem_erase.mp ha₁
    obtain ⟨ha₂b, ha₂₀⟩ := mem_erase.mp ha₂
    have h1 := type2 hw₀ hw₁ hne ha₁₀ hb₀ hb₁ hc₁ ha₁b hcb
    have h2 := type2 hw₀ hw₁ hne ha₂₀ hb₀ hb₁ hc₁ ha₂b hcb
    exact par_inj hw₀ ha₁₀ ha₂₀ ha12 (h1.trans h2.symm)
  -- At most one vertex in N3 M x has d ≥ 3 (via tripleUnique)
  let W := (N3 M x).filter fun w => 2 ≤ (D M x w).card
  let W3 := (N3 M x).filter fun w => 3 ≤ (D M x w).card
  have hW3 : W3.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro w₁ hw₁ w₂ hw₂
    have getP (w : V) (hw : w ∈ W3) :
        ∃ P : Finset V, 3 ≤ P.card ∧
          ∀ p ∈ P, M.Adj x p ∧ p ≠ w ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z w := by
      have hw3 := (mem_filter.mp hw).1
      have h3 := (mem_filter.mp hw).2
      have hinj : Set.InjOn par (D M x w) := fun a ha b hb heq => by
        by_contra hne; exact par_inj hw3 ha hb hne heq
      refine ⟨(D M x w).image par, by rwa [card_image_of_injOn hinj], ?_⟩
      intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      have hz2 := (mem_inter.mp hz).2
      have zw := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).symm
      exact ⟨(hpar z hz2).1, par_ne_w hw3 hz, z, ((mem_N2_iff x z).mp hz2).1, (hpar z hz2).2, zw⟩
    obtain ⟨P₁, hP₁, s₁⟩ := getP w₁ hw₁
    obtain ⟨P₂, hP₂, s₂⟩ := getP w₂ hw₂
    exact tripleUnique reg tri no4 no8 hP₁ hP₂ s₁ s₂
  have hc6_W : c6Ord M x = ∑ w ∈ W, (D M x w).card * ((D M x w).card - 1) := by
    rw [c6Ord, ← sum_filter_add_sum_filter_not (N3 M x) (fun w => 2 ≤ (D M x w).card)]
    have hzero : ∑ w ∈ (N3 M x).filter (fun w => ¬ 2 ≤ (D M x w).card),
        (D M x w).card * ((D M x w).card - 1) = 0 := by
      apply sum_eq_zero; intro w hw
      have hlt : (D M x w).card < 2 := Nat.lt_of_not_le (mem_filter.mp hw).2
      have : (D M x w).card = 0 ∨ (D M x w).card = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hzero, add_zero]
  have d_le_4 : ∀ w ∈ N3 M x, (D M x w).card ≤ 4 := fun w _ =>
    (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg w])
  -- Split on whether W3 is nonempty
  by_cases hW3ne : W3.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hW3ne
    have hw₀_N3 : w₀ ∈ N3 M x := (mem_filter.mp hw₀).1
    have hw₀_3 : 3 ≤ (D M x w₀).card := (mem_filter.mp hw₀).2
    have hw₀_4 : (D M x w₀).card ≤ 4 := d_le_4 w₀ hw₀_N3
    have hw₀_W : w₀ ∈ W := mem_filter.mpr ⟨hw₀_N3, by omega⟩
    have hW_other : ∀ w ∈ W.erase w₀, (D M x w).card = 2 := by
      intro w hw
      obtain ⟨hwne, hwW⟩ := mem_erase.mp hw
      have hwN3 := (mem_filter.mp hwW).1
      have hw2 := (mem_filter.mp hwW).2
      have hnot3 : ¬ 3 ≤ (D M x w).card := fun h3 => by
        have : w = w₀ := card_le_one.mp hW3 w (mem_filter.mpr ⟨hwN3, h3⟩) w₀ hw₀
        exact hwne this
      omega
    have hP0_sub : (D M x w₀).image par ⊆ M.neighborFinset x := by
      intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      exact (M.mem_neighborFinset _ _).mpr (hpar z (mem_inter.mp hz).2).1
    have hP0_card : ((D M x w₀).image par).card = (D M x w₀).card :=
      card_image_of_injOn fun a ha b hb heq => by
        by_contra hne; exact par_inj hw₀_N3 ha hb hne heq
    -- Case 1: d(w₀) = 4
    by_cases h4 : (D M x w₀).card = 4
    · have hP0_eq : (D M x w₀).image par = M.neighborFinset x :=
        eq_of_subset_of_card_le hP0_sub (by rw [hP0_card, h4, card_neighborFinset_eq_degree, reg x])
      have hW_empty : W.erase w₀ = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun w₁ hw₁ => ?_
        obtain ⟨hne, hw₁W⟩ := mem_erase.mp hw₁
        have hw₁N3 := (mem_filter.mp hw₁W).1
        have hw₁2 := (mem_filter.mp hw₁W).2
        obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := one_lt_card.mp (by omega : 1 < (D M x w₁).card)
        have hpa₂ : par a₂ ∈ (D M x w₀).image par := by
          rw [hP0_eq]; exact (M.mem_neighborFinset _ _).mpr (hpar a₂ (mem_inter.mp ha₂).2).1
        have hpb₂ : par b₂ ∈ (D M x w₀).image par := by
          rw [hP0_eq]; exact (M.mem_neighborFinset _ _).mpr (hpar b₂ (mem_inter.mp hb₂).2).1
        obtain ⟨a₁, ha₁, hpa⟩ := mem_image.mp hpa₂
        obtain ⟨b₁, hb₁, hpb⟩ := mem_image.mp hpb₂
        have hab₁ : a₁ ≠ b₁ := fun h => par_inj hw₁N3 ha₂ hb₂ hab₂ (hpa.symm.trans ((congrArg par h).trans hpb))
        have hd := disj_of_ge3 hw₀_N3 hw₁N3 hne.symm hw₀_3 hw₁2
        rcases type1 hw₀_N3 hw₁N3 hne.symm ha₁ hb₁ ha₂ hb₂ hab₁ hpa hpb with rfl | rfl
        · exact disjoint_left.mp hd ha₁ ha₂
        · exact disjoint_left.mp hd hb₁ hb₂
      rw [hc6_W, ← insert_erase hw₀_W, hW_empty, sum_insert (notMem_empty _), sum_empty, add_zero, h4]; decide
    -- Case 2: d(w₀) = 3
    · have h3 : (D M x w₀).card = 3 := by omega
      have hdiff_card : (M.neighborFinset x \ (D M x w₀).image par).card = 1 := by
        rw [card_sdiff, inter_eq_left.mpr hP0_sub, card_neighborFinset_eq_degree, reg x, hP0_card, h3]
      obtain ⟨p₀, hp₀_eq⟩ := card_eq_one.mp hdiff_card
      have hp₀_mem : p₀ ∈ M.neighborFinset x \ (D M x w₀).image par := by rw [hp₀_eq]; simp
      have hp₀_N1 : p₀ ∈ M.neighborFinset x := (mem_sdiff.mp hp₀_mem).1
      have hp₀_not : p₀ ∉ (D M x w₀).image par := (mem_sdiff.mp hp₀_mem).2
      let Sp0 := (M.neighborFinset p₀).erase x
      have hSp0_card : Sp0.card = 3 := by
        rw [show Sp0 = _ from rfl, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr
          ((M.mem_neighborFinset _ _).mp hp₀_N1).symm), card_neighborFinset_eq_degree, reg p₀]
      -- Every w₁ ∈ W.erase w₀ must have a vertex in Sp0
      have hits_Sp0 : ∀ w₁ ∈ W.erase w₀, ∃ u ∈ Sp0, u ∈ D M x w₁ := by
        intro w₁ hw₁
        obtain ⟨hne, hw₁W⟩ := mem_erase.mp hw₁
        have hw₁N3 := (mem_filter.mp hw₁W).1
        have hw₁2 := (mem_filter.mp hw₁W).2
        obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := one_lt_card.mp (by omega : 1 < (D M x w₁).card)
        by_contra hnone
        push Not at hnone
        have not_p0 : ∀ z ∈ D M x w₁, par z ≠ p₀ := by
          intro z hz hzp
          have hz2 := (mem_inter.mp hz).2
          have hu : z ∈ Sp0 := mem_erase.mpr ⟨((mem_N2_iff x z).mp hz2).1,
            (M.mem_neighborFinset _ _).mpr (hzp ▸ (hpar z hz2).2)⟩
          exact hnone z hu hz
        have in_P0 : ∀ z ∈ D M x w₁, par z ∈ (D M x w₀).image par := by
          intro z hz
          have hzN1 : par z ∈ M.neighborFinset x :=
            (M.mem_neighborFinset _ _).mpr (hpar z (mem_inter.mp hz).2).1
          by_contra hnot
          have hmem : par z ∈ M.neighborFinset x \ (D M x w₀).image par :=
            mem_sdiff.mpr ⟨hzN1, hnot⟩
          rw [hp₀_eq, mem_singleton] at hmem
          exact not_p0 z hz hmem
        obtain ⟨a₁, ha₁, hpa⟩ := mem_image.mp (in_P0 a₂ ha₂)
        obtain ⟨b₁, hb₁, hpb⟩ := mem_image.mp (in_P0 b₂ hb₂)
        have hab₁ : a₁ ≠ b₁ := fun h => par_inj hw₁N3 ha₂ hb₂ hab₂ (hpa.symm.trans ((congrArg par h).trans hpb))
        have hd := disj_of_ge3 hw₀_N3 hw₁N3 hne.symm hw₀_3 hw₁2
        rcases type1 hw₀_N3 hw₁N3 hne.symm ha₁ hb₁ ha₂ hb₂ hab₁ hpa hpb with rfl | rfl
        · exact disjoint_left.mp hd ha₁ ha₂
        · exact disjoint_left.mp hd hb₁ hb₂
      -- For each u ∈ Sp0, at most 2 vertices w₁ ∈ W.erase w₀ have u ∈ D M x w₁
      have cap_u : ∀ u ∈ Sp0, ((W.erase w₀).filter fun w₁ => u ∈ D M x w₁).card ≤ 2 := by
        intro u hu
        let F := (W.erase w₀).filter fun w₁ => u ∈ D M x w₁
        by_cases hF : F.Nonempty
        · obtain ⟨w_ref, hw_ref⟩ := hF
          have hw_ref_e := (mem_filter.mp hw_ref).1
          have hu_ref := (mem_filter.mp hw_ref).2
          have hw_ref_N3 := (mem_filter.mp (mem_erase.mp hw_ref_e).2).1
          have hw_ref_2 := (mem_filter.mp (mem_erase.mp hw_ref_e).2).2
          have hpos_ref : 0 < ((D M x w_ref).erase u).card := by rw [card_erase_of_mem hu_ref]; omega
          obtain ⟨v_ref, hv_ref⟩ := card_pos.mp hpos_ref
          obtain ⟨hv_ne, hv_D⟩ := mem_erase.mp hv_ref
          let q := par v_ref
          have hq_P0 : q ∈ (D M x w₀).image par := by
            have hqN1 : q ∈ M.neighborFinset x :=
              (M.mem_neighborFinset _ _).mpr (hpar v_ref (mem_inter.mp hv_D).2).1
            by_contra hnot
            have hmem : q ∈ M.neighborFinset x \ (D M x w₀).image par := mem_sdiff.mpr ⟨hqN1, hnot⟩
            rw [hp₀_eq, mem_singleton] at hmem
            have hu2 : u ∈ N2 M x := (mem_inter.mp hu_ref).2
            have hpu : par u = p₀ := par_eq hu2 ((M.mem_neighborFinset _ _).mp hp₀_N1)
              ((M.mem_neighborFinset _ _).mp (mem_erase.mp hu).2)
            exact par_inj hw_ref_N3 hv_D hu_ref hv_ne (hmem.trans hpu.symm)
          obtain ⟨z₀, hz₀, hz₀q⟩ := mem_image.mp hq_P0
          -- Map each w₁ ∈ F to its other neighbor in ((M.neighborFinset q).erase x).erase z₀
          have hex_other : ∀ w₁ ∈ F, ∃ v ∈ ((M.neighborFinset q).erase x).erase z₀, v ∈ D M x w₁ ∧ v ≠ u := by
            intro w₁ hw₁
            have hw₁_e := (mem_filter.mp hw₁).1
            have hu₁ := (mem_filter.mp hw₁).2
            have hw₁_N3 := (mem_filter.mp (mem_erase.mp hw₁_e).2).1
            have hw₁_2 := (mem_filter.mp (mem_erase.mp hw₁_e).2).2
            have hpos1 : 0 < ((D M x w₁).erase u).card := by rw [card_erase_of_mem hu₁]; omega
            obtain ⟨v, hv⟩ := card_pos.mp hpos1
            obtain ⟨hvu, hvD⟩ := mem_erase.mp hv
            have hpv : par v = q := by
              by_cases heq : w₁ = w_ref
              · subst heq
                have hcard2 := hW_other w₁ hw₁_e
                have hsub : ({u, v, v_ref} : Finset V) ⊆ D M x w₁ := by
                  intro t ht; simp only [mem_insert, mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl <;> assumption
                by_cases hvv : v = v_ref
                · rw [hvv]
                · have : ({u, v, v_ref} : Finset V).card = 3 := by
                    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                    · simp [hvv]
                    · simp [hvu.symm, hv_ne.symm]
                  have := card_le_card hsub; omega
              · exact type2 hw₁_N3 hw_ref_N3 heq hvD hu₁ hu_ref hv_D hvu hv_ne
            have hv_ne_z0 : v ≠ z₀ := by
              intro rfl
              have hd := disj_of_ge3 hw₀_N3 hw₁_N3 (mem_erase.mp hw₁_e).1.symm hw₀_3 hw₁_2
              exact disjoint_left.mp hd hz₀ hvD
            have hv2 := (mem_inter.mp hvD).2
            refine ⟨v, mem_erase.mpr ⟨hv_ne_z0, mem_erase.mpr ⟨((mem_N2_iff x v).mp hv2).1,
              (M.mem_neighborFinset _ _).mpr (hpv ▸ (hpar v hv2).2)⟩⟩, hvD, hvu⟩
          choose! f hf using hex_other
          have hfinj : Set.InjOn f F := by
            intro w₁ hw₁ w₂ hw₂ hfeq
            have hu₁ := (mem_filter.mp hw₁).2
            have hu₂ := (mem_filter.mp hw₂).2
            have hv₁ := (hf w₁ hw₁).2.1
            have hv₂ := (hf w₂ hw₂).2.1
            have hne := (hf w₁ hw₁).2.2
            rw [← hfeq] at hv₂
            exact uniqueCommon no4 hne
              ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv₁).1).symm
              ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu₁).1).symm
              ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv₂).1).symm
              ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu₂).1).symm
          have hsub : F.image f ⊆ ((M.neighborFinset q).erase x).erase z₀ := by
            intro v hv; obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp hv; exact (hf w₁ hw₁).1
          have hcard_tgt : (((M.neighborFinset q).erase x).erase z₀).card = 2 := by
            have hz0_2 := (mem_inter.mp hz₀).2
            have hz0_mem : z₀ ∈ (M.neighborFinset q).erase x :=
              mem_erase.mpr ⟨((mem_N2_iff x z₀).mp hz0_2).1,
                (M.mem_neighborFinset _ _).mpr (hz₀q ▸ (hpar z₀ hz0_2).2)⟩
            have hx_mem : x ∈ M.neighborFinset q :=
              (M.mem_neighborFinset _ _).mpr (hpar v_ref (mem_inter.mp hv_D).2).1.symm
            rw [card_erase_of_mem hz0_mem, card_erase_of_mem hx_mem,
              card_neighborFinset_eq_degree, reg q]
          rw [← card_image_of_injOn hfinj]
          exact (card_le_card hsub).trans hcard_tgt.le
        · show F.card ≤ 2; rw [not_nonempty_iff_eq_empty.mp hF]; simp
      have hWe_le : (W.erase w₀).card ≤ 6 := by
        have hsub : W.erase w₀ ⊆ Sp0.biUnion (fun u => (W.erase w₀).filter fun w₁ => u ∈ D M x w₁) := by
          intro w₁ hw₁
          obtain ⟨u, hu, huD⟩ := hits_Sp0 w₁ hw₁
          exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hw₁, huD⟩⟩
        calc
          (W.erase w₀).card ≤ (Sp0.biUnion (fun u => (W.erase w₀).filter fun w₁ => u ∈ D M x w₁)).card :=
            card_le_card hsub
          _ ≤ ∑ u ∈ Sp0, ((W.erase w₀).filter fun w₁ => u ∈ D M x w₁).card := card_biUnion_le
          _ ≤ ∑ _ ∈ Sp0, (2 : ℕ) := sum_le_sum cap_u
          _ = 6 := by simp [hSp0_card]
      rw [hc6_W, ← sum_erase_add _ _ hw₀_W, h3]
      have hsum2 : ∑ w ∈ W.erase w₀, (D M x w).card * ((D M x w).card - 1) = (W.erase w₀).card * 2 := by
        rw [sum_const_nat (m := 2) (fun w hw => by rw [hW_other w hw])]
      rw [hsum2]; omega
  -- Case 3: W3 = ∅, so every w ∈ W has d(w) = 2
  · have hW_2 : ∀ w ∈ W, (D M x w).card = 2 := by
      intro w hw
      have hwN3 := (mem_filter.mp hw).1
      have hw2 := (mem_filter.mp hw).2
      have hnot3 : ¬ 3 ≤ (D M x w).card := fun h3 => hW3ne ⟨w, mem_filter.mpr ⟨hwN3, h3⟩⟩
      omega
    -- Degree of z ∈ N2 M x into W
    let degW (z : V) := (W.filter fun w => z ∈ D M x w).card
    let H := (N2 M x).filter fun z => 2 ≤ degW z
    let L := (N2 M x).filter fun z => degW z ≤ 1
    have hHL : H.card + L.card = 12 := by
      have h1 : L = (N2 M x).filter (fun z => ¬ 2 ≤ degW z) := by
        ext z; simp only [L, mem_filter]; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
      rw [h1, ← card_union_of_disjoint (disjoint_filter_filter_not _ _ _),
          show (N2 M x).filter (fun z => 2 ≤ degW z) ∪ (N2 M x).filter (fun z => ¬ 2 ≤ degW z) = N2 M x
            by ext z; simp only [mem_union, mem_filter]; tauto, N2_card reg no4 x]
    -- No w ∈ W can have both endpoints in H
    have no_HH : ∀ w ∈ W, ∃ z ∈ L, z ∈ D M x w := by
      intro w hw
      have hwN3 := (mem_filter.mp hw).1
      have hw2 := hW_2 w hw
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < (D M x w).card)
      by_contra hnone
      push Not at hnone
      have huH : 2 ≤ degW u := by
        by_contra hlt
        exact hnone u (mem_filter.mpr ⟨(mem_inter.mp hu).2, by omega⟩) hu
      have hvH : 2 ≤ degW v := by
        by_contra hlt
        exact hnone v (mem_filter.mpr ⟨(mem_inter.mp hv).2, by omega⟩) hv
      have hu_w : w ∈ W.filter (fun w' => u ∈ D M x w') := mem_filter.mpr ⟨hw, hu⟩
      have hv_w : w ∈ W.filter (fun w' => v ∈ D M x w') := mem_filter.mpr ⟨hw, hv⟩
      obtain ⟨w₁, hw₁⟩ := card_pos.mp (show 0 < ((W.filter fun w' => u ∈ D M x w').erase w).card by
        rw [card_erase_of_mem hu_w]; exact Nat.sub_pos_of_lt (by omega : 1 < degW u))
      obtain ⟨hw₁_ne, hw₁_f⟩ := mem_erase.mp hw₁
      have hw₁W := (mem_filter.mp hw₁_f).1
      have hu₁ := (mem_filter.mp hw₁_f).2
      have hw₁N3 := (mem_filter.mp hw₁W).1
      obtain ⟨w₂, hw₂⟩ := card_pos.mp (show 0 < ((W.filter fun w' => v ∈ D M x w').erase w).card by
        rw [card_erase_of_mem hv_w]; exact Nat.sub_pos_of_lt (by omega : 1 < degW v))
      obtain ⟨hw₂_ne, hw₂_f⟩ := mem_erase.mp hw₂
      have hw₂W := (mem_filter.mp hw₂_f).1
      have hv₂ := (mem_filter.mp hw₂_f).2
      have hw₂N3 := (mem_filter.mp hw₂W).1
      -- w₁ ≠ w₂ (else u, v ∈ D w₁ ∩ D w, contradicting no C4!)
      have hw12 : w₁ ≠ w₂ := by
        intro rfl
        exact hw₁_ne (uniqueCommon no4 huv
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu₁).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv₂).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1).symm)
      -- Other vertex v' of w₁ and u' of w₂
      obtain ⟨v', hv'⟩ := card_pos.mp (show 0 < ((D M x w₁).erase u).card by
        rw [card_erase_of_mem hu₁, hW_2 w₁ hw₁W]; decide)
      obtain ⟨hv'u, hv'₁⟩ := mem_erase.mp hv'
      obtain ⟨u', hu'⟩ := card_pos.mp (show 0 < ((D M x w₂).erase v).card by
        rw [card_erase_of_mem hv₂, hW_2 w₂ hw₂W]; decide)
      obtain ⟨hu'v, hu'₂⟩ := mem_erase.mp hu'
      have hpv' : par v' = par v := type2 hw₁N3 hwN3 hw₁_ne hv'₁ hu₁ hu hv hv'u huv.symm
      have hpu' : par u' = par u := type2 hw₂N3 hwN3 hw₂_ne hu'₂ hv₂ hv hu hu'v huv
      have huu' : u ≠ u' := fun h => by
        subst h
        exact hw₂_ne (uniqueCommon no4 huv
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu'₂).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv₂).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1).symm)
      have hvv' : v' ≠ v := fun h => by
        subst h
        exact hw₁_ne (uniqueCommon no4 huv
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu₁).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv'₁).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1).symm)
      rcases type1 hw₁N3 hw₂N3 hw12 hu₁ hv'₁ hu'₂ hv₂ hv'u.symm hpu'.symm hpv' with h | h
      · exact huu' h
      · exact hvv' h
    -- Every z ∈ H has degW z ≤ 3 (all its W-partners lie in a single branch of size 3)
    have hH_le3 : ∀ z ∈ H, degW z ≤ 3 := by
      intro z hz
      let F := W.filter fun w => z ∈ D M x w
      have h2 : 2 ≤ F.card := (mem_filter.mp hz).2
      obtain ⟨w_ref, hw_ref⟩ := card_pos.mp (by omega : 0 < F.card)
      have hw_ref_W := (mem_filter.mp hw_ref).1
      have hz_ref := (mem_filter.mp hw_ref).2
      have hw_ref_N3 := (mem_filter.mp hw_ref_W).1
      obtain ⟨v_ref, hv_ref⟩ := card_pos.mp (show 0 < ((D M x w_ref).erase z).card by
        rw [card_erase_of_mem hz_ref, hW_2 w_ref hw_ref_W]; decide)
      obtain ⟨hv_ne, hv_D⟩ := mem_erase.mp hv_ref
      let q := par v_ref
      have hex_o : ∀ w ∈ F, ∃ v ∈ (M.neighborFinset q).erase x, v ∈ D M x w ∧ v ≠ z := by
        intro w hw
        have hwW := (mem_filter.mp hw).1
        have hzw := (mem_filter.mp hw).2
        have hwN3 := (mem_filter.mp hwW).1
        obtain ⟨v, hv⟩ := card_pos.mp (show 0 < ((D M x w).erase z).card by
          rw [card_erase_of_mem hzw, hW_2 w hwW]; decide)
        obtain ⟨hvz, hvD⟩ := mem_erase.mp hv
        have hpv : par v = q := by
          by_cases heq : w = w_ref
          · subst heq
            have hsub : ({z, v, v_ref} : Finset V) ⊆ D M x w := by
              intro t ht; simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl | rfl <;> assumption
            by_cases hvv : v = v_ref
            · rw [hvv]
            · have : ({z, v, v_ref} : Finset V).card = 3 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                · simp [hvv]
                · simp [hvz.symm, hv_ne.symm]
              have := card_le_card hsub; have := hW_2 w hwW; omega
          · exact type2 hwN3 hw_ref_N3 heq hvD hzw hz_ref hv_D hvz hv_ne
        have hv2 := (mem_inter.mp hvD).2
        exact ⟨v, mem_erase.mpr ⟨((mem_N2_iff x v).mp hv2).1,
          (M.mem_neighborFinset _ _).mpr (hpv ▸ (hpar v hv2).2)⟩, hvD, hvz⟩
      choose! f hf using hex_o
      have hfinj : Set.InjOn f F := by
        intro w₁ hw₁ w₂ hw₂ hfeq
        have hz₁ := (mem_filter.mp hw₁).2
        have hz₂ := (mem_filter.mp hw₂).2
        have hv₁ := (hf w₁ hw₁).2.1
        have hv₂ := (hf w₂ hw₂).2.1
        rw [← hfeq] at hv₂
        exact uniqueCommon no4 (hf w₁ hw₁).2.2
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv₁).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz₁).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv₂).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz₂).1).symm
      have hsub : F.image f ⊆ (M.neighborFinset q).erase x := by
        intro v hv; obtain ⟨w, hw, rfl⟩ := mem_image.mp hv; exact (hf w hw).1
      have hcard_tgt : ((M.neighborFinset q).erase x).card = 3 := by
        rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr (hpar v_ref (mem_inter.mp hv_D).2).1.symm),
          card_neighborFinset_eq_degree, reg q]
      show F.card ≤ 3
      rw [← card_image_of_injOn hfinj]
      exact (card_le_card hsub).trans hcard_tgt.le
    -- Split W into W_HL (1 endpoint in H, 1 in L) and W_LL (both in L)
    let W_HL := W.filter fun w => (D M x w ∩ H).Nonempty
    let W_LL := W.filter fun w => ¬ (D M x w ∩ H).Nonempty
    have hW_split : W_HL.card + W_LL.card = W.card := by
      rw [← card_union_of_disjoint (disjoint_filter_filter_not _ _ _),
          show W_HL ∪ W_LL = W by ext w; simp only [W_HL, W_LL, mem_union, mem_filter]; tauto]
    -- Each w ∈ W_HL has 1 endpoint in H and 1 in L; each w ∈ W_LL has 2 endpoints in L
    have h_sum_H : W_HL.card ≤ ∑ z ∈ H, degW z := by
      have h1 : ∑ w ∈ W_HL, 1 ≤ ∑ w ∈ W_HL, (D M x w ∩ H).card :=
        sum_le_sum fun w hw => card_pos.mpr (mem_filter.mp hw).2
      have h2 : ∑ w ∈ W_HL, (D M x w ∩ H).card ≤ ∑ w ∈ W, (D M x w ∩ H).card :=
        sum_le_sum_of_subset (filter_subset _ _)
      have h3 : ∑ w ∈ W, (D M x w ∩ H).card = ∑ z ∈ H, degW z := by
        have hl : ∀ w ∈ W, (D M x w ∩ H).card = (H.bipartiteAbove (fun w z => z ∈ D M x w) w).card := by
          intro w _; congr 1; ext z; simp [Finset.bipartiteAbove, and_comm]
        have hr : ∀ z ∈ H, degW z = (W.bipartiteBelow (fun w z => z ∈ D M x w) z).card := by
          intro z _; rfl
        rw [sum_congr rfl hl, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, sum_congr rfl hr]
      simp only [sum_const, smul_eq_mul, mul_one] at h1
      omega
    have h_H_bound : W_HL.card ≤ 3 * H.card := by
      calc
        W_HL.card ≤ ∑ z ∈ H, degW z := h_sum_H
        _ ≤ ∑ _ ∈ H, (3 : ℕ) := sum_le_sum hH_le3
        _ = 3 * H.card := by simp [mul_comm]
    have h_sum_L : W_HL.card + 2 * W_LL.card ≤ ∑ z ∈ L, degW z := by
      have hHL1 : ∀ w ∈ W_HL, 1 ≤ (D M x w ∩ L).card := by
        intro w hw
        obtain ⟨z, hzL, hzD⟩ := no_HH w (mem_filter.mp hw).1
        exact card_pos.mpr ⟨z, mem_inter.mpr ⟨hzD, hzL⟩⟩
      have hLL2 : ∀ w ∈ W_LL, 2 ≤ (D M x w ∩ L).card := by
        intro w hw
        have hwW := (mem_filter.mp hw).1
        have hnotH := (mem_filter.mp hw).2
        have hsub : D M x w ⊆ D M x w ∩ L := by
          intro z hz
          refine mem_inter.mpr ⟨hz, mem_filter.mpr ⟨(mem_inter.mp hz).2, ?_⟩⟩
          by_contra hlt
          exact hnotH ⟨z, mem_inter.mpr ⟨hz, mem_filter.mpr ⟨(mem_inter.mp hz).2, by omega⟩⟩⟩
        rw [← hW_2 w hwW]; exact card_le_card hsub
      have h1 : W_HL.card + 2 * W_LL.card ≤
          ∑ w ∈ W_HL, (D M x w ∩ L).card + ∑ w ∈ W_LL, (D M x w ∩ L).card := by
        have a := sum_le_sum hHL1
        have b := sum_le_sum hLL2
        simp only [sum_const, smul_eq_mul, mul_comm] at a b
        omega
      have h2 : ∑ w ∈ W_HL, (D M x w ∩ L).card + ∑ w ∈ W_LL, (D M x w ∩ L).card =
          ∑ w ∈ W, (D M x w ∩ L).card := sum_filter_add_sum_filter_not W _ _
      have h3 : ∑ w ∈ W, (D M x w ∩ L).card = ∑ z ∈ L, degW z := by
        have hl : ∀ w ∈ W, (D M x w ∩ L).card = (L.bipartiteAbove (fun w z => z ∈ D M x w) w).card := by
          intro w _; congr 1; ext z; simp [Finset.bipartiteAbove, and_comm]
        have hr : ∀ z ∈ L, degW z = (W.bipartiteBelow (fun w z => z ∈ D M x w) z).card := by
          intro z _; rfl
        rw [sum_congr rfl hl, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, sum_congr rfl hr]
      omega
    have h_L_bound : W_HL.card + 2 * W_LL.card ≤ L.card := by
      calc
        W_HL.card + 2 * W_LL.card ≤ ∑ z ∈ L, degW z := h_sum_L
        _ ≤ ∑ _ ∈ L, (1 : ℕ) := sum_le_sum fun z hz => (mem_filter.mp hz).2
        _ = L.card := by simp
    have hW_le9 : W.card ≤ 9 := by omega
    rw [hc6_W, sum_const_nat (m := 2) (fun w hw => by rw [hW_2 w hw])]
    omega

/-- Averaging bound on |evenReach M x| over all x ∈ V:
2 * ∑ x, |evenReach M x| + 4 * ∑ x, c6Ord M x ≥ 218 * |V|. -/
private lemma sum_evenReach_lower (hne : Nonempty V) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) :
    218 * Fintype.card V ≤
      2 * (∑ x : V, (evenReach M x).card) + 4 * (∑ x : V, c6Ord M x) := by
  -- For each x, let Coll x be the Finset of ordered colliding triples (z₁, z₂, y)
  let route (x z y : V) := ∃ p q, M.Adj x p ∧ M.Adj p z ∧ M.Adj z q ∧ M.Adj q y ∧
    x ≠ z ∧ p ≠ q ∧ z ≠ y
  let Coll (x : V) : Finset (V × V × V) :=
    ((N2 M x) ×ˢ ((N2 M x) ×ˢ ((evenReach M x).erase x))).filter fun t =>
      t.1 ≠ t.2.1 ∧ route x t.1 t.2.2 ∧ route x t.2.1 t.2.2
  -- Step 1: 218 ≤ 2 * |evenReach M x| + |Coll x| for every x
  have per_x : ∀ x : V, 218 ≤ 2 * (evenReach M x).card + (Coll x).card := by
    intro x
    let T := (evenReach M x).erase x
    have many : ∀ z ∈ N2 M x, 9 ≤ (T.bipartiteAbove (route x) z).card := by
      intro z hz
      obtain ⟨zx, p, xp, pz⟩ := (mem_N2_iff x z).mp hz
      have hpz := (M.mem_neighborFinset z p).mpr pz.symm
      obtain ⟨Y, hy, finish⟩ := branches reg no4 z ((M.neighborFinset z).erase p) (erase_subset _ _)
      rw [card_erase_of_mem hpz, card_neighborFinset_eq_degree, reg z] at hy
      refine le_trans hy.ge (card_le_card ?_)
      intro y h
      obtain ⟨yz, q, hq, qy⟩ := finish y h
      obtain ⟨qp, hq⟩ := mem_erase.mp hq
      have zq := (M.mem_neighborFinset _ _).mp hq
      have yx := apart no4 zq pz.symm qy xp.symm qp yz
      exact mem_filter.mpr
        ⟨mem_erase.mpr ⟨yx, mem_filter.mpr ⟨mem_univ _, .inr ⟨p, z, q, xp, pz, zq, qy⟩⟩⟩,
         p, q, xp, pz, zq, qy, zx.symm, qp.symm, yz.symm⟩
    have h108 : 108 ≤ ∑ y ∈ T, ((N2 M x).bipartiteBelow (route x) y).card := by
      calc
        108 = ∑ _ ∈ N2 M x, (9 : ℕ) := by simp [N2_card reg no4 x]
        _ ≤ ∑ z ∈ N2 M x, (T.bipartiteAbove (route x) z).card := sum_le_sum many
        _ = ∑ y ∈ T, ((N2 M x).bipartiteBelow (route x) y).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (route x)
    -- |Coll x| = ∑ y ∈ T, m(y) * (m(y) - 1)
    have hColl : (Coll x).card =
        ∑ y ∈ T, ((N2 M x).bipartiteBelow (route x) y).card *
          (((N2 M x).bipartiteBelow (route x) y).card - 1) := by
      let B (y : V) := (N2 M x).bipartiteBelow (route x) y
      have hbi : Coll x = T.biUnion fun y =>
          ((B y).offDiag).image fun p => (p.1, p.2, y) := by
        ext ⟨z₁, z₂, y⟩
        simp only [Coll, B, mem_filter, mem_product, mem_biUnion, mem_image, mem_offDiag,
          Finset.bipartiteBelow, Prod.exists, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hz₁, hz₂, hy⟩, hne, hr₁, hr₂⟩
          exact ⟨y, hy, z₁, z₂, ⟨⟨hz₁, hr₁⟩, ⟨hz₂, hr₂⟩, hne⟩, rfl, rfl, rfl⟩
        · rintro ⟨y', hy', a, b, ⟨⟨ha, hra⟩, ⟨hb, hrb⟩, hne⟩, rfl, rfl, rfl⟩
          exact ⟨⟨ha, hb, hy'⟩, hne, hra, hrb⟩
      have hdisj : (T : Set V).PairwiseDisjoint fun y =>
          ((B y).offDiag).image fun p => (p.1, p.2, y) := by
        intro y₁ _ y₂ _ hne
        refine disjoint_left.mpr fun t ht₁ ht₂ => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp ht₁
        obtain ⟨_, _, h2⟩ := mem_image.mp ht₂
        exact hne (congrArg (fun u => u.2.2) h2).symm
      rw [hbi, card_biUnion hdisj]
      refine sum_congr rfl fun y _ => ?_
      rw [card_image_of_injective _ (fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
      rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hpt : ∀ y ∈ T, 2 * ((N2 M x).bipartiteBelow (route x) y).card ≤
        2 + ((N2 M x).bipartiteBelow (route x) y).card *
          (((N2 M x).bipartiteBelow (route x) y).card - 1) := by
      intro y _
      set m := ((N2 M x).bipartiteBelow (route x) y).card
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0]; omega
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h2
        · omega
        · have : 2 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right _ h2
          omega
    have hsum := sum_le_sum hpt
    rw [← mul_sum, sum_add_distrib, sum_const_nat (m := 2) (fun _ _ => rfl), ← hColl] at hsum
    have hx_mem : x ∈ evenReach M x := mem_filter.mpr ⟨mem_univ _, .inl rfl⟩
    have hT : T.card = (evenReach M x).card - 1 := card_erase_of_mem hx_mem
    have hEpos : 1 ≤ (evenReach M x).card := card_pos.mpr ⟨x, hx_mem⟩
    omega
  -- Step 2: Split Coll x into Col-type (q₁ = q₂) and Row-type (p₁ = p₂)
  let isCol (x : V) (t : V × V × V) :=
    ∃ q ∈ N3 M x, t.1 ∈ D M x q ∧ t.2.1 ∈ D M x q ∧ M.Adj q t.2.2 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1
  let isRow (x : V) (t : V × V × V) :=
    ∃ p ∈ M.neighborFinset x, M.Adj p t.1 ∧ M.Adj p t.2.1 ∧
      ∃ q₁ q₂, q₁ ≠ q₂ ∧ q₁ ∈ D M p t.2.2 ∧ q₂ ∈ D M p t.2.2 ∧
        M.Adj t.1 q₁ ∧ M.Adj t.2.1 q₂ ∧ t.2.2 ∈ N3 M p
  have hcover : ∀ x : V, ∀ t ∈ Coll x, isCol x t ∨ isRow x t := by
    intro x ⟨z₁, z₂, y⟩ ht
    obtain ⟨hmem, hne, ⟨p₁, q₁, xp₁, p₁z₁, z₁q₁, q₁y, xz₁, p₁q₁, z₁y⟩,
      ⟨p₂, q₂, xp₂, p₂z₂, z₂q₂, q₂y, xz₂, p₂q₂, z₂y⟩⟩ := mem_filter.mp ht
    have hz₁ : z₁ ∈ N2 M x := (mem_product.mp hmem).1
    have hz₂ : z₂ ∈ N2 M x := (mem_product.mp (mem_product.mp hmem).2).1
    by_cases hq : q₁ = q₂
    · left
      subst hq
      have hqN3 : q₁ ∈ N3 M x := mem_filter.mpr ⟨mem_univ _, z₁, hz₁, z₁q₁, fun p xp pz => by
        have : p = p₁ := uniqueCommon no4 xz₁ xp pz.symm xp₁ p₁z₁.symm
        exact this ▸ p₁q₁.symm⟩
      exact ⟨q₁, hqN3, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr z₁q₁.symm, hz₁⟩,
        mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr z₂q₂.symm, hz₂⟩, q₁y, z₁y.symm, z₂y.symm⟩
    · right
      have hp : p₁ = p₂ := by
        by_contra hp
        exact noTrace tri no4 no8 xp₁ p₁z₁ z₁q₁ q₁y q₂y.symm z₂q₂.symm p₂z₂.symm xp₂.symm
          xz₁ p₁q₁ z₁y hq z₂y.symm p₂q₂.symm xz₂.symm (Ne.symm hp)
      subst hp
      have hq1_N2 : q₁ ∈ N2 M p₁ := (mem_N2_iff p₁ q₁).mpr ⟨p₁q₁.symm, z₁, p₁z₁, z₁q₁⟩
      have hq2_N2 : q₂ ∈ N2 M p₁ := (mem_N2_iff p₁ q₂).mpr ⟨p₂q₂.symm, z₂, p₂z₂, z₂q₂⟩
      have hy_N3 : y ∈ N3 M p₁ := mem_filter.mpr ⟨mem_univ _, q₁, hq1_N2, q₁y, fun z pz zq => by
        have : z = z₁ := uniqueCommon no4 p₁q₁ pz zq.symm p₁z₁ z₁q₁.symm
        exact this ▸ z₁y.symm⟩
      exact ⟨p₁, (M.mem_neighborFinset _ _).mpr xp₁, p₁z₁, p₂z₂, q₁, q₂, hq,
        mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr q₁y.symm, hq1_N2⟩,
        mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr q₂y.symm, hq2_N2⟩, z₁q₁, z₂q₂, hy_N3⟩
  -- Step 3: Bound Col-type at each x by 2 * c6Ord M x
  have hCol_le : ∀ x : V, ((Coll x).filter (isCol x)).card ≤ 2 * c6Ord M x := by
    intro x
    let ColSet := (N3 M x).biUnion fun q =>
      ((D M x q).offDiag).biUnion fun p =>
        (((M.neighborFinset q).erase p.1).erase p.2).image fun y => (p.1, p.2, y)
    have hsub : (Coll x).filter (isCol x) ⊆ ColSet := by
      intro ⟨z₁, z₂, y⟩ ht
      obtain ⟨htC, q, hqN3, hz₁D, hz₂D, qy, yz₁, yz₂⟩ := mem_filter.mp ht
      have hne : z₁ ≠ z₂ := (mem_filter.mp htC).2.1
      refine mem_biUnion.mpr ⟨q, hqN3, mem_biUnion.mpr ⟨(z₁, z₂),
        mem_offDiag.mpr ⟨hz₁D, hz₂D, hne⟩, mem_image.mpr ⟨y,
          mem_erase.mpr ⟨yz₂, mem_erase.mpr ⟨yz₁, (M.mem_neighborFinset _ _).mpr qy⟩⟩, rfl⟩⟩⟩
    calc
      ((Coll x).filter (isCol x)).card ≤ ColSet.card := card_le_card hsub
      _ ≤ ∑ q ∈ N3 M x, (((D M x q).offDiag).biUnion fun p =>
            (((M.neighborFinset q).erase p.1).erase p.2).image fun y => (p.1, p.2, y)).card :=
        card_biUnion_le
      _ ≤ ∑ q ∈ N3 M x, ∑ p ∈ (D M x q).offDiag,
            ((((M.neighborFinset q).erase p.1).erase p.2).image fun y => (p.1, p.2, y)).card :=
        sum_le_sum fun q _ => card_biUnion_le
      _ ≤ ∑ q ∈ N3 M x, ∑ _ ∈ (D M x q).offDiag, (2 : ℕ) := by
        refine sum_le_sum fun q _ => sum_le_sum fun p hp => ?_
        obtain ⟨hp1, hp2, hpne⟩ := mem_offDiag.mp hp
        have h1 : p.1 ∈ M.neighborFinset q := (mem_inter.mp hp1).1
        have h2 : p.2 ∈ (M.neighborFinset q).erase p.1 :=
          mem_erase.mpr ⟨hpne.symm, (mem_inter.mp hp2).1⟩
        refine card_image_le.trans ?_
        rw [card_erase_of_mem h2, card_erase_of_mem h1, card_neighborFinset_eq_degree, reg q]
      _ = 2 * c6Ord M x := by
        rw [c6Ord, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_const_nat (m := 2) (fun _ _ => rfl), offDiag_card, Nat.mul_sub_left_distrib, mul_one, mul_comm]
  -- Step 4: Bound ∑ x, |Row x| by 2 * ∑ p, c6Ord M p
  have hRow_sum : ∑ x : V, ((Coll x).filter (isRow x)).card ≤ 2 * ∑ p : V, c6Ord M p := by
    let AllRow : Finset (V × V × V × V) :=
      univ.biUnion fun x => ((Coll x).filter (isRow x)).image fun t => (x, t)
    have hAll_card : AllRow.card = ∑ x : V, ((Coll x).filter (isRow x)).card := by
      have hd : ((univ : Finset V) : Set V).PairwiseDisjoint fun x =>
          ((Coll x).filter (isRow x)).image fun t => (x, t) := by
        intro x₁ _ x₂ _ hne
        refine disjoint_left.mpr fun u hu₁ hu₂ => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp hu₁
        obtain ⟨_, _, h2⟩ := mem_image.mp hu₂
        exact hne (congrArg Prod.fst h2).symm
      rw [card_biUnion hd]
      exact sum_congr rfl fun x _ =>
        card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
    -- Map AllRow injectively into Target5 : Finset (V × V × V × V × V)
    let Target5 : Finset (V × V × V × V × V) :=
      univ.biUnion fun p =>
        (N3 M p).biUnion fun y =>
          ((D M p y).offDiag).biUnion fun q =>
            ((M.neighborFinset p).filter fun x =>
              (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
              (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)).image fun x =>
                (x, p, y, q.1, q.2)
    have hmem_map : ∀ u ∈ AllRow, ∃ v ∈ Target5,
        v.1 = u.1 ∧ v.2.2.1 = u.2.2.2 ∧
        M.Adj v.2.1 u.2.1 ∧ M.Adj v.2.1 u.2.2.1 ∧
        M.Adj u.2.1 v.2.2.2.1 ∧ M.Adj u.2.2.1 v.2.2.2.2 := by
      intro ⟨x, z₁, z₂, y⟩ hu
      obtain ⟨x', _, hx'⟩ := mem_biUnion.mp hu
      obtain ⟨⟨z₁', z₂', y'⟩, hrow, heq⟩ := mem_image.mp hx'
      have heq' := heq.symm
      simp only [Prod.mk.injEq] at heq'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq'
      obtain ⟨htC, p, hpN1, pz₁, pz₂, q₁, q₂, hqne, hq₁D, hq₂D, z₁q₁, z₂q₂, hyN3⟩ := mem_filter.mp hrow
      have hmemC := (mem_filter.mp htC).1
      have hz₁ : z₁ ∈ N2 M x := (mem_product.mp hmemC).1
      have hz₂ : z₂ ∈ N2 M x := (mem_product.mp (mem_product.mp hmemC).2).1
      have xp : M.Adj x p := (M.mem_neighborFinset _ _).mp hpN1
      have hxz₁ : x ≠ z₁ := ((mem_N2_iff x z₁).mp hz₁).1.symm
      have hxz₂ : x ≠ z₂ := ((mem_N2_iff x z₂).mp hz₂).1.symm
      have hq₁p : p ≠ q₁ := ((mem_N2_iff p q₁).mp (mem_inter.mp hq₁D).2).1.symm
      have hq₂p : p ≠ q₂ := ((mem_N2_iff p q₂).mp (mem_inter.mp hq₂D).2).1.symm
      have hx_filt : x ∈ (M.neighborFinset p).filter fun x =>
          (∀ z, M.Adj p z → M.Adj z q₁ → x ≠ z) ∧ (∀ z, M.Adj p z → M.Adj z q₂ → x ≠ z) := by
        refine mem_filter.mpr ⟨(M.mem_neighborFinset _ _).mpr xp.symm, ?_, ?_⟩
        · intro z pz zq; rw [uniqueCommon no4 hq₁p pz zq.symm pz₁ z₁q₁.symm]; exact hxz₁
        · intro z pz zq; rw [uniqueCommon no4 hq₂p pz zq.symm pz₂ z₂q₂.symm]; exact hxz₂
      refine ⟨(x, p, y, q₁, q₂), mem_biUnion.mpr ⟨p, mem_univ _, mem_biUnion.mpr ⟨y, hyN3,
        mem_biUnion.mpr ⟨(q₁, q₂), mem_offDiag.mpr ⟨hq₁D, hq₂D, hqne⟩,
          mem_image.mpr ⟨x, hx_filt, rfl⟩⟩⟩⟩, rfl, rfl, pz₁, pz₂, z₁q₁, z₂q₂⟩
    choose! g hg using hmem_map
    have hginj : Set.InjOn g AllRow := by
      intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨hv₁, hx₁, hy₁, pz₁1, pz₂1, z₁q₁1, z₂q₂1⟩ := hg u₁ hu₁
      obtain ⟨hv₂, hx₂, hy₂, pz₁2, pz₂2, z₁q₁2, z₂q₂2⟩ := hg u₂ hu₂
      rw [← heq] at hx₂ hy₂ pz₁2 pz₂2 z₁q₁2 z₂q₂2
      -- p ≠ q₁ and p ≠ q₂ from hv₁ ∈ Target5
      obtain ⟨p, _, hp'⟩ := mem_biUnion.mp hv₁
      obtain ⟨y, _, hy'⟩ := mem_biUnion.mp hp'
      obtain ⟨⟨q₁, q₂⟩, hq', hxq⟩ := mem_biUnion.mp hy'
      obtain ⟨x, _, hveq⟩ := mem_image.mp hxq
      have hq₁p : (g u₁).2.1 ≠ (g u₁).2.2.2.1 := by
        rw [← hveq]; exact ((mem_N2_iff p q₁).mp (mem_inter.mp (mem_offDiag.mp hq').1).2).1.symm
      have hq₂p : (g u₁).2.1 ≠ (g u₁).2.2.2.2 := by
        rw [← hveq]; exact ((mem_N2_iff p q₂).mp (mem_inter.mp (mem_offDiag.mp hq').2.1).2).1.symm
      have hz1 : u₁.2.1 = u₂.2.1 := uniqueCommon no4 hq₁p pz₁1 z₁q₁1.symm pz₁2 z₁q₁2.symm
      have hz2 : u₁.2.2.1 = u₂.2.2.1 := uniqueCommon no4 hq₂p pz₂1 z₂q₂1.symm pz₂2 z₂q₂2.symm
      rcases u₁ with ⟨a1, b1, c1, d1⟩; rcases u₂ with ⟨a2, b2, c2, d2⟩
      simp only at hx₁ hx₂ hy₁ hy₂ hz1 hz2
      simp [hx₁.symm.trans hx₂, hz1, hz2, hy₁.symm.trans hy₂]
    have hsub5 : AllRow.image g ⊆ Target5 := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := mem_image.mp hv; exact (hg u hu).1
    -- Bound Target5.card ≤ 2 * ∑ p, c6Ord M p
    have hT5_le : Target5.card ≤ 2 * ∑ p : V, c6Ord M p := by
      calc
        Target5.card ≤ ∑ p : V, ((N3 M p).biUnion fun y =>
            ((D M p y).offDiag).biUnion fun q =>
              ((M.neighborFinset p).filter fun x =>
                (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
                (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)).image fun x =>
                  (x, p, y, q.1, q.2)).card := card_biUnion_le
        _ ≤ ∑ p : V, ∑ y ∈ N3 M p, (((D M p y).offDiag).biUnion fun q =>
              ((M.neighborFinset p).filter fun x =>
                (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
                (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)).image fun x =>
                  (x, p, y, q.1, q.2)).card := sum_le_sum fun p _ => card_biUnion_le
        _ ≤ ∑ p : V, ∑ y ∈ N3 M p, ∑ q ∈ (D M p y).offDiag,
              (((M.neighborFinset p).filter fun x =>
                (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
                (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)).image fun x =>
                  (x, p, y, q.1, q.2)).card :=
          sum_le_sum fun p _ => sum_le_sum fun y _ => card_biUnion_le
        _ ≤ ∑ p : V, ∑ y ∈ N3 M p, ∑ _ ∈ (D M p y).offDiag, (2 : ℕ) := by
          refine sum_le_sum fun p _ => sum_le_sum fun y hy => sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hq2, hqne⟩ := mem_offDiag.mp hq
          obtain ⟨_, z₁, pz₁, z₁q₁⟩ := (mem_N2_iff p q.1).mp (mem_inter.mp hq1).2
          obtain ⟨_, z₂, pz₂, z₂q₂⟩ := (mem_N2_iff p q.2).mp (mem_inter.mp hq2).2
          have hz12 : z₁ ≠ z₂ := by
            intro rfl
            have q1y := (M.mem_neighborFinset _ _).mp (mem_inter.mp hq1).1
            have q2y := (M.mem_neighborFinset _ _).mp (mem_inter.mp hq2).1
            have hz1y : z₁ ≠ y := fun h => by
              subst h
              exact (disjoint_left.mp (N3_disjoint_N1 no4 p) hy) ((M.mem_neighborFinset _ _).mpr pz₁)
            exact no4 (shortSquare z₁q₁ q1y.symm q2y z₂q₂.symm hz1y hqne)
          have hsub_x : ((M.neighborFinset p).filter fun x =>
              (∀ z, M.Adj p z → M.Adj z q.1 → x ≠ z) ∧
              (∀ z, M.Adj p z → M.Adj z q.2 → x ≠ z)) ⊆ ((M.neighborFinset p).erase z₁).erase z₂ := by
            intro x hx
            obtain ⟨hxN1, h1, h2⟩ := mem_filter.mp hx
            exact mem_erase.mpr ⟨h2 z₂ pz₂ z₂q₂, mem_erase.mpr ⟨h1 z₁ pz₁ z₁q₁, hxN1⟩⟩
          refine card_image_le.trans ((card_le_card hsub_x).trans ?_)
          have hz1m : z₁ ∈ M.neighborFinset p := (M.mem_neighborFinset _ _).mpr pz₁
          have hz2m : z₂ ∈ (M.neighborFinset p).erase z₁ :=
            mem_erase.mpr ⟨hz12.symm, (M.mem_neighborFinset _ _).mpr pz₂⟩
          rw [card_erase_of_mem hz2m, card_erase_of_mem hz1m, card_neighborFinset_eq_degree, reg p]
        _ = 2 * ∑ p : V, c6Ord M p := by
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [c6Ord, mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_const_nat (m := 2) (fun _ _ => rfl), offDiag_card, Nat.mul_sub_left_distrib, mul_one, mul_comm]
    rw [← hAll_card, ← card_image_of_injOn hginj]
    exact (card_le_card hsub5).trans hT5_le
  -- Step 5: Combine per_x, hcover, hCol_le, hRow_sum
  have hColl_le : ∀ x : V, (Coll x).card ≤
      ((Coll x).filter (isCol x)).card + ((Coll x).filter (isRow x)).card := by
    intro x
    have hsub : Coll x ⊆ (Coll x).filter (isCol x) ∪ (Coll x).filter (isRow x) := by
      intro t ht
      rcases hcover x t ht with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨ht, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsum_all := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per_x x)
  simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum] at hsum_all
  have hsum_coll : ∑ x : V, (Coll x).card ≤
      2 * (∑ x : V, c6Ord M x) + 2 * (∑ x : V, c6Ord M x) := by
    calc
      ∑ x : V, (Coll x).card ≤ ∑ x : V, (((Coll x).filter (isCol x)).card +
          ((Coll x).filter (isRow x)).card) := sum_le_sum fun x _ => hColl_le x
      _ = (∑ x : V, ((Coll x).filter (isCol x)).card) +
          (∑ x : V, ((Coll x).filter (isRow x)).card) := sum_add_distrib
      _ ≤ (∑ x : V, 2 * c6Ord M x) + 2 * (∑ p : V, c6Ord M p) :=
        Nat.add_le_add (sum_le_sum fun x _ => hCol_le x) hRow_sum
      _ = 2 * (∑ x : V, c6Ord M x) + 2 * (∑ x : V, c6Ord M x) := by rw [← mul_sum]
  omega

/-- Global overlap lower bound: 104 * |V| ≤ |V|^2 + ∑ x, |evenReach M x ∩ (N1(x) ∪ N3 M x)|. -/
private lemma sum_overlap_lower (hne : Nonempty V) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) :
    104 * Fintype.card V ≤
      Fintype.card V * Fintype.card V +
        ∑ x : V, (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card := by
  have per_x : ∀ x : V, (evenReach M x).card + 4 + (N3 M x).card ≤
      Fintype.card V + (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card := by
    intro x
    have hn1 : (M.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, reg x]
    have d_N1N3 : Disjoint (M.neighborFinset x) (N3 M x) := (N3_disjoint_N1 no4 x).symm
    have hU : (M.neighborFinset x ∪ N3 M x).card = 4 + (N3 M x).card := by
      rw [card_union_of_disjoint d_N1N3, hn1]
    have h1 := card_le_univ (evenReach M x ∪ (M.neighborFinset x ∪ N3 M x))
    have h2 := card_union_add_card_inter (evenReach M x) (M.neighborFinset x ∪ N3 M x)
    omega
  have h1 : 2 * ((∑ x : V, (evenReach M x).card) + 4 * Fintype.card V + (∑ x : V, (N3 M x).card)) ≤
      2 * (Fintype.card V * Fintype.card V) +
        2 * (∑ x : V, (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card) := by
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per_x x)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hs
    omega
  have h2 := sum_evenReach_lower hne reg tri no4 no8
  have h3 : 72 * Fintype.card V ≤ 2 * (∑ x : V, (N3 M x).card) + ∑ x : V, c6Ord M x := by
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => N3_card_lower reg no4 x)
    simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum] at hs
    omega
  have h4 : ∑ x : V, c6Ord M x ≤ 18 * Fintype.card V := by
    calc
      ∑ x : V, c6Ord M x ≤ ∑ _ : V, (18 : ℕ) := sum_le_sum fun x _ => c6Ord_le_18 reg tri no4 no8 x
      _ = 18 * Fintype.card V := by simp [mul_comm]
  omega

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

/-- (E2 M x).card is always even, via the fixed-point-free involution Prod.swap. -/
private lemma even_E2_card (x : V) : Even (E2 M x).card := by
  have hswap : ∀ p ∈ E2 M x, p.swap ∈ E2 M x := by
    intro p hp
    rw [mem_E2_iff] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  have hne : ∀ p ∈ E2 M x, p.swap ≠ p := by
    intro p hp heq
    rw [mem_E2_iff] at hp
    have h12 : p.1 = p.2 := by
      have := congrArg Prod.fst heq
      simpa using this.symm
    exact hp.2.2.ne h12
  let f : V × V → Sym2 V := fun p => s(p.1, p.2)
  have hcard : (E2 M x).card = ∑ e ∈ (E2 M x).image f, ((E2 M x).filter fun p => f p = e).card := by
    rw [← card_biUnion]
    · congr 1; ext p
      simp only [mem_biUnion, mem_image, mem_filter]
      exact ⟨fun hp => ⟨f p, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
    · intro e1 _ e2 _ hne_e
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne_e ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  rw [hcard]
  have hfib : ∀ e ∈ (E2 M x).image f, ((E2 M x).filter fun p => f p = e).card = 2 := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    have hset : (E2 M x).filter (fun q => f q = f p) = {p, p.swap} := by
      ext q
      simp only [mem_filter, mem_insert, mem_singleton, f, Sym2.eq_iff]
      constructor
      · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      · rintro (rfl | rfl)
        · exact ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hswap p hp, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, card_pair (hne p hp).symm]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  exact ⟨((E2 M x).image f).card, by ring⟩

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

/-- Combined dense-C5 lower bound: |V| * (104 - |V|) ≤ 6 * ∑ x, |E2 M x|. -/
private lemma sum_E2_lower (hne : Nonempty V) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (hhi : Fintype.card V ≤ 100) :
    Fintype.card V * (104 - Fintype.card V) ≤ 6 * ∑ x : V, (E2 M x).card := by
  have h1 := sum_overlap_lower hne reg tri no4 no8
  have h2 := sum_O13_le_6_sum_E2 reg tri no4 no7
  have hmul : Fintype.card V * (104 - Fintype.card V) + Fintype.card V * Fintype.card V =
      104 * Fintype.card V := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), mul_comm]
  omega


/-- In a 4-regular C3/C4/C7-free graph with vertex-disjoint C5s (∀ y, |E2 M y| ≤ 2),
no vertex z₁ participating in an edge (z₁, z₂) ∈ E2 M x can lie in D M x w for any w ∈ N3 M x
with |D M x w| ≥ 2. -/
private lemma not_mem_D_of_E2_disjoint
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (hdisj : ∀ y : V, (E2 M y).card ≤ 2)
    {x z₁ z₂ w : V} (he : (z₁, z₂) ∈ E2 M x) (hw : w ∈ N3 M x)
    (hz₁w : z₁ ∈ D M x w) (hd2 : 2 ≤ (D M x w).card) : False := by
  obtain ⟨hz₁2, hz₂2, hz12⟩ := (mem_E2_iff x (z₁, z₂)).mp he
  obtain ⟨hz₁x, p₁, xp₁, p₁z₁⟩ := (mem_N2_iff x z₁).mp hz₁2
  obtain ⟨hz₂x, p₂, xp₂, p₂z₂⟩ := (mem_N2_iff x z₂).mp hz₂2
  have hp12 : p₁ ≠ p₂ := fun h => tri p₁ z₁ z₂ p₁z₁ hz12 (h ▸ p₂z₂).symm
  have hpos : 0 < ((D M x w).erase z₁).card := by rw [card_erase_of_mem hz₁w]; omega
  obtain ⟨z', hz'⟩ := card_pos.mp hpos
  obtain ⟨hz'ne, hz'w⟩ := mem_erase.mp hz'
  have hz'2 : z' ∈ N2 M x := (mem_inter.mp hz'w).2
  obtain ⟨hz'x, p', xp', p'z'⟩ := (mem_N2_iff x z').mp hz'2
  have wz₁ : M.Adj w z₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hz₁w).1
  have wz' : M.Adj w z' := (M.mem_neighborFinset _ _).mp (mem_inter.mp hz'w).1
  have hwN1 : w ∉ M.neighborFinset x := fun h => disjoint_left.mp (N3_disjoint_N1 no4 x) hw h
  have hwx : w ≠ x := fun h => x_not_mem_N3 tri x (h ▸ hw)
  have hwp1 : w ≠ p₁ := fun h => hwN1 ((M.mem_neighborFinset _ _).mpr (h ▸ xp₁))
  have hwp2 : w ≠ p₂ := fun h => hwN1 ((M.mem_neighborFinset _ _).mpr (h ▸ xp₂))
  have hwp' : w ≠ p' := fun h => hwN1 ((M.mem_neighborFinset _ _).mpr (h ▸ xp'))
  have hp'1 : p' ≠ p₁ := by
    intro h
    exact no4 (shortSquare p₁z₁ wz₁.symm wz' (h ▸ p'z').symm hwp1.symm hz'ne.symm)
  by_cases hp'2 : p' = p₂
  · -- Two distinct C5s through p₂: p₂-x-p₁-z₁-z₂-p₂ and p₂-z₂-z₁-w-z'-p₂ give |E2 M p₂| ≥ 4
    have hp1_ne_p2 : p₁ ≠ p₂ := hp12
    have hz1_ne_p2 : z₁ ≠ p₂ := fun h => tri x p₁ p₂ xp₁ (h ▸ p₁z₁) xp₂.symm
    have hsub : ({(p₁, z₁), (z₁, p₁), (z₁, w), (w, z₁)} : Finset (V × V)) ⊆ E2 M p₂ := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (mem_E2_iff p₂ (p₁, z₁)).mpr
          ⟨(mem_N2_iff p₂ p₁).mpr ⟨hp1_ne_p2, x, xp₂.symm, xp₁⟩,
           (mem_N2_iff p₂ z₁).mpr ⟨hz1_ne_p2, z₂, p₂z₂, hz12.symm⟩, p₁z₁⟩
      · exact (mem_E2_iff p₂ (z₁, p₁)).mpr
          ⟨(mem_N2_iff p₂ z₁).mpr ⟨hz1_ne_p2, z₂, p₂z₂, hz12.symm⟩,
           (mem_N2_iff p₂ p₁).mpr ⟨hp1_ne_p2, x, xp₂.symm, xp₁⟩, p₁z₁.symm⟩
      · exact (mem_E2_iff p₂ (z₁, w)).mpr
          ⟨(mem_N2_iff p₂ z₁).mpr ⟨hz1_ne_p2, z₂, p₂z₂, hz12.symm⟩,
           (mem_N2_iff p₂ w).mpr ⟨hwp2, z', hp'2 ▸ p'z', wz'.symm⟩, wz₁.symm⟩
      · exact (mem_E2_iff p₂ (w, z₁)).mpr
          ⟨(mem_N2_iff p₂ w).mpr ⟨hwp2, z', hp'2 ▸ p'z', wz'.symm⟩,
           (mem_N2_iff p₂ z₁).mpr ⟨hz1_ne_p2, z₂, p₂z₂, hz12.symm⟩, wz₁⟩
    have hc4 : ({(p₁, z₁), (z₁, p₁), (z₁, w), (w, z₁)} : Finset (V × V)).card = 4 := by
      have n1 : (p₁, z₁) ∉ ({(z₁, p₁), (z₁, w), (w, z₁)} : Finset (V × V)) := by
        simp [p₁z₁.ne, hwp1.symm, wz₁.ne]
      have n2 : (z₁, p₁) ∉ ({(z₁, w), (w, z₁)} : Finset (V × V)) := by
        simp [hwp1.symm, p₁z₁.ne.symm, wz₁.ne.symm]
      have n3 : (z₁, w) ∉ ({(w, z₁)} : Finset (V × V)) := by
        simp [wz₁.ne.symm]
      rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_insert_of_notMem n3, card_singleton]
    have := card_le_card hsub
    have := hdisj p₂
    omega
  · -- Explicit C7: x - p₂ - z₂ - z₁ - w - z' - p' - x
    have hN2N1 : ∀ z ∈ N2 M x, ∀ p, M.Adj x p → z ≠ p := fun z hz p xp heq =>
      let ⟨_, q, xq, qz⟩ := (mem_N2_iff x z).mp hz
      tri x q p xq (heq ▸ qz) xp.symm
    have hz2_ne_z' : z₂ ≠ z' := fun h => hp'2 (uniqueCommon no4 hz₂x.symm xp' (h ▸ p'z').symm xp₂ p₂z₂.symm)
    have h_w_ne_z2 : w ≠ z₂ := by
      intro h
      have hz2z' : M.Adj z₂ z' := h ▸ wz'
      have hsub : ({(z₁, z₂), (z₂, z₁), (z₂, z'), (z', z₂)} : Finset (V × V)) ⊆ E2 M x := by
        intro q hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact (mem_E2_iff x (z₁, z₂)).mpr ⟨hz₁2, hz₂2, hz12⟩
        · exact (mem_E2_iff x (z₂, z₁)).mpr ⟨hz₂2, hz₁2, hz12.symm⟩
        · exact (mem_E2_iff x (z₂, z')).mpr ⟨hz₂2, hz'2, hz2z'⟩
        · exact (mem_E2_iff x (z', z₂)).mpr ⟨hz'2, hz₂2, hz2z'.symm⟩
      have hc4 : ({(z₁, z₂), (z₂, z₁), (z₂, z'), (z', z₂)} : Finset (V × V)).card = 4 := by
        have n1 : (z₁, z₂) ∉ ({(z₂, z₁), (z₂, z'), (z', z₂)} : Finset (V × V)) := by
          simp only [mem_insert, mem_singleton, Prod.mk.injEq]
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact hz12.ne h
          · exact hz12.ne h
          · exact hz'ne h.symm
        have n2 : (z₂, z₁) ∉ ({(z₂, z'), (z', z₂)} : Finset (V × V)) := by
          simp only [mem_insert, mem_singleton, Prod.mk.injEq]
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hz'ne h.symm
          · exact hz2z'.ne h
        have n3 : (z₂, z') ∉ ({(z', z₂)} : Finset (V × V)) := by
          simp only [mem_singleton, Prod.mk.injEq]
          rintro ⟨h, _⟩; exact hz2z'.ne h
        rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_insert_of_notMem n3, card_singleton]
      have := card_le_card hsub
      have := hdisj x
      omega
    exact no7 (cycle7_of_vertices
      xp₂ p₂z₂ hz12.symm wz₁.symm wz' p'z'.symm xp'.symm
      hz₂x.symm hz₁x.symm hwx.symm hz'x.symm
      (hN2N1 z₁ hz₁2 p₂ xp₂).symm hwp2.symm (hN2N1 z' hz'2 p₂ xp₂).symm (Ne.symm hp'2)
      h_w_ne_z2.symm hz2_ne_z' (hN2N1 z₂ hz₂2 p' xp')
      hz'ne.symm (hN2N1 z₁ hz₁2 p' xp')
      hwp')

set_option maxHeartbeats 800000 in
/-- In the disjoint-C5 regime (∀ y, |E2 M y| ≤ 2), any vertex x on a C5 satisfies c6Ord M x ≤ 14. -/
private lemma c6Ord_le_14_of_E2 (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (hdisj : ∀ y : V, (E2 M y).card ≤ 2) (x : V) (hE : 0 < (E2 M x).card) :
    c6Ord M x ≤ 14 := by
  obtain ⟨⟨z₁, z₂⟩, he⟩ := card_pos.mp hE
  obtain ⟨hz₁2, hz₂2, hz12⟩ := (mem_E2_iff x (z₁, z₂)).mp he
  have he' : (z₂, z₁) ∈ E2 M x := (mem_E2_iff x (z₂, z₁)).mpr ⟨hz₂2, hz₁2, hz12.symm⟩
  have hz1_ne_z2 : z₁ ≠ z₂ := hz12.ne
  let _ : Nonempty V := ⟨x⟩
  have hex : ∀ z : V, z ∈ N2 M x → ∃ p, M.Adj x p ∧ M.Adj p z := fun z hz =>
    ((mem_N2_iff x z).mp hz).2
  choose! par hpar using hex
  have par_eq : ∀ {z p}, z ∈ N2 M x → M.Adj x p → M.Adj p z → par z = p := by
    intro z p hz xp pz
    exact uniqueCommon no4 ((mem_N2_iff x z).mp hz).1.symm (hpar z hz).1 (hpar z hz).2.symm xp pz.symm
  have par_ne_w : ∀ {w}, w ∈ N3 M x → ∀ {a}, a ∈ D M x w → par a ≠ w := by
    intro w hw a ha hEq
    have hxp : M.Adj x w := hEq ▸ (hpar a (mem_inter.mp ha).2).1
    exact (disjoint_left.mp (N3_disjoint_N1 no4 x) hw) ((M.mem_neighborFinset _ _).mpr hxp)
  have par_inj : ∀ {w}, w ∈ N3 M x → ∀ {a b}, a ∈ D M x w → b ∈ D M x w → a ≠ b → par a ≠ par b := by
    intro w hw a b ha hb hab hpeq
    have wa := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
    have wb := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
    have pa := (hpar a (mem_inter.mp ha).2).2
    have pb : M.Adj (par a) b := hpeq ▸ (hpar b (mem_inter.mp hb).2).2
    exact no4 (shortSquare pa wa.symm wb pb.symm (par_ne_w hw ha) hab)
  have type2 : ∀ {w₁ w₂}, w₁ ∈ N3 M x → w₂ ∈ N3 M x → w₁ ≠ w₂ →
      ∀ {a b c}, a ∈ D M x w₁ → b ∈ D M x w₁ → b ∈ D M x w₂ → c ∈ D M x w₂ →
        a ≠ b → c ≠ b → par a = par c := by
    intro w₁ w₂ hw₁ hw₂ hwne a b c ha₁ hb₁ hb₂ hc₂ hab hcb
    by_contra hpac
    have ha2 := (mem_inter.mp ha₁).2
    have hc2 := (mem_inter.mp hc₂).2
    have wa₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha₁).1
    have wb₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₁).1
    have wb₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₂).1
    have wc₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hc₂).1
    exact noTrace tri no4 no8
      (hpar a ha2).1 (hpar a ha2).2 wa₁.symm wb₁ wb₂.symm wc₂ (hpar c hc2).2.symm (hpar c hc2).1.symm
      ((mem_N2_iff x a).mp ha2).1.symm (par_ne_w hw₁ ha₁) hab hwne hcb.symm
      (par_ne_w hw₂ hc₂).symm ((mem_N2_iff x c).mp hc2).1 (Ne.symm hpac)
  have type1 : ∀ {w₁ w₂}, w₁ ∈ N3 M x → w₂ ∈ N3 M x → w₁ ≠ w₂ →
      ∀ {a₁ b₁ a₂ b₂}, a₁ ∈ D M x w₁ → b₁ ∈ D M x w₁ → a₂ ∈ D M x w₂ → b₂ ∈ D M x w₂ →
        a₁ ≠ b₁ → par a₁ = par a₂ → par b₁ = par b₂ → a₁ = a₂ ∨ b₁ = b₂ := by
    intro w₁ w₂ hw₁ hw₂ hwne a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hab₁ hpa hpb
    by_contra! hne
    obtain ⟨ha_ne, hb_ne⟩ := hne
    have wa₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha₁).1
    have wb₁ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₁).1
    have wa₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp ha₂).1
    have wb₂ := (M.mem_neighborFinset _ _).mp (mem_inter.mp hb₂).1
    have pa₁ := (hpar a₁ (mem_inter.mp ha₁).2).2
    have pb₁ := (hpar b₁ (mem_inter.mp hb₁).2).2
    have pa₂ : M.Adj (par a₁) a₂ := hpa ▸ (hpar a₂ (mem_inter.mp ha₂).2).2
    have pb₂ : M.Adj (par b₁) b₂ := hpb ▸ (hpar b₂ (mem_inter.mp hb₂).2).2
    have ha₂b₂ : a₂ ≠ b₂ := fun h => par_inj hw₁ ha₁ hb₁ hab₁ (hpa.trans ((congrArg par h).trans hpb.symm))
    exact noTrace tri no4 no8
      pa₁ wa₁.symm wb₁ pb₁.symm pb₂ wb₂.symm wa₂ pa₂.symm
      (par_ne_w hw₁ ha₁) hab₁ (par_ne_w hw₁ hb₁).symm hb_ne
      (hpb ▸ par_ne_w hw₂ hb₂) ha₂b₂.symm (hpa ▸ par_ne_w hw₂ ha₂).symm ha_ne.symm
  have disj_of_ge3 : ∀ {w₀ w₁}, w₀ ∈ N3 M x → w₁ ∈ N3 M x → w₀ ≠ w₁ →
      3 ≤ (D M x w₀).card → 2 ≤ (D M x w₁).card → Disjoint (D M x w₀) (D M x w₁) := by
    intro w₀ w₁ hw₀ hw₁ hne h3 h2
    refine disjoint_left.mpr fun b hb₀ hb₁ => ?_
    have hpos1 : 0 < ((D M x w₁).erase b).card := by rw [card_erase_of_mem hb₁]; omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos1
    obtain ⟨hcb, hc₁⟩ := mem_erase.mp hc
    have h2' : 1 < ((D M x w₀).erase b).card := by rw [card_erase_of_mem hb₀]; omega
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := one_lt_card.mp h2'
    obtain ⟨ha₁b, ha₁₀⟩ := mem_erase.mp ha₁
    obtain ⟨ha₂b, ha₂₀⟩ := mem_erase.mp ha₂
    have h1 := type2 hw₀ hw₁ hne ha₁₀ hb₀ hb₁ hc₁ ha₁b hcb
    have h2 := type2 hw₀ hw₁ hne ha₂₀ hb₀ hb₁ hc₁ ha₂b hcb
    exact par_inj hw₀ ha₁₀ ha₂₀ ha12 (h1.trans h2.symm)
  let W := (N3 M x).filter fun w => 2 ≤ (D M x w).card
  let W3 := (N3 M x).filter fun w => 3 ≤ (D M x w).card
  have hz1_notW : ∀ w ∈ W, z₁ ∉ D M x w := fun w hw hmem =>
    not_mem_D_of_E2_disjoint tri no4 no7 hdisj he (mem_filter.mp hw).1 hmem (mem_filter.mp hw).2
  have hz2_notW : ∀ w ∈ W, z₂ ∉ D M x w := fun w hw hmem =>
    not_mem_D_of_E2_disjoint tri no4 no7 hdisj he' (mem_filter.mp hw).1 hmem (mem_filter.mp hw).2
  have hW3 : W3.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro w₁ hw₁ w₂ hw₂
    have getP (w : V) (hw : w ∈ W3) :
        ∃ P : Finset V, 3 ≤ P.card ∧
          ∀ p ∈ P, M.Adj x p ∧ p ≠ w ∧ ∃ z, z ≠ x ∧ M.Adj p z ∧ M.Adj z w := by
      have hw3 := (mem_filter.mp hw).1
      have h3 := (mem_filter.mp hw).2
      have hinj : Set.InjOn par (D M x w) := fun a ha b hb heq => by
        by_contra hne; exact par_inj hw3 ha hb hne heq
      refine ⟨(D M x w).image par, by rwa [card_image_of_injOn hinj], ?_⟩
      intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      have hz2 := (mem_inter.mp hz).2
      have zw := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz).1).symm
      exact ⟨(hpar z hz2).1, par_ne_w hw3 hz, z, ((mem_N2_iff x z).mp hz2).1, (hpar z hz2).2, zw⟩
    obtain ⟨P₁, hP₁, s₁⟩ := getP w₁ hw₁
    obtain ⟨P₂, hP₂, s₂⟩ := getP w₂ hw₂
    exact tripleUnique reg tri no4 no8 hP₁ hP₂ s₁ s₂
  have hc6_W : c6Ord M x = ∑ w ∈ W, (D M x w).card * ((D M x w).card - 1) := by
    rw [c6Ord, ← sum_filter_add_sum_filter_not (N3 M x) (fun w => 2 ≤ (D M x w).card)]
    have hzero : ∑ w ∈ (N3 M x).filter (fun w => ¬ 2 ≤ (D M x w).card),
        (D M x w).card * ((D M x w).card - 1) = 0 := by
      apply sum_eq_zero; intro w hw
      have hlt : (D M x w).card < 2 := Nat.lt_of_not_le (mem_filter.mp hw).2
      have : (D M x w).card = 0 ∨ (D M x w).card = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hzero, add_zero]
  have d_le_4 : ∀ w ∈ N3 M x, (D M x w).card ≤ 4 := fun w _ =>
    (card_le_card inter_subset_left).trans (by rw [card_neighborFinset_eq_degree, reg w])
  -- Helper: no edge in W_sub with both endpoints of deg >= 2
  have no_HH_gen : ∀ (Ws : Finset V), (∀ w ∈ Ws, w ∈ N3 M x ∧ (D M x w).card = 2) →
      ∀ w ∈ Ws, ∃ z ∈ D M x w, (Ws.filter fun w' => z ∈ D M x w').card ≤ 1 := by
    intro Ws hWs w hw
    by_contra hall; push Not at hall
    have hwN3 := (hWs w hw).1
    have hw2 := (hWs w hw).2
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (D M x w).card)
    have hpos_a : 0 < ((Ws.filter fun w' => a ∈ D M x w').erase w).card := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hw, ha⟩)]; have := hall a ha; omega
    obtain ⟨w₁, hw₁⟩ := card_pos.mp hpos_a
    obtain ⟨hw₁ne, hw₁f⟩ := mem_erase.mp hw₁
    have hw₁Ws := (mem_filter.mp hw₁f).1
    have ha₁ := (mem_filter.mp hw₁f).2
    have hpos_b : 0 < ((Ws.filter fun w' => b ∈ D M x w').erase w).card := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hw, hb⟩)]; have := hall b hb; omega
    obtain ⟨w₂, hw₂⟩ := card_pos.mp hpos_b
    obtain ⟨hw₂ne, hw₂f⟩ := mem_erase.mp hw₂
    have hw₂Ws := (mem_filter.mp hw₂f).1
    have hb₂ := (mem_filter.mp hw₂f).2
    have hpos_c1 : 0 < ((D M x w₁).erase a).card := by rw [card_erase_of_mem ha₁, (hWs w₁ hw₁Ws).2]; omega
    obtain ⟨c₁, hc₁⟩ := card_pos.mp hpos_c1
    obtain ⟨hc₁a, hc₁D⟩ := mem_erase.mp hc₁
    have hpos_c2 : 0 < ((D M x w₂).erase b).card := by rw [card_erase_of_mem hb₂, (hWs w₂ hw₂Ws).2]; omega
    obtain ⟨c₂, hc₂⟩ := card_pos.mp hpos_c2
    obtain ⟨hc₂b, hc₂D⟩ := mem_erase.mp hc₂
    have hpc1 : par c₁ = par b := type2 (hWs w₁ hw₁Ws).1 hwN3 hw₁ne hc₁D ha₁ ha hb hc₁a hab.symm
    have hpc2 : par c₂ = par a := type2 (hWs w₂ hw₂Ws).1 hwN3 hw₂ne hc₂D hb₂ hb ha hc₂b hab
    have hw12 : w₁ ≠ w₂ := by
      intro rfl
      exact hw₁ne (uniqueCommon no4 hab
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha₁).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb₂).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1).symm)
    have hca : a ≠ c₂ := by
      intro rfl
      exact hw₂ne (uniqueCommon no4 hab
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hc₂D).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb₂).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1).symm)
    have hcb : c₁ ≠ b := by
      intro rfl
      exact hw₁ne (uniqueCommon no4 hab
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha₁).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hc₁D).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp ha).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hb).1).symm)
    rcases type1 (hWs w₁ hw₁Ws).1 (hWs w₂ hw₂Ws).1 hw12 ha₁ hc₁D hc₂D hb₂ hc₁a.symm hpc2.symm hpc1 with h | h
    · exact hca h
    · exact hcb h
  by_cases hW3ne : W3.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hW3ne
    have hw₀_N3 := (mem_filter.mp hw₀).1
    have hw₀_3 := (mem_filter.mp hw₀).2
    have hw₀_W : w₀ ∈ W := mem_filter.mpr ⟨hw₀_N3, by omega⟩
    have hW_other : ∀ w ∈ W.erase w₀, (D M x w).card = 2 := by
      intro w hw
      obtain ⟨hne, hwW⟩ := mem_erase.mp hw
      have hge := (mem_filter.mp hwW).2
      have hlt : (D M x w).card < 3 := by
        by_contra h3
        exact hne (card_le_one.mp hW3 w (mem_filter.mpr ⟨(mem_filter.mp hwW).1, by omega⟩) w₀ hw₀)
      omega
    have hle4 := d_le_4 w₀ hw₀_N3
    rcases (show (D M x w₀).card = 4 ∨ (D M x w₀).card = 3 by omega) with h4 | h3
    · -- Quadruple: W = {w₀}, c6Ord = 12 ≤ 14
      have hWe : W.erase w₀ = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro w₁ hw₁
        obtain ⟨hne, hw₁W⟩ := mem_erase.mp hw₁
        have hw₁N3 := (mem_filter.mp hw₁W).1
        have hw₁2 := (mem_filter.mp hw₁W).2
        obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := one_lt_card.mp (by omega : 1 < (D M x w₁).card)
        have hP : (D M x w₀).image par = M.neighborFinset x := by
          apply eq_of_subset_of_card_le
          · intro p hp
            obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
            exact (M.mem_neighborFinset _ _).mpr (hpar z (mem_inter.mp hz).2).1
          · have hinj : Set.InjOn par (D M x w₀) := fun a ha b hb heq => by
              by_contra h; exact par_inj hw₀_N3 ha hb h heq
            rw [card_image_of_injOn hinj, h4, card_neighborFinset_eq_degree, reg x]
        have ha₂p : par a₂ ∈ (D M x w₀).image par := by
          rw [hP]; exact (M.mem_neighborFinset _ _).mpr (hpar a₂ (mem_inter.mp ha₂).2).1
        have hb₂p : par b₂ ∈ (D M x w₀).image par := by
          rw [hP]; exact (M.mem_neighborFinset _ _).mpr (hpar b₂ (mem_inter.mp hb₂).2).1
        obtain ⟨a₁, ha₁, hpa⟩ := mem_image.mp ha₂p
        obtain ⟨b₁, hb₁, hpb⟩ := mem_image.mp hb₂p
        have hab₁ : a₁ ≠ b₁ := fun h => par_inj hw₁N3 ha₂ hb₂ hab₂ (hpa.symm.trans ((congrArg par h).trans hpb))
        have hd := disj_of_ge3 hw₀_N3 hw₁N3 hne.symm hw₀_3 hw₁2
        rcases type1 hw₀_N3 hw₁N3 hne.symm ha₁ hb₁ ha₂ hb₂ hab₁ hpa hpb with rfl | rfl
        · exact disjoint_left.mp hd ha₁ ha₂
        · exact disjoint_left.mp hd hb₁ hb₂
      rw [hc6_W, ← sum_erase_add _ _ hw₀_W, hWe, sum_empty, zero_add, h4]; omega
    · -- Triple: d(w₀) = 3, show (W.erase w₀).card ≤ 4 so c6Ord ≤ 6 + 8 = 14
      have hP0_sub : (D M x w₀).image par ⊆ M.neighborFinset x := by
        intro p hp; obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
        exact (M.mem_neighborFinset _ _).mpr (hpar z (mem_inter.mp hz).2).1
      have hP0_card : ((D M x w₀).image par).card = 3 := by
        have hinj : Set.InjOn par (D M x w₀) := fun a ha b hb heq => by
          by_contra h; exact par_inj hw₀_N3 ha hb h heq
        rw [card_image_of_injOn hinj, h3]
      have hrem_card : (M.neighborFinset x \ (D M x w₀).image par).card = 1 := by
        rw [card_sdiff, inter_eq_left.mpr hP0_sub, hP0_card, card_neighborFinset_eq_degree, reg x]
      obtain ⟨p₀, hp₀_eq⟩ := card_eq_one.mp hrem_card
      have hp₀_mem : p₀ ∈ M.neighborFinset x \ (D M x w₀).image par := by rw [hp₀_eq]; simp
      have hp₀_N1 : p₀ ∈ M.neighborFinset x := (mem_sdiff.mp hp₀_mem).1
      let Sp0 := (M.neighborFinset p₀).erase x
      have hSp0_card : Sp0.card = 3 := by
        rw [show Sp0 = _ from rfl, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr
          ((M.mem_neighborFinset _ _).mp hp₀_N1).symm), card_neighborFinset_eq_degree, reg p₀]
      have hits_Sp0 : ∀ w₁ ∈ W.erase w₀, ∃ u ∈ Sp0, u ∈ D M x w₁ := by
        intro w₁ hw₁
        obtain ⟨hne, hw₁W⟩ := mem_erase.mp hw₁
        have hw₁N3 := (mem_filter.mp hw₁W).1
        have hw₁2 := (mem_filter.mp hw₁W).2
        obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := one_lt_card.mp (by omega : 1 < (D M x w₁).card)
        by_contra hnone; push Not at hnone
        have not_p0 : ∀ z ∈ D M x w₁, par z ≠ p₀ := fun z hz hzp =>
          hnone z (mem_erase.mpr ⟨((mem_N2_iff x z).mp (mem_inter.mp hz).2).1,
            (M.mem_neighborFinset _ _).mpr (hzp ▸ (hpar z (mem_inter.mp hz).2).2)⟩) hz
        have in_P0 : ∀ z ∈ D M x w₁, par z ∈ (D M x w₀).image par := by
          intro z hz; by_contra hnot
          have hmem : par z ∈ M.neighborFinset x \ (D M x w₀).image par :=
            mem_sdiff.mpr ⟨(M.mem_neighborFinset _ _).mpr (hpar z (mem_inter.mp hz).2).1, hnot⟩
          rw [hp₀_eq, mem_singleton] at hmem; exact not_p0 z hz hmem
        obtain ⟨a₁, ha₁, hpa⟩ := mem_image.mp (in_P0 a₂ ha₂)
        obtain ⟨b₁, hb₁, hpb⟩ := mem_image.mp (in_P0 b₂ hb₂)
        have hab₁ : a₁ ≠ b₁ := fun h => par_inj hw₁N3 ha₂ hb₂ hab₂ (hpa.symm.trans ((congrArg par h).trans hpb))
        have hd := disj_of_ge3 hw₀_N3 hw₁N3 hne.symm hw₀_3 hw₁2
        rcases type1 hw₀_N3 hw₁N3 hne.symm ha₁ hb₁ ha₂ hb₂ hab₁ hpa hpb with rfl | rfl
        · exact disjoint_left.mp hd ha₁ ha₂
        · exact disjoint_left.mp hd hb₁ hb₂
      have cap_u : ∀ u ∈ Sp0, ((W.erase w₀).filter fun w₁ => u ∈ D M x w₁).card ≤ 2 := by
        intro u hu
        let F := (W.erase w₀).filter fun w₁ => u ∈ D M x w₁
        by_cases hF : F.Nonempty
        · obtain ⟨w_ref, hw_ref⟩ := hF
          have hw_ref_e := (mem_filter.mp hw_ref).1
          have hu_ref := (mem_filter.mp hw_ref).2
          have hw_ref_N3 := (mem_filter.mp (mem_erase.mp hw_ref_e).2).1
          have hpos_ref : 0 < ((D M x w_ref).erase u).card := by rw [card_erase_of_mem hu_ref, hW_other w_ref hw_ref_e]; omega
          obtain ⟨v_ref, hv_ref⟩ := card_pos.mp hpos_ref
          obtain ⟨hv_ne, hv_D⟩ := mem_erase.mp hv_ref
          let q := par v_ref
          have hq_P0 : q ∈ (D M x w₀).image par := by
            by_contra hnot
            have hmem : q ∈ M.neighborFinset x \ (D M x w₀).image par :=
              mem_sdiff.mpr ⟨(M.mem_neighborFinset _ _).mpr (hpar v_ref (mem_inter.mp hv_D).2).1, hnot⟩
            rw [hp₀_eq, mem_singleton] at hmem
            have hpu : par u = p₀ := par_eq (mem_inter.mp hu_ref).2 ((M.mem_neighborFinset _ _).mp hp₀_N1)
              ((M.mem_neighborFinset _ _).mp (mem_erase.mp hu).2)
            exact par_inj hw_ref_N3 hv_D hu_ref hv_ne (hmem.trans hpu.symm)
          obtain ⟨z₀, hz₀, hz₀q⟩ := mem_image.mp hq_P0
          have hex_other : ∀ w₁ ∈ F, ∃ v ∈ ((M.neighborFinset q).erase x).erase z₀, v ∈ D M x w₁ ∧ v ≠ u := by
            intro w₁ hw₁
            have hw₁_e := (mem_filter.mp hw₁).1
            have hu₁ := (mem_filter.mp hw₁).2
            have hw₁_N3 := (mem_filter.mp (mem_erase.mp hw₁_e).2).1
            have hw₁_2 := (mem_filter.mp (mem_erase.mp hw₁_e).2).2
            have hpos1 : 0 < ((D M x w₁).erase u).card := by rw [card_erase_of_mem hu₁]; omega
            obtain ⟨v, hv⟩ := card_pos.mp hpos1
            obtain ⟨hvu, hvD⟩ := mem_erase.mp hv
            have hpv : par v = q := by
              by_cases heq : w₁ = w_ref
              · subst heq
                have hcard2 := hW_other w₁ hw₁_e
                have hsub : ({u, v, v_ref} : Finset V) ⊆ D M x w₁ := by
                  intro t ht; simp only [mem_insert, mem_singleton] at ht
                  rcases ht with rfl | rfl | rfl <;> assumption
                by_cases hvv : v = v_ref
                · rw [hvv]
                · have : ({u, v, v_ref} : Finset V).card = 3 := by
                    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                    · simp [hvv]
                    · simp [hvu.symm, hv_ne.symm]
                  have := card_le_card hsub; omega
              · exact type2 hw₁_N3 hw_ref_N3 heq hvD hu₁ hu_ref hv_D hvu hv_ne
            have hv_ne_z0 : v ≠ z₀ := fun h =>
              disjoint_left.mp (disj_of_ge3 hw₀_N3 hw₁_N3 (mem_erase.mp hw₁_e).1.symm hw₀_3 hw₁_2) hz₀ (h ▸ hvD)
            have hv2 := (mem_inter.mp hvD).2
            refine ⟨v, mem_erase.mpr ⟨hv_ne_z0, mem_erase.mpr ⟨((mem_N2_iff x v).mp hv2).1,
              (M.mem_neighborFinset _ _).mpr (hpv ▸ (hpar v hv2).2)⟩⟩, hvD, hvu⟩
          choose! f hf using hex_other
          have hfinj : Set.InjOn f F := by
            intro w₁ hw₁ w₂ hw₂ hfeq
            have hu₁ := (mem_filter.mp hw₁).2; have hu₂ := (mem_filter.mp hw₂).2
            have hv₁ := (hf w₁ hw₁).2.1; have hv₂ := (hf w₂ hw₂).2.1
            rw [← hfeq] at hv₂
            exact uniqueCommon no4 (hf w₁ hw₁).2.2
              ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv₁).1).symm
              ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu₁).1).symm
              ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv₂).1).symm
              ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu₂).1).symm
          have hsub : F.image f ⊆ ((M.neighborFinset q).erase x).erase z₀ := by
            intro v hv; obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp hv; exact (hf w₁ hw₁).1
          have hcard_tgt : (((M.neighborFinset q).erase x).erase z₀).card = 2 := by
            have hz0_2 := (mem_inter.mp hz₀).2
            rw [card_erase_of_mem (mem_erase.mpr ⟨((mem_N2_iff x z₀).mp hz0_2).1,
                  (M.mem_neighborFinset _ _).mpr (hz₀q ▸ (hpar z₀ hz0_2).2)⟩),
                card_erase_of_mem ((M.mem_neighborFinset _ _).mpr (hpar v_ref (mem_inter.mp hv_D).2).1.symm),
                card_neighborFinset_eq_degree, reg q]
          rw [← card_image_of_injOn hfinj]
          exact (card_le_card hsub).trans hcard_tgt.le
        · show F.card ≤ 2; rw [not_nonempty_iff_eq_empty.mp hF]; simp
      have hWe_le4 : (W.erase w₀).card ≤ 4 := by
        by_cases hzSp : z₁ ∈ Sp0 ∨ z₂ ∈ Sp0
        · -- Subcase A: one of z₁, z₂ is in Sp0, so its fiber is empty; remaining 2 vertices have cap ≤ 2
          obtain ⟨z_ex, hz_ex_Sp, hz_ex_notW⟩ : ∃ z ∈ Sp0, ∀ w ∈ W, z ∉ D M x w := by
            rcases hzSp with h1 | h2
            · exact ⟨z₁, h1, hz1_notW⟩
            · exact ⟨z₂, h2, hz2_notW⟩
          have hsub : W.erase w₀ ⊆ (Sp0.erase z_ex).biUnion (fun u => (W.erase w₀).filter fun w₁ => u ∈ D M x w₁) := by
            intro w₁ hw₁
            obtain ⟨u, hu, huD⟩ := hits_Sp0 w₁ hw₁
            have hne : u ≠ z_ex := fun h => hz_ex_notW w₁ (mem_erase.mp hw₁).2 (h ▸ huD)
            exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hne, hu⟩, mem_filter.mpr ⟨hw₁, huD⟩⟩
          calc (W.erase w₀).card
              ≤ ((Sp0.erase z_ex).biUnion (fun u => (W.erase w₀).filter fun w₁ => u ∈ D M x w₁)).card := card_le_card hsub
            _ ≤ ∑ u ∈ Sp0.erase z_ex, ((W.erase w₀).filter fun w₁ => u ∈ D M x w₁).card := card_biUnion_le
            _ ≤ ∑ _ ∈ Sp0.erase z_ex, (2 : ℕ) := sum_le_sum fun u hu => cap_u u (mem_erase.mp hu).2
            _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hz_ex_Sp, hSp0_card]
        · -- Subcase B: neither z₁ nor z₂ is in Sp0, so both lie in B_full = N2 \ (Sp0 ∪ D w₀)
          push Not at hzSp
          let We := W.erase w₀
          let B := ((N2 M x \ Sp0) \ D M x w₀) \ ({z₁, z₂} : Finset V)
          have hSp0_sub : Sp0 ⊆ N2 M x := fun z hz =>
            (mem_N2_iff x z).mpr ⟨(mem_erase.mp hz).1, p₀, (M.mem_neighborFinset _ _).mp hp₀_N1,
              (M.mem_neighborFinset _ _).mp (mem_erase.mp hz).2⟩
          have hDw0_sub : D M x w₀ ⊆ N2 M x \ Sp0 := by
            intro z hz
            refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2, fun hzS => ?_⟩
            have hpu : par z = p₀ := par_eq (mem_inter.mp hz).2 ((M.mem_neighborFinset _ _).mp hp₀_N1)
              ((M.mem_neighborFinset _ _).mp (mem_erase.mp hzS).2)
            exact (mem_sdiff.mp hp₀_mem).2 (hpu ▸ mem_image_of_mem par hz)
          have hz12_sub : ({z₁, z₂} : Finset V) ⊆ (N2 M x \ Sp0) \ D M x w₀ := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz₁2, hzSp.1⟩, hz1_notW w₀ hw₀_W⟩
            · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hz₂2, hzSp.2⟩, hz2_notW w₀ hw₀_W⟩
          have hB_card : B.card = 4 := by
            have h1 : (N2 M x \ Sp0).card = 9 := by
              rw [card_sdiff, inter_eq_left.mpr hSp0_sub, N2_card reg no4 x, hSp0_card]
            have h2 : ((N2 M x \ Sp0) \ D M x w₀).card = 6 := by
              rw [card_sdiff, inter_eq_left.mpr hDw0_sub, h1, h3]
            rw [show B = _ from rfl, card_sdiff, inter_eq_left.mpr hz12_sub, h2, card_pair hz1_ne_z2]
          -- Every w₁ ∈ We has 1 endpoint in Sp0 and 1 endpoint in B
          have hWe_bipart : ∀ w₁ ∈ We, (D M x w₁ ∩ Sp0).card = 1 ∧ (D M x w₁ ∩ B).card = 1 := by
            intro w₁ hw₁
            obtain ⟨hne, hw₁W⟩ := mem_erase.mp hw₁
            have hw₁N3 := (mem_filter.mp hw₁W).1
            have hw₁2 := hW_other w₁ hw₁
            obtain ⟨u, huS, huD⟩ := hits_Sp0 w₁ hw₁
            have hpos : 0 < ((D M x w₁).erase u).card := by rw [card_erase_of_mem huD, hw₁2]; omega
            obtain ⟨v, hv⟩ := card_pos.mp hpos
            obtain ⟨hvu, hvD⟩ := mem_erase.mp hv
            have hpu : par u = p₀ := par_eq (mem_inter.mp huD).2 ((M.mem_neighborFinset _ _).mp hp₀_N1)
              ((M.mem_neighborFinset _ _).mp (mem_erase.mp huS).2)
            have hv_notS : v ∉ Sp0 := fun hvS => by
              have hpv : par v = p₀ := par_eq (mem_inter.mp hvD).2 ((M.mem_neighborFinset _ _).mp hp₀_N1)
                ((M.mem_neighborFinset _ _).mp (mem_erase.mp hvS).2)
              exact par_inj hw₁N3 hvD huD hvu (hpv.trans hpu.symm)
            have hv_notDw0 : v ∉ D M x w₀ := fun h =>
              disjoint_left.mp (disj_of_ge3 hw₀_N3 hw₁N3 hne.symm hw₀_3 (by omega)) h hvD
            have hv_not12 : v ∉ ({z₁, z₂} : Finset V) := by
              simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
              · exact hz1_notW w₁ hw₁W hvD
              · exact hz2_notW w₁ hw₁W hvD
            have hvB : v ∈ B := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hvD).2, hv_notS⟩, hv_notDw0⟩, hv_not12⟩
            have hDw1_eq : D M x w₁ = {u, v} := by
              apply (eq_of_subset_of_card_le ?_ (by rw [hw₁2, card_pair hvu.symm])).symm
              intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
            have hu_notB : u ∉ B := fun h => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp h).1).1).2 huS
            constructor
            · have : D M x w₁ ∩ Sp0 = {u} := by
                ext t; rw [hDw1_eq]; simp only [mem_inter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, htS⟩
                  · rfl
                  · exact (hv_notS htS).elim
                · rintro rfl; exact ⟨Or.inl rfl, huS⟩
              rw [this, card_singleton]
            · have : D M x w₁ ∩ B = {v} := by
                ext t; rw [hDw1_eq]; simp only [mem_inter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, htB⟩
                  · exact (hu_notB htB).elim
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, hvB⟩
              rw [this, card_singleton]
          let degWe (z : V) : ℕ := (We.filter fun w => z ∈ D M x w).card
          let H_S := Sp0.filter fun z => 2 ≤ degWe z
          let L_S := Sp0.filter fun z => degWe z ≤ 1
          let H_B := B.filter fun z => 2 ≤ degWe z
          let L_B := B.filter fun z => degWe z ≤ 1
          have hS_sp : H_S.card + L_S.card = 3 := by
            have := card_filter_add_card_filter_not (s := Sp0) (fun z => 2 ≤ degWe z)
            have heq : Sp0.filter (fun z => ¬ 2 ≤ degWe z) = L_S := filter_congr fun _ _ => by omega
            rw [heq, hSp0_card] at this; exact this
          have hB_sp : H_B.card + L_B.card = 4 := by
            have := card_filter_add_card_filter_not (s := B) (fun z => 2 ≤ degWe z)
            have heq : B.filter (fun z => ¬ 2 ≤ degWe z) = L_B := filter_congr fun _ _ => by omega
            rw [heq, hB_card] at this; exact this
          let W_HL := We.filter fun w => (D M x w ∩ H_S).Nonempty
          let W_LH := We.filter fun w => (D M x w ∩ H_B).Nonempty
          let W_LL := We.filter fun w => ¬ (D M x w ∩ H_S).Nonempty ∧ ¬ (D M x w ∩ H_B).Nonempty
          have hdisj_HL_LH : Disjoint W_HL W_LH := by
            refine disjoint_left.mpr fun w hw1 hw2 => ?_
            have hwWe := (mem_filter.mp hw1).1
            obtain ⟨u, hu⟩ := (mem_filter.mp hw1).2
            obtain ⟨v, hv⟩ := (mem_filter.mp hw2).2
            have huD := (mem_inter.mp hu).1; have huH := (mem_filter.mp (mem_inter.mp hu).2).2
            have hvD := (mem_inter.mp hv).1; have hvH := (mem_filter.mp (mem_inter.mp hv).2).2
            have huv : u ≠ v := fun h =>
              (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hv).2).1).1).1).2
                (h ▸ (mem_filter.mp (mem_inter.mp hu).2).1)
            have hDw_eq : D M x w = {u, v} := by
              apply (eq_of_subset_of_card_le ?_ (by rw [hW_other w hwWe, card_pair huv])).symm
              intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
            obtain ⟨z, hzD, hz1⟩ := no_HH_gen We (fun w' hw' => ⟨(mem_filter.mp (mem_erase.mp hw').2).1, hW_other w' hw'⟩) w hwWe
            change degWe z ≤ 1 at hz1
            rw [hDw_eq] at hzD; simp only [mem_insert, mem_singleton] at hzD
            rcases hzD with rfl | rfl <;> omega
          have hWe_part : W_HL.card + W_LH.card + W_LL.card = We.card := by
            have h12 : Disjoint (W_HL ∪ W_LH) W_LL := disjoint_left.mpr fun w hw1 hw2 => by
              rcases mem_union.mp hw1 with h | h
              · exact (mem_filter.mp hw2).2.1 (mem_filter.mp h).2
              · exact (mem_filter.mp hw2).2.2 (mem_filter.mp h).2
            have hun : (W_HL ∪ W_LH) ∪ W_LL = We := by
              ext w; simp only [W_HL, W_LH, W_LL, mem_union, mem_filter]; tauto
            rw [← hun, card_union_of_disjoint h12, card_union_of_disjoint hdisj_HL_LH]
          have h_inc : ∀ (S : Finset V), ∑ w ∈ We, (D M x w ∩ S).card = ∑ z ∈ S, degWe z := by
            intro S
            have hl : ∀ w ∈ We, (D M x w ∩ S).card = (S.bipartiteAbove (fun w z => z ∈ D M x w) w).card := by
              intro w _; congr 1; ext z; simp [Finset.bipartiteAbove, and_comm]
            have hr : ∀ z ∈ S, degWe z = (We.bipartiteBelow (fun w z => z ∈ D M x w) z).card := fun _ _ => rfl
            rw [sum_congr rfl hl, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, sum_congr rfl hr]
          have ha_le : W_HL.card ≤ 2 * H_S.card := by
            calc W_HL.card = ∑ _ ∈ W_HL, (1 : ℕ) := by simp
              _ ≤ ∑ w ∈ W_HL, (D M x w ∩ H_S).card := sum_le_sum fun w hw => card_pos.mpr (mem_filter.mp hw).2
              _ ≤ ∑ w ∈ We, (D M x w ∩ H_S).card := sum_le_sum_of_subset (filter_subset _ _)
              _ = ∑ z ∈ H_S, degWe z := h_inc H_S
              _ ≤ ∑ _ ∈ H_S, (2 : ℕ) := sum_le_sum fun z hz => cap_u z (mem_filter.mp hz).1
              _ = 2 * H_S.card := by simp [mul_comm]
          have hb_le : W_LH.card ≤ 3 * H_B.card := by
            have hdeg_le3 : ∀ z ∈ H_B, degWe z ≤ 3 := fun z _ => by
              have hsub : We.filter (fun w => z ∈ D M x w) ⊆ Sp0.biUnion (fun u => We.filter fun w => u ∈ D M x w ∧ z ∈ D M x w) := by
                intro w hw
                obtain ⟨u, huS, huD⟩ := hits_Sp0 w (mem_filter.mp hw).1
                exact mem_biUnion.mpr ⟨u, huS, mem_filter.mpr ⟨(mem_filter.mp hw).1, huD, (mem_filter.mp hw).2⟩⟩
              calc degWe z ≤ (Sp0.biUnion (fun u => We.filter fun w => u ∈ D M x w ∧ z ∈ D M x w)).card := card_le_card hsub
                _ ≤ ∑ u ∈ Sp0, (We.filter fun w => u ∈ D M x w ∧ z ∈ D M x w).card := card_biUnion_le
                _ ≤ ∑ _ ∈ Sp0, (1 : ℕ) := sum_le_sum fun u hu => card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => by
                    have hne : u ≠ z := fun h =>
                      (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp ‹z ∈ H_B›).1).1).1).2 (h ▸ hu)
                    exact uniqueCommon no4 hne
                      ((M.mem_neighborFinset _ _).mp (mem_inter.mp (mem_filter.mp hw₁).2.1).1).symm
                      ((M.mem_neighborFinset _ _).mp (mem_inter.mp (mem_filter.mp hw₁).2.2).1).symm
                      ((M.mem_neighborFinset _ _).mp (mem_inter.mp (mem_filter.mp hw₂).2.1).1).symm
                      ((M.mem_neighborFinset _ _).mp (mem_inter.mp (mem_filter.mp hw₂).2.2).1).symm
                _ = 3 := by simp [hSp0_card]
            calc W_LH.card = ∑ _ ∈ W_LH, (1 : ℕ) := by simp
              _ ≤ ∑ w ∈ W_LH, (D M x w ∩ H_B).card := sum_le_sum fun w hw => card_pos.mpr (mem_filter.mp hw).2
              _ ≤ ∑ w ∈ We, (D M x w ∩ H_B).card := sum_le_sum_of_subset (filter_subset _ _)
              _ = ∑ z ∈ H_B, degWe z := h_inc H_B
              _ ≤ ∑ _ ∈ H_B, (3 : ℕ) := sum_le_sum hdeg_le3
              _ = 3 * H_B.card := by simp [mul_comm]
          have hac_le : W_HL.card + W_LL.card ≤ L_B.card := by
            have hdisj_ac : Disjoint W_HL W_LL := disjoint_left.mpr fun w h1 h2 =>
              (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
            have h1 : ∀ w ∈ W_HL ∪ W_LL, 1 ≤ (D M x w ∩ L_B).card := by
              intro w hw
              have hwWe : w ∈ We := by rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
              have hnotHB : ¬ (D M x w ∩ H_B).Nonempty := by
                rcases mem_union.mp hw with h | h
                · intro hHB; exact disjoint_left.mp hdisj_HL_LH h (mem_filter.mpr ⟨hwWe, hHB⟩)
                · exact (mem_filter.mp h).2.2
              obtain ⟨v, hv⟩ := card_pos.mp (by rw [(hWe_bipart w hwWe).2]; omega)
              refine card_pos.mpr ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨(mem_inter.mp hv).2, ?_⟩⟩⟩
              by_contra h2; exact hnotHB ⟨v, mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨(mem_inter.mp hv).2, Nat.succ_le_of_lt (Nat.lt_of_not_ge h2)⟩⟩⟩
            calc W_HL.card + W_LL.card = (W_HL ∪ W_LL).card := (card_union_of_disjoint hdisj_ac).symm
              _ = ∑ _ ∈ W_HL ∪ W_LL, (1 : ℕ) := by simp
              _ ≤ ∑ w ∈ W_HL ∪ W_LL, (D M x w ∩ L_B).card := sum_le_sum h1
              _ ≤ ∑ w ∈ We, (D M x w ∩ L_B).card := sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
              _ = ∑ z ∈ L_B, degWe z := h_inc L_B
              _ ≤ ∑ _ ∈ L_B, (1 : ℕ) := sum_le_sum fun z hz => (mem_filter.mp hz).2
              _ = L_B.card := by simp
          have hbc_le : W_LH.card + W_LL.card ≤ L_S.card := by
            have hdisj_bc : Disjoint W_LH W_LL := disjoint_left.mpr fun w h1 h2 =>
              (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
            have h1 : ∀ w ∈ W_LH ∪ W_LL, 1 ≤ (D M x w ∩ L_S).card := by
              intro w hw
              have hwWe : w ∈ We := by rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
              have hnotHS : ¬ (D M x w ∩ H_S).Nonempty := by
                rcases mem_union.mp hw with h | h
                · intro hHS; exact disjoint_left.mp hdisj_HL_LH (mem_filter.mpr ⟨hwWe, hHS⟩) h
                · exact (mem_filter.mp h).2.1
              obtain ⟨u, hu⟩ := card_pos.mp (by rw [(hWe_bipart w hwWe).1]; omega)
              refine card_pos.mpr ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨(mem_inter.mp hu).2, ?_⟩⟩⟩
              by_contra h2; exact hnotHS ⟨u, mem_inter.mpr ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨(mem_inter.mp hu).2, Nat.succ_le_of_lt (Nat.lt_of_not_ge h2)⟩⟩⟩
            calc W_LH.card + W_LL.card = (W_LH ∪ W_LL).card := (card_union_of_disjoint hdisj_bc).symm
              _ = ∑ _ ∈ W_LH ∪ W_LL, (1 : ℕ) := by simp
              _ ≤ ∑ w ∈ W_LH ∪ W_LL, (D M x w ∩ L_S).card := sum_le_sum h1
              _ ≤ ∑ w ∈ We, (D M x w ∩ L_S).card := sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
              _ = ∑ z ∈ L_S, degWe z := h_inc L_S
              _ ≤ ∑ _ ∈ L_S, (1 : ℕ) := sum_le_sum fun z hz => (mem_filter.mp hz).2
              _ = L_S.card := by simp
          have hfin : We.card ≤ 4 := by
            have := hS_sp; have := hB_sp; have := hWe_part; have := ha_le; have := hb_le; have := hac_le; have := hbc_le
            clear_value W We Sp0 B H_S L_S H_B L_B W_HL W_LH W_LL degWe
            omega
          exact hfin
      rw [hc6_W, ← sum_erase_add _ _ hw₀_W, h3]
      have hsum2 : ∑ w ∈ W.erase w₀, (D M x w).card * ((D M x w).card - 1) = (W.erase w₀).card * 2 := by
        rw [sum_const_nat (m := 2) (fun w hw => by rw [hW_other w hw])]
      rw [hsum2]; omega
  · -- Case 3: W3 = ∅, every w ∈ W has d(w) = 2; active N2 vertices = N2 \ {z₁, z₂} has card 10
    have hW_2 : ∀ w ∈ W, (D M x w).card = 2 := by
      intro w hw
      have hge := (mem_filter.mp hw).2
      have hlt : (D M x w).card < 3 := by
        by_contra h3
        exact hW3ne ⟨w, mem_filter.mpr ⟨(mem_filter.mp hw).1, by omega⟩⟩
      omega
    let Act := N2 M x \ ({z₁, z₂} : Finset V)
    have hAct_card : Act.card = 10 := by
      have hsub : ({z₁, z₂} : Finset V) ⊆ N2 M x := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      rw [show Act = _ from rfl, card_sdiff, inter_eq_left.mpr hsub, N2_card reg no4 x, card_pair hz1_ne_z2]
    have hD_sub_Act : ∀ w ∈ W, D M x w ⊆ Act := by
      intro w hw z hz
      refine mem_sdiff.mpr ⟨(mem_inter.mp hz).2, ?_⟩
      simp only [mem_insert, mem_singleton]; rintro (rfl | rfl)
      · exact hz1_notW w hw hz
      · exact hz2_notW w hw hz
    let degW (z : V) : ℕ := (W.filter fun w => z ∈ D M x w).card
    let H := Act.filter fun z => 2 ≤ degW z
    let L := Act.filter fun z => degW z ≤ 1
    have hHL_card : H.card + L.card = 10 := by
      have hsp := card_filter_add_card_filter_not (s := Act) (fun z => 2 ≤ degW z)
      have heq : Act.filter (fun z => ¬ 2 ≤ degW z) = L := filter_congr fun _ _ => by omega
      rw [heq, hAct_card] at hsp; exact hsp
    have hH_le3 : ∀ z ∈ H, degW z ≤ 3 := by
      intro z hz
      let F := W.filter fun w => z ∈ D M x w
      have hF : F.Nonempty := card_pos.mp (by have := (mem_filter.mp hz).2; change 2 ≤ F.card at this; omega)
      obtain ⟨w_ref, hw_ref⟩ := hF
      have hw_ref_W := (mem_filter.mp hw_ref).1
      have hz_ref := (mem_filter.mp hw_ref).2
      have hpos : 0 < ((D M x w_ref).erase z).card := by rw [card_erase_of_mem hz_ref, hW_2 w_ref hw_ref_W]; omega
      obtain ⟨v_ref, hv_ref⟩ := card_pos.mp hpos
      obtain ⟨hv_ne, hv_D⟩ := mem_erase.mp hv_ref
      let q := par v_ref
      have hex_other : ∀ w ∈ F, ∃ v ∈ (M.neighborFinset q).erase x, v ∈ D M x w ∧ v ≠ z := by
        intro w hw
        have hwW := (mem_filter.mp hw).1; have hzw := (mem_filter.mp hw).2
        have hpos1 : 0 < ((D M x w).erase z).card := by rw [card_erase_of_mem hzw, hW_2 w hwW]; omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos1
        obtain ⟨hvz, hvD⟩ := mem_erase.mp hv
        have hpv : par v = q := by
          by_cases heq : w = w_ref
          · subst heq
            have hsub : ({z, v, v_ref} : Finset V) ⊆ D M x w := by
              intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
            by_cases hvv : v = v_ref
            · rw [hvv]
            · have : ({z, v, v_ref} : Finset V).card = 3 := by
                rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
                · simp [hvv]
                · simp [hvz.symm, hv_ne.symm]
              have := card_le_card hsub; have := hW_2 w hwW; omega
          · exact type2 (mem_filter.mp hwW).1 (mem_filter.mp hw_ref_W).1 heq hvD hzw hz_ref hv_D hvz hv_ne
        have hv2 := (mem_inter.mp hvD).2
        exact ⟨v, mem_erase.mpr ⟨((mem_N2_iff x v).mp hv2).1,
          (M.mem_neighborFinset _ _).mpr (hpv ▸ (hpar v hv2).2)⟩, hvD, hvz⟩
      choose! f hf using hex_other
      have hfinj : Set.InjOn f F := fun w₁ hw₁ w₂ hw₂ hfeq => by
        have hv₂ := (hf w₂ hw₂).2.1; rw [← hfeq] at hv₂
        exact uniqueCommon no4 (hf w₁ hw₁).2.2
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp (hf w₁ hw₁).2.1).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp (mem_filter.mp hw₁).2).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv₂).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp (mem_filter.mp hw₂).2).1).symm
      have hsub : F.image f ⊆ (M.neighborFinset q).erase x := fun v hv => by
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hv; exact (hf w hw).1
      have hcard_tgt : ((M.neighborFinset q).erase x).card = 3 := by
        rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr (hpar v_ref (mem_inter.mp hv_D).2).1.symm),
          card_neighborFinset_eq_degree, reg q]
      show F.card ≤ 3
      rw [← card_image_of_injOn hfinj]; exact (card_le_card hsub).trans hcard_tgt.le
    let W_HL := W.filter fun w => (D M x w ∩ H).Nonempty
    let W_LL := W.filter fun w => ¬ (D M x w ∩ H).Nonempty
    have hW_split : W_HL.card + W_LL.card = W.card := by
      rw [← card_union_of_disjoint (disjoint_filter_filter_not _ _ _),
          show W_HL ∪ W_LL = W by ext w; simp only [W_HL, W_LL, mem_union, mem_filter]; tauto]
    have h_inc : ∀ (S : Finset V), ∑ w ∈ W, (D M x w ∩ S).card = ∑ z ∈ S, degW z := fun S => by
      have hl : ∀ w ∈ W, (D M x w ∩ S).card = (S.bipartiteAbove (fun w z => z ∈ D M x w) w).card := by
        intro w _; congr 1; ext z; simp [Finset.bipartiteAbove, and_comm]
      have hr : ∀ z ∈ S, degW z = (W.bipartiteBelow (fun w z => z ∈ D M x w) z).card := fun _ _ => rfl
      rw [sum_congr rfl hl, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, sum_congr rfl hr]
    have h_H_bound : W_HL.card ≤ 3 * H.card := by
      calc W_HL.card = ∑ _ ∈ W_HL, (1 : ℕ) := by simp
        _ ≤ ∑ w ∈ W_HL, (D M x w ∩ H).card := sum_le_sum fun w hw => card_pos.mpr (mem_filter.mp hw).2
        _ ≤ ∑ w ∈ W, (D M x w ∩ H).card := sum_le_sum_of_subset (filter_subset _ _)
        _ = ∑ z ∈ H, degW z := h_inc H
        _ ≤ ∑ _ ∈ H, (3 : ℕ) := sum_le_sum hH_le3
        _ = 3 * H.card := by simp [mul_comm]
    have h_L_bound : W_HL.card + 2 * W_LL.card ≤ L.card := by
      have hHL1 : ∀ w ∈ W_HL, 1 ≤ (D M x w ∩ L).card := fun w hw => by
        have hwW := (mem_filter.mp hw).1
        obtain ⟨z, hzD, hz1⟩ := no_HH_gen W (fun w' hw' => ⟨(mem_filter.mp hw').1, hW_2 w' hw'⟩) w hwW
        exact card_pos.mpr ⟨z, mem_inter.mpr ⟨hzD, mem_filter.mpr ⟨hD_sub_Act w hwW hzD, hz1⟩⟩⟩
      have hLL2 : ∀ w ∈ W_LL, 2 ≤ (D M x w ∩ L).card := fun w hw => by
        have hwW := (mem_filter.mp hw).1; have hnotH := (mem_filter.mp hw).2
        have hsub : D M x w ⊆ D M x w ∩ L := fun z hz => by
          refine mem_inter.mpr ⟨hz, mem_filter.mpr ⟨hD_sub_Act w hwW hz, ?_⟩⟩
          by_contra hlt; exact hnotH ⟨z, mem_inter.mpr ⟨hz, mem_filter.mpr ⟨hD_sub_Act w hwW hz, by omega⟩⟩⟩
        rw [← hW_2 w hwW]; exact card_le_card hsub
      calc W_HL.card + 2 * W_LL.card
          = ∑ _ ∈ W_HL, (1 : ℕ) + ∑ _ ∈ W_LL, (2 : ℕ) := by simp [mul_comm]
        _ ≤ ∑ w ∈ W_HL, (D M x w ∩ L).card + ∑ w ∈ W_LL, (D M x w ∩ L).card :=
            Nat.add_le_add (sum_le_sum hHL1) (sum_le_sum hLL2)
        _ = ∑ w ∈ W, (D M x w ∩ L).card := sum_filter_add_sum_filter_not W _ _
        _ = ∑ z ∈ L, degW z := h_inc L
        _ ≤ ∑ _ ∈ L, (1 : ℕ) := sum_le_sum fun z hz => (mem_filter.mp hz).2
        _ = L.card := by simp
    have hW_le7 : W.card ≤ 7 := by omega
    rw [hc6_W, sum_const_nat (m := 2) (fun w hw => by rw [hW_2 w hw])]
    omega

private theorem card_ge_102_of_disjoint_C5 (hne : Nonempty V) (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    (hdisj : ∀ y : V, (E2 M y).card ≤ 2) :
    102 ≤ Fintype.card V := by
  have per_x : ∀ x : V, (evenReach M x).card + 4 + (N3 M x).card ≤
      Fintype.card V + (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card := by
    intro x
    have hn1 : (M.neighborFinset x).card = 4 := by rw [card_neighborFinset_eq_degree, reg x]
    have d_N1N3 : Disjoint (M.neighborFinset x) (N3 M x) := (N3_disjoint_N1 no4 x).symm
    have hU : (M.neighborFinset x ∪ N3 M x).card = 4 + (N3 M x).card := by
      rw [card_union_of_disjoint d_N1N3, hn1]
    have h1 := card_le_univ (evenReach M x ∪ (M.neighborFinset x ∪ N3 M x))
    have h2 := card_union_add_card_inter (evenReach M x) (M.neighborFinset x ∪ N3 M x)
    omega
  have h1 : 2 * ((∑ x : V, (evenReach M x).card) + 4 * Fintype.card V + (∑ x : V, (N3 M x).card)) ≤
      2 * (Fintype.card V * Fintype.card V) +
        2 * (∑ x : V, (evenReach M x ∩ (M.neighborFinset x ∪ N3 M x)).card) := by
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => per_x x)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul] at hs
    omega
  have h2 := sum_evenReach_lower hne reg tri no4 no8
  have h3 : 72 * Fintype.card V ≤ 2 * (∑ x : V, (N3 M x).card) + ∑ x : V, c6Ord M x := by
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => N3_card_lower reg no4 x)
    simp only [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum] at hs
    omega
  have hO13 := sum_O13_le_6_sum_E2 reg tri no4 no7
  have hc6_pt : ∀ x : V, c6Ord M x + 2 * (E2 M x).card ≤ 18 := by
    intro x
    have hle2 := hdisj x
    by_cases hpos : 0 < (E2 M x).card
    · have := c6Ord_le_14_of_E2 reg tri no4 no7 no8 hdisj x hpos; omega
    · have h0 : (E2 M x).card = 0 := by omega
      have := c6Ord_le_18 reg tri no4 no8 x; omega
  have hc6_sum : (∑ x : V, c6Ord M x) + 2 * (∑ x : V, (E2 M x).card) ≤ 18 * Fintype.card V := by
    have hs := sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) => hc6_pt x)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hs
    omega
  have hE2_sum : ∑ x : V, (E2 M x).card ≤ 2 * Fintype.card V := by
    calc ∑ x : V, (E2 M x).card ≤ ∑ _ : V, (2 : ℕ) := sum_le_sum fun x _ => hdisj x
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
  have hquad : 102 * Fintype.card V ≤ Fintype.card V * Fintype.card V := by omega
  nlinarith

end H3Proof

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro V _ M _ hlo hhi hreg hno4 hno8 _ htri _ _ hno7 _ hdisj
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h102 := card_ge_102_of_disjoint_C5 hne hreg htri hno4 hno7 hno8 hdisj
  omega

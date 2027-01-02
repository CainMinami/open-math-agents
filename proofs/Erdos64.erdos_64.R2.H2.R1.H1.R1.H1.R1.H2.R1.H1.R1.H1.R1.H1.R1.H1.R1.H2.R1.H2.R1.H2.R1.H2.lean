import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Closure of the Θ(3,3,3) branch of the dense Θ(2,3,3) child
(Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2).
Proves that any 4-regular {C3, C4, C7, C8, C16}-free graph containing Θ(3,3,3)
satisfies |V| ≥ 101 > 100 via the exact radius-4 ball-count identity at a Θ(3,3,3) endpoint x:
  |V| + 4 * (2 e2(x)) + 5 * s(x) + (2 e3(x) + t(x)) ≥ 161.
- Branch decomposition: by ¬C7 and ¬C8, 2 e3(x) + t(x) splits additively across the 4 branches
  B(p_i), with each branch bounded by M(c1, c2, c3) ≤ 7 using only ¬{C3, C4, C7, C8}.
- Case w ∈ L2(x): e2 = 3, s = 0, branch counts (3,3,2)^3 + (3,3,0) => |B4(x)| ≥ 110 > 100.
- Case w ∈ L3(x), d2(w) = 4 (Θ(3,3,3,3)): e2 = 0, s = 3, counts (3,3,2)^4 => |B4(x)| ≥ 118 > 100.
- Case w ∈ L3(x), d2(w) = 3: every u_j ∈ B(p4) connects to at most one branch i ∈ {1,2,3}
  with degree ≤ 2 (and any deg-2 u_j is alone in its branch), so e2 ≤ 2, e2 + s_extra ≤ 6;
  all cases except the unique Row-4 configuration (e2 = 1, s_extra = 5) give |B4(x)| ≥ 101 > 100
  directly from M, and in Row 4 every branch-4 edge/collision closes a C8 or C16, giving |B4(x)| ≥ 103 > 100.
-/

open SimpleGraph Finset
open scoped Classical

section Theta333BallClosure

variable {V : Type} {M : SimpleGraph V}

-- ============================================================
-- Section 1: Cycle embedding helpers (C4, C7, C8, C16)
-- ============================================================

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

private lemma card_three_eq {S : Finset V} (h : S.card = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} := by
  rw [Finset.card_eq_three] at h
  exact h

variable [Fintype V] [DecidableRel M.Adj]

private lemma deg4_other3 (reg : M.IsRegularOfDegree 4) {u v : V} (huv : M.Adj u v) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (M.neighborFinset u).erase v = {a, b, c} := by
  have hv : v ∈ M.neighborFinset u := (M.mem_neighborFinset _ _).mpr huv
  have hcard : ((M.neighborFinset u).erase v).card = 3 := by
    rw [card_erase_of_mem hv, M.card_neighborFinset_eq_degree, reg u]
  exact card_three_eq hcard

-- ============================================================
-- Section 2: BFS Layers L0..L4 & Exact Ball-Size Identity
-- ============================================================

private noncomputable def L1 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  M.neighborFinset x

private noncomputable def B2 (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) : Finset V :=
  (M.neighborFinset p).erase x

private noncomputable def L2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (L1 M x).biUnion (B2 M x)

private noncomputable def L3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  ((L2 M x).biUnion (fun y => M.neighborFinset y)) \ (L1 M x ∪ L2 M x)

private noncomputable def L4 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  ((L3 M x).biUnion (fun y => M.neighborFinset y)) \ (L2 M x ∪ L3 M x)

private noncomputable def d2 (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : ℕ :=
  (M.neighborFinset w ∩ L2 M x).card

private noncomputable def d3 (M : SimpleGraph V) [DecidableRel M.Adj] (x v : V) : ℕ :=
  (M.neighborFinset v ∩ L3 M x).card

private noncomputable def two_e2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ y ∈ L2 M x, (M.neighborFinset y ∩ L2 M x).card

private noncomputable def sL3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ w ∈ L3 M x, (d2 M x w - 1)

private noncomputable def two_e3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ w ∈ L3 M x, (M.neighborFinset w ∩ L3 M x).card

private noncomputable def tL4 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ v ∈ L4 M x, (d3 M x v - 1)

private lemma mem_L1 {x p : V} : p ∈ L1 M x ↔ M.Adj x p := M.mem_neighborFinset x p

private lemma mem_L2 {x y : V} : y ∈ L2 M x ↔ ∃ p, M.Adj x p ∧ M.Adj p y ∧ y ≠ x := by
  simp only [L2, B2, L1, mem_biUnion, mem_erase, mem_neighborFinset]
  constructor
  · rintro ⟨p, hp, hyx, hpy⟩; exact ⟨p, hp, hpy, hyx⟩
  · rintro ⟨p, hp, hpy, hyx⟩; exact ⟨p, hp, hyx, hpy⟩

private lemma x_not_mem_L1 {x : V} : x ∉ L1 M x := by
  simp [L1]

private lemma x_not_mem_L2 {x : V} : x ∉ L2 M x := by
  rw [mem_L2]; rintro ⟨_, _, _, h⟩; exact h rfl

private lemma L2_not_adj_x (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    {x y : V} (hy : y ∈ L2 M x) : ¬ M.Adj x y := by
  obtain ⟨p, hxp, hpy, _⟩ := mem_L2.mp hy
  intro hxy; exact tri x p y hxp hpy hxy.symm

private lemma L1_disjoint_L2 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (x : V) :
    Disjoint (L1 M x) (L2 M x) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  exact L2_not_adj_x tri hy2 (mem_L1.mp hy1)

private lemma B2_pairwiseDisjoint (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (L1 M x : Set V).PairwiseDisjoint (B2 M x) := by
  intro p1 hp1 p2 hp2 hne
  dsimp [Function.onFun]; rw [Finset.disjoint_left]
  intro y hy1 hy2
  simp only [B2, mem_erase, mem_neighborFinset] at hy1 hy2
  exact no4 (shortSquare (mem_L1.mp hp1) hy1.2 hy2.2.symm (mem_L1.mp hp2).symm hy1.1.symm hne)

private lemma card_L1 (reg : M.IsRegularOfDegree 4) (x : V) : (L1 M x).card = 4 := by
  rw [L1, M.card_neighborFinset_eq_degree, reg x]

private lemma card_B2 (reg : M.IsRegularOfDegree 4) {x p : V} (hp : p ∈ L1 M x) :
    (B2 M x p).card = 3 := by
  rw [B2, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr (mem_L1.mp hp).symm),
      M.card_neighborFinset_eq_degree, reg p]

private lemma card_L2 (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (L2 M x).card = 12 := by
  rw [L2, card_biUnion (B2_pairwiseDisjoint no4 x)]
  rw [sum_congr rfl fun p hp => card_B2 reg hp, sum_const, card_L1 reg x]; rfl

omit [Fintype V] [DecidableRel M.Adj] in
private lemma L2_unique_L1_parent (no4 : ¬ cycleGraph 4 ⊑ M) {x y p1 p2 : V}
    (hp1 : M.Adj x p1) (hp1y : M.Adj p1 y) (hp2 : M.Adj x p2) (hp2y : M.Adj p2 y)
    (hyx : y ≠ x) : p1 = p2 := by
  by_contra hne
  exact no4 (shortSquare hp1 hp1y hp2y.symm hp2.symm hyx.symm hne)

private lemma mem_L3_iff {x w : V} :
    w ∈ L3 M x ↔ (∃ y ∈ L2 M x, M.Adj y w) ∧ w ∉ L1 M x ∧ w ∉ L2 M x := by
  simp [L3, mem_sdiff, mem_biUnion, mem_union, mem_neighborFinset]

private lemma x_not_mem_L3 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) {x : V} :
    x ∉ L3 M x := by
  rw [mem_L3_iff]; rintro ⟨⟨y, hy, hyx⟩, _, _⟩
  exact L2_not_adj_x tri hy hyx.symm

private lemma L3_not_adj_x {x w : V} (hw : w ∈ L3 M x) : ¬ M.Adj x w := by
  intro hxw; exact (mem_L3_iff.mp hw).2.1 (mem_L1.mpr hxw)

private lemma L3_not_adj_L1 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    {x w p : V} (hw : w ∈ L3 M x) (hp : p ∈ L1 M x) : ¬ M.Adj p w := by
  intro hpw
  have hwx : w ≠ x := fun h => x_not_mem_L3 tri (h ▸ hw)
  exact (mem_L3_iff.mp hw).2.2 (mem_L2.mpr ⟨p, mem_L1.mp hp, hpw, hwx⟩)

private lemma mem_L4_iff {x v : V} :
    v ∈ L4 M x ↔ (∃ w ∈ L3 M x, M.Adj w v) ∧ v ∉ L2 M x ∧ v ∉ L3 M x := by
  simp [L4, mem_sdiff, mem_biUnion, mem_union, mem_neighborFinset]

private lemma x_not_mem_L4 {x : V} : x ∉ L4 M x := by
  rw [mem_L4_iff]; rintro ⟨⟨w, hw, hwx⟩, _, _⟩
  exact L3_not_adj_x hw hwx.symm

private lemma L4_disjoint_L1 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (x : V) :
    Disjoint (L4 M x) (L1 M x) := by
  rw [Finset.disjoint_left]
  intro p hp4 hp1
  obtain ⟨⟨w, hw, hwp⟩, _, _⟩ := mem_L4_iff.mp hp4
  exact L3_not_adj_L1 tri hw hp1 hwp.symm

private lemma L2_neighbor_partition (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x y : V} (hy : y ∈ L2 M x) :
    (M.neighborFinset y ∩ L2 M x).card + (M.neighborFinset y ∩ L3 M x).card = 3 := by
  obtain ⟨p, hxp, hpy, hyx⟩ := mem_L2.mp hy
  have hp_mem : p ∈ M.neighborFinset y := (M.mem_neighborFinset _ _).mpr hpy.symm
  have hsub : (M.neighborFinset y).erase p =
      (M.neighborFinset y ∩ L2 M x) ∪ (M.neighborFinset y ∩ L3 M x) := by
    ext z
    simp only [mem_erase, mem_union, mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨hzp, hyz⟩
      by_cases hz2 : z ∈ L2 M x
      · exact Or.inl ⟨hyz, hz2⟩
      · right
        refine ⟨hyz, mem_L3_iff.mpr ⟨⟨y, hy, hyz⟩, ?_, hz2⟩⟩
        intro hz1
        have := L2_unique_L1_parent no4 hxp hpy (mem_L1.mp hz1) hyz.symm hyx
        exact hzp this.symm
    · rintro (⟨hyz, hz2⟩ | ⟨hyz, hz3⟩)
      · refine ⟨?_, hyz⟩
        rintro rfl
        exact Finset.disjoint_left.mp (L1_disjoint_L2 tri x) (mem_L1.mpr hxp) hz2
      · refine ⟨?_, hyz⟩
        rintro rfl
        exact (mem_L3_iff.mp hz3).2.1 (mem_L1.mpr hxp)
  have hdisj : Disjoint (M.neighborFinset y ∩ L2 M x) (M.neighborFinset y ∩ L3 M x) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (mem_L3_iff.mp (mem_inter.mp h2).2).2.2 (mem_inter.mp h1).2
  have hcard : ((M.neighborFinset y).erase p).card = 3 := by
    rw [card_erase_of_mem hp_mem, M.card_neighborFinset_eq_degree, reg y]
  rw [hsub, card_union_of_disjoint hdisj] at hcard
  exact hcard

private lemma L3_neighbor_partition (reg : M.IsRegularOfDegree 4)
    {x w : V} (hw : w ∈ L3 M x) :
    d2 M x w + (M.neighborFinset w ∩ L3 M x).card + (M.neighborFinset w ∩ L4 M x).card = 4 := by
  have hunion : M.neighborFinset w =
      (M.neighborFinset w ∩ L2 M x) ∪ (M.neighborFinset w ∩ L3 M x) ∪ (M.neighborFinset w ∩ L4 M x) := by
    ext z
    simp only [mem_union, mem_inter, mem_neighborFinset]
    constructor
    · intro hwz
      by_cases hz2 : z ∈ L2 M x
      · exact Or.inl (Or.inl ⟨hwz, hz2⟩)
      · by_cases hz3 : z ∈ L3 M x
        · exact Or.inl (Or.inr ⟨hwz, hz3⟩)
        · exact Or.inr ⟨hwz, mem_L4_iff.mpr ⟨⟨w, hw, hwz⟩, hz2, hz3⟩⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd23 : Disjoint (M.neighborFinset w ∩ L2 M x) (M.neighborFinset w ∩ L3 M x) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (mem_L3_iff.mp (mem_inter.mp h2).2).2.2 (mem_inter.mp h1).2
  have hd23_4 : Disjoint ((M.neighborFinset w ∩ L2 M x) ∪ (M.neighborFinset w ∩ L3 M x))
      (M.neighborFinset w ∩ L4 M x) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    have h4 := mem_L4_iff.mp (mem_inter.mp h2).2
    rcases mem_union.mp h1 with h | h
    · exact h4.2.1 (mem_inter.mp h).2
    · exact h4.2.2 (mem_inter.mp h).2
  have h4 : (M.neighborFinset w).card = 4 := by
    rw [M.card_neighborFinset_eq_degree, reg w]
  rw [hunion, card_union_of_disjoint hd23_4, card_union_of_disjoint hd23] at h4
  exact h4

private lemma d2_pos {x w : V} (hw : w ∈ L3 M x) : 1 ≤ d2 M x w := by
  obtain ⟨⟨y, hy, hyw⟩, _, _⟩ := mem_L3_iff.mp hw
  exact card_pos.mpr ⟨y, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hyw.symm, hy⟩⟩

private lemma d3_pos {x v : V} (hv : v ∈ L4 M x) : 1 ≤ d3 M x v := by
  obtain ⟨⟨w, hw, hwv⟩, _, _⟩ := mem_L4_iff.mp hv
  exact card_pos.mpr ⟨w, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hwv.symm, hw⟩⟩

private lemma sum_bipartite_edges (A B : Finset V) :
    ∑ a ∈ A, (M.neighborFinset a ∩ B).card = ∑ b ∈ B, (M.neighborFinset b ∩ A).card := by
  calc ∑ a ∈ A, (M.neighborFinset a ∩ B).card
      = ∑ a ∈ A, ∑ b ∈ B, if M.Adj a b then 1 else 0 := by
          refine sum_congr rfl fun a _ => ?_
          rw [card_eq_sum_ones, ← sum_filter]
          congr 1; ext b; simp [mem_inter, mem_filter, mem_neighborFinset, and_comm]
    _ = ∑ b ∈ B, ∑ a ∈ A, if M.Adj a b then 1 else 0 := sum_comm
    _ = ∑ b ∈ B, (M.neighborFinset b ∩ A).card := by
          refine sum_congr rfl fun b _ => ?_
          rw [card_eq_sum_ones, ← sum_filter]
          congr 1; ext a; simp [mem_inter, mem_filter, mem_neighborFinset, adj_comm, and_comm]

private lemma card_L3_identity (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (L3 M x).card + two_e2 M x + sL3 M x = 36 := by
  have h1 : two_e2 M x + ∑ y ∈ L2 M x, (M.neighborFinset y ∩ L3 M x).card = 36 := by
    rw [two_e2, ← sum_add_distrib]
    rw [sum_congr rfl fun y hy => L2_neighbor_partition reg tri no4 hy, sum_const, card_L2 reg no4 x]; rfl
  have h2 : ∑ y ∈ L2 M x, (M.neighborFinset y ∩ L3 M x).card =
      ∑ w ∈ L3 M x, d2 M x w := sum_bipartite_edges (L2 M x) (L3 M x)
  have h3 : ∑ w ∈ L3 M x, d2 M x w = (L3 M x).card + sL3 M x := by
    rw [sL3, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    have := d2_pos hw; omega
  omega

private lemma card_L4_identity (reg : M.IsRegularOfDegree 4) (x : V) :
    (L4 M x).card + sL3 M x + two_e3 M x + tL4 M x = 3 * (L3 M x).card := by
  have h1 : ∑ w ∈ L3 M x, d2 M x w + two_e3 M x +
      ∑ w ∈ L3 M x, (M.neighborFinset w ∩ L4 M x).card = 4 * (L3 M x).card := by
    rw [two_e3, ← sum_add_distrib, ← sum_add_distrib]
    rw [sum_congr rfl fun w hw => L3_neighbor_partition reg hw, sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ w ∈ L3 M x, d2 M x w = (L3 M x).card + sL3 M x := by
    rw [sL3, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    have := d2_pos hw; omega
  have h3 : ∑ w ∈ L3 M x, (M.neighborFinset w ∩ L4 M x).card =
      ∑ v ∈ L4 M x, d3 M x v := sum_bipartite_edges (L3 M x) (L4 M x)
  have h4 : ∑ v ∈ L4 M x, d3 M x v = (L4 M x).card + tL4 M x := by
    rw [tL4, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun v hv => ?_
    have := d3_pos hv; omega
  omega

private lemma ball_card_identity (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    161 ≤ Fintype.card V + 4 * two_e2 M x + 5 * sL3 M x + two_e3 M x + tL4 M x := by
  have hL3 := card_L3_identity reg tri no4 x
  have hL4 := card_L4_identity reg x
  have hcard1 : (L1 M x).card = 4 := card_L1 reg x
  have hcard2 : (L2 M x).card = 12 := card_L2 reg no4 x
  have hdisj01 : Disjoint ({x} : Finset V) (L1 M x) := by simp [x_not_mem_L1]
  have hdisj01_2 : Disjoint ({x} ∪ L1 M x) (L2 M x) := by
    rw [disjoint_union_left]; exact ⟨by simp [x_not_mem_L2], L1_disjoint_L2 tri x⟩
  have hdisj012_3 : Disjoint ({x} ∪ L1 M x ∪ L2 M x) (L3 M x) := by
    rw [Finset.disjoint_left]; intro z hz h3
    have h3' := mem_L3_iff.mp h3
    simp only [mem_union, mem_singleton] at hz
    rcases hz with (rfl | h1) | h2
    · exact x_not_mem_L3 tri h3
    · exact h3'.2.1 h1
    · exact h3'.2.2 h2
  have hdisj0123_4 : Disjoint ({x} ∪ L1 M x ∪ L2 M x ∪ L3 M x) (L4 M x) := by
    rw [Finset.disjoint_left]; intro z hz h4
    have h4' := mem_L4_iff.mp h4
    simp only [mem_union, mem_singleton] at hz
    rcases hz with ((rfl | h1) | h2) | h3
    · exact x_not_mem_L4 h4
    · exact Finset.disjoint_left.mp (L4_disjoint_L1 tri x) h4 h1
    · exact h4'.2.1 h2
    · exact h4'.2.2 h3
  have hle : ({x} ∪ L1 M x ∪ L2 M x ∪ L3 M x ∪ L4 M x).card ≤ Fintype.card V := card_le_univ _
  rw [card_union_of_disjoint hdisj0123_4, card_union_of_disjoint hdisj012_3,
      card_union_of_disjoint hdisj01_2, card_union_of_disjoint hdisj01,
      card_singleton, hcard1, hcard2] at hle
  omega

-- ============================================================
-- Section 3: Branch Decomposition of two_e3 + tL4
-- ============================================================

private noncomputable def C3 (M : SimpleGraph V) [DecidableRel M.Adj] (x y : V) : Finset V :=
  (L3 M x).filter fun w => M.Adj y w ∧ d2 M x w = 1

private noncomputable def B3 (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) : Finset V :=
  (B2 M x p).biUnion (C3 M x)

private noncomputable def Qbranch (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) : Finset V :=
  (L4 M x).filter fun v => 2 ≤ d3 M x v ∧ ∀ w ∈ M.neighborFinset v ∩ L3 M x, w ∈ B3 M x p

private noncomputable def two_e3_branch (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) : ℕ :=
  ∑ w ∈ B3 M x p, (M.neighborFinset w ∩ B3 M x p).card

private noncomputable def t_branch (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) : ℕ :=
  ∑ v ∈ Qbranch M x p, (d3 M x v - 1)

private lemma C3_unique_parent {x y1 y2 w : V}
    (hy1 : y1 ∈ L2 M x) (hy2 : y2 ∈ L2 M x)
    (hw1 : w ∈ C3 M x y1) (hw2 : w ∈ C3 M x y2) : y1 = y2 := by
  have hd : d2 M x w = 1 := (mem_filter.mp hw1).2.2
  have h1 : y1 ∈ M.neighborFinset w ∩ L2 M x :=
    mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr (mem_filter.mp hw1).2.1.symm, hy1⟩
  have h2 : y2 ∈ M.neighborFinset w ∩ L2 M x :=
    mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr (mem_filter.mp hw2).2.1.symm, hy2⟩
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hd
  rw [hz, mem_singleton] at h1 h2
  exact h1.trans h2.symm

private lemma C3_pairwiseDisjoint (x : V) :
    (L2 M x : Set V).PairwiseDisjoint (C3 M x) := by
  intro y1 hy1 y2 hy2 hne
  dsimp [Function.onFun]; rw [Finset.disjoint_left]
  intro w hw1 hw2
  exact hne (C3_unique_parent hy1 hy2 hw1 hw2)

private lemma B3_pairwiseDisjoint (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (L1 M x : Set V).PairwiseDisjoint (B3 M x) := by
  intro p1 hp1 p2 hp2 hne
  dsimp [Function.onFun]; rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨y1, hy1, hw1'⟩ := mem_biUnion.mp hw1
  obtain ⟨y2, hy2, hw2'⟩ := mem_biUnion.mp hw2
  have hy1L2 : y1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hy1⟩
  have hy2L2 : y2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hy2⟩
  have heq : y1 = y2 := C3_unique_parent hy1L2 hy2L2 hw1' hw2'
  rw [← heq] at hy2
  exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp2 hne) hy1 hy2

private lemma L3_adj_same_branch
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (_no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    {x w1 w2 y1 y2 p1 p2 : V}
    (hw1 : w1 ∈ L3 M x) (hw2 : w2 ∈ L3 M x) (hw12 : M.Adj w1 w2)
    (hp1 : M.Adj x p1) (hp1y1 : M.Adj p1 y1) (hy1x : y1 ≠ x) (hy1w1 : M.Adj y1 w1)
    (hp2 : M.Adj x p2) (hp2y2 : M.Adj p2 y2) (hy2x : y2 ≠ x) (hy2w2 : M.Adj y2 w2) :
    p1 = p2 := by
  by_contra hne
  have hy1L2 : y1 ∈ L2 M x := mem_L2.mpr ⟨p1, hp1, hp1y1, hy1x⟩
  have hy2L2 : y2 ∈ L2 M x := mem_L2.mpr ⟨p2, hp2, hp2y2, hy2x⟩
  have hw1p1 : w1 ≠ p1 := fun h => (mem_L3_iff.mp hw1).2.1 (h ▸ mem_L1.mpr hp1)
  have hw2p2 : w2 ≠ p2 := fun h => (mem_L3_iff.mp hw2).2.1 (h ▸ mem_L1.mpr hp2)
  have hw2y1 : w2 ≠ y1 := fun h => (mem_L3_iff.mp hw2).2.2 (h ▸ hy1L2)
  have hw1y2 : w1 ≠ y2 := fun h => (mem_L3_iff.mp hw1).2.2 (h ▸ hy2L2)
  exact c7_of_7 tri no7 hp1 hp1y1 hy1w1 hw12 hy2w2.symm hp2y2.symm hp2.symm
    hy1x.symm hw1p1.symm hw2y1.symm hw1y2 hw2p2 hy2x (Ne.symm hne)

private lemma L3_adj_d2_eq_one
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    {x w1 w2 : V} (hw1 : w1 ∈ L3 M x) (hw2 : w2 ∈ L3 M x) (hw12 : M.Adj w1 w2) :
    d2 M x w1 = 1 ∧ d2 M x w2 = 1 ∧ ∃ p ∈ L1 M x, w1 ∈ B3 M x p ∧ w2 ∈ B3 M x p := by
  have hd1 : d2 M x w1 = 1 := by
    by_contra hne
    have hge : 2 ≤ d2 M x w1 := by have := d2_pos hw1; omega
    obtain ⟨y1, hy1, y1', hy1', hyne⟩ := Finset.one_lt_card.mp (by dsimp [d2] at hge; omega : 1 < (M.neighborFinset w1 ∩ L2 M x).card)
    obtain ⟨⟨y2, hy2, hy2w2⟩, _, _⟩ := mem_L3_iff.mp hw2
    obtain ⟨p1, hp1, hp1y1, hy1x⟩ := mem_L2.mp (mem_inter.mp hy1).2
    obtain ⟨p1', hp1', hp1'y1', hy1'x⟩ := mem_L2.mp (mem_inter.mp hy1').2
    obtain ⟨p2, hp2, hp2y2, hy2x⟩ := mem_L2.mp hy2
    have h1 := L3_adj_same_branch tri no4 no7 hw1 hw2 hw12
      hp1 hp1y1 hy1x ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1).symm hp2 hp2y2 hy2x hy2w2
    have h1' := L3_adj_same_branch tri no4 no7 hw1 hw2 hw12
      hp1' hp1'y1' hy1'x ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1').1).symm hp2 hp2y2 hy2x hy2w2
    rw [h1] at hp1y1; rw [h1'] at hp1'y1'
    exact no4 (shortSquare hp1y1 ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1).symm
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1').1) hp1'y1'.symm
      (fun h => (mem_L3_iff.mp hw1).2.1 (h ▸ mem_L1.mpr hp2)) hyne)
  have hd2 : d2 M x w2 = 1 := by
    by_contra hne
    have hge : 2 ≤ d2 M x w2 := by have := d2_pos hw2; omega
    obtain ⟨y2, hy2, y2', hy2', hyne⟩ := Finset.one_lt_card.mp (by dsimp [d2] at hge; omega : 1 < (M.neighborFinset w2 ∩ L2 M x).card)
    obtain ⟨⟨y1, hy1, hy1w1⟩, _, _⟩ := mem_L3_iff.mp hw1
    obtain ⟨p2, hp2, hp2y2, hy2x⟩ := mem_L2.mp (mem_inter.mp hy2).2
    obtain ⟨p2', hp2', hp2'y2', hy2'x⟩ := mem_L2.mp (mem_inter.mp hy2').2
    obtain ⟨p1, hp1, hp1y1, hy1x⟩ := mem_L2.mp hy1
    have h2 := L3_adj_same_branch tri no4 no7 hw2 hw1 hw12.symm
      hp2 hp2y2 hy2x ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1).symm hp1 hp1y1 hy1x hy1w1
    have h2' := L3_adj_same_branch tri no4 no7 hw2 hw1 hw12.symm
      hp2' hp2'y2' hy2'x ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2').1).symm hp1 hp1y1 hy1x hy1w1
    rw [h2] at hp2y2; rw [h2'] at hp2'y2'
    exact no4 (shortSquare hp2y2 ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1).symm
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2').1) hp2'y2'.symm
      (fun h => (mem_L3_iff.mp hw2).2.1 (h ▸ mem_L1.mpr hp1)) hyne)
  obtain ⟨⟨y1, hy1, hy1w1⟩, _, _⟩ := mem_L3_iff.mp hw1
  obtain ⟨⟨y2, hy2, hy2w2⟩, _, _⟩ := mem_L3_iff.mp hw2
  obtain ⟨p1, hp1, hp1y1, hy1x⟩ := mem_L2.mp hy1
  obtain ⟨p2, hp2, hp2y2, hy2x⟩ := mem_L2.mp hy2
  have hp12 := L3_adj_same_branch tri no4 no7 hw1 hw2 hw12 hp1 hp1y1 hy1x hy1w1 hp2 hp2y2 hy2x hy2w2
  subst hp12
  refine ⟨hd1, hd2, p1, mem_L1.mpr hp1, ?_, ?_⟩
  · exact mem_biUnion.mpr ⟨y1, mem_erase.mpr ⟨hy1x, (M.mem_neighborFinset _ _).mpr hp1y1⟩,
      mem_filter.mpr ⟨hw1, hy1w1, hd1⟩⟩
  · exact mem_biUnion.mpr ⟨y2, mem_erase.mpr ⟨hy2x, (M.mem_neighborFinset _ _).mpr hp2y2⟩,
      mem_filter.mpr ⟨hw2, hy2w2, hd2⟩⟩

private lemma L4_coll_same_branch
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x v w1 w2 y1 y2 p1 p2 : V}
    (hv : v ∈ L4 M x) (hw1 : w1 ∈ L3 M x) (hw2 : w2 ∈ L3 M x)
    (hw12 : w1 ≠ w2) (hw1v : M.Adj w1 v) (hw2v : M.Adj w2 v)
    (hp1 : M.Adj x p1) (hp1y1 : M.Adj p1 y1) (hy1x : y1 ≠ x) (hy1w1 : M.Adj y1 w1)
    (hp2 : M.Adj x p2) (hp2y2 : M.Adj p2 y2) (hy2x : y2 ≠ x) (hy2w2 : M.Adj y2 w2) :
    p1 = p2 := by
  by_contra hne
  have hy1L2 : y1 ∈ L2 M x := mem_L2.mpr ⟨p1, hp1, hp1y1, hy1x⟩
  have hy2L2 : y2 ∈ L2 M x := mem_L2.mpr ⟨p2, hp2, hp2y2, hy2x⟩
  have hw1p1 : w1 ≠ p1 := fun h => (mem_L3_iff.mp hw1).2.1 (h ▸ mem_L1.mpr hp1)
  have hw2p2 : w2 ≠ p2 := fun h => (mem_L3_iff.mp hw2).2.1 (h ▸ mem_L1.mpr hp2)
  have hvy1 : v ≠ y1 := fun h => (mem_L4_iff.mp hv).2.1 (h ▸ hy1L2)
  have hvy2 : v ≠ y2 := fun h => (mem_L4_iff.mp hv).2.1 (h ▸ hy2L2)
  exact c8_of_8 tri no4 no8 hp1 hp1y1 hy1w1 hw1v hw2v.symm hy2w2.symm hp2y2.symm hp2.symm
    hy1x.symm hw1p1.symm hvy1.symm hw12 hvy2 hw2p2 hy2x (Ne.symm hne)

private lemma L4_coll_in_branch
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x v : V} (hv : v ∈ L4 M x) (hge : 2 ≤ d3 M x v) :
    ∃ p ∈ L1 M x, v ∈ Qbranch M x p := by
  obtain ⟨w0, hw0, w1, hw1, hne01⟩ := Finset.one_lt_card.mp (by dsimp [d3] at hge; omega : 1 < (M.neighborFinset v ∩ L3 M x).card)
  have hw0L3 : w0 ∈ L3 M x := (mem_inter.mp hw0).2
  have hw1L3 : w1 ∈ L3 M x := (mem_inter.mp hw1).2
  obtain ⟨⟨y0, hy0, hy0w0⟩, _, _⟩ := mem_L3_iff.mp hw0L3
  obtain ⟨p, hp, hpy0, hy0x⟩ := mem_L2.mp hy0
  refine ⟨p, mem_L1.mpr hp, mem_filter.mpr ⟨hv, hge, ?_⟩⟩
  intro w hw
  have hwL3 : w ∈ L3 M x := (mem_inter.mp hw).2
  have hwv : M.Adj w v := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw).1).symm
  obtain ⟨w', hw'L3, hw'v, hww'⟩ : ∃ w' ∈ L3 M x, M.Adj w' v ∧ w ≠ w' := by
    by_cases h0 : w = w0
    · exact ⟨w1, hw1L3, ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).1).symm, h0 ▸ hne01⟩
    · exact ⟨w0, hw0L3, ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw0).1).symm, h0⟩
  obtain ⟨⟨y', hy', hy'w'⟩, _, _⟩ := mem_L3_iff.mp hw'L3
  obtain ⟨p', hp', hp'y', hy'x⟩ := mem_L2.mp hy'
  have hd : d2 M x w = 1 := by
    by_contra hne
    have h2 : 2 ≤ d2 M x w := by have := d2_pos hwL3; omega
    obtain ⟨ya, hya, yb, hyb, hyab⟩ := Finset.one_lt_card.mp (by dsimp [d2] at h2; omega : 1 < (M.neighborFinset w ∩ L2 M x).card)
    obtain ⟨pa, hpa, hpay, hyax⟩ := mem_L2.mp (mem_inter.mp hya).2
    obtain ⟨pb, hpb, hpby, hybx⟩ := mem_L2.mp (mem_inter.mp hyb).2
    have ha := L4_coll_same_branch tri no4 no8 hv hwL3 hw'L3 hww' hwv hw'v
      hpa hpay hyax ((M.mem_neighborFinset _ _).mp (mem_inter.mp hya).1).symm hp' hp'y' hy'x hy'w'
    have hb := L4_coll_same_branch tri no4 no8 hv hwL3 hw'L3 hww' hwv hw'v
      hpb hpby hybx ((M.mem_neighborFinset _ _).mp (mem_inter.mp hyb).1).symm hp' hp'y' hy'x hy'w'
    rw [ha] at hpay; rw [hb] at hpby
    exact no4 (shortSquare hpay ((M.mem_neighborFinset _ _).mp (mem_inter.mp hya).1).symm
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hyb).1) hpby.symm
      (fun h => (mem_L3_iff.mp hwL3).2.1 (h ▸ mem_L1.mpr hp')) hyab)
  obtain ⟨⟨y, hy, hyw⟩, _, _⟩ := mem_L3_iff.mp hwL3
  obtain ⟨pw, hpw, hpwy, hyx⟩ := mem_L2.mp hy
  have hpw_eq_p : pw = p := by
    by_cases h0 : w = w0
    · subst h0
      obtain ⟨⟨y1, hy1, hy1w1⟩, _, _⟩ := mem_L3_iff.mp hw1L3
      obtain ⟨p1, hp1, hp1y1, hy1x⟩ := mem_L2.mp hy1
      have h1a := L4_coll_same_branch tri no4 no8 hv hw0L3 hw1L3 hne01
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw0).1).symm ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).1).symm
        hpw hpwy hyx hyw hp1 hp1y1 hy1x hy1w1
      have h1b := L4_coll_same_branch tri no4 no8 hv hw0L3 hw1L3 hne01
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw0).1).symm ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).1).symm
        hp hpy0 hy0x hy0w0 hp1 hp1y1 hy1x hy1w1
      exact h1a.trans h1b.symm
    · exact L4_coll_same_branch tri no4 no8 hv hwL3 hw0L3 h0 hwv
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw0).1).symm hpw hpwy hyx hyw hp hpy0 hy0x hy0w0
  subst hpw_eq_p
  exact mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hyx, (M.mem_neighborFinset _ _).mpr hpwy⟩,
    mem_filter.mpr ⟨hwL3, hyw, hd⟩⟩

private lemma two_e3_eq_sum_branches
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (x : V) :
    two_e3 M x = ∑ p ∈ L1 M x, two_e3_branch M x p := by
  have hsub : (L1 M x).biUnion (B3 M x) ⊆ L3 M x := by
    intro w hw
    obtain ⟨p, _, hw'⟩ := mem_biUnion.mp hw
    obtain ⟨y, _, hw''⟩ := mem_biUnion.mp hw'
    exact (mem_filter.mp hw'').1
  have hzero : ∀ w ∈ L3 M x, w ∉ (L1 M x).biUnion (B3 M x) →
      (M.neighborFinset w ∩ L3 M x).card = 0 := by
    intro w hw hnot
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w2 hw2
    have h2 := mem_inter.mp hw2
    obtain ⟨_, _, p, hp, hwp, _⟩ := L3_adj_d2_eq_one tri no4 no7 hw h2.2 ((M.mem_neighborFinset _ _).mp h2.1)
    exact hnot (mem_biUnion.mpr ⟨p, hp, hwp⟩)
  rw [two_e3, ← sum_subset hsub hzero, sum_biUnion (B3_pairwiseDisjoint no4 x)]
  refine sum_congr rfl fun p hp => ?_
  rw [two_e3_branch]
  refine sum_congr rfl fun w hw => ?_
  congr 1; ext w2
  simp only [mem_inter, mem_neighborFinset]
  constructor
  · rintro ⟨hww2, hw2L3⟩
    have hwL3 : w ∈ L3 M x := hsub (mem_biUnion.mpr ⟨p, hp, hw⟩)
    obtain ⟨_, _, p', hp', hwp', hw2p'⟩ := L3_adj_d2_eq_one tri no4 no7 hwL3 hw2L3 hww2
    have hpp' : p = p' := by
      by_contra hne
      exact Finset.disjoint_left.mp (B3_pairwiseDisjoint no4 x hp hp' hne) hw hwp'
    exact ⟨hww2, hpp' ▸ hw2p'⟩
  · rintro ⟨hww2, hw2p⟩
    exact ⟨hww2, hsub (mem_biUnion.mpr ⟨p, hp, hw2p⟩)⟩

private lemma Qbranch_pairwiseDisjoint (no4 : ¬ cycleGraph 4 ⊑ M) (x : V) :
    (L1 M x : Set V).PairwiseDisjoint (Qbranch M x) := by
  intro p1 hp1 p2 hp2 hne
  dsimp [Function.onFun]; rw [Finset.disjoint_left]
  intro v hv1 hv2
  have h1 := mem_filter.mp hv1
  have h2 := mem_filter.mp hv2
  obtain ⟨w, hw⟩ := card_pos.mp (by have := h1.2.1; dsimp [d3] at this; omega : 0 < (M.neighborFinset v ∩ L3 M x).card)
  exact Finset.disjoint_left.mp (B3_pairwiseDisjoint no4 x hp1 hp2 hne) (h1.2.2 w hw) (h2.2.2 w hw)

private lemma tL4_eq_sum_branches
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x : V) :
    tL4 M x = ∑ p ∈ L1 M x, t_branch M x p := by
  have hsub : (L1 M x).biUnion (Qbranch M x) ⊆ L4 M x := by
    intro v hv
    obtain ⟨p, _, hv'⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp hv').1
  have hzero : ∀ v ∈ L4 M x, v ∉ (L1 M x).biUnion (Qbranch M x) → d3 M x v - 1 = 0 := by
    intro v hv hnot
    by_contra hne
    have hge : 2 ≤ d3 M x v := by omega
    obtain ⟨p, hp, hvp⟩ := L4_coll_in_branch tri no4 no8 hv hge
    exact hnot (mem_biUnion.mpr ⟨p, hp, hvp⟩)
  rw [tL4, ← sum_subset hsub hzero, sum_biUnion (Qbranch_pairwiseDisjoint no4 x)]
  rfl

private lemma two_e3_add_tL4_eq_sum_branches
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x : V) :
    two_e3 M x + tL4 M x = ∑ p ∈ L1 M x, (two_e3_branch M x p + t_branch M x p) := by
  rw [two_e3_eq_sum_branches tri no4 no7 x, tL4_eq_sum_branches tri no4 no8 x, ← sum_add_distrib]


-- ============================================================
-- Section 4: Single-Branch Score Bound M(c1, c2, c3)
-- ============================================================

private def Mbranch (a b c : ℕ) : ℕ :=
  let s := a + b + c
  if (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) then 0
  else if s ≤ 2 then 2
  else if s = 3 then (if a = 1 ∧ b = 1 ∧ c = 1 then 4 else 3)
  else if s ≤ 5 then 4
  else if s = 6 then (if (a = 3 ∧ b = 3) ∨ (a = 3 ∧ c = 3) ∨ (b = 3 ∧ c = 3) then 6 else 5)
  else if s = 7 then 6
  else 7

private lemma Mbranch_comm12 {a b c : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) :
    Mbranch a b c = Mbranch b a c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> rfl

private lemma Mbranch_comm23 {a b c : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) :
    Mbranch a b c = Mbranch a c b := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> rfl

private lemma Mbranch_le_seven {a b c : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) :
    Mbranch a b c ≤ 7 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private lemma Mbranch_ge_four {a b c : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c)
    (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) : 4 ≤ Mbranch a b c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private lemma Mbranch_arith_C {a b c q2 q3 y2 y3 : ℕ}
    (ha2 : 2 ≤ a) (hb2 : 2 ≤ b) (ha3 : a ≤ 3) (hb3 : b ≤ 3) (hc3 : c ≤ 3)
    (hy : y2 + y3 ≤ c)
    (hq2 : q2 ≤ if a = 3 then y2 else 0) (hq3 : q3 ≤ if b = 3 then y3 else 0) :
    4 + q2 + q3 ≤ Mbranch a b c := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    (simp only [Mbranch, Nat.reduceEqDiff, ite_true, ite_false] at hq2 hq3 ⊢;
     norm_num at *; omega)

private lemma Mbranch_of_bounds {a b c k : ℕ}
    (h0 : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0) → k = 0)
    (h2 : a + b + c ≤ 2 → k ≤ 2)
    (h3a : a = 1 ∧ b = 1 ∧ c = 1 → k ≤ 4)
    (h3b : a + b + c = 3 → ¬(a = 1 ∧ b = 1 ∧ c = 1) → k ≤ 3)
    (h5 : a + b + c ≤ 5 → k ≤ 4)
    (h6a : a + b + c = 6 → (a = 3 ∧ b = 3) ∨ (a = 3 ∧ c = 3) ∨ (b = 3 ∧ c = 3) → k ≤ 6)
    (h6b : a + b + c = 6 → ¬((a = 3 ∧ b = 3) ∨ (a = 3 ∧ c = 3) ∨ (b = 3 ∧ c = 3)) → k ≤ 5)
    (h7 : a + b + c = 7 → k ≤ 6)
    (h8 : k ≤ 7) : k ≤ Mbranch a b c := by
  unfold Mbranch
  dsimp only
  by_cases c0 : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ c = 0) ∨ (b = 0 ∧ c = 0)
  · rw [if_pos c0]; have := h0 c0; omega
  · rw [if_neg c0]
    by_cases c2 : a + b + c ≤ 2
    · rw [if_pos c2]; exact h2 c2
    · rw [if_neg c2]
      by_cases c3 : a + b + c = 3
      · rw [if_pos c3]
        by_cases c3a : a = 1 ∧ b = 1 ∧ c = 1
        · rw [if_pos c3a]; exact h3a c3a
        · rw [if_neg c3a]; exact h3b c3 c3a
      · rw [if_neg c3]
        by_cases c5 : a + b + c ≤ 5
        · rw [if_pos c5]; exact h5 c5
        · rw [if_neg c5]
          by_cases c6 : a + b + c = 6
          · rw [if_pos c6]
            by_cases c6a : (a = 3 ∧ b = 3) ∨ (a = 3 ∧ c = 3) ∨ (b = 3 ∧ c = 3)
            · rw [if_pos c6a]; exact h6a c6 c6a
            · rw [if_neg c6a]; exact h6b c6 c6a
          · rw [if_neg c6]
            by_cases c7 : a + b + c = 7
            · rw [if_pos c7]; exact h7 c7
            · rw [if_neg c7]; exact h8

private lemma Mbranch_arith_E {a b c q1 q2 q3 u1 v1 u2 y2 v3 y3 : ℕ}
    (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hu : u1 + u2 ≤ a) (hv : v1 + v3 ≤ b) (hy : y2 + y3 ≤ c)
    (h1 : (q1 = 0 ∧ u1 = 0 ∧ v1 = 0) ∨ (1 ≤ q1 ∧ u1 = 1 ∧ v1 = q1) ∨ (1 ≤ q1 ∧ u1 = q1 ∧ v1 = 1))
    (h2 : (q2 = 0 ∧ u2 = 0 ∧ y2 = 0) ∨ (1 ≤ q2 ∧ u2 = 1 ∧ y2 = q2) ∨ (1 ≤ q2 ∧ u2 = q2 ∧ y2 = 1))
    (h3 : (q3 = 0 ∧ v3 = 0 ∧ y3 = 0) ∨ (1 ≤ q3 ∧ v3 = 1 ∧ y3 = q3) ∨ (1 ≤ q3 ∧ v3 = q3 ∧ y3 = 1)) :
    q1 + q2 + q3 ≤ Mbranch a b c := by
  apply Mbranch_of_bounds
  all_goals
    intros
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega

private lemma Mbranch_arith_D {a b c q1 q2 q3 eu1 ev1 u2 y2 v3 y3 : ℕ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hu : eu1 + u2 ≤ a - 1) (hv : ev1 + v3 ≤ b - 1) (hy : y2 + y3 ≤ c)
    (h1 : (q1 = 0 ∧ eu1 = 0 ∧ ev1 = 0) ∨ (1 ≤ q1 ∧ eu1 = 0 ∧ ev1 = q1) ∨ (1 ≤ q1 ∧ eu1 = q1 ∧ ev1 = 0))
    (h2 : (q2 = 0 ∧ u2 = 0 ∧ y2 = 0) ∨ (1 ≤ q2 ∧ u2 = 1 ∧ y2 = q2) ∨ (1 ≤ q2 ∧ u2 = q2 ∧ y2 = 1))
    (h3 : (q3 = 0 ∧ v3 = 0 ∧ y3 = 0) ∨ (1 ≤ q3 ∧ v3 = 1 ∧ y3 = q3) ∨ (1 ≤ q3 ∧ v3 = q3 ∧ y3 = 1)) :
    2 + q1 + q2 + q3 ≤ Mbranch a b c := by
  apply Mbranch_of_bounds
  all_goals
    intros
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> omega

private noncomputable def ePair (M : SimpleGraph V) [DecidableRel M.Adj] (A B : Finset V) : ℕ :=
  ∑ u ∈ A, (M.neighborFinset u ∩ B).card

private lemma ePair_comm (A B : Finset V) : ePair M A B = ePair M B A :=
  sum_bipartite_edges A B

private noncomputable def Q2 (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) (A B : Finset V) : Finset V :=
  (Qbranch M x p).filter fun v => d3 M x v = 2 ∧ (∃ u ∈ A, M.Adj u v) ∧ (∃ w ∈ B, M.Adj w v)

private noncomputable def Q3 (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) : Finset V :=
  (Qbranch M x p).filter fun v => d3 M x v = 3

private noncomputable def usedOn (M : SimpleGraph V) [DecidableRel M.Adj] (A Q : Finset V) : Finset V :=
  A.filter fun u => ∃ q ∈ Q, M.Adj u q

private lemma C3_card_le_three (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x y : V} (hy : y ∈ L2 M x) : (C3 M x y).card ≤ 3 := by
  have hsub : C3 M x y ⊆ M.neighborFinset y ∩ L3 M x := by
    intro w hw; have h := mem_filter.mp hw
    exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr h.2.1, h.1⟩
  have hpart := L2_neighbor_partition reg tri no4 hy
  have := card_le_card hsub; omega

private lemma C3_no_internal_edge (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    {x y u1 u2 : V} (hu1 : u1 ∈ C3 M x y) (hu2 : u2 ∈ C3 M x y) : ¬ M.Adj u1 u2 := by
  intro h; exact tri y u1 u2 (mem_filter.mp hu1).2.1 h (mem_filter.mp hu2).2.1.symm

private lemma Qbranch_at_most_one_in_C3 (no4 : ¬ cycleGraph 4 ⊑ M)
    {x y v u1 u2 : V} (hv : v ∈ L4 M x) (hy : y ∈ L2 M x)
    (hu1 : u1 ∈ C3 M x y) (hu2 : u2 ∈ C3 M x y) (h1 : M.Adj u1 v) (h2 : M.Adj u2 v) : u1 = u2 := by
  by_contra hne
  have hvy : v ≠ y := fun h => (mem_L4_iff.mp hv).2.1 (h ▸ hy)
  exact no4 (shortSquare (mem_filter.mp hu1).2.1 h1 h2.symm (mem_filter.mp hu2).2.1.symm hvy.symm hne)

private lemma ePair_at_most_one_nbr (no4 : ¬ cycleGraph 4 ⊑ M)
    {x a1 a2 u v1 v2 : V} (_ha1 : a1 ∈ L2 M x) (ha2 : a2 ∈ L2 M x) (_ha12 : a1 ≠ a2)
    (hu : u ∈ C3 M x a1) (hv1 : v1 ∈ C3 M x a2) (hv2 : v2 ∈ C3 M x a2)
    (h1 : M.Adj u v1) (h2 : M.Adj u v2) : v1 = v2 := by
  by_contra hne
  have hua2 : u ≠ a2 := fun h => (mem_L3_iff.mp (mem_filter.mp hu).1).2.2 (h ▸ ha2)
  exact no4 (shortSquare h1 (mem_filter.mp hv1).2.1.symm (mem_filter.mp hv2).2.1 h2.symm hua2 hne)

private lemma ePair_le_min (no4 : ¬ cycleGraph 4 ⊑ M)
    {x a1 a2 : V} (ha1 : a1 ∈ L2 M x) (ha2 : a2 ∈ L2 M x) (ha12 : a1 ≠ a2) :
    ePair M (C3 M x a1) (C3 M x a2) ≤ (C3 M x a1).card ∧
    ePair M (C3 M x a1) (C3 M x a2) ≤ (C3 M x a2).card := by
  have h1 : ∀ u ∈ C3 M x a1, (M.neighborFinset u ∩ C3 M x a2).card ≤ 1 := by
    intro u hu; rw [card_le_one]; intro v1 hv1 v2 hv2
    exact ePair_at_most_one_nbr no4 ha1 ha2 ha12 hu (mem_inter.mp hv1).2 (mem_inter.mp hv2).2
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv1).1) ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv2).1)
  have h2 : ∀ v ∈ C3 M x a2, (M.neighborFinset v ∩ C3 M x a1).card ≤ 1 := by
    intro v hv; rw [card_le_one]; intro u1 hu1 u2 hu2
    exact ePair_at_most_one_nbr no4 ha2 ha1 ha12.symm hv (mem_inter.mp hu1).2 (mem_inter.mp hu2).2
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu1).1) ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu2).1)
  constructor
  · calc ePair M (C3 M x a1) (C3 M x a2) ≤ ∑ _ ∈ C3 M x a1, 1 := sum_le_sum h1
      _ = (C3 M x a1).card := by simp
  · rw [ePair_comm]
    calc ePair M (C3 M x a2) (C3 M x a1) ≤ ∑ _ ∈ C3 M x a2, 1 := sum_le_sum h2
      _ = (C3 M x a2).card := by simp

private lemma ePair_cross_share
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p a1 a2 a3 u1 u2 v1 y2 : V}
    (hp : p ∈ L1 M x) (ha1 : a1 ∈ B2 M x p) (ha2 : a2 ∈ B2 M x p) (ha3 : a3 ∈ B2 M x p)
    (_h12 : a1 ≠ a2) (_h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (hu1 : u1 ∈ C3 M x a1) (hu2 : u2 ∈ C3 M x a1) (hv1 : v1 ∈ C3 M x a2) (hy2 : y2 ∈ C3 M x a3)
    (he1 : M.Adj u1 v1) (he2 : M.Adj u2 y2) : u1 = u2 := by
  by_contra hne
  have hpa1 : M.Adj p a1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha1).2
  have hpa2 : M.Adj p a2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha2).2
  have hpa3 : M.Adj p a3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha3).2
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha1⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha2⟩
  have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha3⟩
  have hu1p : u1 ≠ p := fun h => (mem_L3_iff.mp (mem_filter.mp hu1).1).2.1 (h ▸ hp)
  have hu2p : u2 ≠ p := fun h => (mem_L3_iff.mp (mem_filter.mp hu2).1).2.1 (h ▸ hp)
  have hv1p : v1 ≠ p := fun h => (mem_L3_iff.mp (mem_filter.mp hv1).1).2.1 (h ▸ hp)
  have hy2p : y2 ≠ p := fun h => (mem_L3_iff.mp (mem_filter.mp hy2).1).2.1 (h ▸ hp)
  have hv1a1 : v1 ≠ a1 := fun h => (mem_L3_iff.mp (mem_filter.mp hv1).1).2.2 (h ▸ ha1L2)
  have hu1a2 : u1 ≠ a2 := fun h => (mem_L3_iff.mp (mem_filter.mp hu1).1).2.2 (h ▸ ha2L2)
  have hy2a1 : y2 ≠ a1 := fun h => (mem_L3_iff.mp (mem_filter.mp hy2).1).2.2 (h ▸ ha1L2)
  have hu2a3 : u2 ≠ a3 := fun h => (mem_L3_iff.mp (mem_filter.mp hu2).1).2.2 (h ▸ ha3L2)
  exact c8_of_8 tri no4 no8 hpa2 (mem_filter.mp hv1).2.1 he1.symm (mem_filter.mp hu1).2.1.symm
    (mem_filter.mp hu2).2.1 he2 (mem_filter.mp hy2).2.1.symm hpa3.symm
    hv1p.symm hu1a2.symm hv1a1 hne hy2a1.symm hu2a3 hy2p h23.symm

private lemma Q2_pair_share
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x a1 a2 u1 u2 v1 v2 q1 q2 : V}
    (ha1 : a1 ∈ L2 M x) (ha2 : a2 ∈ L2 M x) (ha12 : a1 ≠ a2)
    (hu1 : u1 ∈ C3 M x a1) (hu2 : u2 ∈ C3 M x a1) (hv1 : v1 ∈ C3 M x a2) (hv2 : v2 ∈ C3 M x a2)
    (hq1 : q1 ∈ L4 M x) (hq2 : q2 ∈ L4 M x)
    (h1u : M.Adj u1 q1) (h1v : M.Adj v1 q1) (h2u : M.Adj u2 q2) (h2v : M.Adj v2 q2) :
    u1 = u2 ∨ v1 = v2 := by
  by_contra h
  push Not at h
  have hq1a1 : q1 ≠ a1 := fun e => (mem_L4_iff.mp hq1).2.1 (e ▸ ha1)
  have hq1a2 : q1 ≠ a2 := fun e => (mem_L4_iff.mp hq1).2.1 (e ▸ ha2)
  have hq2a1 : q2 ≠ a1 := fun e => (mem_L4_iff.mp hq2).2.1 (e ▸ ha1)
  have hq2a2 : q2 ≠ a2 := fun e => (mem_L4_iff.mp hq2).2.1 (e ▸ ha2)
  have hu1v1 : u1 ≠ v1 := fun e => ha12 (C3_unique_parent ha1 ha2 hu1 (e ▸ hv1))
  have hv2u2 : v2 ≠ u2 := fun e => ha12.symm (C3_unique_parent ha2 ha1 hv2 (e ▸ hu2))
  exact c8_of_8 tri no4 no8 (mem_filter.mp hu1).2.1 h1u h1v.symm (mem_filter.mp hv1).2.1.symm
    (mem_filter.mp hv2).2.1 h2v h2u.symm (mem_filter.mp hu2).2.1.symm
    hq1a1.symm hu1v1 hq1a2 h.2 hq2a2.symm hv2u2 hq2a1 h.1.symm


private lemma Q2_used_star
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p a1 a2 : V} (ha1 : a1 ∈ L2 M x) (ha2 : a2 ∈ L2 M x) (ha12 : a1 ≠ a2) :
    let Q := Q2 M x p (C3 M x a1) (C3 M x a2)
    let U1 := usedOn M (C3 M x a1) Q
    let U2 := usedOn M (C3 M x a2) Q
    (Q.card = 0 ∧ U1.card = 0 ∧ U2.card = 0) ∨
    (1 ≤ Q.card ∧ U1.card = 1 ∧ U2.card = Q.card) ∨
    (1 ≤ Q.card ∧ U1.card = Q.card ∧ U2.card = 1) := by
  intro Q U1 U2
  by_cases hQ : Q.card = 0
  · left
    have hQe : Q = ∅ := card_eq_zero.mp hQ
    refine ⟨hQ, ?_, ?_⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
      obtain ⟨_, q, hq, _⟩ := mem_filter.mp hu; rw [hQe] at hq; exact notMem_empty q hq
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨_, q, hq, _⟩ := mem_filter.mp hv; rw [hQe] at hq; exact notMem_empty q hq
  · have hQpos : 1 ≤ Q.card := by omega
    -- Each q ∈ Q has a unique neighbor in C3 a1 and a unique neighbor in C3 a2
    have huniq1 : ∀ q ∈ Q, ∃! u, u ∈ C3 M x a1 ∧ M.Adj u q := by
      intro q hq
      have hqf := mem_filter.mp hq
      obtain ⟨u, hu, huq⟩ := hqf.2.2.1
      refine ⟨u, ⟨hu, huq⟩, fun u' ⟨hu', hu'q⟩ => ?_⟩
      exact Qbranch_at_most_one_in_C3 no4 (mem_filter.mp hqf.1).1 ha1 hu' hu hu'q huq
    have huniq2 : ∀ q ∈ Q, ∃! v, v ∈ C3 M x a2 ∧ M.Adj v q := by
      intro q hq
      have hqf := mem_filter.mp hq
      obtain ⟨v, hv, hvq⟩ := hqf.2.2.2
      refine ⟨v, ⟨hv, hvq⟩, fun v' ⟨hv', hv'q⟩ => ?_⟩
      exact Qbranch_at_most_one_in_C3 no4 (mem_filter.mp hqf.1).1 ha2 hv' hv hv'q hvq
    -- Case Q.card = 1
    by_cases hQ1 : Q.card = 1
    · right; left
      obtain ⟨q, hq_eq⟩ := card_eq_one.mp hQ1
      have hq : q ∈ Q := by rw [hq_eq]; simp
      obtain ⟨u, ⟨hu, huq⟩, hu_uniq⟩ := huniq1 q hq
      obtain ⟨v, ⟨hv, hvq⟩, hv_uniq⟩ := huniq2 q hq
      have hU1 : U1 = {u} := by
        ext u'; simp only [U1, usedOn, mem_filter, mem_singleton]
        constructor
        · rintro ⟨hu', q', hq', hu'q'⟩
          rw [hq_eq, mem_singleton] at hq'; subst hq'
          exact hu_uniq u' ⟨hu', hu'q'⟩
        · rintro rfl; exact ⟨hu, q, hq, huq⟩
      have hU2 : U2 = {v} := by
        ext v'; simp only [U2, usedOn, mem_filter, mem_singleton]
        constructor
        · rintro ⟨hv', q', hq', hv'q'⟩
          rw [hq_eq, mem_singleton] at hq'; subst hq'
          exact hv_uniq v' ⟨hv', hv'q'⟩
        · rintro rfl; exact ⟨hv, q, hq, hvq⟩
      rw [hU1, hU2, card_singleton, card_singleton, hQ1]; exact ⟨by omega, rfl, rfl⟩
    · -- Case Q.card ≥ 2: pick q1 ≠ q2 ∈ Q
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := one_lt_card.mp (by omega : 1 < Q.card)
      obtain ⟨u1, ⟨hu1, h1u⟩, hu1_uniq⟩ := huniq1 q1 hq1
      obtain ⟨v1, ⟨hv1, h1v⟩, hv1_uniq⟩ := huniq2 q1 hq1
      obtain ⟨u2, ⟨hu2, h2u⟩, hu2_uniq⟩ := huniq1 q2 hq2
      obtain ⟨v2, ⟨hv2, h2v⟩, hv2_uniq⟩ := huniq2 q2 hq2
      have hshare := Q2_pair_share tri no4 no8 ha1 ha2 ha12 hu1 hu2 hv1 hv2
        (mem_filter.mp (mem_filter.mp hq1).1).1 (mem_filter.mp (mem_filter.mp hq2).1).1 h1u h1v h2u h2v
      -- Cannot share both u and v (by ¬C4)
      have hnotboth : ¬(u1 = u2 ∧ v1 = v2) := by
        rintro ⟨rfl, rfl⟩
        have hu1v1 : u1 ≠ v1 := fun e => ha12 (C3_unique_parent ha1 ha2 hu1 (e ▸ hv1))
        exact no4 (shortSquare h1u h1v.symm h2v h2u.symm hu1v1 hq12)
      rcases hshare with rfl | rfl
      · -- Shared center u1 in C3 a1; v1 ≠ v2
        have hv12 : v1 ≠ v2 := fun e => hnotboth ⟨rfl, e⟩
        have hall_u1 : ∀ q ∈ Q, M.Adj u1 q := by
          intro q hq
          obtain ⟨u, ⟨hu, huq⟩, _⟩ := huniq1 q hq
          obtain ⟨v, ⟨hv, hvq⟩, _⟩ := huniq2 q hq
          have h1 := Q2_pair_share tri no4 no8 ha1 ha2 ha12 hu1 hu hv1 hv
            (mem_filter.mp (mem_filter.mp hq1).1).1 (mem_filter.mp (mem_filter.mp hq).1).1 h1u h1v huq hvq
          have h2 := Q2_pair_share tri no4 no8 ha1 ha2 ha12 hu1 hu hv2 hv
            (mem_filter.mp (mem_filter.mp hq2).1).1 (mem_filter.mp (mem_filter.mp hq).1).1 h2u h2v huq hvq
          rcases h1 with rfl | rfl
          · exact huq
          · rcases h2 with rfl | hv_eq
            · exact huq
            · exact (hv12 hv_eq.symm).elim
        have hU1 : U1 = {u1} := by
          ext u'; simp only [U1, usedOn, mem_filter, mem_singleton]
          constructor
          · rintro ⟨hu', q, hq, hu'q⟩
            exact (huniq1 q hq).choose_spec.2 u' ⟨hu', hu'q⟩ |>.trans
              ((huniq1 q hq).choose_spec.2 u1 ⟨hu1, hall_u1 q hq⟩).symm
          · rintro rfl; exact ⟨hu1, q1, hq1, h1u⟩
        -- Bijection Q -> U2 via unique C3 a2 neighbor
        have hU2_card : U2.card = Q.card := by
          refine (Finset.card_bij (fun q hq => (huniq2 q hq).choose) ?_ ?_ ?_).symm
          · intro q hq
            have hs := (huniq2 q hq).choose_spec.1
            exact mem_filter.mpr ⟨hs.1, q, hq, hs.2⟩
          · intro qa hqa qb hqb heq
            by_contra hne
            have hsa := (huniq2 qa hqa).choose_spec.1
            have hsb := (huniq2 qb hqb).choose_spec.1
            rw [← heq] at hsb
            have hne_uv : u1 ≠ (huniq2 qa hqa).choose := fun e =>
              ha12 (C3_unique_parent ha1 ha2 hu1 (e ▸ hsa.1))
            exact no4 (shortSquare (hall_u1 qa hqa) hsa.2.symm hsb.2 (hall_u1 qb hqb).symm hne_uv hne)
          · intro v hv
            obtain ⟨hvC, q, hq, hvq⟩ := mem_filter.mp hv
            exact ⟨q, hq, ((huniq2 q hq).choose_spec.2 v ⟨hvC, hvq⟩).symm⟩
        right; left; rw [hU1, card_singleton]; exact ⟨hQpos, rfl, hU2_card⟩
      · -- Shared center v1 in C3 a2; u1 ≠ u2
        have hu12 : u1 ≠ u2 := fun e => hnotboth ⟨e, rfl⟩
        have hall_v1 : ∀ q ∈ Q, M.Adj v1 q := by
          intro q hq
          obtain ⟨u, ⟨hu, huq⟩, _⟩ := huniq1 q hq
          obtain ⟨v, ⟨hv, hvq⟩, _⟩ := huniq2 q hq
          have h1 := Q2_pair_share tri no4 no8 ha1 ha2 ha12 hu1 hu hv1 hv
            (mem_filter.mp (mem_filter.mp hq1).1).1 (mem_filter.mp (mem_filter.mp hq).1).1 h1u h1v huq hvq
          have h2 := Q2_pair_share tri no4 no8 ha1 ha2 ha12 hu2 hu hv1 hv
            (mem_filter.mp (mem_filter.mp hq2).1).1 (mem_filter.mp (mem_filter.mp hq).1).1 h2u h2v huq hvq
          rcases h1 with rfl | rfl
          · rcases h2 with hu_eq | rfl
            · exact (hu12 hu_eq.symm).elim
            · exact hvq
          · exact hvq
        have hU2 : U2 = {v1} := by
          ext v'; simp only [U2, usedOn, mem_filter, mem_singleton]
          constructor
          · rintro ⟨hv', q, hq, hv'q⟩
            exact (huniq2 q hq).choose_spec.2 v' ⟨hv', hv'q⟩ |>.trans
              ((huniq2 q hq).choose_spec.2 v1 ⟨hv1, hall_v1 q hq⟩).symm
          · rintro rfl; exact ⟨hv1, q1, hq1, h1v⟩
        have hU1_card : U1.card = Q.card := by
          refine (Finset.card_bij (fun q hq => (huniq1 q hq).choose) ?_ ?_ ?_).symm
          · intro q hq
            have hs := (huniq1 q hq).choose_spec.1
            exact mem_filter.mpr ⟨hs.1, q, hq, hs.2⟩
          · intro qa hqa qb hqb heq
            by_contra hne
            have hsa := (huniq1 qa hqa).choose_spec.1
            have hsb := (huniq1 qb hqb).choose_spec.1
            rw [← heq] at hsb
            have hne_uv : (huniq1 qa hqa).choose ≠ v1 := fun e =>
              ha12 (C3_unique_parent ha1 ha2 hsa.1 (e ▸ hv1))
            exact no4 (shortSquare hsa.2 (hall_v1 qa hqa).symm (hall_v1 qb hqb) hsb.2.symm hne_uv hne)
          · intro u hu
            obtain ⟨huC, q, hq, huq⟩ := mem_filter.mp hu
            exact ⟨q, hq, ((huniq1 q hq).choose_spec.2 u ⟨huC, huq⟩).symm⟩
        right; right; rw [hU2, card_singleton]; exact ⟨hQpos, hU1_card, rfl⟩

private lemma Q2_cross_disjoint
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p a1 a2 a3 : V}
    (hp : p ∈ L1 M x) (ha1 : a1 ∈ B2 M x p) (ha2 : a2 ∈ B2 M x p) (ha3 : a3 ∈ B2 M x p)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    Disjoint (usedOn M (C3 M x a1) (Q2 M x p (C3 M x a1) (C3 M x a2)))
             (usedOn M (C3 M x a1) (Q2 M x p (C3 M x a1) (C3 M x a3))) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  obtain ⟨huC, q1, hq1, huq1⟩ := mem_filter.mp hu1
  obtain ⟨_, q2, hq2, huq2⟩ := mem_filter.mp hu2
  obtain ⟨v1, hv1, hv1q1⟩ := (mem_filter.mp hq1).2.2.2
  obtain ⟨y1, hy1, hy1q2⟩ := (mem_filter.mp hq2).2.2.2
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha1⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha2⟩
  have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha3⟩
  have hpa2 : M.Adj p a2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha2).2
  have hpa3 : M.Adj p a3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha3).2
  have hq1L4 : q1 ∈ L4 M x := (mem_filter.mp (mem_filter.mp hq1).1).1
  have hq2L4 : q2 ∈ L4 M x := (mem_filter.mp (mem_filter.mp hq2).1).1
  have hq12 : q1 ≠ q2 := by
    rintro rfl
    -- q1 would have 3 distinct L3-neighbors u, v1, y1, contradicting d3 q1 = 2
    have hcard : ({u, v1, y1} : Finset V).card ≤ d3 M x q1 := by
      refine card_le_card ?_
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr huq1.symm, (mem_filter.mp huC).1⟩
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hv1q1.symm, (mem_filter.mp hv1).1⟩
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hy1q2.symm, (mem_filter.mp hy1).1⟩
    have huv : u ≠ v1 := fun e => h12 (C3_unique_parent ha1L2 ha2L2 huC (e ▸ hv1))
    have huy : u ≠ y1 := fun e => h13 (C3_unique_parent ha1L2 ha3L2 huC (e ▸ hy1))
    have hvy : v1 ≠ y1 := fun e => h23 (C3_unique_parent ha2L2 ha3L2 hv1 (e ▸ hy1))
    have h3 : ({u, v1, y1} : Finset V).card = 3 := by simp [huv, huy, hvy]
    have hd2 : d3 M x q1 = 2 := (mem_filter.mp hq1).2.1
    omega
  have hv1p : v1 ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hv1).1).2.1 (e ▸ hp)
  have hy1p : y1 ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hy1).1).2.1 (e ▸ hp)
  have hq1a2 : q1 ≠ a2 := fun e => (mem_L4_iff.mp hq1L4).2.1 (e ▸ ha2L2)
  have hq2a3 : q2 ≠ a3 := fun e => (mem_L4_iff.mp hq2L4).2.1 (e ▸ ha3L2)
  have huv : u ≠ v1 := fun e => h12 (C3_unique_parent ha1L2 ha2L2 huC (e ▸ hv1))
  have huy : u ≠ y1 := fun e => h13 (C3_unique_parent ha1L2 ha3L2 huC (e ▸ hy1))
  exact c8_of_8 tri no4 no8 hpa2 (mem_filter.mp hv1).2.1 hv1q1 huq1.symm huq2 hy1q2.symm
    (mem_filter.mp hy1).2.1.symm hpa3.symm
    hv1p.symm hq1a2.symm huv.symm hq12 huy hq2a3 hy1p h23.symm

private lemma ePair_Q2_same_share
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no7 : ¬ cycleGraph 7 ⊑ M)
    {x a1 a2 u1 u2 v1 v2 q : V}
    (ha1 : a1 ∈ L2 M x) (ha2 : a2 ∈ L2 M x) (ha12 : a1 ≠ a2)
    (hu1 : u1 ∈ C3 M x a1) (hu2 : u2 ∈ C3 M x a1) (hv1 : v1 ∈ C3 M x a2) (hv2 : v2 ∈ C3 M x a2)
    (hq : q ∈ L4 M x) (he : M.Adj u1 v1) (hqu : M.Adj u2 q) (hqv : M.Adj v2 q) :
    u1 = u2 ∨ v1 = v2 := by
  by_contra h
  push Not at h
  have hqa1 : q ≠ a1 := fun e => (mem_L4_iff.mp hq).2.1 (e ▸ ha1)
  have hqa2 : q ≠ a2 := fun e => (mem_L4_iff.mp hq).2.1 (e ▸ ha2)
  have hv1a1 : v1 ≠ a1 := fun e => (mem_L3_iff.mp (mem_filter.mp hv1).1).2.2 (e ▸ ha1)
  have hu1a2 : u1 ≠ a2 := fun e => (mem_L3_iff.mp (mem_filter.mp hu1).1).2.2 (e ▸ ha2)
  have hu2v2 : u2 ≠ v2 := fun e => ha12 (C3_unique_parent ha1 ha2 hu2 (e ▸ hv2))
  exact c7_of_7 tri no7 (mem_filter.mp hu1).2.1 he (mem_filter.mp hv1).2.1.symm
    (mem_filter.mp hv2).2.1 hqv hqu.symm (mem_filter.mp hu2).2.1.symm
    hv1a1.symm hu1a2 h.2 hqa2.symm hu2v2.symm hqa1 h.1.symm

private lemma ePair_two_kills_Q2
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p a1 a2 u1 u2 v1 v2 q : V}
    (hp : p ∈ L1 M x) (ha1 : a1 ∈ B2 M x p) (ha2 : a2 ∈ B2 M x p) (ha12 : a1 ≠ a2)
    (hu1 : u1 ∈ C3 M x a1) (hu2 : u2 ∈ C3 M x a1) (hv1 : v1 ∈ C3 M x a2) (hv2 : v2 ∈ C3 M x a2)
    (hu12 : u1 ≠ u2) (hv12 : v1 ≠ v2) (he1 : M.Adj u1 v1) (he2 : M.Adj u2 v2)
    (hq : q ∈ Q2 M x p (C3 M x a1) (C3 M x a2)) : False := by
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha1⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha2⟩
  have hpa1 : M.Adj p a1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha1).2
  have hpa2 : M.Adj p a2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha2).2
  have hqL4 : q ∈ L4 M x := (mem_filter.mp (mem_filter.mp hq).1).1
  obtain ⟨uq, huq, hqu⟩ := (mem_filter.mp hq).2.2.1
  obtain ⟨vq, hvq, hqv⟩ := (mem_filter.mp hq).2.2.2
  have hs1 := ePair_Q2_same_share tri no7 ha1L2 ha2L2 ha12 hu1 huq hv1 hvq hqL4 he1 hqu hqv
  have hs2 := ePair_Q2_same_share tri no7 ha1L2 ha2L2 ha12 hu2 huq hv2 hvq hqL4 he2 hqu hqv

  have hC8 : ∀ (ua ub va vb : V), ua ∈ C3 M x a1 → ub ∈ C3 M x a1 → va ∈ C3 M x a2 → vb ∈ C3 M x a2 →
      M.Adj ua va → M.Adj ub vb → M.Adj ua q → M.Adj vb q → False := by
    intro ua ub va vb hua hub hva hvb hea heb hqa hqb
    have huap : ua ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hua).1).2.1 (e ▸ hp)
    have hubp : ub ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hub).1).2.1 (e ▸ hp)
    have hvap : va ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hva).1).2.1 (e ▸ hp)
    have hvbp : vb ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hvb).1).2.1 (e ▸ hp)
    have hqva : q ≠ va := fun e => (mem_L4_iff.mp hqL4).2.2 (e ▸ (mem_filter.mp hva).1)
    have hqub : q ≠ ub := fun e => (mem_L4_iff.mp hqL4).2.2 (e ▸ (mem_filter.mp hub).1)
    have huab : ua ≠ vb := fun e => ha12 (C3_unique_parent ha1L2 ha2L2 hua (e ▸ hvb))
    have huba : ub ≠ va := fun e => ha12 (C3_unique_parent ha1L2 ha2L2 hub (e ▸ hva))
    have hvba2 : vb ≠ a1 := fun e => (mem_L3_iff.mp (mem_filter.mp hvb).1).2.2 (e ▸ ha1L2)
    have hu1a2 : ua ≠ a2 := fun e => (mem_L3_iff.mp (mem_filter.mp hua).1).2.2 (e ▸ ha2L2)
    exact c8_of_8 tri no4 no8 hpa1 (mem_filter.mp hub).2.1 heb hqb hqa.symm hea
      (mem_filter.mp hva).2.1.symm hpa2.symm
      hubp.symm hvba2.symm hqub.symm huab.symm hqva hu1a2 hvap ha12.symm
  rcases hs1 with rfl | rfl
  · rcases hs2 with h | rfl
    · exact hu12 h.symm
    · exact hC8 u1 u2 v1 v2 hu1 hu2 hv1 hv2 he1 he2 hqu hqv
  · rcases hs2 with rfl | h
    · exact hC8 u2 u1 v2 v1 hu2 hu1 hv2 hv1 he2 he1 hqu hqv
    · exact hv12 h.symm

private lemma ePair_Q2_cross_disjoint
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no7 : ¬ cycleGraph 7 ⊑ M)
    {x p a1 a2 a3 u1 v1 : V}
    (hp : p ∈ L1 M x) (ha1 : a1 ∈ B2 M x p) (ha2 : a2 ∈ B2 M x p) (ha3 : a3 ∈ B2 M x p)
    (_h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (hu1 : u1 ∈ C3 M x a1) (hv1 : v1 ∈ C3 M x a2) (he : M.Adj u1 v1) :
    u1 ∉ usedOn M (C3 M x a1) (Q2 M x p (C3 M x a1) (C3 M x a3)) := by
  intro hmem
  obtain ⟨_, q, hq, huq⟩ := mem_filter.mp hmem
  obtain ⟨y1, hy1, hyq⟩ := (mem_filter.mp hq).2.2.2
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha1⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha2⟩
  have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha3⟩
  have hpa2 : M.Adj p a2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha2).2
  have hpa3 : M.Adj p a3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha3).2
  have hqL4 : q ∈ L4 M x := (mem_filter.mp (mem_filter.mp hq).1).1
  have hv1p : v1 ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hv1).1).2.1 (e ▸ hp)
  have hy1p : y1 ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hy1).1).2.1 (e ▸ hp)
  have hu1a2 : u1 ≠ a2 := fun e => (mem_L3_iff.mp (mem_filter.mp hu1).1).2.2 (e ▸ ha2L2)
  have hqv1 : q ≠ v1 := fun e => (mem_L4_iff.mp hqL4).2.2 (e ▸ (mem_filter.mp hv1).1)
  have hqa3 : q ≠ a3 := fun e => (mem_L4_iff.mp hqL4).2.1 (e ▸ ha3L2)
  have hu1y1 : u1 ≠ y1 := fun e => h13 (C3_unique_parent ha1L2 ha3L2 hu1 (e ▸ hy1))
  exact c7_of_7 tri no7 hpa2 (mem_filter.mp hv1).2.1 he.symm huq hyq.symm
    (mem_filter.mp hy1).2.1.symm hpa3.symm
    hv1p.symm hu1a2.symm hqv1.symm hu1y1 hqa3 hy1p h23.symm

private lemma ePair_star_kills_Q2_same
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p a1 a2 a3 u1 v1 y1 : V}
    (hp : p ∈ L1 M x) (ha1 : a1 ∈ B2 M x p) (ha2 : a2 ∈ B2 M x p) (ha3 : a3 ∈ B2 M x p)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (hu1 : u1 ∈ C3 M x a1) (hv1 : v1 ∈ C3 M x a2) (hy1 : y1 ∈ C3 M x a3)
    (hev : M.Adj u1 v1) (hey : M.Adj u1 y1) :
    Q2 M x p (C3 M x a1) (C3 M x a2) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro q hq
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha1⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha2⟩
  have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha3⟩
  have hpa1 : M.Adj p a1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha1).2
  have hpa3 : M.Adj p a3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha3).2
  have hqL4 : q ∈ L4 M x := (mem_filter.mp (mem_filter.mp hq).1).1
  obtain ⟨u2, hu2, hqu⟩ := (mem_filter.mp hq).2.2.1
  obtain ⟨v2, hv2, hqv⟩ := (mem_filter.mp hq).2.2.2
  -- u2 cannot be u1 (by ePair_Q2_cross_disjoint on edge u1-y1 and Q2(a1,a2))
  have hu12 : u1 ≠ u2 := by
    rintro rfl
    exact ePair_Q2_cross_disjoint tri no7 hp ha1 ha3 ha2 h13 h12 h23.symm hu1 hy1 hey
      (mem_filter.mpr ⟨hu1, q, hq, hqu⟩)
  -- By ePair_Q2_same_share on u1-v1, v2 = v1
  have hv12 : v1 = v2 := by
    rcases ePair_Q2_same_share tri no7 ha1L2 ha2L2 h12 hu1 hu2 hv1 hv2 hqL4 hev hqu hqv with h | h
    · exact (hu12 h).elim
    · exact h
  subst hv12
  -- C8: p - a3 - y1 - u1 - v1 - q - u2 - a1 - p
  have hy1p : y1 ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hy1).1).2.1 (e ▸ hp)
  have hu2p : u2 ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hu2).1).2.1 (e ▸ hp)
  have hu1a3 : u1 ≠ a3 := fun e => (mem_L3_iff.mp (mem_filter.mp hu1).1).2.2 (e ▸ ha3L2)
  have hy1v1 : y1 ≠ v1 := fun e => h23.symm (C3_unique_parent ha3L2 ha2L2 hy1 (e ▸ hv1))
  have hqu1 : q ≠ u1 := fun e => (mem_L4_iff.mp hqL4).2.2 (e ▸ (mem_filter.mp hu1).1)
  have hv1u2 : v1 ≠ u2 := fun e => h12.symm (C3_unique_parent ha2L2 ha1L2 hv1 (e ▸ hu2))
  have hqa1 : q ≠ a1 := fun e => (mem_L4_iff.mp hqL4).2.1 (e ▸ ha1L2)
  exact c8_of_8 tri no4 no8 hpa3 (mem_filter.mp hy1).2.1 hey.symm hev hqv hqu.symm
    (mem_filter.mp hu2).2.1.symm hpa1.symm
    hy1p.symm hu1a3.symm hy1v1 hqu1.symm hv1u2 hqa1 hu2p h13

private lemma ePair_star_kills_Q2_opp
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p a1 a2 a3 u1 v1 y1 : V}
    (hp : p ∈ L1 M x) (ha1 : a1 ∈ B2 M x p) (ha2 : a2 ∈ B2 M x p) (ha3 : a3 ∈ B2 M x p)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (hu1 : u1 ∈ C3 M x a1) (hv1 : v1 ∈ C3 M x a2) (hy1 : y1 ∈ C3 M x a3)
    (hev : M.Adj u1 v1) (hey : M.Adj u1 y1) :
    Q2 M x p (C3 M x a2) (C3 M x a3) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro q hq
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha1⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha2⟩
  have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha3⟩
  have hqL4 : q ∈ L4 M x := (mem_filter.mp (mem_filter.mp hq).1).1
  obtain ⟨v2, hv2, hqv⟩ := (mem_filter.mp hq).2.2.1
  obtain ⟨y2, hy2, hqy⟩ := (mem_filter.mp hq).2.2.2
  have hv12 : v1 ≠ v2 := by
    rintro rfl
    exact ePair_Q2_cross_disjoint tri no7 hp ha2 ha1 ha3 h12.symm h23 h13 hv1 hu1 hev.symm
      (mem_filter.mpr ⟨hv1, q, hq, hqv⟩)
  have hy12 : y1 ≠ y2 := by
    rintro rfl
    have hq' : q ∈ Q2 M x p (C3 M x a3) (C3 M x a2) :=
      mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.1, ⟨y1, hy1, hqy⟩, ⟨v2, hv2, hqv⟩⟩
    exact ePair_Q2_cross_disjoint tri no7 hp ha3 ha1 ha2 h13.symm h23.symm h12 hy1 hu1 hey.symm
      (mem_filter.mpr ⟨hy1, q, hq', hqy⟩)
  -- C8: a2 - v1 - u1 - y1 - a3 - y2 - q - v2 - a2
  have hu1a2 : u1 ≠ a2 := fun e => (mem_L3_iff.mp (mem_filter.mp hu1).1).2.2 (e ▸ ha2L2)
  have hv1y1 : v1 ≠ y1 := fun e => h23 (C3_unique_parent ha2L2 ha3L2 hv1 (e ▸ hy1))
  have hu1a3 : u1 ≠ a3 := fun e => (mem_L3_iff.mp (mem_filter.mp hu1).1).2.2 (e ▸ ha3L2)
  have hqa3 : q ≠ a3 := fun e => (mem_L4_iff.mp hqL4).2.1 (e ▸ ha3L2)
  have hy2v2 : y2 ≠ v2 := fun e => h23.symm (C3_unique_parent ha3L2 ha2L2 hy2 (e ▸ hv2))
  have hqa2 : q ≠ a2 := fun e => (mem_L4_iff.mp hqL4).2.1 (e ▸ ha2L2)
  exact c8_of_8 tri no4 no8 (mem_filter.mp hv1).2.1 hev.symm hey (mem_filter.mp hy1).2.1.symm
    (mem_filter.mp hy2).2.1 hqy hqv.symm (mem_filter.mp hv2).2.1.symm
    hu1a2.symm hv1y1 hu1a3 hy12 hqa3.symm hy2v2 hqa2 hv12.symm


private lemma Q3_kills_ePair_and_Q2
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p a1 a2 a3 q : V}
    (hp : p ∈ L1 M x) (hB2 : B2 M x p = {a1, a2, a3})
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (hq : q ∈ Q3 M x p) :
    two_e3_branch M x p = 0 ∧ t_branch M x p = 2 ∧
    1 ≤ (C3 M x a1).card ∧ 1 ≤ (C3 M x a2).card ∧ 1 ≤ (C3 M x a3).card := by
  have ha1 : a1 ∈ B2 M x p := by rw [hB2]; simp
  have ha2 : a2 ∈ B2 M x p := by rw [hB2]; simp
  have ha3 : a3 ∈ B2 M x p := by rw [hB2]; simp
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha1⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha2⟩
  have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha3⟩
  have hqB := (mem_filter.mp hq).1
  have hqL4 : q ∈ L4 M x := (mem_filter.mp hqB).1
  have hq_d3 : d3 M x q = 3 := (mem_filter.mp hq).2
  have hq_sub : M.neighborFinset q ∩ L3 M x ⊆ C3 M x a1 ∪ C3 M x a2 ∪ C3 M x a3 := by
    intro w hw
    have hwB3 := (mem_filter.mp hqB).2.2 w hw
    obtain ⟨y, hy, hwy⟩ := mem_biUnion.mp hwB3
    rw [hB2] at hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [hwy]
  -- At most 1 neighbor in each C3 a_i, and total is 3 => exactly 1 in each!
  have hle1 : (M.neighborFinset q ∩ C3 M x a1).card ≤ 1 := by
    rw [card_le_one]; intro w1 h1 w2 h2
    exact Qbranch_at_most_one_in_C3 no4 hqL4 ha1L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp h1).1).symm ((M.mem_neighborFinset _ _).mp (mem_inter.mp h2).1).symm
  have hle2 : (M.neighborFinset q ∩ C3 M x a2).card ≤ 1 := by
    rw [card_le_one]; intro w1 h1 w2 h2
    exact Qbranch_at_most_one_in_C3 no4 hqL4 ha2L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp h1).1).symm ((M.mem_neighborFinset _ _).mp (mem_inter.mp h2).1).symm
  have hle3 : (M.neighborFinset q ∩ C3 M x a3).card ≤ 1 := by
    rw [card_le_one]; intro w1 h1 w2 h2
    exact Qbranch_at_most_one_in_C3 no4 hqL4 ha3L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp h1).1).symm ((M.mem_neighborFinset _ _).mp (mem_inter.mp h2).1).symm
  have hsum3 : d3 M x q ≤ (M.neighborFinset q ∩ C3 M x a1).card +
      (M.neighborFinset q ∩ C3 M x a2).card + (M.neighborFinset q ∩ C3 M x a3).card := by
    have hsub' : M.neighborFinset q ∩ L3 M x ⊆
        (M.neighborFinset q ∩ C3 M x a1) ∪ (M.neighborFinset q ∩ C3 M x a2) ∪ (M.neighborFinset q ∩ C3 M x a3) := by
      intro w hw
      have h1 := (mem_inter.mp hw).1
      have h2 := hq_sub hw
      simp only [mem_union, mem_inter] at h2 ⊢
      rcases h2 with (h | h) | h
      · exact Or.inl (Or.inl ⟨h1, h⟩)
      · exact Or.inl (Or.inr ⟨h1, h⟩)
      · exact Or.inr ⟨h1, h⟩
    calc d3 M x q ≤ ((M.neighborFinset q ∩ C3 M x a1) ∪ (M.neighborFinset q ∩ C3 M x a2) ∪
            (M.neighborFinset q ∩ C3 M x a3)).card := card_le_card hsub'
      _ ≤ ((M.neighborFinset q ∩ C3 M x a1) ∪ (M.neighborFinset q ∩ C3 M x a2)).card +
            (M.neighborFinset q ∩ C3 M x a3).card := card_union_le _ _
      _ ≤ _ := by linarith [card_union_le (M.neighborFinset q ∩ C3 M x a1) (M.neighborFinset q ∩ C3 M x a2)]
  obtain ⟨u0, hu0'⟩ := card_pos.mp (by omega : 0 < (M.neighborFinset q ∩ C3 M x a1).card)
  obtain ⟨v0, hv0'⟩ := card_pos.mp (by omega : 0 < (M.neighborFinset q ∩ C3 M x a2).card)
  obtain ⟨y0, hy0'⟩ := card_pos.mp (by omega : 0 < (M.neighborFinset q ∩ C3 M x a3).card)
  have hu0 : u0 ∈ C3 M x a1 := (mem_inter.mp hu0').2
  have hv0 : v0 ∈ C3 M x a2 := (mem_inter.mp hv0').2
  have hy0 : y0 ∈ C3 M x a3 := (mem_inter.mp hy0').2
  have hqu0 : M.Adj u0 q := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu0').1).symm
  have hqv0 : M.Adj v0 q := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv0').1).symm
  have hqy0 : M.Adj y0 q := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy0').1).symm
  -- No edge between any two distinct C3 a_i, C3 a_j (by ¬C7)
  have hno_edge : ∀ (ai aj ak ui vj wi zj : V),
      ai ∈ B2 M x p → aj ∈ B2 M x p → ak ∈ B2 M x p →
      ai ≠ aj → ai ≠ ak → aj ≠ ak →
      ui ∈ C3 M x ai → vj ∈ C3 M x aj → M.Adj ui q → M.Adj vj q →
      wi ∈ C3 M x ai → zj ∈ C3 M x aj → ¬ M.Adj wi zj := by
    intro ai aj ak ui vj wi zj hai haj hak hij hik hjk hui hvj hqui hqvj hwi hzj he
    have haiL2 : ai ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hai⟩
    have hajL2 : aj ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, haj⟩
    have hakL2 : ak ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hak⟩
    -- First, wi = ui or zj = vj by ePair_Q2_same_share
    have hsh := ePair_Q2_same_share tri no7 haiL2 hajL2 hij hwi hui hzj hvj hqL4 he hqui hqvj
    -- If wi = ui and zj = vj => C3(ui, vj, q)
    have hpa_j : M.Adj p aj := (M.mem_neighborFinset _ _).mp (mem_erase.mp haj).2
    have hpa_k : M.Adj p ak := (M.mem_neighborFinset _ _).mp (mem_erase.mp hak).2
    have hpa_i : M.Adj p ai := (M.mem_neighborFinset _ _).mp (mem_erase.mp hai).2
    -- Pick the third neighbor uk of q in C3 ak
    have hq_ak : ∃ uk ∈ C3 M x ak, M.Adj uk q := by
      rw [hB2] at hak; simp only [mem_insert, mem_singleton] at hak
      rcases hak with rfl | rfl | rfl
      · exact ⟨u0, hu0, hqu0⟩
      · exact ⟨v0, hv0, hqv0⟩
      · exact ⟨y0, hy0, hqy0⟩
    obtain ⟨uk, huk, hquk⟩ := hq_ak
    rcases hsh with rfl | rfl
    · -- wi = ui; so zj ≠ vj (else C3(wi, vj, q))
      -- C7: p - aj - zj - wi - q - uk - ak - p
      have hzj_p : zj ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hzj).1).2.1 (e ▸ hp)
      have huk_p : uk ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp huk).1).2.1 (e ▸ hp)
      have hwi_aj : wi ≠ aj := fun e => (mem_L3_iff.mp (mem_filter.mp hwi).1).2.2 (e ▸ hajL2)
      have hq_zj : q ≠ zj := fun e => (mem_L4_iff.mp hqL4).2.2 (e ▸ (mem_filter.mp hzj).1)
      have hwi_uk : wi ≠ uk := fun e => hik (C3_unique_parent haiL2 hakL2 hwi (e ▸ huk))
      have hq_ak' : q ≠ ak := fun e => (mem_L4_iff.mp hqL4).2.1 (e ▸ hakL2)
      exact c7_of_7 tri no7 hpa_j (mem_filter.mp hzj).2.1 he.symm hqui hquk.symm
        (mem_filter.mp huk).2.1.symm hpa_k.symm
        hzj_p.symm hwi_aj.symm hq_zj.symm hwi_uk hq_ak' huk_p hjk.symm
    · -- zj = vj; C7: p - ai - wi - zj - q - uk - ak - p
      have hwi_p : wi ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hwi).1).2.1 (e ▸ hp)
      have huk_p : uk ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp huk).1).2.1 (e ▸ hp)
      have hzj_ai : zj ≠ ai := fun e => (mem_L3_iff.mp (mem_filter.mp hzj).1).2.2 (e ▸ haiL2)
      have hq_wi : q ≠ wi := fun e => (mem_L4_iff.mp hqL4).2.2 (e ▸ (mem_filter.mp hwi).1)
      have hzj_uk : zj ≠ uk := fun e => hjk (C3_unique_parent hajL2 hakL2 hzj (e ▸ huk))
      have hq_ak' : q ≠ ak := fun e => (mem_L4_iff.mp hqL4).2.1 (e ▸ hakL2)
      exact c7_of_7 tri no7 hpa_i (mem_filter.mp hwi).2.1 he hqvj hquk.symm
        (mem_filter.mp huk).2.1.symm hpa_k.symm
        hwi_p.symm hzj_ai.symm hq_wi.symm hzj_uk hq_ak' huk_p hik.symm
  -- Therefore two_e3_branch M x p = 0
  have he3_zero : two_e3_branch M x p = 0 := by
    rw [two_e3_branch, sum_eq_zero]
    intro w hw
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w2 hw2
    have hww2 : M.Adj w w2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hw2).1
    obtain ⟨yi, hyi, hwi⟩ := mem_biUnion.mp hw
    obtain ⟨yj, hyj, hwj⟩ := mem_biUnion.mp (mem_inter.mp hw2).2
    rw [hB2] at hyi hyj; simp only [mem_insert, mem_singleton] at hyi hyj
    rcases hyi with hi | hi | hi <;> rcases hyj with hj | hj | hj
    · rw [hi] at hwi; rw [hj] at hwj; exact C3_no_internal_edge tri hwi hwj hww2
    · rw [hi] at hwi; rw [hj] at hwj; exact hno_edge a1 a2 a3 u0 v0 w w2 ha1 ha2 ha3 h12 h13 h23 hu0 hv0 hqu0 hqv0 hwi hwj hww2
    · rw [hi] at hwi; rw [hj] at hwj; exact hno_edge a1 a3 a2 u0 y0 w w2 ha1 ha3 ha2 h13 h12 h23.symm hu0 hy0 hqu0 hqy0 hwi hwj hww2
    · rw [hi] at hwi; rw [hj] at hwj; exact hno_edge a2 a1 a3 v0 u0 w w2 ha2 ha1 ha3 h12.symm h23 h13 hv0 hu0 hqv0 hqu0 hwi hwj hww2
    · rw [hi] at hwi; rw [hj] at hwj; exact C3_no_internal_edge tri hwi hwj hww2
    · rw [hi] at hwi; rw [hj] at hwj; exact hno_edge a2 a3 a1 v0 y0 w w2 ha2 ha3 ha1 h23 h12.symm h13.symm hv0 hy0 hqv0 hqy0 hwi hwj hww2
    · rw [hi] at hwi; rw [hj] at hwj; exact hno_edge a3 a1 a2 y0 u0 w w2 ha3 ha1 ha2 h13.symm h23.symm h12 hy0 hu0 hqy0 hqu0 hwi hwj hww2
    · rw [hi] at hwi; rw [hj] at hwj; exact hno_edge a3 a2 a1 y0 v0 w w2 ha3 ha2 ha1 h23.symm h13.symm h12.symm hy0 hv0 hqy0 hqv0 hwi hwj hww2
    · rw [hi] at hwi; rw [hj] at hwj; exact C3_no_internal_edge tri hwi hwj hww2
  -- Also Qbranch M x p = {q}! Any other q' ∈ Qbranch M x p shares a vertex with q or is disjoint => C4 or C8
  have hQ_eq : Qbranch M x p = {q} := by
    ext q'
    simp only [mem_singleton]
    constructor
    · intro hq'
      by_contra hne
      have hq'L4 : q' ∈ L4 M x := (mem_filter.mp hq').1
      have hd2 : 2 ≤ d3 M x q' := (mem_filter.mp hq').2.1
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by dsimp [d3] at hd2; omega : 1 < (M.neighborFinset q' ∩ L3 M x).card)
      have hw1B := (mem_filter.mp hq').2.2 w1 hw1
      have hw2B := (mem_filter.mp hq').2.2 w2 hw2
      have hq'1 : M.Adj w1 q' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).1).symm
      have hq'2 : M.Adj w2 q' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw2).1).symm
      obtain ⟨yi, hyi, hwi⟩ := mem_biUnion.mp hw1B
      obtain ⟨yj, hyj, hwj⟩ := mem_biUnion.mp hw2B
      have hyij : yi ≠ yj := by
        rintro rfl
        exact hw12 (Qbranch_at_most_one_in_C3 no4 hq'L4 (mem_biUnion.mpr ⟨p, hp, hyi⟩) hwi hwj hq'1 hq'2)
      -- Helper: q' hitting distinct C3 ai and C3 aj contradicts q hitting all 3!
      have hkill : ∀ (ai aj ak ui vj uk : V),
          ai ∈ B2 M x p → aj ∈ B2 M x p → ak ∈ B2 M x p →
          ai ≠ aj → ai ≠ ak → aj ≠ ak →
          ui ∈ C3 M x ai → vj ∈ C3 M x aj → uk ∈ C3 M x ak →
          M.Adj ui q → M.Adj vj q → M.Adj uk q →
          w1 ∈ C3 M x ai → w2 ∈ C3 M x aj → False := by
        intro ai aj ak ui vj uk hai haj hak hij hik hjk hui hvj huk hqui hqvj hquk hw1i hw2j
        have haiL2 : ai ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hai⟩
        have hajL2 : aj ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, haj⟩
        have hakL2 : ak ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hak⟩
        have hpa_j : M.Adj p aj := (M.mem_neighborFinset _ _).mp (mem_erase.mp haj).2
        have hpa_k : M.Adj p ak := (M.mem_neighborFinset _ _).mp (mem_erase.mp hak).2
        have hpa_i : M.Adj p ai := (M.mem_neighborFinset _ _).mp (mem_erase.mp hai).2
        have hsh := Q2_pair_share tri no4 no8 haiL2 hajL2 hij hui hw1i hvj hw2j hqL4 hq'L4 hqui hqvj hq'1 hq'2
        rcases hsh with h1 | h2
        · -- ui = w1
          rw [h1] at hqui
          by_cases h2 : vj = w2
          · rw [h2] at hqvj
            exact no4 (shortSquare hqui hqvj.symm hq'2 hq'1.symm hw12 (Ne.symm hne))
          · have hw2_p : w2 ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hw2j).1).2.1 (e ▸ hp)
            have huk_p : uk ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp huk).1).2.1 (e ▸ hp)
            have hq'_aj : q' ≠ aj := fun e => (mem_L4_iff.mp hq'L4).2.1 (e ▸ hajL2)
            have hq_ak' : q ≠ ak := fun e => (mem_L4_iff.mp hqL4).2.1 (e ▸ hakL2)
            have hw1_uk : w1 ≠ uk := fun e => hik (C3_unique_parent haiL2 hakL2 hw1i (e ▸ huk))
            exact c8_of_8 tri no4 no8 hpa_j (mem_filter.mp hw2j).2.1 hq'2 hq'1.symm hqui hquk.symm
              (mem_filter.mp huk).2.1.symm hpa_k.symm
              hw2_p.symm hq'_aj.symm hw12.symm hne hw1_uk hq_ak' huk_p hjk.symm
        · -- vj = w2
          rw [h2] at hqvj
          by_cases h1 : ui = w1
          · rw [h1] at hqui
            exact no4 (shortSquare hqui hqvj.symm hq'2 hq'1.symm hw12 (Ne.symm hne))
          · have hw1_p : w1 ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp hw1i).1).2.1 (e ▸ hp)
            have huk_p : uk ≠ p := fun e => (mem_L3_iff.mp (mem_filter.mp huk).1).2.1 (e ▸ hp)
            have hq'_ai : q' ≠ ai := fun e => (mem_L4_iff.mp hq'L4).2.1 (e ▸ haiL2)
            have hq_ak' : q ≠ ak := fun e => (mem_L4_iff.mp hqL4).2.1 (e ▸ hakL2)
            have hw2_uk : w2 ≠ uk := fun e => hjk (C3_unique_parent hajL2 hakL2 hw2j (e ▸ huk))
            exact c8_of_8 tri no4 no8 hpa_i (mem_filter.mp hw1i).2.1 hq'1 hq'2.symm hqvj hquk.symm
              (mem_filter.mp huk).2.1.symm hpa_k.symm
              hw1_p.symm hq'_ai.symm hw12 hne hw2_uk hq_ak' huk_p hik.symm
      rw [hB2] at hyi hyj; simp only [mem_insert, mem_singleton] at hyi hyj
      rcases hyi with hi | hi | hi <;> rcases hyj with hj | hj | hj
      · exact hyij (hi.trans hj.symm)
      · rw [hi] at hwi; rw [hj] at hwj; exact hkill a1 a2 a3 u0 v0 y0 ha1 ha2 ha3 h12 h13 h23 hu0 hv0 hy0 hqu0 hqv0 hqy0 hwi hwj
      · rw [hi] at hwi; rw [hj] at hwj; exact hkill a1 a3 a2 u0 y0 v0 ha1 ha3 ha2 h13 h12 h23.symm hu0 hy0 hv0 hqu0 hqy0 hqv0 hwi hwj
      · rw [hi] at hwi; rw [hj] at hwj; exact hkill a2 a1 a3 v0 u0 y0 ha2 ha1 ha3 h12.symm h23 h13 hv0 hu0 hy0 hqv0 hqu0 hqy0 hwi hwj
      · exact hyij (hi.trans hj.symm)
      · rw [hi] at hwi; rw [hj] at hwj; exact hkill a2 a3 a1 v0 y0 u0 ha2 ha3 ha1 h23 h12.symm h13.symm hv0 hy0 hu0 hqv0 hqy0 hqu0 hwi hwj
      · rw [hi] at hwi; rw [hj] at hwj; exact hkill a3 a1 a2 y0 u0 v0 ha3 ha1 ha2 h13.symm h23.symm h12 hy0 hu0 hv0 hqy0 hqu0 hqv0 hwi hwj
      · rw [hi] at hwi; rw [hj] at hwj; exact hkill a3 a2 a1 y0 v0 u0 ha3 ha2 ha1 h23.symm h13.symm h12.symm hy0 hv0 hu0 hqy0 hqv0 hqu0 hwi hwj
      · exact hyij (hi.trans hj.symm)
    · rintro rfl; exact hqB
  refine ⟨he3_zero, ?_, card_pos.mpr ⟨u0, hu0⟩, card_pos.mpr ⟨v0, hv0⟩, card_pos.mpr ⟨y0, hy0⟩⟩
  rw [t_branch, hQ_eq, sum_singleton, hq_d3]


private lemma branch_score_le_of_Q3_empty_perm
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p a1 a2 a3 : V}
    (hp : p ∈ L1 M x) (hB2 : B2 M x p = {a1, a2, a3})
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (hQ3 : Q3 M x p = ∅)
    (he12_ge : ePair M (C3 M x a1) (C3 M x a2) ≥ ePair M (C3 M x a1) (C3 M x a3))
    (he12_ge2 : ePair M (C3 M x a1) (C3 M x a2) ≥ ePair M (C3 M x a2) (C3 M x a3)) :
    two_e3_branch M x p + t_branch M x p ≤
      Mbranch (C3 M x a1).card (C3 M x a2).card (C3 M x a3).card := by
  have ha1 : a1 ∈ B2 M x p := by rw [hB2]; simp
  have ha2 : a2 ∈ B2 M x p := by rw [hB2]; simp
  have ha3 : a3 ∈ B2 M x p := by rw [hB2]; simp
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha1⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha2⟩
  have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, ha3⟩
  set U := C3 M x a1
  set V1 := C3 M x a2
  set Y := C3 M x a3
  have hU3 : U.card ≤ 3 := C3_card_le_three reg tri no4 ha1L2
  have hV3 : V1.card ≤ 3 := C3_card_le_three reg tri no4 ha2L2
  have hY3 : Y.card ≤ 3 := C3_card_le_three reg tri no4 ha3L2
  have hdUV : Disjoint U V1 := C3_pairwiseDisjoint x ha1L2 ha2L2 h12
  have hdUY : Disjoint U Y := C3_pairwiseDisjoint x ha1L2 ha3L2 h13
  have hdVY : Disjoint V1 Y := C3_pairwiseDisjoint x ha2L2 ha3L2 h23
  have hB3_eq : B3 M x p = U ∪ V1 ∪ Y := by
    ext w; simp [B3, hB2, U, V1, Y]
  -- 1) two_e3_branch = 2 * (ePair U V1 + ePair U Y + ePair V1 Y)
  have htwo_e3 : two_e3_branch M x p = 2 * (ePair M U V1 + ePair M U Y + ePair M V1 Y) := by
    have hno_in : ∀ (A : Finset V), (∀ u ∈ A, ∀ v ∈ A, ¬ M.Adj u v) → ePair M A A = 0 := by
      intro A hA; rw [ePair, sum_eq_zero]; intro u hu
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
      exact hA u hu v (mem_inter.mp hv).2 ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1)
    have hinter_union : ∀ (w : V), (M.neighborFinset w ∩ B3 M x p).card =
        (M.neighborFinset w ∩ U).card + (M.neighborFinset w ∩ V1).card + (M.neighborFinset w ∩ Y).card := by
      intro w
      rw [hB3_eq, inter_union_distrib_left, inter_union_distrib_left,
          card_union_of_disjoint, card_union_of_disjoint]
      · exact hdUV.mono inter_subset_right inter_subset_right
      · exact (disjoint_union_left.mpr ⟨hdUY, hdVY⟩).mono
          (union_subset (inter_subset_right.trans subset_union_left) (inter_subset_right.trans subset_union_right))
          inter_subset_right
    rw [two_e3_branch, sum_congr rfl fun w _ => hinter_union w, hB3_eq,
        sum_union (disjoint_union_left.mpr ⟨hdUY, hdVY⟩), sum_union hdUV]
    simp only [sum_add_distrib]
    change (ePair M U U + ePair M U V1 + ePair M U Y) +
           (ePair M V1 U + ePair M V1 V1 + ePair M V1 Y) +
           (ePair M Y U + ePair M Y V1 + ePair M Y Y) = _
    rw [hno_in U (fun u hu v hv => C3_no_internal_edge tri hu hv),
        hno_in V1 (fun u hu v hv => C3_no_internal_edge tri hu hv),
        hno_in Y (fun u hu v hv => C3_no_internal_edge tri hu hv),
        ePair_comm V1 U, ePair_comm Y U, ePair_comm Y V1]
    omega
  -- 2) t_branch = (Q2 U V1).card + (Q2 U Y).card + (Q2 V1 Y).card
  set QUV := Q2 M x p U V1
  set QUY := Q2 M x p U Y
  set QVY := Q2 M x p V1 Y
  have ht_eq : t_branch M x p = QUV.card + QUY.card + QVY.card := by
    have hmem_d3 : ∀ v ∈ Qbranch M x p, d3 M x v = 2 := by
      intro v hv
      have hge : 2 ≤ d3 M x v := (mem_filter.mp hv).2.1
      have hvL4 : v ∈ L4 M x := (mem_filter.mp hv).1
      have hle1 : (M.neighborFinset v ∩ U).card ≤ 1 := by
        rw [card_le_one]; intro w1 h1 w2 h2
        exact Qbranch_at_most_one_in_C3 no4 hvL4 ha1L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp h1).1).symm ((M.mem_neighborFinset _ _).mp (mem_inter.mp h2).1).symm
      have hle2 : (M.neighborFinset v ∩ V1).card ≤ 1 := by
        rw [card_le_one]; intro w1 h1 w2 h2
        exact Qbranch_at_most_one_in_C3 no4 hvL4 ha2L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp h1).1).symm ((M.mem_neighborFinset _ _).mp (mem_inter.mp h2).1).symm
      have hle3 : (M.neighborFinset v ∩ Y).card ≤ 1 := by
        rw [card_le_one]; intro w1 h1 w2 h2
        exact Qbranch_at_most_one_in_C3 no4 hvL4 ha3L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp h1).1).symm ((M.mem_neighborFinset _ _).mp (mem_inter.mp h2).1).symm
      have hsub : M.neighborFinset v ∩ L3 M x ⊆
          (M.neighborFinset v ∩ U) ∪ (M.neighborFinset v ∩ V1) ∪ (M.neighborFinset v ∩ Y) := by
        intro w hw
        have hwB := (mem_filter.mp hv).2.2 w hw
        rw [hB3_eq] at hwB
        have h1 := (mem_inter.mp hw).1
        simp only [mem_union, mem_inter] at hwB ⊢
        rcases hwB with (h | h) | h
        · exact Or.inl (Or.inl ⟨h1, h⟩)
        · exact Or.inl (Or.inr ⟨h1, h⟩)
        · exact Or.inr ⟨h1, h⟩
      have hle3_tot : d3 M x v ≤ 3 := by
        calc d3 M x v ≤ ((M.neighborFinset v ∩ U) ∪ (M.neighborFinset v ∩ V1) ∪ (M.neighborFinset v ∩ Y)).card :=
              card_le_card hsub
          _ ≤ ((M.neighborFinset v ∩ U) ∪ (M.neighborFinset v ∩ V1)).card + (M.neighborFinset v ∩ Y).card :=
              card_union_le _ _
          _ ≤ (M.neighborFinset v ∩ U).card + (M.neighborFinset v ∩ V1).card + (M.neighborFinset v ∩ Y).card := by
              linarith [card_union_le (M.neighborFinset v ∩ U) (M.neighborFinset v ∩ V1)]
          _ ≤ 3 := by omega
      by_contra hne2
      have h3 : d3 M x v = 3 := by omega
      have : v ∈ Q3 M x p := mem_filter.mpr ⟨hv, h3⟩
      rw [hQ3] at this; exact notMem_empty v this
    have hpart : Qbranch M x p = QUV ∪ QUY ∪ QVY := by
      ext v; constructor
      · intro hv
        have hd2 := hmem_d3 v hv
        have hvL4 : v ∈ L4 M x := (mem_filter.mp hv).1
        obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by dsimp [d3] at hd2; omega : 1 < (M.neighborFinset v ∩ L3 M x).card)
        have h1B := (mem_filter.mp hv).2.2 w1 hw1
        have h2B := (mem_filter.mp hv).2.2 w2 hw2
        have ha1' : M.Adj w1 v := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).1).symm
        have ha2' : M.Adj w2 v := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw2).1).symm
        rw [hB3_eq] at h1B h2B
        simp only [mem_union] at h1B h2B ⊢
        rcases h1B with (h1 | h1) | h1 <;> rcases h2B with (h2 | h2) | h2
        · exact (hw12 (Qbranch_at_most_one_in_C3 no4 hvL4 ha1L2 h1 h2 ha1' ha2')).elim
        · exact Or.inl (Or.inl (mem_filter.mpr ⟨hv, hd2, ⟨w1, h1, ha1'⟩, ⟨w2, h2, ha2'⟩⟩))
        · exact Or.inl (Or.inr (mem_filter.mpr ⟨hv, hd2, ⟨w1, h1, ha1'⟩, ⟨w2, h2, ha2'⟩⟩))
        · exact Or.inl (Or.inl (mem_filter.mpr ⟨hv, hd2, ⟨w2, h2, ha2'⟩, ⟨w1, h1, ha1'⟩⟩))
        · exact (hw12 (Qbranch_at_most_one_in_C3 no4 hvL4 ha2L2 h1 h2 ha1' ha2')).elim
        · exact Or.inr (mem_filter.mpr ⟨hv, hd2, ⟨w1, h1, ha1'⟩, ⟨w2, h2, ha2'⟩⟩)
        · exact Or.inl (Or.inr (mem_filter.mpr ⟨hv, hd2, ⟨w2, h2, ha2'⟩, ⟨w1, h1, ha1'⟩⟩))
        · exact Or.inr (mem_filter.mpr ⟨hv, hd2, ⟨w2, h2, ha2'⟩, ⟨w1, h1, ha1'⟩⟩)
        · exact (hw12 (Qbranch_at_most_one_in_C3 no4 hvL4 ha3L2 h1 h2 ha1' ha2')).elim
      · intro hv
        simp only [mem_union] at hv
        rcases hv with (h | h) | h <;> exact (mem_filter.mp h).1
    -- Pairwise disjointness of QUV, QUY, QVY (since d3 = 2, cannot hit all 3)
    have hno3 : ∀ v, v ∈ Qbranch M x p → d3 M x v = 2 →
        ¬((∃ u ∈ U, M.Adj u v) ∧ (∃ w ∈ V1, M.Adj w v) ∧ (∃ z ∈ Y, M.Adj z v)) := by
      rintro v _ hd2 ⟨⟨u, hu, huv⟩, ⟨w, hw, hwv⟩, ⟨z, hz, hzv⟩⟩
      have huw : u ≠ w := fun e => h12 (C3_unique_parent ha1L2 ha2L2 hu (e ▸ hw))
      have huz : u ≠ z := fun e => h13 (C3_unique_parent ha1L2 ha3L2 hu (e ▸ hz))
      have hwz : w ≠ z := fun e => h23 (C3_unique_parent ha2L2 ha3L2 hw (e ▸ hz))
      have hsub : ({u, w, z} : Finset V) ⊆ M.neighborFinset v ∩ L3 M x := by
        intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr huv.symm, (mem_filter.mp hu).1⟩
        · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hwv.symm, (mem_filter.mp hw).1⟩
        · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hzv.symm, (mem_filter.mp hz).1⟩
      have hc := card_le_card hsub
      have h3 : ({u, w, z} : Finset V).card = 3 := by simp [huw, huz, hwz]
      dsimp [d3] at hd2; omega
    have hd12 : Disjoint QUV QUY := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have f1 := mem_filter.mp h1; have f2 := mem_filter.mp h2
      exact hno3 v f1.1 f1.2.1 ⟨f1.2.2.1, f1.2.2.2, f2.2.2.2⟩
    have hd12_3 : Disjoint (QUV ∪ QUY) QVY := by
      rw [Finset.disjoint_left]; intro v h12' h3
      have f3 := mem_filter.mp h3
      rcases mem_union.mp h12' with h1 | h2
      · have f1 := mem_filter.mp h1; exact hno3 v f1.1 f1.2.1 ⟨f1.2.2.1, f1.2.2.2, f3.2.2.2⟩
      · have f2 := mem_filter.mp h2; exact hno3 v f2.1 f2.2.1 ⟨f2.2.2.1, f3.2.2.1, f2.2.2.2⟩
    rw [t_branch, sum_congr rfl fun v hv => by rw [hmem_d3 v hv], sum_const, smul_eq_mul,
        show 2 - 1 = 1 from rfl, mul_one, hpart, card_union_of_disjoint hd12_3, card_union_of_disjoint hd12]
  rw [htwo_e3, ht_eq]
  -- Star & cross-disjointness facts for QUV, QUY, QVY
  have hS1 : (QUV.card = 0 ∧ (usedOn M U QUV).card = 0 ∧ (usedOn M V1 QUV).card = 0) ∨
      (1 ≤ QUV.card ∧ (usedOn M U QUV).card = 1 ∧ (usedOn M V1 QUV).card = QUV.card) ∨
      (1 ≤ QUV.card ∧ (usedOn M U QUV).card = QUV.card ∧ (usedOn M V1 QUV).card = 1) :=
    Q2_used_star tri no4 no8 ha1L2 ha2L2 h12 (p := p)
  have hS2 : (QUY.card = 0 ∧ (usedOn M U QUY).card = 0 ∧ (usedOn M Y QUY).card = 0) ∨
      (1 ≤ QUY.card ∧ (usedOn M U QUY).card = 1 ∧ (usedOn M Y QUY).card = QUY.card) ∨
      (1 ≤ QUY.card ∧ (usedOn M U QUY).card = QUY.card ∧ (usedOn M Y QUY).card = 1) :=
    Q2_used_star tri no4 no8 ha1L2 ha3L2 h13 (p := p)
  have hS3 : (QVY.card = 0 ∧ (usedOn M V1 QVY).card = 0 ∧ (usedOn M Y QVY).card = 0) ∨
      (1 ≤ QVY.card ∧ (usedOn M V1 QVY).card = 1 ∧ (usedOn M Y QVY).card = QVY.card) ∨
      (1 ≤ QVY.card ∧ (usedOn M V1 QVY).card = QVY.card ∧ (usedOn M Y QVY).card = 1) :=
    Q2_used_star tri no4 no8 ha2L2 ha3L2 h23 (p := p)
  have hDU := Q2_cross_disjoint tri no4 no8 hp ha1 ha2 ha3 h12 h13 h23
  have hDV : Disjoint (usedOn M V1 QUV) (usedOn M V1 QVY) := by
    have h := Q2_cross_disjoint tri no4 no8 hp ha2 ha1 ha3 h12.symm h23 h13
    have hsym : Q2 M x p V1 U = QUV := by ext v; simp [QUV, Q2, and_comm]
    rwa [hsym] at h
  have hDY : Disjoint (usedOn M Y QUY) (usedOn M Y QVY) := by
    have h := Q2_cross_disjoint tri no4 no8 hp ha3 ha1 ha2 h13.symm h23.symm h12
    have hsym1 : Q2 M x p Y U = QUY := by ext v; simp [QUY, Q2, and_comm]
    have hsym2 : Q2 M x p Y V1 = QVY := by ext v; simp [QVY, Q2, and_comm]
    rwa [hsym1, hsym2] at h
  have hU_le : (usedOn M U QUV).card + (usedOn M U QUY).card ≤ U.card := by
    rw [← card_union_of_disjoint hDU]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hV_le : (usedOn M V1 QUV).card + (usedOn M V1 QVY).card ≤ V1.card := by
    rw [← card_union_of_disjoint hDV]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hY_le : (usedOn M Y QUY).card + (usedOn M Y QVY).card ≤ Y.card := by
    rw [← card_union_of_disjoint hDY]; exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Case split on ePair M U V1 (which is the max of the 3 edge counts, ≤ 3)
  have he12_le : ePair M U V1 ≤ U.card ∧ ePair M U V1 ≤ V1.card := ePair_le_min no4 ha1L2 ha2L2 h12
  have he12_3 : ePair M U V1 ≤ 3 := by omega
  -- Helper: extract an edge from ePair ≥ 1
  have extract1 : ∀ (A B : Finset V), 1 ≤ ePair M A B → ∃ u ∈ A, ∃ v ∈ B, M.Adj u v := by
    intro A B hpos
    by_contra hnone; push Not at hnone
    have h0 : ePair M A B = 0 := by
      rw [ePair, sum_eq_zero]; intro u hu
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
      exact hnone u hu v (mem_inter.mp hv).2 ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1)
    omega
  -- Helper: extract 2 vertex-disjoint edges from ePair ≥ 2 (using matching property)
  have extract2 : ∀ (ai aj : V), ai ∈ L2 M x → aj ∈ L2 M x → ai ≠ aj →
      2 ≤ ePair M (C3 M x ai) (C3 M x aj) →
      ∃ u1 ∈ C3 M x ai, ∃ u2 ∈ C3 M x ai, ∃ v1 ∈ C3 M x aj, ∃ v2 ∈ C3 M x aj,
        u1 ≠ u2 ∧ v1 ≠ v2 ∧ M.Adj u1 v1 ∧ M.Adj u2 v2 := by
    intro ai aj hai haj hij hge
    set S := (C3 M x ai).filter fun u => (M.neighborFinset u ∩ C3 M x aj).Nonempty
    have hS : 2 ≤ S.card := by
      have hle : ePair M (C3 M x ai) (C3 M x aj) ≤ S.card := by
        calc ePair M (C3 M x ai) (C3 M x aj)
            = ∑ u ∈ S, (M.neighborFinset u ∩ C3 M x aj).card := by
                refine (sum_subset (filter_subset _ _) ?_).symm
                intro u hu hnot
                rw [card_eq_zero]; by_contra hne
                exact hnot (mem_filter.mpr ⟨hu, nonempty_iff_ne_empty.mpr hne⟩)
          _ ≤ ∑ _ ∈ S, 1 := by
                refine sum_le_sum fun u hu => ?_
                rw [card_le_one]; intro v1 h1 v2 h2
                exact ePair_at_most_one_nbr no4 hai haj hij (mem_filter.mp hu).1
                  (mem_inter.mp h1).2 (mem_inter.mp h2).2
                  ((M.mem_neighborFinset _ _).mp (mem_inter.mp h1).1)
                  ((M.mem_neighborFinset _ _).mp (mem_inter.mp h2).1)
          _ = S.card := by simp
      omega
    obtain ⟨u1, hu1S, u2, hu2S, hu12⟩ := one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨v1, hv1⟩ := (mem_filter.mp hu1S).2
    obtain ⟨v2, hv2⟩ := (mem_filter.mp hu2S).2
    have hv12 : v1 ≠ v2 := by
      rintro rfl
      exact hu12 (ePair_at_most_one_nbr no4 haj hai hij.symm (mem_inter.mp hv1).2
        (mem_filter.mp hu1S).1 (mem_filter.mp hu2S).1
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv1).1).symm
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv2).1).symm)
    exact ⟨u1, (mem_filter.mp hu1S).1, u2, (mem_filter.mp hu2S).1,
      v1, (mem_inter.mp hv1).2, v2, (mem_inter.mp hv2).2, hu12, hv12,
      (M.mem_neighborFinset _ _).mp (mem_inter.mp hv1).1,
      (M.mem_neighborFinset _ _).mp (mem_inter.mp hv2).1⟩
  -- Now split on ePair M U V1 ∈ {0, 1, 2, 3}
  interval_cases he : ePair M U V1
  · -- Case E: ePair U V1 = 0 => all 3 ePairs = 0!
    have h13_0 : ePair M U Y = 0 := by omega
    have h23_0 : ePair M V1 Y = 0 := by omega
    rw [h13_0, h23_0]
    have := Mbranch_arith_E hU3 hV3 hY3 hU_le hV_le hY_le hS1 hS2 hS3
    omega
  · -- Case ePair U V1 = 1
    obtain ⟨u1, hu1, v1, hv1, he1⟩ := extract1 U V1 (by omega)
    by_cases hother : ePair M U Y ≥ 1 ∨ ePair M V1 Y ≥ 1
    · -- 2-edge star!
      have hstar : (ePair M U Y = 1 ∧ ePair M V1 Y = 0 ∧ QUV = ∅ ∧ QUY = ∅ ∧ QVY = ∅ ∧ 1 ≤ Y.card) ∨
                   (ePair M U Y = 0 ∧ ePair M V1 Y = 1 ∧ QUV = ∅ ∧ QUY = ∅ ∧ QVY = ∅ ∧ 1 ≤ Y.card) := by
        rcases hother with hUY | hVY
        · left
          obtain ⟨u2, hu2, y1, hy1, he2⟩ := extract1 U Y hUY
          have hu12 : u1 = u2 := ePair_cross_share tri no4 no8 hp ha1 ha2 ha3 h12 h13 h23 hu1 hu2 hv1 hy1 he1 he2
          subst hu12
          have hVY0 : ePair M V1 Y = 0 := by
            by_contra hne
            obtain ⟨v2, hv2, y2, hy2, he3⟩ := extract1 V1 Y (by omega)
            have hv12 : v1 = v2 := ePair_cross_share tri no4 no8 hp ha2 ha1 ha3 h12.symm h23 h13 hv1 hv2 hu1 hy2 he1.symm he3
            have hy12 : y1 = y2 := ePair_cross_share tri no4 no8 hp ha3 ha1 ha2 h13.symm h23.symm h12 hy1 hy2 hu1 hv2 he2.symm he3.symm
            subst hv12; subst hy12; exact tri u1 v1 y1 he1 he3 he2.symm
          have hQ1 : QUV = ∅ := ePair_star_kills_Q2_same tri no4 no7 no8 hp ha1 ha2 ha3 h12 h13 h23 hu1 hv1 hy1 he1 he2
          have hQ2 : QUY = ∅ := ePair_star_kills_Q2_same tri no4 no7 no8 hp ha1 ha3 ha2 h13 h12 h23.symm hu1 hy1 hv1 he2 he1
          have hQ3' : QVY = ∅ := ePair_star_kills_Q2_opp tri no4 no7 no8 hp ha1 ha2 ha3 h12 h13 h23 hu1 hv1 hy1 he1 he2
          exact ⟨by omega, hVY0, hQ1, hQ2, hQ3', card_pos.mpr ⟨y1, hy1⟩⟩
        · right
          obtain ⟨v2, hv2, y1, hy1, he2⟩ := extract1 V1 Y hVY
          have hv12 : v1 = v2 := ePair_cross_share tri no4 no8 hp ha2 ha1 ha3 h12.symm h23 h13 hv1 hv2 hu1 hy1 he1.symm he2
          subst hv12
          have hUY0 : ePair M U Y = 0 := by
            by_contra hne
            obtain ⟨u2, hu2, y2, hy2, he3⟩ := extract1 U Y (by omega)
            have hu12 : u1 = u2 := ePair_cross_share tri no4 no8 hp ha1 ha2 ha3 h12 h13 h23 hu1 hu2 hv1 hy2 he1 he3
            have hy12 : y1 = y2 := ePair_cross_share tri no4 no8 hp ha3 ha2 ha1 h23.symm h13.symm h12.symm hy1 hy2 hv1 hu2 he2.symm he3.symm
            subst hu12; subst hy12; exact tri u1 v1 y1 he1 he2 he3.symm
          have hQ1' : Q2 M x p V1 U = ∅ := ePair_star_kills_Q2_same tri no4 no7 no8 hp ha2 ha1 ha3 h12.symm h23 h13 hv1 hu1 hy1 he1.symm he2
          have hQ1 : QUV = ∅ := by
            have hsym : Q2 M x p V1 U = QUV := by ext v; simp [QUV, Q2, and_comm]
            rwa [hsym] at hQ1'
          have hQ3' : QVY = ∅ := ePair_star_kills_Q2_same tri no4 no7 no8 hp ha2 ha3 ha1 h23 h12.symm h13.symm hv1 hy1 hu1 he2 he1.symm
          have hQ2 : QUY = ∅ := ePair_star_kills_Q2_opp tri no4 no7 no8 hp ha2 ha1 ha3 h12.symm h23 h13 hv1 hu1 hy1 he1.symm he2
          exact ⟨hUY0, by omega, hQ1, hQ2, hQ3', card_pos.mpr ⟨y1, hy1⟩⟩
      have hUpos : 1 ≤ U.card := card_pos.mpr ⟨u1, hu1⟩
      have hVpos : 1 ≤ V1.card := card_pos.mpr ⟨v1, hv1⟩
      rcases hstar with ⟨h1, h2, hq1, hq2, hq3, hYpos⟩ | ⟨h1, h2, hq1, hq2, hq3, hYpos⟩ <;>
        (rw [h1, h2, hq1, hq2, hq3, card_empty];
         have hM4 : 4 ≤ Mbranch U.card V1.card Y.card := Mbranch_ge_four hUpos hVpos hYpos hU3 hV3 hY3
         omega)
    · -- Case D: single edge u1-v1, ePair U Y = 0 and ePair V1 Y = 0
      push Not at hother
      have hUY0 : ePair M U Y = 0 := by omega
      have hVY0 : ePair M V1 Y = 0 := by omega
      rw [hUY0, hVY0]
      have hu1_not_QUY : u1 ∉ usedOn M U QUY := ePair_Q2_cross_disjoint tri no7 hp ha1 ha2 ha3 h12 h13 h23 hu1 hv1 he1
      have hv1_not_QVY : v1 ∉ usedOn M V1 QVY := ePair_Q2_cross_disjoint tri no7 hp ha2 ha1 ha3 h12.symm h23 h13 hv1 hu1 he1.symm
      have hUpos : 1 ≤ U.card := card_pos.mpr ⟨u1, hu1⟩
      have hVpos : 1 ≤ V1.card := card_pos.mpr ⟨v1, hv1⟩
      -- Every q ∈ QUV hits u1 or v1, and not both (¬C3)
      have hQUV_hit : ∀ q ∈ QUV, M.Adj u1 q ∨ M.Adj v1 q := by
        intro q hq
        obtain ⟨u2, hu2, hqu⟩ := (mem_filter.mp hq).2.2.1
        obtain ⟨v2, hv2, hqv⟩ := (mem_filter.mp hq).2.2.2
        rcases ePair_Q2_same_share tri no7 ha1L2 ha2L2 h12 hu1 hu2 hv1 hv2
            (mem_filter.mp (mem_filter.mp hq).1).1 he1 hqu hqv with rfl | rfl
        · exact Or.inl hqu
        · exact Or.inr hqv
      have hQUV_not_both : ∀ q ∈ QUV, ¬(M.Adj u1 q ∧ M.Adj v1 q) := by
        intro q _ ⟨h1, h2⟩; exact tri u1 v1 q he1 h2 h1.symm
      -- Split on QUV = ∅ vs center u1 vs center v1
      by_cases hQ1e : QUV.card = 0
      · have hU' : 0 + (usedOn M U QUY).card ≤ U.card - 1 := by
          have hsub : usedOn M U QUY ⊆ U.erase u1 := fun u hu =>
            mem_erase.mpr ⟨fun e => hu1_not_QUY (e ▸ hu), (mem_filter.mp hu).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hu1] at this; omega
        have hV' : 0 + (usedOn M V1 QVY).card ≤ V1.card - 1 := by
          have hsub : usedOn M V1 QVY ⊆ V1.erase v1 := fun v hv =>
            mem_erase.mpr ⟨fun e => hv1_not_QVY (e ▸ hv), (mem_filter.mp hv).1⟩
          have := card_le_card hsub; rw [card_erase_of_mem hv1] at this; omega
        have := Mbranch_arith_D hUpos hVpos hU3 hV3 hY3 hU' hV' hY_le (Or.inl ⟨hQ1e, rfl, rfl⟩) hS2 hS3
        omega
      · -- QUV.Nonempty: either usedOn U QUV = {u1} (and usedOn V1 QUV ⊆ V1.erase v1) or symmetrically
        have hQ1pos : 1 ≤ QUV.card := by omega
        obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < QUV.card)
        rcases hS1 with ⟨h0, _, _⟩ | ⟨_, hU1, hV1⟩ | ⟨_, hU1, hV1⟩
        · omega
        · -- usedOn U QUV has card 1 and usedOn V1 QUV has card QUV.card
          -- Check whether u1 ∈ usedOn U QUV
          by_cases hu1_in : u1 ∈ usedOn M U QUV
          · -- Center is u1 => v1 ∉ usedOn V1 QUV (by ¬C3)
            have hv1_not : v1 ∉ usedOn M V1 QUV := by
              intro hv1_in
              obtain ⟨_, q, hq, hv1q⟩ := mem_filter.mp hv1_in
              obtain ⟨u', hu', hu'q⟩ := (mem_filter.mp hq).2.2.1
              have hu'in : u' ∈ usedOn M U QUV := mem_filter.mpr ⟨hu', q, hq, hu'q⟩
              obtain ⟨z, hz⟩ := card_eq_one.mp hU1
              rw [hz, mem_singleton] at hu1_in hu'in
              rw [hu'in, ← hu1_in] at hu'q
              exact hQUV_not_both q hq ⟨hu'q, hv1q⟩
            have hU' : 0 + (usedOn M U QUY).card ≤ U.card - 1 := by
              have hsub : usedOn M U QUY ⊆ U.erase u1 := fun u hu =>
                mem_erase.mpr ⟨fun e => hu1_not_QUY (e ▸ hu), (mem_filter.mp hu).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hu1] at this; omega
            have hV' : QUV.card + (usedOn M V1 QVY).card ≤ V1.card - 1 := by
              rw [← hV1, ← card_union_of_disjoint hDV]
              have hsub : usedOn M V1 QUV ∪ usedOn M V1 QVY ⊆ V1.erase v1 := by
                intro v hv; rw [mem_erase]
                rcases mem_union.mp hv with h | h
                · exact ⟨fun e => hv1_not (e ▸ h), (mem_filter.mp h).1⟩
                · exact ⟨fun e => hv1_not_QVY (e ▸ h), (mem_filter.mp h).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hv1] at this; exact this
            have := Mbranch_arith_D hUpos hVpos hU3 hV3 hY3 hU' hV' hY_le
              (Or.inr (Or.inl ⟨hQ1pos, rfl, rfl⟩)) hS2 hS3
            omega
          · -- u1 ∉ usedOn U QUV => EVERY q ∈ QUV hits v1 => usedOn V1 QUV = {v1}, so QUV.card = 1!
            have hQ1_eq1 : QUV.card = 1 := by
              have hsub : usedOn M V1 QUV ⊆ {v1} := by
                intro v hv; rw [mem_singleton]
                obtain ⟨hvC, q, hq, hvq⟩ := mem_filter.mp hv
                rcases hQUV_hit q hq with hu1q | hv1q
                · exact (hu1_in (mem_filter.mpr ⟨hu1, q, hq, hu1q⟩)).elim
                · exact Qbranch_at_most_one_in_C3 no4 (mem_filter.mp (mem_filter.mp hq).1).1 ha2L2 hvC hv1 hvq hv1q
              have := card_le_card hsub; rw [card_singleton] at this; omega
            have hU' : QUV.card + (usedOn M U QUY).card ≤ U.card - 1 := by
              have h1' : QUV.card = (usedOn M U QUV).card := by omega
              rw [h1', ← card_union_of_disjoint hDU]
              have hsub : usedOn M U QUV ∪ usedOn M U QUY ⊆ U.erase u1 := by
                intro u hu; rw [mem_erase]
                rcases mem_union.mp hu with h | h
                · exact ⟨fun e => hu1_in (e ▸ h), (mem_filter.mp h).1⟩
                · exact ⟨fun e => hu1_not_QUY (e ▸ h), (mem_filter.mp h).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hu1] at this; exact this
            have hV' : 0 + (usedOn M V1 QVY).card ≤ V1.card - 1 := by
              have hsub : usedOn M V1 QVY ⊆ V1.erase v1 := fun v hv =>
                mem_erase.mpr ⟨fun e => hv1_not_QVY (e ▸ hv), (mem_filter.mp hv).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hv1] at this; omega
            have := Mbranch_arith_D hUpos hVpos hU3 hV3 hY3 hU' hV' hY_le
              (Or.inr (Or.inr ⟨hQ1pos, rfl, rfl⟩)) hS2 hS3
            omega
        · -- Symmetric: usedOn V1 QUV has card 1 and usedOn U QUV has card QUV.card
          by_cases hv1_in : v1 ∈ usedOn M V1 QUV
          · have hu1_not : u1 ∉ usedOn M U QUV := by
              intro hu1_in
              obtain ⟨_, q, hq, hu1q⟩ := mem_filter.mp hu1_in
              obtain ⟨v', hv', hv'q⟩ := (mem_filter.mp hq).2.2.2
              have hv'in : v' ∈ usedOn M V1 QUV := mem_filter.mpr ⟨hv', q, hq, hv'q⟩
              obtain ⟨z, hz⟩ := card_eq_one.mp hV1
              rw [hz, mem_singleton] at hv1_in hv'in
              rw [hv'in, ← hv1_in] at hv'q
              exact hQUV_not_both q hq ⟨hu1q, hv'q⟩
            have hU' : QUV.card + (usedOn M U QUY).card ≤ U.card - 1 := by
              rw [← hU1, ← card_union_of_disjoint hDU]
              have hsub : usedOn M U QUV ∪ usedOn M U QUY ⊆ U.erase u1 := by
                intro u hu; rw [mem_erase]
                rcases mem_union.mp hu with h | h
                · exact ⟨fun e => hu1_not (e ▸ h), (mem_filter.mp h).1⟩
                · exact ⟨fun e => hu1_not_QUY (e ▸ h), (mem_filter.mp h).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hu1] at this; exact this
            have hV' : 0 + (usedOn M V1 QVY).card ≤ V1.card - 1 := by
              have hsub : usedOn M V1 QVY ⊆ V1.erase v1 := fun v hv =>
                mem_erase.mpr ⟨fun e => hv1_not_QVY (e ▸ hv), (mem_filter.mp hv).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hv1] at this; omega
            have := Mbranch_arith_D hUpos hVpos hU3 hV3 hY3 hU' hV' hY_le
              (Or.inr (Or.inr ⟨hQ1pos, rfl, rfl⟩)) hS2 hS3
            omega
          · have hQ1_eq1 : QUV.card = 1 := by
              have hsub : usedOn M U QUV ⊆ {u1} := by
                intro u hu; rw [mem_singleton]
                obtain ⟨huC, q, hq, huq⟩ := mem_filter.mp hu
                rcases hQUV_hit q hq with hu1q | hv1q
                · exact Qbranch_at_most_one_in_C3 no4 (mem_filter.mp (mem_filter.mp hq).1).1 ha1L2 huC hu1 huq hu1q
                · exact (hv1_in (mem_filter.mpr ⟨hv1, q, hq, hv1q⟩)).elim
              have := card_le_card hsub; rw [card_singleton] at this; omega
            have hU' : 0 + (usedOn M U QUY).card ≤ U.card - 1 := by
              have hsub : usedOn M U QUY ⊆ U.erase u1 := fun u hu =>
                mem_erase.mpr ⟨fun e => hu1_not_QUY (e ▸ hu), (mem_filter.mp hu).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hu1] at this; omega
            have hV' : QUV.card + (usedOn M V1 QVY).card ≤ V1.card - 1 := by
              have h1' : QUV.card = (usedOn M V1 QUV).card := by omega
              rw [h1', ← card_union_of_disjoint hDV]
              have hsub : usedOn M V1 QUV ∪ usedOn M V1 QVY ⊆ V1.erase v1 := by
                intro v hv; rw [mem_erase]
                rcases mem_union.mp hv with h | h
                · exact ⟨fun e => hv1_in (e ▸ h), (mem_filter.mp h).1⟩
                · exact ⟨fun e => hv1_not_QVY (e ▸ h), (mem_filter.mp h).1⟩
              have := card_le_card hsub; rw [card_erase_of_mem hv1] at this; exact this
            have := Mbranch_arith_D hUpos hVpos hU3 hV3 hY3 hU' hV' hY_le
              (Or.inr (Or.inl ⟨hQ1pos, rfl, rfl⟩)) hS2 hS3
            omega
  · -- Case C: ePair U V1 = 2
    obtain ⟨u1, hu1, u2, hu2, v1, hv1, v2, hv2, hu12, hv12, he1, he2⟩ :=
      extract2 a1 a2 ha1L2 ha2L2 h12 (by change 2 ≤ ePair M U V1; omega)
    have hUY0 : ePair M U Y = 0 := by
      by_contra hne
      obtain ⟨u3, hu3, y1, hy1, he3⟩ := extract1 U Y (by omega)
      have h1 := ePair_cross_share tri no4 no8 hp ha1 ha2 ha3 h12 h13 h23 hu1 hu3 hv1 hy1 he1 he3
      have h2 := ePair_cross_share tri no4 no8 hp ha1 ha2 ha3 h12 h13 h23 hu2 hu3 hv2 hy1 he2 he3
      exact hu12 (h1.trans h2.symm)
    have hVY0 : ePair M V1 Y = 0 := by
      by_contra hne
      obtain ⟨v3, hv3, y1, hy1, he3⟩ := extract1 V1 Y (by omega)
      have h1 := ePair_cross_share tri no4 no8 hp ha2 ha1 ha3 h12.symm h23 h13 hv1 hv3 hu1 hy1 he1.symm he3
      have h2 := ePair_cross_share tri no4 no8 hp ha2 ha1 ha3 h12.symm h23 h13 hv2 hv3 hu2 hy1 he2.symm he3
      exact hv12 (h1.trans h2.symm)
    have hQUV0 : QUV = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro q hq
      exact ePair_two_kills_Q2 tri no4 no7 no8 hp ha1 ha2 h12 hu1 hu2 hv1 hv2 hu12 hv12 he1 he2 hq
    rw [hUY0, hVY0, hQUV0, card_empty]
    have hU_rem : (usedOn M U QUY).card ≤ U.card - 2 := by
      have hsub : usedOn M U QUY ⊆ (U.erase u1).erase u2 := by
        intro u hu; rw [mem_erase, mem_erase]
        refine ⟨fun e => ePair_Q2_cross_disjoint tri no7 hp ha1 ha2 ha3 h12 h13 h23 hu2 hv2 he2 (e ▸ hu),
                fun e => ePair_Q2_cross_disjoint tri no7 hp ha1 ha2 ha3 h12 h13 h23 hu1 hv1 he1 (e ▸ hu),
                (mem_filter.mp hu).1⟩
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2⟩), card_erase_of_mem hu1] at this; exact this
    have hV_rem : (usedOn M V1 QVY).card ≤ V1.card - 2 := by
      have hsub : usedOn M V1 QVY ⊆ (V1.erase v1).erase v2 := by
        intro v hv; rw [mem_erase, mem_erase]
        refine ⟨fun e => ePair_Q2_cross_disjoint tri no7 hp ha2 ha1 ha3 h12.symm h23 h13 hv2 hu2 he2.symm (e ▸ hv),
                fun e => ePair_Q2_cross_disjoint tri no7 hp ha2 ha1 ha3 h12.symm h23 h13 hv1 hu1 he1.symm (e ▸ hv),
                (mem_filter.mp hv).1⟩
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hv12.symm, hv2⟩), card_erase_of_mem hv1] at this; exact this
    have h2leU : 2 ≤ U.card := by omega
    have h2leV : 2 ≤ V1.card := by omega
    -- Now U.card - 2 ≤ 1 and V1.card - 2 ≤ 1, so QUY.card ≤ (usedOn Y QUY).card (if U.card = 3, else 0)
    have hq2_le : QUY.card ≤ (if U.card = 3 then (usedOn M Y QUY).card else 0) := by
      rcases hS2 with ⟨h0, _, _⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> (split_ifs <;> omega)
    have hq3_le : QVY.card ≤ (if V1.card = 3 then (usedOn M Y QVY).card else 0) := by
      rcases hS3 with ⟨h0, _, _⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> (split_ifs <;> omega)
    have hM_C : 4 + QUY.card + QVY.card ≤ Mbranch U.card V1.card Y.card :=
      Mbranch_arith_C h2leU h2leV hU3 hV3 hY3 hY_le hq2_le hq3_le
    omega
  · -- Case A: ePair U V1 = 3 => U.card = 3, V1.card = 3, all other ePairs and all Q2 = 0!
    have hUeq3 : U.card = 3 := by omega
    have hVeq3 : V1.card = 3 := by omega
    obtain ⟨u1, hu1, u2, hu2, v1, hv1, v2, hv2, hu12, hv12, he1, he2⟩ :=
      extract2 a1 a2 ha1L2 ha2L2 h12 (by change 2 ≤ ePair M U V1; omega)
    have hUY0 : ePair M U Y = 0 := by
      by_contra hne
      obtain ⟨u3, hu3, y1, hy1, he3⟩ := extract1 U Y (by omega)
      have h1 := ePair_cross_share tri no4 no8 hp ha1 ha2 ha3 h12 h13 h23 hu1 hu3 hv1 hy1 he1 he3
      have h2 := ePair_cross_share tri no4 no8 hp ha1 ha2 ha3 h12 h13 h23 hu2 hu3 hv2 hy1 he2 he3
      exact hu12 (h1.trans h2.symm)
    have hVY0 : ePair M V1 Y = 0 := by
      by_contra hne
      obtain ⟨v3, hv3, y1, hy1, he3⟩ := extract1 V1 Y (by omega)
      have h1 := ePair_cross_share tri no4 no8 hp ha2 ha1 ha3 h12.symm h23 h13 hv1 hv3 hu1 hy1 he1.symm he3
      have h2 := ePair_cross_share tri no4 no8 hp ha2 ha1 ha3 h12.symm h23 h13 hv2 hv3 hu2 hy1 he2.symm he3
      exact hv12 (h1.trans h2.symm)
    have hQUV0 : QUV = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro q hq
      exact ePair_two_kills_Q2 tri no4 no7 no8 hp ha1 ha2 h12 hu1 hu2 hv1 hv2 hu12 hv12 he1 he2 hq
    -- Every u ∈ U has an edge to V1 (since ePair U V1 = 3 = U.card and each u has ≤ 1)
    have hallU : ∀ u ∈ U, ∃ v ∈ V1, M.Adj u v := by
      intro u hu; by_contra hno; push Not at hno
      have hle : ePair M U V1 ≤ (U.erase u).card := by
        calc ePair M U V1 = ∑ u' ∈ U.erase u, (M.neighborFinset u' ∩ V1).card := by
              refine (sum_subset (erase_subset _ _) ?_).symm
              intro u' hu' hnot
              have : u' = u := by by_contra hne; exact hnot (mem_erase.mpr ⟨hne, hu'⟩)
              subst this; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
              exact hno v (mem_inter.mp hv).2 ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1)
          _ ≤ ∑ _ ∈ U.erase u, 1 := by
              refine sum_le_sum fun u' hu' => ?_
              rw [card_le_one]; intro v1 h1 v2 h2
              exact ePair_at_most_one_nbr no4 ha1L2 ha2L2 h12 (mem_of_mem_erase hu')
                (mem_inter.mp h1).2 (mem_inter.mp h2).2
                ((M.mem_neighborFinset _ _).mp (mem_inter.mp h1).1)
                ((M.mem_neighborFinset _ _).mp (mem_inter.mp h2).1)
          _ = (U.erase u).card := by simp
      rw [card_erase_of_mem hu] at hle; omega
    have hallV : ∀ v ∈ V1, ∃ u ∈ U, M.Adj u v := by
      intro v hv; by_contra hno; push Not at hno
      have hle : ePair M V1 U ≤ (V1.erase v).card := by
        calc ePair M V1 U = ∑ v' ∈ V1.erase v, (M.neighborFinset v' ∩ U).card := by
              refine (sum_subset (erase_subset _ _) ?_).symm
              intro v' hv' hnot
              have : v' = v := by by_contra hne; exact hnot (mem_erase.mpr ⟨hne, hv'⟩)
              subst this; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
              exact hno u (mem_inter.mp hu).2 ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).symm
          _ ≤ ∑ _ ∈ V1.erase v, 1 := by
              refine sum_le_sum fun v' hv' => ?_
              rw [card_le_one]; intro u1 h1 u2 h2
              exact ePair_at_most_one_nbr no4 ha2L2 ha1L2 h12.symm (mem_of_mem_erase hv')
                (mem_inter.mp h1).2 (mem_inter.mp h2).2
                ((M.mem_neighborFinset _ _).mp (mem_inter.mp h1).1)
                ((M.mem_neighborFinset _ _).mp (mem_inter.mp h2).1)
          _ = (V1.erase v).card := by simp
      rw [ePair_comm, card_erase_of_mem hv] at hle; omega
    have hQUY0 : QUY = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro q hq
      obtain ⟨u, hu, huq⟩ := (mem_filter.mp hq).2.2.1
      obtain ⟨v, hv, huv⟩ := hallU u hu
      exact ePair_Q2_cross_disjoint tri no7 hp ha1 ha2 ha3 h12 h13 h23 hu hv huv
        (mem_filter.mpr ⟨hu, q, hq, huq⟩)
    have hQVY0 : QVY = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro q hq
      obtain ⟨v, hv, hvq⟩ := (mem_filter.mp hq).2.2.1
      obtain ⟨u, hu, huv⟩ := hallV v hv
      exact ePair_Q2_cross_disjoint tri no7 hp ha2 ha1 ha3 h12.symm h23 h13 hv hu huv.symm
        (mem_filter.mpr ⟨hv, q, hq, hvq⟩)
    rw [hUY0, hVY0, hQUV0, hQUY0, hQVY0, card_empty, hUeq3, hVeq3]
    interval_cases hYc : Y.card <;> decide

private lemma branch_score_le
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p a1 a2 a3 : V}
    (hp : p ∈ L1 M x) (hB2 : B2 M x p = {a1, a2, a3})
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    two_e3_branch M x p + t_branch M x p ≤
      Mbranch (C3 M x a1).card (C3 M x a2).card (C3 M x a3).card := by
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, by rw [hB2]; simp⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, by rw [hB2]; simp⟩
  have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, by rw [hB2]; simp⟩
  have h1 := C3_card_le_three reg tri no4 ha1L2
  have h2 := C3_card_le_three reg tri no4 ha2L2
  have h3 := C3_card_le_three reg tri no4 ha3L2
  by_cases hQ3 : (Q3 M x p).Nonempty
  · obtain ⟨q, hq⟩ := hQ3
    obtain ⟨he0, ht2, hc1, hc2, hc3⟩ := Q3_kills_ePair_and_Q2 tri no4 no7 no8 hp hB2 h12 h13 h23 hq
    rw [he0, ht2]
    have := Mbranch_ge_four hc1 hc2 hc3 h1 h2 h3; omega
  · rw [not_nonempty_iff_eq_empty] at hQ3
    set e12 := ePair M (C3 M x a1) (C3 M x a2)
    set e13 := ePair M (C3 M x a1) (C3 M x a3)
    set e23 := ePair M (C3 M x a2) (C3 M x a3)
    by_cases hm1 : e12 ≥ e13 ∧ e12 ≥ e23
    · exact branch_score_le_of_Q3_empty_perm reg tri no4 no7 no8 hp hB2 h12 h13 h23 hQ3 hm1.1 hm1.2
    · by_cases hm2 : e13 ≥ e12 ∧ e13 ≥ e23
      · have hB2' : B2 M x p = {a1, a3, a2} := by rw [hB2]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        have h := branch_score_le_of_Q3_empty_perm reg tri no4 no7 no8 hp hB2' h13 h12 h23.symm hQ3
          hm2.1 (by rw [ePair_comm (C3 M x a3) (C3 M x a2)]; exact hm2.2)
        rwa [Mbranch_comm23 h1 h3 h2] at h
      · have hm3 : e23 ≥ e12 ∧ e23 ≥ e13 := by omega
        have hB2' : B2 M x p = {a2, a3, a1} := by rw [hB2]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
        have h := branch_score_le_of_Q3_empty_perm reg tri no4 no7 no8 hp hB2' h23 h12.symm h13.symm hQ3
          (by rw [ePair_comm (C3 M x a2) (C3 M x a1)]; exact hm3.1)
          (by rw [ePair_comm (C3 M x a3) (C3 M x a1)]; exact hm3.2)
        rw [Mbranch_comm23 h2 h3 h1, Mbranch_comm12 h2 h1 h3] at h
        exact h


-- ============================================================
-- Section 5: Case w ∈ L2(x) (|B4(x)| ≥ 110 > 100)
-- ============================================================

private lemma branch_score_le_seven
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p : V} (hp : p ∈ L1 M x) :
    two_e3_branch M x p + t_branch M x p ≤ 7 := by
  obtain ⟨a1, a2, a3, h12, h13, h23, hB2⟩ := card_three_eq (card_B2 reg hp)
  have hle := branch_score_le reg tri no4 no7 no8 hp hB2 h12 h13 h23
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, by rw [hB2]; simp⟩
  have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, by rw [hB2]; simp⟩
  have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, by rw [hB2]; simp⟩
  exact hle.trans (Mbranch_le_seven (C3_card_le_three reg tri no4 ha1L2)
    (C3_card_le_three reg tri no4 ha2L2) (C3_card_le_three reg tri no4 ha3L2))

private lemma no_theta333_w_in_L2
    (hcard : Fintype.card V ≤ 100)
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp14 : p1 ≠ p4)
    (hp23 : p2 ≠ p3) (hp24 : p2 ≠ p4) (hp34 : p3 ≠ p4)
    (hxp1 : M.Adj x p1) (hxp2 : M.Adj x p2) (hxp3 : M.Adj x p3) (hxp4 : M.Adj x p4)
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3) (hw : w ∈ B2 M x p4)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3) : False := by
  have hp1 : p1 ∈ L1 M x := mem_L1.mpr hxp1
  have hp2 : p2 ∈ L1 M x := mem_L1.mpr hxp2
  have hp3 : p3 ∈ L1 M x := mem_L1.mpr hxp3
  have hp4 : p4 ∈ L1 M x := mem_L1.mpr hxp4
  have hL1 : L1 M x = {p1, p2, p3, p4} := by
    have hsub : ({p1, p2, p3, p4} : Finset V) ⊆ L1 M x := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({p1, p2, p3, p4} : Finset V).card = 4 := by
      simp [hp12, hp13, hp14, hp23, hp24, hp34]
    exact (eq_of_subset_of_card_le hsub (by rw [card_L1 reg x, h4])).symm
  have hp4w : M.Adj p4 w := (M.mem_neighborFinset _ _).mp (mem_erase.mp hw).2
  have hwx : w ≠ x := (mem_erase.mp hw).1
  have hz1L2 : z1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hz1⟩
  have hz2L2 : z2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hz2⟩
  have hz3L2 : z3 ∈ L2 M x := mem_biUnion.mpr ⟨p3, hp3, hz3⟩
  have hwL2 : w ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hw⟩
  have hz12 : z1 ≠ z2 := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp2 hp12) hz1 (e ▸ hz2)
  have hz13 : z1 ≠ z3 := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp3 hp13) hz1 (e ▸ hz3)
  have hz23 : z2 ≠ z3 := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp3 hp23) hz2 (e ▸ hz3)
  have hw_z1 : w ≠ z1 := hwz1.ne
  have hw_z2 : w ≠ z2 := hwz2.ne
  have hw_z3 : w ≠ z3 := hwz3.ne
  have hL1_ne_L2 : ∀ p ∈ L1 M x, ∀ y ∈ L2 M x, p ≠ y := fun p hp y hy e =>
    Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hy)
  have hNw : M.neighborFinset w = {p4, z1, z2, z3} := by
    have hsub : ({p4, z1, z2, z3} : Finset V) ⊆ M.neighborFinset w := by
      intro v hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (M.mem_neighborFinset _ _).mpr hp4w.symm
      · exact (M.mem_neighborFinset _ _).mpr hwz1
      · exact (M.mem_neighborFinset _ _).mpr hwz2
      · exact (M.mem_neighborFinset _ _).mpr hwz3
    have h4 : ({p4, z1, z2, z3} : Finset V).card = 4 := by
      simp [hL1_ne_L2 p4 hp4 z1 hz1L2, hL1_ne_L2 p4 hp4 z2 hz2L2, hL1_ne_L2 p4 hp4 z3 hz3L2, hz12, hz13, hz23]
    exact (eq_of_subset_of_card_le hsub (by rw [M.card_neighborFinset_eq_degree, reg w, h4])).symm
  have hno_extra_e2 : ∀ y1 ∈ L2 M x, ∀ y2 ∈ L2 M x, M.Adj y1 y2 →
      (y1 = w ∧ (y2 = z1 ∨ y2 = z2 ∨ y2 = z3)) ∨ (y2 = w ∧ (y1 = z1 ∨ y1 = z2 ∨ y1 = z3)) := by
    intro y1 hy1 y2 hy2 h12
    by_cases h1w : y1 = w
    · left; refine ⟨h1w, ?_⟩
      have : y2 ∈ M.neighborFinset w := (M.mem_neighborFinset _ _).mpr (h1w ▸ h12)
      rw [hNw] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with hy2p | h | h | h
      · exact (hL1_ne_L2 p4 hp4 y2 hy2 hy2p.symm).elim
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · by_cases h2w : y2 = w
      · right; refine ⟨h2w, ?_⟩
        have : y1 ∈ M.neighborFinset w := (M.mem_neighborFinset _ _).mpr (h2w ▸ h12.symm)
        rw [hNw] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with hy1p | h | h | h
        · exact (hL1_ne_L2 p4 hp4 y1 hy1 hy1p.symm).elim
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exfalso
        obtain ⟨qa, hqa, hya⟩ := mem_biUnion.mp hy1
        obtain ⟨qb, hqb, hyb⟩ := mem_biUnion.mp hy2
        have hqab : qa ≠ qb := by
          rintro rfl
          exact tri qa y1 y2 ((M.mem_neighborFinset _ _).mp (mem_erase.mp hya).2) h12
            ((M.mem_neighborFinset _ _).mp (mem_erase.mp hyb).2).symm
        have hkill_12 : ∀ (pa pb za zb ya yb : V),
            pa ∈ L1 M x → pb ∈ L1 M x → pa ≠ pb → pa ≠ p4 → pb ≠ p4 →
            za ∈ B2 M x pa → zb ∈ B2 M x pb → M.Adj w za → M.Adj w zb →
            ya ∈ B2 M x pa → yb ∈ B2 M x pb → M.Adj ya yb → False := by
          intro pa pb za zb ya yb hpa hpb hpab hpa4 hpb4 hza hzb hwza hwzb hya' hyb' hay
          have hzaL2 : za ∈ L2 M x := mem_biUnion.mpr ⟨pa, hpa, hza⟩
          have hzbL2 : zb ∈ L2 M x := mem_biUnion.mpr ⟨pb, hpb, hzb⟩
          have hyaL2 : ya ∈ L2 M x := mem_biUnion.mpr ⟨pa, hpa, hya'⟩
          have hybL2 : yb ∈ L2 M x := mem_biUnion.mpr ⟨pb, hpb, hyb'⟩
          have hpa_za : M.Adj pa za := (M.mem_neighborFinset _ _).mp (mem_erase.mp hza).2
          have hpb_zb : M.Adj pb zb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzb).2
          have hpa_ya : M.Adj pa ya := (M.mem_neighborFinset _ _).mp (mem_erase.mp hya').2
          have hpb_yb : M.Adj pb yb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hyb').2
          have hz_ab : za ≠ zb := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpa hpb hpab) hza (e ▸ hzb)
          by_cases h1 : ya = za
          · by_cases h2 : yb = zb
            · rw [h1, h2] at hay; exact tri w za zb hwza hay hwzb.symm
            · rw [h1] at hay
              exact c8_of_8 tri no4 no8 (mem_L1.mp hpa) hpa_za hay hpb_yb.symm hpb_zb hwzb.symm hp4w.symm hxp4.symm
                (mem_erase.mp hza).1.symm (hL1_ne_L2 pa hpa yb hybL2)
                (hL1_ne_L2 pb hpb za hzaL2).symm h2
                (hL1_ne_L2 pb hpb w hwL2) (hL1_ne_L2 p4 hp4 zb hzbL2).symm hwx hpa4.symm
          · by_cases h2 : yb = zb
            · rw [h2] at hay
              exact c8_of_8 tri no4 no8 (mem_L1.mp hpb) hpb_zb hay.symm hpa_ya.symm hpa_za hwza.symm hp4w.symm hxp4.symm
                (mem_erase.mp hzb).1.symm (hL1_ne_L2 pb hpb ya hyaL2)
                (hL1_ne_L2 pa hpa zb hzbL2).symm h1
                (hL1_ne_L2 pa hpa w hwL2) (hL1_ne_L2 p4 hp4 za hzaL2).symm hwx hpb4.symm
            · exact c7_of_7 tri no7 hpa_ya hay hpb_yb.symm hpb_zb hwzb.symm hwza hpa_za.symm
                (hL1_ne_L2 pa hpa yb hybL2) (hL1_ne_L2 pb hpb ya hyaL2).symm h2
                (hL1_ne_L2 pb hpb w hwL2) hz_ab.symm (hL1_ne_L2 pa hpa w hwL2).symm (Ne.symm h1)
        have hkill_14 : ∀ (pa pb za zb ya u : V),
            pa ∈ L1 M x → pb ∈ L1 M x → pa ≠ pb → pa ≠ p4 → pb ≠ p4 →
            za ∈ B2 M x pa → zb ∈ B2 M x pb → M.Adj w za → M.Adj w zb →
            ya ∈ B2 M x pa → u ∈ B2 M x p4 → u ≠ w → M.Adj ya u → False := by
          intro pa pb za zb ya u hpa hpb hpab _hpa4 _hpb4 hza hzb hwza hwzb hya' hu huw hay
          have hpa_ya : M.Adj pa ya := (M.mem_neighborFinset _ _).mp (mem_erase.mp hya').2
          have hpb_zb : M.Adj pb zb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzb).2
          have hp4_u : M.Adj p4 u := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu).2
          have hzbL2 : zb ∈ L2 M x := mem_biUnion.mpr ⟨pb, hpb, hzb⟩
          have hyaL2 : ya ∈ L2 M x := mem_biUnion.mpr ⟨pa, hpa, hya'⟩
          have huL2 : u ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hu⟩
          by_cases h1 : ya = za
          · rw [h1] at hay
            exact no4 (shortSquare hp4w hwza hay hp4_u.symm (hL1_ne_L2 p4 hp4 za (mem_biUnion.mpr ⟨pa, hpa, hza⟩)) huw.symm)
          · exact c8_of_8 tri no4 no8 (mem_L1.mp hpa) hpa_ya hay hp4_u.symm hp4w hwzb hpb_zb.symm (mem_L1.mp hpb).symm
              (mem_erase.mp hya').1.symm (hL1_ne_L2 pa hpa u huL2)
              (hL1_ne_L2 p4 hp4 ya hyaL2).symm huw
              (hL1_ne_L2 p4 hp4 zb hzbL2) (hL1_ne_L2 pb hpb w hwL2).symm (mem_erase.mp hzb).1 hpab.symm
        rw [hL1] at hqa hqb; simp only [mem_insert, mem_singleton] at hqa hqb
        rcases hqa with ha | ha | ha | ha <;> rcases hqb with hb | hb | hb | hb
        · exact hqab (ha.trans hb.symm)
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_12 p1 p2 z1 z2 y1 y2 hp1 hp2 hp12 hp14 hp24 hz1 hz2 hwz1 hwz2 hya hyb h12
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_12 p1 p3 z1 z3 y1 y2 hp1 hp3 hp13 hp14 hp34 hz1 hz3 hwz1 hwz3 hya hyb h12
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_14 p1 p2 z1 z2 y1 y2 hp1 hp2 hp12 hp14 hp24 hz1 hz2 hwz1 hwz2 hya hyb h2w h12
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_12 p2 p1 z2 z1 y1 y2 hp2 hp1 hp12.symm hp24 hp14 hz2 hz1 hwz2 hwz1 hya hyb h12
        · exact hqab (ha.trans hb.symm)
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_12 p2 p3 z2 z3 y1 y2 hp2 hp3 hp23 hp24 hp34 hz2 hz3 hwz2 hwz3 hya hyb h12
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_14 p2 p1 z2 z1 y1 y2 hp2 hp1 hp12.symm hp24 hp14 hz2 hz1 hwz2 hwz1 hya hyb h2w h12
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_12 p3 p1 z3 z1 y1 y2 hp3 hp1 hp13.symm hp34 hp14 hz3 hz1 hwz3 hwz1 hya hyb h12
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_12 p3 p2 z3 z2 y1 y2 hp3 hp2 hp23.symm hp34 hp24 hz3 hz2 hwz3 hwz2 hya hyb h12
        · exact hqab (ha.trans hb.symm)
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_14 p3 p1 z3 z1 y1 y2 hp3 hp1 hp13.symm hp34 hp14 hz3 hz1 hwz3 hwz1 hya hyb h2w h12
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_14 p1 p2 z1 z2 y2 y1 hp1 hp2 hp12 hp14 hp24 hz1 hz2 hwz1 hwz2 hyb hya h1w h12.symm
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_14 p2 p1 z2 z1 y2 y1 hp2 hp1 hp12.symm hp24 hp14 hz2 hz1 hwz2 hwz1 hyb hya h1w h12.symm
        · rw [ha] at hya; rw [hb] at hyb; exact hkill_14 p3 p1 z3 z1 y2 y1 hp3 hp1 hp13.symm hp34 hp14 hz3 hz1 hwz3 hwz1 hyb hya h1w h12.symm
        · exact hqab (ha.trans hb.symm)
  have htwo_e2 : two_e2 M x = 6 := by
    have hsub : ({w, z1, z2, z3} : Finset V) ⊆ L2 M x := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hzero : ∀ y ∈ L2 M x, y ∉ ({w, z1, z2, z3} : Finset V) → (M.neighborFinset y ∩ L2 M x).card = 0 := by
      intro y hy hnot
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro y2 hy2
      have h12 := hno_extra_e2 y hy y2 (mem_inter.mp hy2).2 ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1)
      rcases h12 with ⟨h, _⟩ | ⟨_, h | h | h⟩ <;> (rw [h] at hnot; exact hnot (by simp))
    have hw_deg : (M.neighborFinset w ∩ L2 M x).card = 3 := by
      have heq : M.neighborFinset w ∩ L2 M x = {z1, z2, z3} := by
        ext y; rw [mem_inter, hNw]; simp only [mem_insert, mem_singleton]
        constructor
        · rintro ⟨hy4 | rfl | rfl | rfl, hy2⟩
          · exact (hL1_ne_L2 p4 hp4 y hy2 hy4.symm).elim
          · simp
          · simp
          · simp
        · rintro (rfl | rfl | rfl) <;> simp [hz1L2, hz2L2, hz3L2]
      rw [heq]; simp [hz12, hz13, hz23]
    have hz_deg : ∀ z, z ∈ ({z1, z2, z3} : Finset V) → (M.neighborFinset z ∩ L2 M x).card = 1 := by
      intro z hz
      have hzL2 : z ∈ L2 M x := by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hzw : M.Adj z w := by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> [exact hwz1.symm; exact hwz2.symm; exact hwz3.symm]
      have hzne : z ≠ w := hzw.ne
      have heq : M.neighborFinset z ∩ L2 M x = {w} := by
        ext y; simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hyz, hyL2⟩
          rcases hno_extra_e2 z hzL2 y hyL2 ((M.mem_neighborFinset _ _).mp hyz) with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hzne h).elim
          · exact h
        · rintro rfl; exact ⟨(M.mem_neighborFinset _ _).mpr hzw, hwL2⟩
      rw [heq, card_singleton]
    rw [two_e2, ← sum_subset hsub hzero]
    rw [sum_insert (by simp [hw_z1, hw_z2, hw_z3]),
        sum_insert (by simp [hz12, hz13]),
        sum_insert (by simp [hz23]),
        sum_singleton, hw_deg, hz_deg z1 (by simp), hz_deg z2 (by simp), hz_deg z3 (by simp)]; rfl
  have hsL3 : sL3 M x = 0 := by
    rw [sL3, sum_eq_zero]
    intro w' hw'
    suffices hd1 : d2 M x w' = 1 by omega
    by_contra hne1
    have hge2 : 2 ≤ d2 M x w' := by have := d2_pos hw'; omega
    obtain ⟨y1, hy1', y2, hy2', hy12⟩ := one_lt_card.mp (by dsimp [d2] at hge2; omega : 1 < (M.neighborFinset w' ∩ L2 M x).card)
    have hy1 : y1 ∈ L2 M x := (mem_inter.mp hy1').2
    have hy2 : y2 ∈ L2 M x := (mem_inter.mp hy2').2
    have h1w' : M.Adj y1 w' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1').1).symm
    have h2w' : M.Adj y2 w' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2').1).symm
    have hy1w : y1 ≠ w := by
      intro h; rw [h] at h1w'
      have : w' ∈ M.neighborFinset w := (M.mem_neighborFinset _ _).mpr h1w'
      rw [hNw] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with hw'e | hw'e | hw'e | hw'e
      · exact (mem_L3_iff.mp hw').2.1 (hw'e ▸ hp4)
      · exact (mem_L3_iff.mp hw').2.2 (hw'e ▸ hz1L2)
      · exact (mem_L3_iff.mp hw').2.2 (hw'e ▸ hz2L2)
      · exact (mem_L3_iff.mp hw').2.2 (hw'e ▸ hz3L2)
    have hy2w : y2 ≠ w := by
      intro h; rw [h] at h2w'
      have : w' ∈ M.neighborFinset w := (M.mem_neighborFinset _ _).mpr h2w'
      rw [hNw] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with hw'e | hw'e | hw'e | hw'e
      · exact (mem_L3_iff.mp hw').2.1 (hw'e ▸ hp4)
      · exact (mem_L3_iff.mp hw').2.2 (hw'e ▸ hz1L2)
      · exact (mem_L3_iff.mp hw').2.2 (hw'e ▸ hz2L2)
      · exact (mem_L3_iff.mp hw').2.2 (hw'e ▸ hz3L2)
    obtain ⟨qa, hqa, hya⟩ := mem_biUnion.mp hy1
    obtain ⟨qb, hqb, hyb⟩ := mem_biUnion.mp hy2
    have hqab : qa ≠ qb := by
      rintro rfl
      have hpw' : qa ≠ w' := fun e => (mem_L3_iff.mp hw').2.1 (e ▸ hqa)
      exact no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp hya).2) h1w' h2w'.symm
        ((M.mem_neighborFinset _ _).mp (mem_erase.mp hyb).2).symm hpw' hy12)
    have hw'ne_L1 : ∀ p ∈ L1 M x, w' ≠ p := fun p hp e => (mem_L3_iff.mp hw').2.1 (e ▸ hp)
    have hw'ne_L2 : ∀ y ∈ L2 M x, w' ≠ y := fun y hy e => (mem_L3_iff.mp hw').2.2 (e ▸ hy)
    have hkill_w12 : ∀ (pa pb za zb ya yb : V),
        pa ∈ L1 M x → pb ∈ L1 M x → pa ≠ pb → pa ≠ p4 → pb ≠ p4 →
        za ∈ B2 M x pa → zb ∈ B2 M x pb → M.Adj w za → M.Adj w zb →
        ya ∈ B2 M x pa → yb ∈ B2 M x pb → M.Adj ya w' → M.Adj yb w' → False := by
      intro pa pb za zb ya yb hpa hpb hpab hpa4 hpb4 hza hzb hwza hwzb hya' hyb' haw hbw
      have hzaL2 : za ∈ L2 M x := mem_biUnion.mpr ⟨pa, hpa, hza⟩
      have hzbL2 : zb ∈ L2 M x := mem_biUnion.mpr ⟨pb, hpb, hzb⟩
      have hpa_za : M.Adj pa za := (M.mem_neighborFinset _ _).mp (mem_erase.mp hza).2
      have hpb_zb : M.Adj pb zb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzb).2
      have hpa_ya : M.Adj pa ya := (M.mem_neighborFinset _ _).mp (mem_erase.mp hya').2
      have hpb_yb : M.Adj pb yb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hyb').2
      have hz_ab : za ≠ zb := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpa hpb hpab) hza (e ▸ hzb)
      have hy_ab : ya ≠ yb := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpa hpb hpab) hya' (e ▸ hyb')
      by_cases h1 : ya = za
      · by_cases h2 : yb = zb
        · rw [h1] at haw; rw [h2] at hbw
          exact no4 (shortSquare hwza haw hbw.symm hwzb.symm (hw'ne_L2 w hwL2).symm hz_ab)
        · rw [h1] at haw hy_ab
          exact c7_of_7 tri no7 hp4w hwza haw hbw.symm hpb_yb.symm (mem_L1.mp hpb).symm hxp4
            (hL1_ne_L2 p4 hp4 za hzaL2) (hw'ne_L2 w hwL2).symm hy_ab
            (hw'ne_L1 pb hpb) (mem_erase.mp hyb').1 hpb4 hwx.symm
      · by_cases h2 : yb = zb
        · rw [h2] at hbw hy_ab
          exact c7_of_7 tri no7 hp4w hwzb hbw haw.symm hpa_ya.symm (mem_L1.mp hpa).symm hxp4
            (hL1_ne_L2 p4 hp4 zb hzbL2) (hw'ne_L2 w hwL2).symm hy_ab.symm
            (hw'ne_L1 pa hpa) (mem_erase.mp hya').1 hpa4 hwx.symm
        · exact c8_of_8 tri no4 no8 hpa_ya haw hbw.symm hpb_yb.symm hpb_zb hwzb.symm hwza hpa_za.symm
            (hw'ne_L1 pa hpa).symm hy_ab (hw'ne_L1 pb hpb) h2
            (hL1_ne_L2 pb hpb w hwL2) hz_ab.symm (hL1_ne_L2 pa hpa w hwL2).symm (Ne.symm h1)
    have hkill_w14 : ∀ (pa pb za zb ya u : V),
        pa ∈ L1 M x → pb ∈ L1 M x → pa ≠ pb → pa ≠ p4 → pb ≠ p4 →
        za ∈ B2 M x pa → zb ∈ B2 M x pb → M.Adj w za → M.Adj w zb →
        ya ∈ B2 M x pa → u ∈ B2 M x p4 → u ≠ w → M.Adj ya w' → M.Adj u w' → False := by
      intro pa pb za zb ya u hpa hpb hpab hpa4 hpb4 hza hzb hwza hwzb hya' hu huw haw huw'
      have hzaL2 : za ∈ L2 M x := mem_biUnion.mpr ⟨pa, hpa, hza⟩
      have hpa_za : M.Adj pa za := (M.mem_neighborFinset _ _).mp (mem_erase.mp hza).2
      have hpb_zb : M.Adj pb zb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzb).2
      have hpa_ya : M.Adj pa ya := (M.mem_neighborFinset _ _).mp (mem_erase.mp hya').2
      have hp4_u : M.Adj p4 u := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu).2
      have hyu : ya ≠ u := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpa hp4 hpa4) hya' (e ▸ hu)
      have hz_ab : za ≠ zb := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpa hpb hpab) hza (e ▸ hzb)
      by_cases h1 : ya = za
      · rw [h1] at haw hyu
        exact c8_of_8 tri no4 no8 hxp4 hp4_u huw' haw.symm hwza.symm hwzb hpb_zb.symm (mem_L1.mp hpb).symm
          (mem_erase.mp hu).1.symm (hw'ne_L1 p4 hp4).symm hyu.symm
          (hw'ne_L2 w hwL2) hz_ab (hL1_ne_L2 pb hpb w hwL2).symm (mem_erase.mp hzb).1 hpb4
      · exact c7_of_7 tri no7 hp4_u huw' haw.symm hpa_ya.symm hpa_za hwza.symm hp4w.symm
          (hw'ne_L1 p4 hp4).symm hyu.symm (hw'ne_L1 pa hpa) h1
          (hL1_ne_L2 pa hpa w hwL2) (hL1_ne_L2 p4 hp4 za hzaL2).symm huw.symm
    rw [hL1] at hqa hqb; simp only [mem_insert, mem_singleton] at hqa hqb
    rcases hqa with ha | ha | ha | ha <;> rcases hqb with hb | hb | hb | hb
    · exact hqab (ha.trans hb.symm)
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w12 p1 p2 z1 z2 y1 y2 hp1 hp2 hp12 hp14 hp24 hz1 hz2 hwz1 hwz2 hya hyb h1w' h2w'
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w12 p1 p3 z1 z3 y1 y2 hp1 hp3 hp13 hp14 hp34 hz1 hz3 hwz1 hwz3 hya hyb h1w' h2w'
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w14 p1 p2 z1 z2 y1 y2 hp1 hp2 hp12 hp14 hp24 hz1 hz2 hwz1 hwz2 hya hyb hy2w h1w' h2w'
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w12 p2 p1 z2 z1 y1 y2 hp2 hp1 hp12.symm hp24 hp14 hz2 hz1 hwz2 hwz1 hya hyb h1w' h2w'
    · exact hqab (ha.trans hb.symm)
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w12 p2 p3 z2 z3 y1 y2 hp2 hp3 hp23 hp24 hp34 hz2 hz3 hwz2 hwz3 hya hyb h1w' h2w'
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w14 p2 p1 z2 z1 y1 y2 hp2 hp1 hp12.symm hp24 hp14 hz2 hz1 hwz2 hwz1 hya hyb hy2w h1w' h2w'
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w12 p3 p1 z3 z1 y1 y2 hp3 hp1 hp13.symm hp34 hp14 hz3 hz1 hwz3 hwz1 hya hyb h1w' h2w'
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w12 p3 p2 z3 z2 y1 y2 hp3 hp2 hp23.symm hp34 hp24 hz3 hz2 hwz3 hwz2 hya hyb h1w' h2w'
    · exact hqab (ha.trans hb.symm)
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w14 p3 p1 z3 z1 y1 y2 hp3 hp1 hp13.symm hp34 hp14 hz3 hz1 hwz3 hwz1 hya hyb hy2w h1w' h2w'
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w14 p1 p2 z1 z2 y2 y1 hp1 hp2 hp12 hp14 hp24 hz1 hz2 hwz1 hwz2 hyb hya hy1w h2w' h1w'
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w14 p2 p1 z2 z1 y2 y1 hp2 hp1 hp12.symm hp24 hp14 hz2 hz1 hwz2 hwz1 hyb hya hy1w h2w' h1w'
    · rw [ha] at hya; rw [hb] at hyb; exact hkill_w14 p3 p1 z3 z1 y2 y1 hp3 hp1 hp13.symm hp34 hp14 hz3 hz1 hwz3 hwz1 hyb hya hy1w h2w' h1w'
    · exact hqab (ha.trans hb.symm)
  have hp4_le6 : two_e3_branch M x p4 + t_branch M x p4 ≤ 6 := by
    have hCw : C3 M x w = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro v hv
      have hvL3 : v ∈ L3 M x := (mem_filter.mp hv).1
      have hwv : v ∈ M.neighborFinset w := (M.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2.1
      rw [hNw] at hwv; simp only [mem_insert, mem_singleton] at hwv
      rcases hwv with hve | hve | hve | hve
      · exact (mem_L3_iff.mp hvL3).2.1 (hve ▸ hp4)
      · exact (mem_L3_iff.mp hvL3).2.2 (hve ▸ hz1L2)
      · exact (mem_L3_iff.mp hvL3).2.2 (hve ▸ hz2L2)
      · exact (mem_L3_iff.mp hvL3).2.2 (hve ▸ hz3L2)
    have h2 : ((B2 M x p4).erase w).card = 2 := by
      rw [card_erase_of_mem hw, card_B2 reg hp4]
    obtain ⟨u2, u3, hu23, heq2⟩ := card_eq_two.mp h2
    have hB2_p4 : B2 M x p4 = {w, u2, u3} := by
      rw [← insert_erase hw, heq2]
    have hwu2 : w ≠ u2 := fun e => (notMem_erase w (B2 M x p4)) (by rw [heq2, e]; simp)
    have hwu3 : w ≠ u3 := fun e => (notMem_erase w (B2 M x p4)) (by rw [heq2, e]; simp)
    have hle := branch_score_le reg tri no4 no7 no8 hp4 hB2_p4 hwu2 hwu3 hu23
    rw [hCw, card_empty] at hle
    have hu2L2 : u2 ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, by rw [hB2_p4]; simp⟩
    have hu3L2 : u3 ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, by rw [hB2_p4]; simp⟩
    have h_u2 := C3_card_le_three reg tri no4 hu2L2
    have h_u3 := C3_card_le_three reg tri no4 hu3L2
    have hM6 : Mbranch 0 (C3 M x u2).card (C3 M x u3).card ≤ 6 := by
      set b := (C3 M x u2).card; set c := (C3 M x u3).card
      interval_cases b <;> interval_cases c <;> decide
    omega
  have hsum := two_e3_add_tL4_eq_sum_branches tri no4 no7 no8 x
  rw [hL1, sum_insert (by simp [hp12, hp13, hp14]),
      sum_insert (by simp [hp23, hp24]),
      sum_insert (by simp [hp34]), sum_singleton] at hsum
  have h1 := branch_score_le_seven reg tri no4 no7 no8 hp1
  have h2 := branch_score_le_seven reg tri no4 no7 no8 hp2
  have h3 := branch_score_le_seven reg tri no4 no7 no8 hp3
  have hball := ball_card_identity reg tri no4 x
  omega


-- ============================================================
-- Section 6a: Case w ∈ L3(x), d2(w) = 4 (Θ(3,3,3,3): |B4(x)| ≥ 118 > 100)
-- ============================================================

private lemma no_theta333_w_in_L3_d4
    (hcard : Fintype.card V ≤ 100)
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 z4 : V}
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp14 : p1 ≠ p4)
    (hp23 : p2 ≠ p3) (hp24 : p2 ≠ p4) (hp34 : p3 ≠ p4)
    (hxp1 : M.Adj x p1) (hxp2 : M.Adj x p2) (hxp3 : M.Adj x p3) (hxp4 : M.Adj x p4)
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3) (hz4 : z4 ∈ B2 M x p4)
    (hw : w ∈ L3 M x)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3) (hwz4 : M.Adj w z4) : False := by
  have hp1 : p1 ∈ L1 M x := mem_L1.mpr hxp1
  have hp2 : p2 ∈ L1 M x := mem_L1.mpr hxp2
  have hp3 : p3 ∈ L1 M x := mem_L1.mpr hxp3
  have hp4 : p4 ∈ L1 M x := mem_L1.mpr hxp4
  have hL1 : L1 M x = {p1, p2, p3, p4} := by
    have hsub : ({p1, p2, p3, p4} : Finset V) ⊆ L1 M x := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({p1, p2, p3, p4} : Finset V).card = 4 := by simp [hp12, hp13, hp14, hp23, hp24, hp34]
    exact (eq_of_subset_of_card_le hsub (by rw [card_L1 reg x, h4])).symm
  have hL1_ne_L2 : ∀ p ∈ L1 M x, ∀ y ∈ L2 M x, p ≠ y := fun p hp y hy e =>
    Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hy)
  have hw_ne_L1 : ∀ p ∈ L1 M x, w ≠ p := fun p hp e => (mem_L3_iff.mp hw).2.1 (e ▸ hp)
  have hw_ne_L2 : ∀ y ∈ L2 M x, w ≠ y := fun y hy e => (mem_L3_iff.mp hw).2.2 (e ▸ hy)
  have hz1L2 : z1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hz1⟩
  have hz2L2 : z2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hz2⟩
  have hz3L2 : z3 ∈ L2 M x := mem_biUnion.mpr ⟨p3, hp3, hz3⟩
  have hz4L2 : z4 ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hz4⟩
  have hthird : ∀ pa pb : V, ∃ pc ∈ L1 M x, pc ≠ pa ∧ pc ≠ pb ∧ ∃ zc ∈ B2 M x pc, M.Adj w zc := by
    intro pa pb
    by_cases c1 : p1 ≠ pa ∧ p1 ≠ pb
    · exact ⟨p1, hp1, c1.1, c1.2, z1, hz1, hwz1⟩
    · by_cases c2 : p2 ≠ pa ∧ p2 ≠ pb
      · exact ⟨p2, hp2, c2.1, c2.2, z2, hz2, hwz2⟩
      · refine ⟨p3, hp3, ?_, ?_, z3, hz3, hwz3⟩
        · intro h; rcases not_and_or.mp c1 with h1 | h1 <;> rcases not_and_or.mp c2 with h2 | h2
          · exact hp12 ((not_ne_iff.mp h1).trans (not_ne_iff.mp h2).symm)
          · exact hp13 ((not_ne_iff.mp h1).trans h.symm)
          · exact hp23 ((not_ne_iff.mp h2).trans h.symm)
          · exact hp12 ((not_ne_iff.mp h1).trans (not_ne_iff.mp h2).symm)
        · intro h; rcases not_and_or.mp c1 with h1 | h1 <;> rcases not_and_or.mp c2 with h2 | h2
          · exact hp12 ((not_ne_iff.mp h1).trans (not_ne_iff.mp h2).symm)
          · exact hp23 ((not_ne_iff.mp h2).trans h.symm)
          · exact hp13 ((not_ne_iff.mp h1).trans h.symm)
          · exact hp12 ((not_ne_iff.mp h1).trans (not_ne_iff.mp h2).symm)
  -- Helper: any L2-edge between two branches B2 pa, B2 pb that both have z ∈ N(w) gives C3 or C7!
  have hno_e2_pair : ∀ (pa pb za zb ya yb : V),
      pa ∈ L1 M x → pb ∈ L1 M x → pa ≠ pb →
      za ∈ B2 M x pa → zb ∈ B2 M x pb → M.Adj w za → M.Adj w zb →
      ya ∈ B2 M x pa → yb ∈ B2 M x pb → ¬ M.Adj ya yb := by
    intro pa pb za zb ya yb hpa hpb hpab hza hzb hwza hwzb hya hyb hay
    have hzaL2 : za ∈ L2 M x := mem_biUnion.mpr ⟨pa, hpa, hza⟩
    have hzbL2 : zb ∈ L2 M x := mem_biUnion.mpr ⟨pb, hpb, hzb⟩
    have hyaL2 : ya ∈ L2 M x := mem_biUnion.mpr ⟨pa, hpa, hya⟩
    have hybL2 : yb ∈ L2 M x := mem_biUnion.mpr ⟨pb, hpb, hyb⟩
    have hpa_za : M.Adj pa za := (M.mem_neighborFinset _ _).mp (mem_erase.mp hza).2
    have hpb_zb : M.Adj pb zb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzb).2
    have hpa_ya : M.Adj pa ya := (M.mem_neighborFinset _ _).mp (mem_erase.mp hya).2
    have hpb_yb : M.Adj pb yb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hyb).2
    have hz_ab : za ≠ zb := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpa hpb hpab) hza (e ▸ hzb)
    by_cases h1 : ya = za
    · by_cases h2 : yb = zb
      · rw [h1, h2] at hay; exact tri w za zb hwza hay hwzb.symm
      · -- C7: x - pa - za - yb - pb - zb - w? No, 7: pa - za - yb - pb - x - pc? No:
        -- Wait: za - yb - pb - zb - w - za is C5! What about C7?
        -- x - pa - za - yb - pb - zb - w? That doesn't close!
        -- Pick a 3rd branch pc with zc ∈ N(w): x - pc - zc - w - za - yb - pb - x IS A C7!!
        obtain ⟨pc, hpc, hpc_a, hpc_b, zc, hzc, hwzc⟩ := hthird pa pb
        have hpc_zc : M.Adj pc zc := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzc).2
        have hz_ca : zc ≠ za := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpc hpa hpc_a) hzc (e ▸ hza)
        rw [h1] at hay
        exact c7_of_7 tri no7 (mem_L1.mp hpc) hpc_zc hwzc.symm hwza hay hpb_yb.symm (mem_L1.mp hpb).symm
          (mem_erase.mp hzc).1.symm (hw_ne_L1 pc hpc).symm hz_ca
          (hw_ne_L2 yb hybL2) (hL1_ne_L2 pb hpb za hzaL2).symm (mem_erase.mp hyb).1 hpc_b.symm
    · by_cases h2 : yb = zb
      · obtain ⟨pc, hpc, hpc_a, hpc_b, zc, hzc, hwzc⟩ := hthird pa pb
        have hpc_zc : M.Adj pc zc := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzc).2
        have hz_cb : zc ≠ zb := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpc hpb hpc_b) hzc (e ▸ hzb)
        rw [h2] at hay
        exact c7_of_7 tri no7 (mem_L1.mp hpc) hpc_zc hwzc.symm hwzb hay.symm hpa_ya.symm (mem_L1.mp hpa).symm
          (mem_erase.mp hzc).1.symm (hw_ne_L1 pc hpc).symm hz_cb
          (hw_ne_L2 ya hyaL2) (hL1_ne_L2 pa hpa zb hzbL2).symm (mem_erase.mp hya).1 hpc_a.symm
      · -- C7: pa - ya - yb - pb - zb - w - za - pa
        exact c7_of_7 tri no7 hpa_ya hay hpb_yb.symm hpb_zb hwzb.symm hwza hpa_za.symm
          (hL1_ne_L2 pa hpa yb hybL2) (hL1_ne_L2 pb hpb ya hyaL2).symm h2
          (hw_ne_L1 pb hpb).symm hz_ab.symm (hw_ne_L1 pa hpa) (Ne.symm h1)
  -- Helper: any extra L3 witness w' ≠ w connecting B2 pa and B2 pb (both having z ∈ N(w)) gives C4 or C8!
  have hno_w_pair : ∀ (w' pa pb za zb ya yb : V),
      w' ∈ L3 M x → w' ≠ w →
      pa ∈ L1 M x → pb ∈ L1 M x → pa ≠ pb →
      za ∈ B2 M x pa → zb ∈ B2 M x pb → M.Adj w za → M.Adj w zb →
      ya ∈ B2 M x pa → yb ∈ B2 M x pb → M.Adj ya w' → M.Adj yb w' → False := by
    intro w' pa pb za zb ya yb hw' hww' hpa hpb hpab hza hzb hwza hwzb hya hyb haw hbw
    have hw'_ne_L1 : ∀ p ∈ L1 M x, w' ≠ p := fun p hp e => (mem_L3_iff.mp hw').2.1 (e ▸ hp)
    have hpa_za : M.Adj pa za := (M.mem_neighborFinset _ _).mp (mem_erase.mp hza).2
    have hpb_zb : M.Adj pb zb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzb).2
    have hpa_ya : M.Adj pa ya := (M.mem_neighborFinset _ _).mp (mem_erase.mp hya).2
    have hpb_yb : M.Adj pb yb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hyb).2
    have hz_ab : za ≠ zb := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpa hpb hpab) hza (e ▸ hzb)
    have hy_ab : ya ≠ yb := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpa hpb hpab) hya (e ▸ hyb)
    by_cases h1 : ya = za
    · by_cases h2 : yb = zb
      · rw [h1] at haw; rw [h2] at hbw
        exact no4 (shortSquare hwza haw hbw.symm hwzb.symm (Ne.symm hww') hz_ab)
      · obtain ⟨pc, hpc, hpc_a, hpc_b, zc, hzc, hwzc⟩ := hthird pa pb
        have hpc_zc : M.Adj pc zc := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzc).2
        have hz_ca : zc ≠ za := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpc hpa hpc_a) hzc (e ▸ hza)
        rw [h1] at haw hy_ab
        -- C8: x - pc - zc - w - za - w' - yb - pb - x
        exact c8_of_8 tri no4 no8 (mem_L1.mp hpc) hpc_zc hwzc.symm hwza haw hbw.symm hpb_yb.symm (mem_L1.mp hpb).symm
          (mem_erase.mp hzc).1.symm (hw_ne_L1 pc hpc).symm hz_ca
          (Ne.symm hww') hy_ab (hw'_ne_L1 pb hpb) (mem_erase.mp hyb).1 hpc_b.symm
    · by_cases h2 : yb = zb
      · obtain ⟨pc, hpc, hpc_a, hpc_b, zc, hzc, hwzc⟩ := hthird pa pb
        have hpc_zc : M.Adj pc zc := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzc).2
        have hz_cb : zc ≠ zb := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpc hpb hpc_b) hzc (e ▸ hzb)
        rw [h2] at hbw hy_ab
        exact c8_of_8 tri no4 no8 (mem_L1.mp hpc) hpc_zc hwzc.symm hwzb hbw haw.symm hpa_ya.symm (mem_L1.mp hpa).symm
          (mem_erase.mp hzc).1.symm (hw_ne_L1 pc hpc).symm hz_cb
          (Ne.symm hww') hy_ab.symm (hw'_ne_L1 pa hpa) (mem_erase.mp hya).1 hpc_a.symm
      · -- C8: pa - ya - w' - yb - pb - zb - w - za - pa
        exact c8_of_8 tri no4 no8 hpa_ya haw hbw.symm hpb_yb.symm hpb_zb hwzb.symm hwza hpa_za.symm
          (hw'_ne_L1 pa hpa).symm hy_ab (hw'_ne_L1 pb hpb) h2
          (hw_ne_L1 pb hpb).symm hz_ab.symm (hw_ne_L1 pa hpa) (Ne.symm h1)
  have htwo_e2 : two_e2 M x = 0 := by
    rw [two_e2, sum_eq_zero]; intro y1 hy1
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro y2 hy2
    have h12 : M.Adj y1 y2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1
    obtain ⟨qa, hqa, hya⟩ := mem_biUnion.mp hy1
    obtain ⟨qb, hqb, hyb⟩ := mem_biUnion.mp (mem_inter.mp hy2).2
    have hqab : qa ≠ qb := by
      rintro rfl
      exact tri qa y1 y2 ((M.mem_neighborFinset _ _).mp (mem_erase.mp hya).2) h12
        ((M.mem_neighborFinset _ _).mp (mem_erase.mp hyb).2).symm
    have hgetz : ∀ p ∈ L1 M x, ∃ z ∈ B2 M x p, M.Adj w z := by
      intro p hp; rw [hL1] at hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨z1, hz1, hwz1⟩
      · exact ⟨z2, hz2, hwz2⟩
      · exact ⟨z3, hz3, hwz3⟩
      · exact ⟨z4, hz4, hwz4⟩
    obtain ⟨za, hza, hwza⟩ := hgetz qa hqa
    obtain ⟨zb, hzb, hwzb⟩ := hgetz qb hqb
    exact hno_e2_pair qa qb za zb y1 y2 hqa hqb hqab hza hzb hwza hwzb hya hyb h12
  have hd2_w : d2 M x w = 4 := by
    have hsub : ({z1, z2, z3, z4} : Finset V) ⊆ M.neighborFinset w ∩ L2 M x := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;>
        exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr ‹_›, ‹_›⟩
    have hz12 : z1 ≠ z2 := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp2 hp12) hz1 (e ▸ hz2)
    have hz13 : z1 ≠ z3 := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp3 hp13) hz1 (e ▸ hz3)
    have hz14 : z1 ≠ z4 := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp4 hp14) hz1 (e ▸ hz4)
    have hz23 : z2 ≠ z3 := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp3 hp23) hz2 (e ▸ hz3)
    have hz24 : z2 ≠ z4 := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp4 hp24) hz2 (e ▸ hz4)
    have hz34 : z3 ≠ z4 := fun e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp3 hp4 hp34) hz3 (e ▸ hz4)
    have h4 : ({z1, z2, z3, z4} : Finset V).card = 4 := by simp [hz12, hz13, hz14, hz23, hz24, hz34]
    have hle4 : d2 M x w ≤ 4 := by
      calc d2 M x w ≤ (M.neighborFinset w).card := card_le_card inter_subset_left
        _ = 4 := by rw [M.card_neighborFinset_eq_degree, reg w]
    have hge4 : 4 ≤ d2 M x w := by rw [← h4]; exact card_le_card hsub
    omega
  have hsL3 : sL3 M x = 3 := by
    have hzero : ∀ w' ∈ L3 M x, w' ∉ ({w} : Finset V) → d2 M x w' - 1 = 0 := by
      intro w' hw' hnot
      have hne : w' ≠ w := by simpa using hnot
      suffices hd1 : d2 M x w' = 1 by omega
      by_contra hne1
      have hge2 : 2 ≤ d2 M x w' := by have := d2_pos hw'; omega
      obtain ⟨y1, hy1', y2, hy2', hy12⟩ := one_lt_card.mp (by dsimp [d2] at hge2; omega : 1 < (M.neighborFinset w' ∩ L2 M x).card)
      obtain ⟨qa, hqa, hya⟩ := mem_biUnion.mp (mem_inter.mp hy1').2
      obtain ⟨qb, hqb, hyb⟩ := mem_biUnion.mp (mem_inter.mp hy2').2
      have h1w' : M.Adj y1 w' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1').1).symm
      have h2w' : M.Adj y2 w' := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2').1).symm
      have hqab : qa ≠ qb := by
        rintro rfl
        exact no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp hya).2) h1w' h2w'.symm
          ((M.mem_neighborFinset _ _).mp (mem_erase.mp hyb).2).symm
          (fun e => (mem_L3_iff.mp hw').2.1 (e ▸ hqa)) hy12)
      have hgetz : ∀ p ∈ L1 M x, ∃ z ∈ B2 M x p, M.Adj w z := by
        intro p hp; rw [hL1] at hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨z1, hz1, hwz1⟩
        · exact ⟨z2, hz2, hwz2⟩
        · exact ⟨z3, hz3, hwz3⟩
        · exact ⟨z4, hz4, hwz4⟩
      obtain ⟨za, hza, hwza⟩ := hgetz qa hqa
      obtain ⟨zb, hzb, hwzb⟩ := hgetz qb hqb
      exact hno_w_pair w' qa qb za zb y1 y2 hw' hne hqa hqb hqab hza hzb hwza hwzb hya hyb h1w' h2w'
    rw [sL3, ← sum_subset (singleton_subset_iff.mpr hw) hzero, sum_singleton, hd2_w]
  have hsum := two_e3_add_tL4_eq_sum_branches tri no4 no7 no8 x
  rw [hL1, sum_insert (by simp [hp12, hp13, hp14]),
      sum_insert (by simp [hp23, hp24]),
      sum_insert (by simp [hp34]), sum_singleton] at hsum
  have h1 := branch_score_le_seven reg tri no4 no7 no8 hp1
  have h2 := branch_score_le_seven reg tri no4 no7 no8 hp2
  have h3 := branch_score_le_seven reg tri no4 no7 no8 hp3
  have h4 := branch_score_le_seven reg tri no4 no7 no8 hp4
  have hball := ball_card_identity reg tri no4 x
  omega


-- ============================================================
-- Section 6b (Part 1): Row-4 C8/C16 killer for Branch 4
-- ============================================================

private lemma row4_branch4_zero
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 a1 b1 z2 b2 z3 b3 u1 u2 u3 w1 w3 w5 : V}
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp14 : p1 ≠ p4)
    (hp23 : p2 ≠ p3) (hp24 : p2 ≠ p4) (hp34 : p3 ≠ p4)
    (hxp1 : M.Adj x p1) (hxp2 : M.Adj x p2) (hxp3 : M.Adj x p3) (hxp4 : M.Adj x p4)
    (hz1 : z1 ∈ B2 M x p1) (ha1 : a1 ∈ B2 M x p1) (hb1 : b1 ∈ B2 M x p1)
    (hz1a1 : z1 ≠ a1) (hz1b1 : z1 ≠ b1)
    (hz2 : z2 ∈ B2 M x p2) (hb2 : b2 ∈ B2 M x p2) (hz2b2 : z2 ≠ b2)
    (hz3 : z3 ∈ B2 M x p3) (hb3 : b3 ∈ B2 M x p3)
    (hB2_4 : B2 M x p4 = {u1, u2, u3}) (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu23 : u2 ≠ u3)
    (hw : w ∈ L3 M x) (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hu1a1 : M.Adj u1 a1)
    (hw1 : w1 ∈ L3 M x) (hw1_ne : w1 ≠ w) (hw1u1 : M.Adj w1 u1) (hw1b1 : M.Adj w1 b1)
    (hw3 : w3 ∈ L3 M x) (hw3_ne : w3 ≠ w) (hw3u2 : M.Adj w3 u2) (hw3b2 : M.Adj w3 b2)
    (hw5 : w5 ∈ L3 M x) (hw5_ne : w5 ≠ w) (hw5u3 : M.Adj w5 u3) (hw5b3 : M.Adj w5 b3)
    (hw13 : w1 ≠ w3) (hw15 : w1 ≠ w5) (hw35 : w3 ≠ w5) :
    two_e3_branch M x p4 = 0 ∧ t_branch M x p4 = 0 := by
  have hp1 : p1 ∈ L1 M x := mem_L1.mpr hxp1
  have hp2 : p2 ∈ L1 M x := mem_L1.mpr hxp2
  have hp3 : p3 ∈ L1 M x := mem_L1.mpr hxp3
  have hp4 : p4 ∈ L1 M x := mem_L1.mpr hxp4
  have hu1 : u1 ∈ B2 M x p4 := by rw [hB2_4]; simp
  have hu2 : u2 ∈ B2 M x p4 := by rw [hB2_4]; simp
  have hu3 : u3 ∈ B2 M x p4 := by rw [hB2_4]; simp
  have hz1L2 : z1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hz1⟩
  have ha1L2 : a1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, ha1⟩
  have hb1L2 : b1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hb1⟩
  have hz2L2 : z2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hz2⟩
  have hb2L2 : b2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hb2⟩
  have hz3L2 : z3 ∈ L2 M x := mem_biUnion.mpr ⟨p3, hp3, hz3⟩
  have hb3L2 : b3 ∈ L2 M x := mem_biUnion.mpr ⟨p3, hp3, hb3⟩
  have hu1L2 : u1 ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hu1⟩
  have hu2L2 : u2 ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hu2⟩
  have hu3L2 : u3 ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hu3⟩
  have hp1z1 : M.Adj p1 z1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz1).2
  have hp1a1 : M.Adj p1 a1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha1).2
  have hp1b1 : M.Adj p1 b1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hb1).2
  have hp2z2 : M.Adj p2 z2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz2).2
  have hp2b2 : M.Adj p2 b2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hb2).2
  have hp3z3 : M.Adj p3 z3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz3).2
  have hp3b3 : M.Adj p3 b3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hb3).2
  have hp4u1 : M.Adj p4 u1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu1).2
  have hp4u2 : M.Adj p4 u2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu2).2
  have hp4u3 : M.Adj p4 u3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu3).2
  -- Layer separation helpers
  have h01 : ∀ p ∈ L1 M x, x ≠ p := fun p hp => (mem_L1.mp hp).ne
  have h02 : ∀ y ∈ L2 M x, x ≠ y := fun y hy e => by
    subst e; obtain ⟨p, _, hyp⟩ := mem_biUnion.mp hy; exact (mem_erase.mp hyp).1 rfl
  have h03 : ∀ v ∈ L3 M x, x ≠ v := fun v hv e => by
    subst e; obtain ⟨y, hy, hyv⟩ := (mem_L3_iff.mp hv).1
    exact (L1_disjoint_L2 tri x |> Finset.disjoint_left.mp) (mem_L1.mpr hyv.symm) hy
  have h04 : ∀ q ∈ L4 M x, x ≠ q := fun q hq e => by
    subst e; obtain ⟨v, hv, hvq⟩ := (mem_L4_iff.mp hq).1
    exact (mem_L3_iff.mp hv).2.1 (mem_L1.mpr hvq.symm)
  have h12 : ∀ p ∈ L1 M x, ∀ y ∈ L2 M x, p ≠ y := fun p hp y hy e => Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hy)
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e => (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have h14 : ∀ p ∈ L1 M x, ∀ q ∈ L4 M x, p ≠ q := fun p hp q hq e => by
    subst e; obtain ⟨v, hv, hvq⟩ := (mem_L4_iff.mp hq).1
    exact (mem_L3_iff.mp hv).2.2 (mem_biUnion.mpr ⟨p, hp, mem_erase.mpr ⟨(h03 v hv).symm, (M.mem_neighborFinset _ _).mpr hvq.symm⟩⟩)
  have h23 : ∀ y ∈ L2 M x, ∀ v ∈ L3 M x, y ≠ v := fun y hy v hv e => (mem_L3_iff.mp hv).2.2 (e ▸ hy)
  have h24 : ∀ y ∈ L2 M x, ∀ q ∈ L4 M x, y ≠ q := fun y hy q hq e => (mem_L4_iff.mp hq).2.1 (e ▸ hy)
  have h34 : ∀ v ∈ L3 M x, ∀ q ∈ L4 M x, v ≠ q := fun v hv q hq e => (mem_L4_iff.mp hq).2.2 (e ▸ hv)
  have hB2_disj : ∀ (qa qb ya yb : V), qa ∈ L1 M x → qb ∈ L1 M x → qa ≠ qb → ya ∈ B2 M x qa → yb ∈ B2 M x qb → ya ≠ yb :=
    fun qa qb ya yb hqa hqb hne hya hyb e => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hqa hqb hne) hya (e ▸ hyb)
  -- Helper: any r ∈ C3 u_j has d2 = 1, so r ∉ {w, w1, w3, w5} (each has d2 ≥ 2!)
  have hd2_ge2 : ∀ (v y1 y2 : V), v ∈ L3 M x → y1 ∈ L2 M x → y2 ∈ L2 M x → y1 ≠ y2 → M.Adj v y1 → M.Adj v y2 → 2 ≤ d2 M x v := by
    intro v y1 y2 _ hy1 hy2 hne h1 h2
    have hsub : ({y1, y2} : Finset V) ⊆ M.neighborFinset v ∩ L2 M x := by
      intro t ht; simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr h1, hy1⟩
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr h2, hy2⟩
    have := card_le_card hsub; rw [card_pair hne] at this; exact this
  have hw_d2 : 2 ≤ d2 M x w := hd2_ge2 w z1 z2 hw hz1L2 hz2L2 (hB2_disj p1 p2 z1 z2 hp1 hp2 hp12 hz1 hz2) hwz1 hwz2
  have hw1_d2 : 2 ≤ d2 M x w1 := hd2_ge2 w1 u1 b1 hw1 hu1L2 hb1L2 (hB2_disj p4 p1 u1 b1 hp4 hp1 hp14.symm hu1 hb1) hw1u1 hw1b1
  have hw3_d2 : 2 ≤ d2 M x w3 := hd2_ge2 w3 u2 b2 hw3 hu2L2 hb2L2 (hB2_disj p4 p2 u2 b2 hp4 hp2 hp24.symm hu2 hb2) hw3u2 hw3b2
  have hw5_d2 : 2 ≤ d2 M x w5 := hd2_ge2 w5 u3 b3 hw5 hu3L2 hb3L2 (hB2_disj p4 p3 u3 b3 hp4 hp3 hp34.symm hu3 hb3) hw5u3 hw5b3
  have hr_ne_W : ∀ (u r : V), r ∈ C3 M x u → r ≠ w ∧ r ≠ w1 ∧ r ≠ w3 ∧ r ≠ w5 := by
    intro u r hr; have hd1 := (mem_filter.mp hr).2.2
    refine ⟨fun e => by rw [e] at hd1; omega, fun e => by rw [e] at hd1; omega,
            fun e => by rw [e] at hd1; omega, fun e => by rw [e] at hd1; omega⟩
  -- (1) No edge between C3 u1 and C3 u2 (or C3 u3): C8!
  have hno_e12 : ∀ r1 ∈ C3 M x u1, ∀ r2 ∈ C3 M x u2, ¬ M.Adj r1 r2 := by
    intro r1 hr1 r2 hr2 h12'
    have hr1L3 := (mem_filter.mp hr1).1; have hr2L3 := (mem_filter.mp hr2).1
    have hu1r1 := (mem_filter.mp hr1).2.1; have hu2r2 := (mem_filter.mp hr2).2.1
    exact c8_of_8 tri no4 no8 hxp1 hp1a1 hu1a1.symm hu1r1 h12' hu2r2.symm hp4u2.symm hxp4.symm
      (mem_erase.mp ha1).1.symm (h12 p1 hp1 u1 hu1L2)
      (h23 a1 ha1L2 r1 hr1L3) (h23 u1 hu1L2 r2 hr2L3)
      (h23 u2 hu2L2 r1 hr1L3).symm (h13 p4 hp4 r2 hr2L3).symm (mem_erase.mp hu2).1 hp14.symm
  have hno_e13 : ∀ r1 ∈ C3 M x u1, ∀ r3 ∈ C3 M x u3, ¬ M.Adj r1 r3 := by
    intro r1 hr1 r3 hr3 h13'
    have hr1L3 := (mem_filter.mp hr1).1; have hr3L3 := (mem_filter.mp hr3).1
    have hu1r1 := (mem_filter.mp hr1).2.1; have hu3r3 := (mem_filter.mp hr3).2.1
    exact c8_of_8 tri no4 no8 hxp1 hp1a1 hu1a1.symm hu1r1 h13' hu3r3.symm hp4u3.symm hxp4.symm
      (mem_erase.mp ha1).1.symm (h12 p1 hp1 u1 hu1L2)
      (h23 a1 ha1L2 r1 hr1L3) (h23 u1 hu1L2 r3 hr3L3)
      (h23 u3 hu3L2 r1 hr1L3).symm (h13 p4 hp4 r3 hr3L3).symm (mem_erase.mp hu3).1 hp14.symm
  -- (2) No edge between C3 u2 and C3 u3: C16!
  -- ['x', 'p3', 'b3', 'w5', 'u3', 'r3', 'r2', 'u2', 'p4', 'u1', 'a1', 'p1', 'z1', 'w', 'z2', 'p2']
  have hno_e23 : ∀ r2 ∈ C3 M x u2, ∀ r3 ∈ C3 M x u3, ¬ M.Adj r2 r3 := by
    intro r2 hr2 r3 hr3 h23'
    have hr2L3 := (mem_filter.mp hr2).1; have hr3L3 := (mem_filter.mp hr3).1
    have hu2r2 := (mem_filter.mp hr2).2.1; have hu3r3 := (mem_filter.mp hr3).2.1
    have hr23 : r2 ≠ r3 := h23'.ne
    have h2W := hr_ne_W u2 r2 hr2; have h3W := hr_ne_W u3 r3 hr3
    let L : List V := [x, p3, b3, w5, u3, r3, r2, u2, p4, u1, a1, p1, z1, w, z2, p2]
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨h01 p3 hp3, h02 b3 hb3L2, h03 w5 hw5, h02 u3 hu3L2, h03 r3 hr3L3, h03 r2 hr2L3, h02 u2 hu2L2,
               h01 p4 hp4, h02 u1 hu1L2, h02 a1 ha1L2, h01 p1 hp1, h02 z1 hz1L2, h03 w hw, h02 z2 hz2L2, h01 p2 hp2⟩,
              ⟨h12 p3 hp3 b3 hb3L2, h13 p3 hp3 w5 hw5, h12 p3 hp3 u3 hu3L2, h13 p3 hp3 r3 hr3L3, h13 p3 hp3 r2 hr2L3,
               h12 p3 hp3 u2 hu2L2, hp34, h12 p3 hp3 u1 hu1L2, h12 p3 hp3 a1 ha1L2, hp13.symm, h12 p3 hp3 z1 hz1L2,
               h13 p3 hp3 w hw, h12 p3 hp3 z2 hz2L2, hp23.symm⟩,
              ⟨h23 b3 hb3L2 w5 hw5, hB2_disj p3 p4 b3 u3 hp3 hp4 hp34 hb3 hu3, h23 b3 hb3L2 r3 hr3L3, h23 b3 hb3L2 r2 hr2L3,
               hB2_disj p3 p4 b3 u2 hp3 hp4 hp34 hb3 hu2, (h12 p4 hp4 b3 hb3L2).symm, hB2_disj p3 p4 b3 u1 hp3 hp4 hp34 hb3 hu1,
               hB2_disj p3 p1 b3 a1 hp3 hp1 hp13.symm hb3 ha1, (h12 p1 hp1 b3 hb3L2).symm,
               hB2_disj p3 p1 b3 z1 hp3 hp1 hp13.symm hb3 hz1, h23 b3 hb3L2 w hw,
               hB2_disj p3 p2 b3 z2 hp3 hp2 hp23.symm hb3 hz2, (h12 p2 hp2 b3 hb3L2).symm⟩,
              ⟨(h23 u3 hu3L2 w5 hw5).symm, h3W.2.2.2.symm, h2W.2.2.2.symm, (h23 u2 hu2L2 w5 hw5).symm,
               (h13 p4 hp4 w5 hw5).symm, (h23 u1 hu1L2 w5 hw5).symm, (h23 a1 ha1L2 w5 hw5).symm,
               (h13 p1 hp1 w5 hw5).symm, (h23 z1 hz1L2 w5 hw5).symm, hw5_ne, (h23 z2 hz2L2 w5 hw5).symm, (h13 p2 hp2 w5 hw5).symm⟩,
              ⟨h23 u3 hu3L2 r3 hr3L3, h23 u3 hu3L2 r2 hr2L3, hu23.symm, (h12 p4 hp4 u3 hu3L2).symm, hu13.symm,
               hB2_disj p4 p1 u3 a1 hp4 hp1 hp14.symm hu3 ha1, (h12 p1 hp1 u3 hu3L2).symm,
               hB2_disj p4 p1 u3 z1 hp4 hp1 hp14.symm hu3 hz1, h23 u3 hu3L2 w hw,
               hB2_disj p4 p2 u3 z2 hp4 hp2 hp24.symm hu3 hz2, (h12 p2 hp2 u3 hu3L2).symm⟩,
              ⟨hr23.symm, (h23 u2 hu2L2 r3 hr3L3).symm, (h13 p4 hp4 r3 hr3L3).symm, (h23 u1 hu1L2 r3 hr3L3).symm,
               (h23 a1 ha1L2 r3 hr3L3).symm, (h13 p1 hp1 r3 hr3L3).symm, (h23 z1 hz1L2 r3 hr3L3).symm, h3W.1,
               (h23 z2 hz2L2 r3 hr3L3).symm, (h13 p2 hp2 r3 hr3L3).symm⟩,
              ⟨(h23 u2 hu2L2 r2 hr2L3).symm, (h13 p4 hp4 r2 hr2L3).symm, (h23 u1 hu1L2 r2 hr2L3).symm,
               (h23 a1 ha1L2 r2 hr2L3).symm, (h13 p1 hp1 r2 hr2L3).symm, (h23 z1 hz1L2 r2 hr2L3).symm, h2W.1,
               (h23 z2 hz2L2 r2 hr2L3).symm, (h13 p2 hp2 r2 hr2L3).symm⟩,
              ⟨(h12 p4 hp4 u2 hu2L2).symm, hu12.symm, hB2_disj p4 p1 u2 a1 hp4 hp1 hp14.symm hu2 ha1,
               (h12 p1 hp1 u2 hu2L2).symm, hB2_disj p4 p1 u2 z1 hp4 hp1 hp14.symm hu2 hz1, h23 u2 hu2L2 w hw,
               hB2_disj p4 p2 u2 z2 hp4 hp2 hp24.symm hu2 hz2, (h12 p2 hp2 u2 hu2L2).symm⟩,
              ⟨h12 p4 hp4 u1 hu1L2, h12 p4 hp4 a1 ha1L2, hp14.symm, h12 p4 hp4 z1 hz1L2, h13 p4 hp4 w hw,
               h12 p4 hp4 z2 hz2L2, hp24.symm⟩,
              ⟨hB2_disj p4 p1 u1 a1 hp4 hp1 hp14.symm hu1 ha1, (h12 p1 hp1 u1 hu1L2).symm,
               hB2_disj p4 p1 u1 z1 hp4 hp1 hp14.symm hu1 hz1, h23 u1 hu1L2 w hw,
               hB2_disj p4 p2 u1 z2 hp4 hp2 hp24.symm hu1 hz2, (h12 p2 hp2 u1 hu1L2).symm⟩,
              ⟨(h12 p1 hp1 a1 ha1L2).symm, hz1a1.symm, h23 a1 ha1L2 w hw, hB2_disj p1 p2 a1 z2 hp1 hp2 hp12 ha1 hz2, (h12 p2 hp2 a1 ha1L2).symm⟩,
              ⟨h12 p1 hp1 z1 hz1L2, h13 p1 hp1 w hw, h12 p1 hp1 z2 hz2L2, hp12⟩,
              ⟨h23 z1 hz1L2 w hw, hB2_disj p1 p2 z1 z2 hp1 hp2 hp12 hz1 hz2, (h12 p2 hp2 z1 hz1L2).symm⟩,
              ⟨(h23 z2 hz2L2 w hw).symm, (h13 p2 hp2 w hw).symm⟩,
              (h12 p2 hp2 z2 hz2L2).symm⟩
    refine c16_of_list no16 L rfl hnd ?_
    intro i; fin_cases i <;>
      first | exact hxp3 | exact hp3b3 | exact hw5b3.symm | exact hw5u3 | exact hu3r3 | exact h23'.symm
            | exact hu2r2.symm | exact hp4u2.symm | exact hp4u1 | exact hu1a1 | exact hp1a1.symm
            | exact hp1z1 | exact hwz1.symm | exact hwz2 | exact hp2z2.symm | exact hxp2.symm
  -- (3) No L4-collision q between any two of C3 u1, C3 u2, C3 u3: all 3 give C16!
  have hno_q12 : ∀ q ∈ L4 M x, ∀ r1 ∈ C3 M x u1, ∀ r2 ∈ C3 M x u2, M.Adj r1 q → M.Adj r2 q → False := by
    intro q hq r1 hr1 r2 hr2 h1q h2q
    have hr1L3 := (mem_filter.mp hr1).1; have hr2L3 := (mem_filter.mp hr2).1
    have hu1r1 := (mem_filter.mp hr1).2.1; have hu2r2 := (mem_filter.mp hr2).2.1
    have hr12 : r1 ≠ r2 := fun e => hu12 (C3_unique_parent hu1L2 hu2L2 hr1 (e ▸ hr2))
    have h1W := hr_ne_W u1 r1 hr1; have h2W := hr_ne_W u2 r2 hr2
    -- ['x', 'p3', 'z3', 'w', 'z2', 'p2', 'b2', 'w3', 'u2', 'r2', 'q', 'r1', 'u1', 'w1', 'b1', 'p1']
    let L : List V := [x, p3, z3, w, z2, p2, b2, w3, u2, r2, q, r1, u1, w1, b1, p1]
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨h01 p3 hp3, h02 z3 hz3L2, h03 w hw, h02 z2 hz2L2, h01 p2 hp2, h02 b2 hb2L2, h03 w3 hw3, h02 u2 hu2L2,
               h03 r2 hr2L3, h04 q hq, h03 r1 hr1L3, h02 u1 hu1L2, h03 w1 hw1, h02 b1 hb1L2, h01 p1 hp1⟩,
              ⟨h12 p3 hp3 z3 hz3L2, h13 p3 hp3 w hw, h12 p3 hp3 z2 hz2L2, hp23.symm, h12 p3 hp3 b2 hb2L2, h13 p3 hp3 w3 hw3,
               h12 p3 hp3 u2 hu2L2, h13 p3 hp3 r2 hr2L3, h14 p3 hp3 q hq, h13 p3 hp3 r1 hr1L3, h12 p3 hp3 u1 hu1L2,
               h13 p3 hp3 w1 hw1, h12 p3 hp3 b1 hb1L2, hp13.symm⟩,
              ⟨h23 z3 hz3L2 w hw, hB2_disj p3 p2 z3 z2 hp3 hp2 hp23.symm hz3 hz2, (h12 p2 hp2 z3 hz3L2).symm,
               hB2_disj p3 p2 z3 b2 hp3 hp2 hp23.symm hz3 hb2, h23 z3 hz3L2 w3 hw3, hB2_disj p3 p4 z3 u2 hp3 hp4 hp34 hz3 hu2,
               h23 z3 hz3L2 r2 hr2L3, h24 z3 hz3L2 q hq, h23 z3 hz3L2 r1 hr1L3, hB2_disj p3 p4 z3 u1 hp3 hp4 hp34 hz3 hu1,
               h23 z3 hz3L2 w1 hw1, hB2_disj p3 p1 z3 b1 hp3 hp1 hp13.symm hz3 hb1, (h12 p1 hp1 z3 hz3L2).symm⟩,
              ⟨(h23 z2 hz2L2 w hw).symm, (h13 p2 hp2 w hw).symm, (h23 b2 hb2L2 w hw).symm, hw3_ne.symm, (h23 u2 hu2L2 w hw).symm,
               h2W.1.symm, h34 w hw q hq, h1W.1.symm, (h23 u1 hu1L2 w hw).symm, hw1_ne.symm, (h23 b1 hb1L2 w hw).symm, (h13 p1 hp1 w hw).symm⟩,
              ⟨(h12 p2 hp2 z2 hz2L2).symm, hz2b2, h23 z2 hz2L2 w3 hw3, hB2_disj p2 p4 z2 u2 hp2 hp4 hp24 hz2 hu2,
               h23 z2 hz2L2 r2 hr2L3, h24 z2 hz2L2 q hq, h23 z2 hz2L2 r1 hr1L3, hB2_disj p2 p4 z2 u1 hp2 hp4 hp24 hz2 hu1,
               h23 z2 hz2L2 w1 hw1, hB2_disj p2 p1 z2 b1 hp2 hp1 hp12.symm hz2 hb1, (h12 p1 hp1 z2 hz2L2).symm⟩,
              ⟨h12 p2 hp2 b2 hb2L2, h13 p2 hp2 w3 hw3, h12 p2 hp2 u2 hu2L2, h13 p2 hp2 r2 hr2L3, h14 p2 hp2 q hq,
               h13 p2 hp2 r1 hr1L3, h12 p2 hp2 u1 hu1L2, h13 p2 hp2 w1 hw1, h12 p2 hp2 b1 hb1L2, hp12.symm⟩,
              ⟨h23 b2 hb2L2 w3 hw3, hB2_disj p2 p4 b2 u2 hp2 hp4 hp24 hb2 hu2, h23 b2 hb2L2 r2 hr2L3, h24 b2 hb2L2 q hq,
               h23 b2 hb2L2 r1 hr1L3, hB2_disj p2 p4 b2 u1 hp2 hp4 hp24 hb2 hu1, h23 b2 hb2L2 w1 hw1,
               hB2_disj p2 p1 b2 b1 hp2 hp1 hp12.symm hb2 hb1, (h12 p1 hp1 b2 hb2L2).symm⟩,
              ⟨(h23 u2 hu2L2 w3 hw3).symm, h2W.2.2.1.symm, h34 w3 hw3 q hq, h1W.2.2.1.symm, (h23 u1 hu1L2 w3 hw3).symm,
               hw13.symm, (h23 b1 hb1L2 w3 hw3).symm, (h13 p1 hp1 w3 hw3).symm⟩,
              ⟨h23 u2 hu2L2 r2 hr2L3, h24 u2 hu2L2 q hq, h23 u2 hu2L2 r1 hr1L3, hu12.symm, h23 u2 hu2L2 w1 hw1,
               hB2_disj p4 p1 u2 b1 hp4 hp1 hp14.symm hu2 hb1, (h12 p1 hp1 u2 hu2L2).symm⟩,
              ⟨h34 r2 hr2L3 q hq, hr12.symm, (h23 u1 hu1L2 r2 hr2L3).symm, h2W.2.1, (h23 b1 hb1L2 r2 hr2L3).symm, (h13 p1 hp1 r2 hr2L3).symm⟩,
              ⟨(h34 r1 hr1L3 q hq).symm, (h24 u1 hu1L2 q hq).symm, (h34 w1 hw1 q hq).symm, (h24 b1 hb1L2 q hq).symm, (h14 p1 hp1 q hq).symm⟩,
              ⟨(h23 u1 hu1L2 r1 hr1L3).symm, h1W.2.1, (h23 b1 hb1L2 r1 hr1L3).symm, (h13 p1 hp1 r1 hr1L3).symm⟩,
              ⟨h23 u1 hu1L2 w1 hw1, hB2_disj p4 p1 u1 b1 hp4 hp1 hp14.symm hu1 hb1, (h12 p1 hp1 u1 hu1L2).symm⟩,
              ⟨(h23 b1 hb1L2 w1 hw1).symm, (h13 p1 hp1 w1 hw1).symm⟩,
              (h12 p1 hp1 b1 hb1L2).symm⟩
    refine c16_of_list no16 L rfl hnd ?_
    intro i; fin_cases i <;>
      first | exact hxp3 | exact hp3z3 | exact hwz3.symm | exact hwz2 | exact hp2z2.symm | exact hp2b2
            | exact hw3b2.symm | exact hw3u2 | exact hu2r2 | exact h2q | exact h1q.symm | exact hu1r1.symm
            | exact hw1u1.symm | exact hw1b1 | exact hp1b1.symm | exact hxp1.symm
  have hno_q13 : ∀ q ∈ L4 M x, ∀ r1 ∈ C3 M x u1, ∀ r3 ∈ C3 M x u3, M.Adj r1 q → M.Adj r3 q → False := by
    intro q hq r1 hr1 r3 hr3 h1q h3q
    have hr1L3 := (mem_filter.mp hr1).1; have hr3L3 := (mem_filter.mp hr3).1
    have hu1r1 := (mem_filter.mp hr1).2.1; have hu3r3 := (mem_filter.mp hr3).2.1
    have hr13 : r1 ≠ r3 := fun e => hu13 (C3_unique_parent hu1L2 hu3L2 hr1 (e ▸ hr3))
    have h1W := hr_ne_W u1 r1 hr1; have h3W := hr_ne_W u3 r3 hr3
    -- ['x', 'p3', 'b3', 'w5', 'u3', 'r3', 'q', 'r1', 'u1', 'w1', 'b1', 'p1', 'z1', 'w', 'z2', 'p2']
    let L : List V := [x, p3, b3, w5, u3, r3, q, r1, u1, w1, b1, p1, z1, w, z2, p2]
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨h01 p3 hp3, h02 b3 hb3L2, h03 w5 hw5, h02 u3 hu3L2, h03 r3 hr3L3, h04 q hq, h03 r1 hr1L3, h02 u1 hu1L2,
               h03 w1 hw1, h02 b1 hb1L2, h01 p1 hp1, h02 z1 hz1L2, h03 w hw, h02 z2 hz2L2, h01 p2 hp2⟩,
              ⟨h12 p3 hp3 b3 hb3L2, h13 p3 hp3 w5 hw5, h12 p3 hp3 u3 hu3L2, h13 p3 hp3 r3 hr3L3, h14 p3 hp3 q hq,
               h13 p3 hp3 r1 hr1L3, h12 p3 hp3 u1 hu1L2, h13 p3 hp3 w1 hw1, h12 p3 hp3 b1 hb1L2, hp13.symm,
               h12 p3 hp3 z1 hz1L2, h13 p3 hp3 w hw, h12 p3 hp3 z2 hz2L2, hp23.symm⟩,
              ⟨h23 b3 hb3L2 w5 hw5, hB2_disj p3 p4 b3 u3 hp3 hp4 hp34 hb3 hu3, h23 b3 hb3L2 r3 hr3L3, h24 b3 hb3L2 q hq,
               h23 b3 hb3L2 r1 hr1L3, hB2_disj p3 p4 b3 u1 hp3 hp4 hp34 hb3 hu1, h23 b3 hb3L2 w1 hw1,
               hB2_disj p3 p1 b3 b1 hp3 hp1 hp13.symm hb3 hb1, (h12 p1 hp1 b3 hb3L2).symm,
               hB2_disj p3 p1 b3 z1 hp3 hp1 hp13.symm hb3 hz1, h23 b3 hb3L2 w hw,
               hB2_disj p3 p2 b3 z2 hp3 hp2 hp23.symm hb3 hz2, (h12 p2 hp2 b3 hb3L2).symm⟩,
              ⟨(h23 u3 hu3L2 w5 hw5).symm, h3W.2.2.2.symm, h34 w5 hw5 q hq, h1W.2.2.2.symm, (h23 u1 hu1L2 w5 hw5).symm,
               hw15.symm, (h23 b1 hb1L2 w5 hw5).symm, (h13 p1 hp1 w5 hw5).symm, (h23 z1 hz1L2 w5 hw5).symm, hw5_ne,
               (h23 z2 hz2L2 w5 hw5).symm, (h13 p2 hp2 w5 hw5).symm⟩,
              ⟨h23 u3 hu3L2 r3 hr3L3, h24 u3 hu3L2 q hq, h23 u3 hu3L2 r1 hr1L3, hu13.symm, h23 u3 hu3L2 w1 hw1,
               hB2_disj p4 p1 u3 b1 hp4 hp1 hp14.symm hu3 hb1, (h12 p1 hp1 u3 hu3L2).symm,
               hB2_disj p4 p1 u3 z1 hp4 hp1 hp14.symm hu3 hz1, h23 u3 hu3L2 w hw,
               hB2_disj p4 p2 u3 z2 hp4 hp2 hp24.symm hu3 hz2, (h12 p2 hp2 u3 hu3L2).symm⟩,
              ⟨h34 r3 hr3L3 q hq, hr13.symm, (h23 u1 hu1L2 r3 hr3L3).symm, h3W.2.1, (h23 b1 hb1L2 r3 hr3L3).symm,
               (h13 p1 hp1 r3 hr3L3).symm, (h23 z1 hz1L2 r3 hr3L3).symm, h3W.1, (h23 z2 hz2L2 r3 hr3L3).symm, (h13 p2 hp2 r3 hr3L3).symm⟩,
              ⟨(h34 r1 hr1L3 q hq).symm, (h24 u1 hu1L2 q hq).symm, (h34 w1 hw1 q hq).symm, (h24 b1 hb1L2 q hq).symm,
               (h14 p1 hp1 q hq).symm, (h24 z1 hz1L2 q hq).symm, (h34 w hw q hq).symm, (h24 z2 hz2L2 q hq).symm, (h14 p2 hp2 q hq).symm⟩,
              ⟨(h23 u1 hu1L2 r1 hr1L3).symm, h1W.2.1, (h23 b1 hb1L2 r1 hr1L3).symm, (h13 p1 hp1 r1 hr1L3).symm,
               (h23 z1 hz1L2 r1 hr1L3).symm, h1W.1, (h23 z2 hz2L2 r1 hr1L3).symm, (h13 p2 hp2 r1 hr1L3).symm⟩,
              ⟨h23 u1 hu1L2 w1 hw1, hB2_disj p4 p1 u1 b1 hp4 hp1 hp14.symm hu1 hb1, (h12 p1 hp1 u1 hu1L2).symm,
               hB2_disj p4 p1 u1 z1 hp4 hp1 hp14.symm hu1 hz1, h23 u1 hu1L2 w hw,
               hB2_disj p4 p2 u1 z2 hp4 hp2 hp24.symm hu1 hz2, (h12 p2 hp2 u1 hu1L2).symm⟩,
              ⟨(h23 b1 hb1L2 w1 hw1).symm, (h13 p1 hp1 w1 hw1).symm, (h23 z1 hz1L2 w1 hw1).symm, hw1_ne,
               (h23 z2 hz2L2 w1 hw1).symm, (h13 p2 hp2 w1 hw1).symm⟩,
              ⟨(h12 p1 hp1 b1 hb1L2).symm, hz1b1.symm, h23 b1 hb1L2 w hw, hB2_disj p1 p2 b1 z2 hp1 hp2 hp12 hb1 hz2, (h12 p2 hp2 b1 hb1L2).symm⟩,
              ⟨h12 p1 hp1 z1 hz1L2, h13 p1 hp1 w hw, h12 p1 hp1 z2 hz2L2, hp12⟩,
              ⟨h23 z1 hz1L2 w hw, hB2_disj p1 p2 z1 z2 hp1 hp2 hp12 hz1 hz2, (h12 p2 hp2 z1 hz1L2).symm⟩,
              ⟨(h23 z2 hz2L2 w hw).symm, (h13 p2 hp2 w hw).symm⟩,
              (h12 p2 hp2 z2 hz2L2).symm⟩
    refine c16_of_list no16 L rfl hnd ?_
    intro i; fin_cases i <;>
      first | exact hxp3 | exact hp3b3 | exact hw5b3.symm | exact hw5u3 | exact hu3r3 | exact h3q
            | exact h1q.symm | exact hu1r1.symm | exact hw1u1.symm | exact hw1b1 | exact hp1b1.symm
            | exact hp1z1 | exact hwz1.symm | exact hwz2 | exact hp2z2.symm | exact hxp2.symm
  have hno_q23 : ∀ q ∈ L4 M x, ∀ r2 ∈ C3 M x u2, ∀ r3 ∈ C3 M x u3, M.Adj r2 q → M.Adj r3 q → False := by
    intro q hq r2 hr2 r3 hr3 h2q h3q
    have hr2L3 := (mem_filter.mp hr2).1; have hr3L3 := (mem_filter.mp hr3).1
    have hu2r2 := (mem_filter.mp hr2).2.1; have hu3r3 := (mem_filter.mp hr3).2.1
    have hr23 : r2 ≠ r3 := fun e => hu23 (C3_unique_parent hu2L2 hu3L2 hr2 (e ▸ hr3))
    have h2W := hr_ne_W u2 r2 hr2; have h3W := hr_ne_W u3 r3 hr3
    -- ['x', 'p3', 'b3', 'w5', 'u3', 'r3', 'q', 'r2', 'u2', 'w3', 'b2', 'p2', 'z2', 'w', 'z1', 'p1']
    let L : List V := [x, p3, b3, w5, u3, r3, q, r2, u2, w3, b2, p2, z2, w, z1, p1]
    have hnd : L.Nodup := by
      simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨h01 p3 hp3, h02 b3 hb3L2, h03 w5 hw5, h02 u3 hu3L2, h03 r3 hr3L3, h04 q hq, h03 r2 hr2L3, h02 u2 hu2L2,
               h03 w3 hw3, h02 b2 hb2L2, h01 p2 hp2, h02 z2 hz2L2, h03 w hw, h02 z1 hz1L2, h01 p1 hp1⟩,
              ⟨h12 p3 hp3 b3 hb3L2, h13 p3 hp3 w5 hw5, h12 p3 hp3 u3 hu3L2, h13 p3 hp3 r3 hr3L3, h14 p3 hp3 q hq,
               h13 p3 hp3 r2 hr2L3, h12 p3 hp3 u2 hu2L2, h13 p3 hp3 w3 hw3, h12 p3 hp3 b2 hb2L2, hp23.symm,
               h12 p3 hp3 z2 hz2L2, h13 p3 hp3 w hw, h12 p3 hp3 z1 hz1L2, hp13.symm⟩,
              ⟨h23 b3 hb3L2 w5 hw5, hB2_disj p3 p4 b3 u3 hp3 hp4 hp34 hb3 hu3, h23 b3 hb3L2 r3 hr3L3, h24 b3 hb3L2 q hq,
               h23 b3 hb3L2 r2 hr2L3, hB2_disj p3 p4 b3 u2 hp3 hp4 hp34 hb3 hu2, h23 b3 hb3L2 w3 hw3,
               hB2_disj p3 p2 b3 b2 hp3 hp2 hp23.symm hb3 hb2, (h12 p2 hp2 b3 hb3L2).symm,
               hB2_disj p3 p2 b3 z2 hp3 hp2 hp23.symm hb3 hz2, h23 b3 hb3L2 w hw,
               hB2_disj p3 p1 b3 z1 hp3 hp1 hp13.symm hb3 hz1, (h12 p1 hp1 b3 hb3L2).symm⟩,
              ⟨(h23 u3 hu3L2 w5 hw5).symm, h3W.2.2.2.symm, h34 w5 hw5 q hq, h2W.2.2.2.symm, (h23 u2 hu2L2 w5 hw5).symm,
               hw35.symm, (h23 b2 hb2L2 w5 hw5).symm, (h13 p2 hp2 w5 hw5).symm, (h23 z2 hz2L2 w5 hw5).symm, hw5_ne,
               (h23 z1 hz1L2 w5 hw5).symm, (h13 p1 hp1 w5 hw5).symm⟩,
              ⟨h23 u3 hu3L2 r3 hr3L3, h24 u3 hu3L2 q hq, h23 u3 hu3L2 r2 hr2L3, hu23.symm, h23 u3 hu3L2 w3 hw3,
               hB2_disj p4 p2 u3 b2 hp4 hp2 hp24.symm hu3 hb2, (h12 p2 hp2 u3 hu3L2).symm,
               hB2_disj p4 p2 u3 z2 hp4 hp2 hp24.symm hu3 hz2, h23 u3 hu3L2 w hw,
               hB2_disj p4 p1 u3 z1 hp4 hp1 hp14.symm hu3 hz1, (h12 p1 hp1 u3 hu3L2).symm⟩,
              ⟨h34 r3 hr3L3 q hq, hr23.symm, (h23 u2 hu2L2 r3 hr3L3).symm, h3W.2.2.1, (h23 b2 hb2L2 r3 hr3L3).symm,
               (h13 p2 hp2 r3 hr3L3).symm, (h23 z2 hz2L2 r3 hr3L3).symm, h3W.1, (h23 z1 hz1L2 r3 hr3L3).symm, (h13 p1 hp1 r3 hr3L3).symm⟩,
              ⟨(h34 r2 hr2L3 q hq).symm, (h24 u2 hu2L2 q hq).symm, (h34 w3 hw3 q hq).symm, (h24 b2 hb2L2 q hq).symm,
               (h14 p2 hp2 q hq).symm, (h24 z2 hz2L2 q hq).symm, (h34 w hw q hq).symm, (h24 z1 hz1L2 q hq).symm, (h14 p1 hp1 q hq).symm⟩,
              ⟨(h23 u2 hu2L2 r2 hr2L3).symm, h2W.2.2.1, (h23 b2 hb2L2 r2 hr2L3).symm, (h13 p2 hp2 r2 hr2L3).symm,
               (h23 z2 hz2L2 r2 hr2L3).symm, h2W.1, (h23 z1 hz1L2 r2 hr2L3).symm, (h13 p1 hp1 r2 hr2L3).symm⟩,
              ⟨h23 u2 hu2L2 w3 hw3, hB2_disj p4 p2 u2 b2 hp4 hp2 hp24.symm hu2 hb2, (h12 p2 hp2 u2 hu2L2).symm,
               hB2_disj p4 p2 u2 z2 hp4 hp2 hp24.symm hu2 hz2, h23 u2 hu2L2 w hw,
               hB2_disj p4 p1 u2 z1 hp4 hp1 hp14.symm hu2 hz1, (h12 p1 hp1 u2 hu2L2).symm⟩,
              ⟨(h23 b2 hb2L2 w3 hw3).symm, (h13 p2 hp2 w3 hw3).symm, (h23 z2 hz2L2 w3 hw3).symm, hw3_ne,
               (h23 z1 hz1L2 w3 hw3).symm, (h13 p1 hp1 w3 hw3).symm⟩,
              ⟨(h12 p2 hp2 b2 hb2L2).symm, hz2b2.symm, h23 b2 hb2L2 w hw, hB2_disj p2 p1 b2 z1 hp2 hp1 hp12.symm hb2 hz1, (h12 p1 hp1 b2 hb2L2).symm⟩,
              ⟨h12 p2 hp2 z2 hz2L2, h13 p2 hp2 w hw, h12 p2 hp2 z1 hz1L2, hp12.symm⟩,
              ⟨h23 z2 hz2L2 w hw, hB2_disj p2 p1 z2 z1 hp2 hp1 hp12.symm hz2 hz1, (h12 p1 hp1 z2 hz2L2).symm⟩,
              ⟨(h23 z1 hz1L2 w hw).symm, (h13 p1 hp1 w hw).symm⟩,
              (h12 p1 hp1 z1 hz1L2).symm⟩
    refine c16_of_list no16 L rfl hnd ?_
    intro i; fin_cases i <;>
      first | exact hxp3 | exact hp3b3 | exact hw5b3.symm | exact hw5u3 | exact hu3r3 | exact h3q
            | exact h2q.symm | exact hu2r2.symm | exact hw3u2.symm | exact hw3b2 | exact hp2b2.symm
            | exact hp2z2 | exact hwz2.symm | exact hwz1 | exact hp1z1.symm | exact hxp1.symm
  -- Combine into two_e3_branch p4 = 0 ∧ t_branch p4 = 0
  have hB3_eq : B3 M x p4 = C3 M x u1 ∪ C3 M x u2 ∪ C3 M x u3 := by
    ext v; simp [B3, hB2_4]
  constructor
  · rw [two_e3_branch, sum_eq_zero]; intro r hr
    rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro r' hr'
    have hrr' : M.Adj r r' := (M.mem_neighborFinset _ _).mp (mem_inter.mp hr').1
    have hr'B := (mem_inter.mp hr').2
    rw [hB3_eq] at hr hr'B; simp only [mem_union] at hr hr'B
    rcases hr with (h1 | h1) | h1 <;> rcases hr'B with (h2 | h2) | h2
    · exact C3_no_internal_edge tri h1 h2 hrr'
    · exact hno_e12 r h1 r' h2 hrr'
    · exact hno_e13 r h1 r' h2 hrr'
    · exact hno_e12 r' h2 r h1 hrr'.symm
    · exact C3_no_internal_edge tri h1 h2 hrr'
    · exact hno_e23 r h1 r' h2 hrr'
    · exact hno_e13 r' h2 r h1 hrr'.symm
    · exact hno_e23 r' h2 r h1 hrr'.symm
    · exact C3_no_internal_edge tri h1 h2 hrr'
  · rw [t_branch, sum_eq_zero]; intro q hq
    exfalso
    have hqL4 := (mem_filter.mp hq).1
    have hd2 : 2 ≤ d3 M x q := (mem_filter.mp hq).2.1
    obtain ⟨r, hr, r', hr', hrr'⟩ := one_lt_card.mp (by dsimp [d3] at hd2; omega : 1 < (M.neighborFinset q ∩ L3 M x).card)
    have hrB := (mem_filter.mp hq).2.2 r hr
    have hr'B := (mem_filter.mp hq).2.2 r' hr'
    have hqr : M.Adj r q := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hr).1).symm
    have hqr' : M.Adj r' q := ((M.mem_neighborFinset _ _).mp (mem_inter.mp hr').1).symm
    rw [hB3_eq] at hrB hr'B; simp only [mem_union] at hrB hr'B
    rcases hrB with (h1 | h1) | h1 <;> rcases hr'B with (h2 | h2) | h2
    · exact hrr' (Qbranch_at_most_one_in_C3 no4 hqL4 hu1L2 h1 h2 hqr hqr')
    · exact hno_q12 q hqL4 r h1 r' h2 hqr hqr'
    · exact hno_q13 q hqL4 r h1 r' h2 hqr hqr'
    · exact hno_q12 q hqL4 r' h2 r h1 hqr' hqr
    · exact hrr' (Qbranch_at_most_one_in_C3 no4 hqL4 hu2L2 h1 h2 hqr hqr')
    · exact hno_q23 q hqL4 r h1 r' h2 hqr hqr'
    · exact hno_q13 q hqL4 r' h2 r h1 hqr' hqr
    · exact hno_q23 q hqL4 r' h2 r h1 hqr' hqr
    · exact hrr' (Qbranch_at_most_one_in_C3 no4 hqL4 hu3L2 h1 h2 hqr hqr')


-- ============================================================
-- Section 6b (Part 2): Case w ∈ L3(x), d2(w) = 3 (|B4(x)| ≥ 101 > 100)
-- ============================================================

private lemma Mbranch_two_le_gA {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3) :
    Mbranch 2 a b ≤ (if a + b = 0 then 0 else if a + b = 1 then 3 else if a + b ≤ 3 then 4 else a + b + 1) := by
  interval_cases a <;> interval_cases b <;> decide

private lemma Mbranch_pos_le_gU {a b c : ℕ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) :
    Mbranch a b c ≤ (if a + b + c ≤ 5 then 4 else if a + b + c ≤ 8 then a + b + c - 1 else 7) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private lemma d3_arith_non_row4 {e2 se s1 s2 s3 s4 : ℕ}
    (he2 : e2 ≤ 2) (hK : e2 + se ≤ 6) (he2_2 : e2 = 2 → se ≤ 2)
    (hnot4 : ¬ (e2 = 1 ∧ se = 5))
    (hs1 : s1 ≤ 6) (hs2 : s2 ≤ 6) (hs3 : s3 ≤ 6)
    (hsumA : s1 + s2 + s3 + e2 + se = 18)
    (hsumU : s4 + e2 + se = 9) :
    8 * e2 + 5 * se +
    (if s1 = 0 then 0 else if s1 = 1 then 3 else if s1 ≤ 3 then 4 else s1 + 1) +
    (if s2 = 0 then 0 else if s2 = 1 then 3 else if s2 ≤ 3 then 4 else s2 + 1) +
    (if s3 = 0 then 0 else if s3 = 1 then 3 else if s3 ≤ 3 then 4 else s3 + 1) +
    (if s4 ≤ 5 then 4 else if s4 ≤ 8 then s4 - 1 else 7) ≤ 50 := by
  split_ifs <;> omega

private lemma d3_arith_row4 {s1 s2 s3 : ℕ}
    (hs1 : s1 ≤ 6) (hs2 : s2 ≤ 6) (hs3 : s3 ≤ 6)
    (hsumA : s1 + s2 + s3 = 12) :
    8 * 1 + 5 * 5 +
    (if s1 = 0 then 0 else if s1 = 1 then 3 else if s1 ≤ 3 then 4 else s1 + 1) +
    (if s2 = 0 then 0 else if s2 = 1 then 3 else if s2 ≤ 3 then 4 else s2 + 1) +
    (if s3 = 0 then 0 else if s3 = 1 then 3 else if s3 ≤ 3 then 4 else s3 + 1) ≤ 50 := by
  split_ifs <;> omega

private lemma d3_no_z_e2
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    {x w qi zi qj zj qk zk p4 y : V}
    (hqi : qi ∈ L1 M x) (hqj : qj ∈ L1 M x) (hqk : qk ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (hqij : qi ≠ qj) (hqik : qi ≠ qk) (hqjk : qj ≠ qk)
    (hqi4 : qi ≠ p4) (hqj4 : qj ≠ p4) (hqk4 : qk ≠ p4)
    (hzi : zi ∈ B2 M x qi) (hzj : zj ∈ B2 M x qj) (hzk : zk ∈ B2 M x qk)
    (hw : w ∈ L3 M x) (hwzi : M.Adj w zi) (hwzj : M.Adj w zj) (hwzk : M.Adj w zk)
    (hyL2 : y ∈ L2 M x) : ¬ M.Adj zi y := by
  intro hziy
  have h02 : ∀ v ∈ L2 M x, x ≠ v := fun v hv e => x_not_mem_L2 (e ▸ hv)
  have h12 : ∀ p ∈ L1 M x, ∀ v ∈ L2 M x, p ≠ v := fun p hp v hv e =>
    Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hv)
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have h23 : ∀ v ∈ L2 M x, ∀ u ∈ L3 M x, v ≠ u := fun v hv u hu e =>
    (mem_L3_iff.mp hu).2.2 (e ▸ hv)
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have hB2_ne : ∀ {q1 q2 y1 y2 : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      y1 ∈ B2 M x q1 → y2 ∈ B2 M x q2 → y1 ≠ y2 := fun hq1 hq2 hne hy1 hy2 e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) hy1 (e ▸ hy2)
  have hziL2 : zi ∈ L2 M x := mem_biUnion.mpr ⟨qi, hqi, hzi⟩
  have hzjL2 : zj ∈ L2 M x := mem_biUnion.mpr ⟨qj, hqj, hzj⟩
  have hqa_case : ∀ {qa za qb zb : V}, qa ∈ L1 M x → qb ∈ L1 M x →
      qi ≠ qa → qi ≠ qb → qa ≠ qb → za ∈ B2 M x qa → zb ∈ B2 M x qb →
      M.Adj w za → M.Adj w zb → y ∈ B2 M x qa → False := by
    intro qa za qb zb hqa hqb hqia hqib hqab hza hzb hwza hwzb hya
    by_cases hyz : y = za
    · rw [hyz] at hziy; exact tri w zi za hwzi hziy hwza.symm
    · exact c7_of_7 tri no7 (mem_L1.mp hqb) (hB2_adj hzb) hwzb.symm hwzi hziy
        (hB2_adj hya).symm (mem_L1.mp hqa).symm
        (h02 zb (mem_biUnion.mpr ⟨qb, hqb, hzb⟩)) (h13 qb hqb w hw)
        (hB2_ne hqb hqi hqib.symm hzb hzi) (h23 y hyL2 w hw).symm
        (h12 qa hqa zi hziL2).symm (h02 y hyL2).symm hqab
  obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp hyL2
  have hq_mem : q = qi ∨ q = qj ∨ q = qk ∨ q = p4 := by
    have hset : ({qi, qj, qk, p4} : Finset V) = L1 M x :=
      eq_of_subset_of_card_le
        (fun r hr => by simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl <;> assumption)
        (by rw [card_L1 reg x]; simp [hqij, hqik, hqjk, hqi4, hqj4, hqk4])
    rw [← hset] at hq; simpa using hq
  rcases hq_mem with hq | hq | hq | hq
  · rw [hq] at hyq; exact tri qi zi y (hB2_adj hzi) hziy (hB2_adj hyq).symm
  · rw [hq] at hyq; exact hqa_case hqj hqk hqij hqik hqjk hzj hzk hwzj hwzk hyq
  · rw [hq] at hyq; exact hqa_case hqk hqj hqik hqij hqjk.symm hzk hzj hwzk hwzj hyq
  · rw [hq] at hyq
    exact c7_of_7 tri no7 (mem_L1.mp hqj) (hB2_adj hzj) hwzj.symm hwzi hziy
      (hB2_adj hyq).symm (mem_L1.mp hp4).symm
      (h02 zj hzjL2) (h13 qj hqj w hw) (hB2_ne hqj hqi hqij.symm hzj hzi)
      (h23 y hyL2 w hw).symm (h12 p4 hp4 zi hziL2).symm (h02 y hyL2).symm hqj4.symm

private lemma d3_no_AA_e2
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    {x w qi zi qj zj y1 y2 : V}
    (hqi : qi ∈ L1 M x) (hqj : qj ∈ L1 M x) (hqij : qi ≠ qj)
    (hzi : zi ∈ B2 M x qi) (hzj : zj ∈ B2 M x qj)
    (hw : w ∈ L3 M x) (hwzi : M.Adj w zi) (hwzj : M.Adj w zj)
    (hy1 : y1 ∈ (B2 M x qi).erase zi) (hy2 : y2 ∈ (B2 M x qj).erase zj) : ¬ M.Adj y1 y2 := by
  intro hy12
  have hy1B := mem_of_mem_erase hy1; have hy2B := mem_of_mem_erase hy2
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have h12 : ∀ p ∈ L1 M x, ∀ v ∈ L2 M x, p ≠ v := fun p hp v hv e =>
    Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hv)
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have hB2_ne : ∀ {q1 q2 a b : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      a ∈ B2 M x q1 → b ∈ B2 M x q2 → a ≠ b := fun hq1 hq2 hne ha hb e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) ha (e ▸ hb)
  exact c7_of_7 tri no7 (hB2_adj hzi) hwzi.symm hwzj (hB2_adj hzj).symm
    (hB2_adj hy2B) hy12.symm (hB2_adj hy1B).symm
    (h13 qi hqi w hw) (hB2_ne hqi hqj hqij hzi hzj) (h13 qj hqj w hw).symm
    (Ne.symm (mem_erase.mp hy2).1) (h12 qj hqj y1 (mem_biUnion.mpr ⟨qi, hqi, hy1B⟩))
    (h12 qi hqi y2 (mem_biUnion.mpr ⟨qj, hqj, hy2B⟩)).symm (mem_erase.mp hy1).1

private lemma d3_no_z_w
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w qi zi qj zj qk zk p4 w' y : V}
    (hqi : qi ∈ L1 M x) (hqj : qj ∈ L1 M x) (hqk : qk ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (hqij : qi ≠ qj) (hqik : qi ≠ qk) (hqjk : qj ≠ qk)
    (hqi4 : qi ≠ p4) (hqj4 : qj ≠ p4) (hqk4 : qk ≠ p4)
    (hzi : zi ∈ B2 M x qi) (hzj : zj ∈ B2 M x qj) (hzk : zk ∈ B2 M x qk)
    (hw : w ∈ L3 M x) (hwzi : M.Adj w zi) (hwzj : M.Adj w zj) (hwzk : M.Adj w zk)
    (hw' : w' ∈ L3 M x) (hw'ne : w' ≠ w) (hw'zi : M.Adj w' zi)
    (hyL2 : y ∈ L2 M x) (hyne : y ≠ zi) : ¬ M.Adj w' y := by
  intro hw'y
  have h02 : ∀ v ∈ L2 M x, x ≠ v := fun v hv e => x_not_mem_L2 (e ▸ hv)
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have hB2_ne : ∀ {q1 q2 y1 y2 : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      y1 ∈ B2 M x q1 → y2 ∈ B2 M x q2 → y1 ≠ y2 := fun hq1 hq2 hne hy1 hy2 e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) hy1 (e ▸ hy2)
  have hzjL2 : zj ∈ L2 M x := mem_biUnion.mpr ⟨qj, hqj, hzj⟩
  have hqa_case : ∀ {qa za qb zb : V}, qa ∈ L1 M x → qb ∈ L1 M x →
      qi ≠ qa → qi ≠ qb → qa ≠ qb → za ∈ B2 M x qa → zb ∈ B2 M x qb →
      M.Adj w za → M.Adj w zb → y ∈ B2 M x qa → False := by
    intro qa za qb zb hqa hqb hqia hqib hqab hza hzb hwza hwzb hya
    by_cases hyz : y = za
    · rw [hyz] at hw'y
      exact no4 (shortSquare hwzi hw'zi.symm hw'y hwza.symm hw'ne.symm (hB2_ne hqi hqa hqia hzi hza))
    · exact c8_of_8 tri no4 no8 (mem_L1.mp hqb) (hB2_adj hzb) hwzb.symm hwzi hw'zi.symm hw'y
        (hB2_adj hya).symm (mem_L1.mp hqa).symm
        (h02 zb (mem_biUnion.mpr ⟨qb, hqb, hzb⟩)) (h13 qb hqb w hw)
        (hB2_ne hqb hqi hqib.symm hzb hzi) hw'ne.symm hyne.symm
        (h13 qa hqa w' hw').symm (h02 y hyL2).symm hqab
  obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp hyL2
  have hq_mem : q = qi ∨ q = qj ∨ q = qk ∨ q = p4 := by
    have hset : ({qi, qj, qk, p4} : Finset V) = L1 M x :=
      eq_of_subset_of_card_le
        (fun r hr => by simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl <;> assumption)
        (by rw [card_L1 reg x]; simp [hqij, hqik, hqjk, hqi4, hqj4, hqk4])
    rw [← hset] at hq; simpa using hq
  rcases hq_mem with hq | hq | hq | hq
  · rw [hq] at hyq
    exact no4 (shortSquare (hB2_adj hzi) hw'zi.symm hw'y (hB2_adj hyq).symm (h13 qi hqi w' hw') hyne.symm)
  · rw [hq] at hyq; exact hqa_case hqj hqk hqij hqik hqjk hzj hzk hwzj hwzk hyq
  · rw [hq] at hyq; exact hqa_case hqk hqj hqik hqij hqjk.symm hzk hzj hwzk hwzj hyq
  · rw [hq] at hyq
    exact c8_of_8 tri no4 no8 (mem_L1.mp hqj) (hB2_adj hzj) hwzj.symm hwzi hw'zi.symm hw'y
      (hB2_adj hyq).symm (mem_L1.mp hp4).symm
      (h02 zj hzjL2) (h13 qj hqj w hw) (hB2_ne hqj hqi hqij.symm hzj hzi)
      hw'ne.symm hyne.symm (h13 p4 hp4 w' hw').symm (h02 y hyL2).symm hqj4.symm

private lemma d3_no_AA_w
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w qi zi qj zj y1 y2 w' : V}
    (hqi : qi ∈ L1 M x) (hqj : qj ∈ L1 M x) (hqij : qi ≠ qj)
    (hzi : zi ∈ B2 M x qi) (hzj : zj ∈ B2 M x qj)
    (hw : w ∈ L3 M x) (hwzi : M.Adj w zi) (hwzj : M.Adj w zj)
    (hw' : w' ∈ L3 M x) (hy1 : y1 ∈ (B2 M x qi).erase zi) (hy2 : y2 ∈ (B2 M x qj).erase zj)
    (h1 : M.Adj w' y1) : ¬ M.Adj w' y2 := by
  intro h2
  have hy1B := mem_of_mem_erase hy1; have hy2B := mem_of_mem_erase hy2
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have hB2_ne : ∀ {q1 q2 a b : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      a ∈ B2 M x q1 → b ∈ B2 M x q2 → a ≠ b := fun hq1 hq2 hne ha hb e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) ha (e ▸ hb)
  exact c8_of_8 tri no4 no8 (hB2_adj hzi) hwzi.symm hwzj (hB2_adj hzj).symm
    (hB2_adj hy2B) h2.symm h1 (hB2_adj hy1B).symm
    (h13 qi hqi w hw) (hB2_ne hqi hqj hqij hzi hzj) (h13 qj hqj w hw).symm
    (Ne.symm (mem_erase.mp hy2).1) (h13 qj hqj w' hw') (hB2_ne hqj hqi hqij.symm hy2B hy1B)
    (h13 qi hqi w' hw').symm (mem_erase.mp hy1).1

private lemma d3_R1
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w qi zi qj zj p4 u u' y y' : V}
    (hqi : qi ∈ L1 M x) (hqj : qj ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (hqij : qi ≠ qj)
    (hzi : zi ∈ B2 M x qi) (hzj : zj ∈ B2 M x qj)
    (hw : w ∈ L3 M x) (hwzi : M.Adj w zi) (hwzj : M.Adj w zj)
    (hu : u ∈ B2 M x p4) (hu' : u' ∈ B2 M x p4)
    (hy : y ∈ (B2 M x qi).erase zi) (hy' : y' ∈ (B2 M x qj).erase zj)
    (huy : M.Adj u y) : ¬ M.Adj u' y' := by
  intro hu'y'
  have hyB := mem_of_mem_erase hy; have hy'B := mem_of_mem_erase hy'
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have h02 : ∀ v ∈ L2 M x, x ≠ v := fun v hv e => x_not_mem_L2 (e ▸ hv)
  have h12 : ∀ p ∈ L1 M x, ∀ v ∈ L2 M x, p ≠ v := fun p hp v hv e =>
    Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hv)
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have hB2_ne : ∀ {q1 q2 a b : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      a ∈ B2 M x q1 → b ∈ B2 M x q2 → a ≠ b := fun hq1 hq2 hne ha hb e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) ha (e ▸ hb)
  by_cases huu' : u = u'
  · rw [huu'] at huy
    exact c8_of_8 tri no4 no8 (hB2_adj hzi) hwzi.symm hwzj (hB2_adj hzj).symm
      (hB2_adj hy'B) hu'y'.symm huy (hB2_adj hyB).symm
      (h13 qi hqi w hw) (hB2_ne hqi hqj hqij hzi hzj) (h13 qj hqj w hw).symm
      (Ne.symm (mem_erase.mp hy').1) (h12 qj hqj u' (mem_biUnion.mpr ⟨p4, hp4, hu'⟩))
      (hB2_ne hqj hqi hqij.symm hy'B hyB)
      (h12 qi hqi u' (mem_biUnion.mpr ⟨p4, hp4, hu'⟩)).symm (mem_erase.mp hy).1
  · exact c8_of_8 tri no4 no8 (mem_L1.mp hqi) (hB2_adj hyB) huy.symm (hB2_adj hu).symm
      (hB2_adj hu') hu'y' (hB2_adj hy'B).symm (mem_L1.mp hqj).symm
      (h02 y (mem_biUnion.mpr ⟨qi, hqi, hyB⟩)) (h12 qi hqi u (mem_biUnion.mpr ⟨p4, hp4, hu⟩))
      (h12 p4 hp4 y (mem_biUnion.mpr ⟨qi, hqi, hyB⟩)).symm huu'
      (h12 p4 hp4 y' (mem_biUnion.mpr ⟨qj, hqj, hy'B⟩))
      (h12 qj hqj u' (mem_biUnion.mpr ⟨p4, hp4, hu'⟩)).symm
      (h02 y' (mem_biUnion.mpr ⟨qj, hqj, hy'B⟩)).symm hqij.symm

private lemma d3_R3_ew
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    {x qi qj p4 u y y' w' : V}
    (hqi : qi ∈ L1 M x) (hqj : qj ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (hqij : qi ≠ qj) (hqj4 : qj ≠ p4)
    (hu : u ∈ B2 M x p4) (hy : y ∈ B2 M x qi) (hy' : y' ∈ B2 M x qj)
    (hw' : w' ∈ L3 M x) (huy : M.Adj u y) (huw' : M.Adj u w') : ¬ M.Adj w' y' := by
  intro hw'y'
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have h02 : ∀ v ∈ L2 M x, x ≠ v := fun v hv e => x_not_mem_L2 (e ▸ hv)
  have h12 : ∀ p ∈ L1 M x, ∀ v ∈ L2 M x, p ≠ v := fun p hp v hv e =>
    Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hv)
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have h23 : ∀ v ∈ L2 M x, ∀ u ∈ L3 M x, v ≠ u := fun v hv u hu e =>
    (mem_L3_iff.mp hu).2.2 (e ▸ hv)
  have hB2_ne : ∀ {q1 q2 a b : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      a ∈ B2 M x q1 → b ∈ B2 M x q2 → a ≠ b := fun hq1 hq2 hne ha hb e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) ha (e ▸ hb)
  exact c7_of_7 tri no7 (mem_L1.mp hqi) (hB2_adj hy) huy.symm huw' hw'y'
    (hB2_adj hy').symm (mem_L1.mp hqj).symm
    (h02 y (mem_biUnion.mpr ⟨qi, hqi, hy⟩)) (h12 qi hqi u (mem_biUnion.mpr ⟨p4, hp4, hu⟩))
    (h23 y (mem_biUnion.mpr ⟨qi, hqi, hy⟩) w' hw')
    (hB2_ne hp4 hqj hqj4.symm hu hy') (h13 qj hqj w' hw').symm
    (h02 y' (mem_biUnion.mpr ⟨qj, hqj, hy'⟩)).symm hqij.symm

private lemma d3_R3_ww
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x qi qj p4 u y y' w1 w2 : V}
    (hqi : qi ∈ L1 M x) (hqj : qj ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (hqij : qi ≠ qj) (hqi4 : qi ≠ p4) (hqj4 : qj ≠ p4)
    (hu : u ∈ B2 M x p4) (hy : y ∈ B2 M x qi) (hy' : y' ∈ B2 M x qj)
    (hw1 : w1 ∈ L3 M x) (hw2 : w2 ∈ L3 M x) (hw12 : w1 ≠ w2)
    (huw1 : M.Adj u w1) (hw1y : M.Adj w1 y) (huw2 : M.Adj u w2) : ¬ M.Adj w2 y' := by
  intro hw2y'
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have h02 : ∀ v ∈ L2 M x, x ≠ v := fun v hv e => x_not_mem_L2 (e ▸ hv)
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have hB2_ne : ∀ {q1 q2 a b : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      a ∈ B2 M x q1 → b ∈ B2 M x q2 → a ≠ b := fun hq1 hq2 hne ha hb e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) ha (e ▸ hb)
  exact c8_of_8 tri no4 no8 (mem_L1.mp hqi) (hB2_adj hy) hw1y.symm huw1.symm huw2 hw2y'
    (hB2_adj hy').symm (mem_L1.mp hqj).symm
    (h02 y (mem_biUnion.mpr ⟨qi, hqi, hy⟩)) (h13 qi hqi w1 hw1)
    (hB2_ne hqi hp4 hqi4 hy hu) hw12 (hB2_ne hp4 hqj hqj4.symm hu hy')
    (h13 qj hqj w2 hw2).symm (h02 y' (mem_biUnion.mpr ⟨qj, hqj, hy'⟩)).symm hqij.symm

private lemma d3_R4
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    {x q p4 u1' u2' y1 y2 w' : V}
    (hq : q ∈ L1 M x) (hp4 : p4 ∈ L1 M x) (hq4 : q ≠ p4)
    (hu1' : u1' ∈ B2 M x p4) (hu2' : u2' ∈ B2 M x p4) (hu12' : u1' ≠ u2')
    (hy1 : y1 ∈ B2 M x q) (hy2 : y2 ∈ B2 M x q) (hy12 : y1 ≠ y2)
    (hw' : w' ∈ L3 M x) (h1 : M.Adj u1' y1) (h2 : M.Adj u2' w') : ¬ M.Adj w' y2 := by
  intro h3
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have h12 : ∀ p ∈ L1 M x, ∀ v ∈ L2 M x, p ≠ v := fun p hp v hv e =>
    Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hv)
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have hB2_ne : ∀ {q1 q2 a b : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      a ∈ B2 M x q1 → b ∈ B2 M x q2 → a ≠ b := fun hq1 hq2 hne ha hb e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) ha (e ▸ hb)
  exact c7_of_7 tri no7 (hB2_adj hy2) h3.symm h2.symm (hB2_adj hu2').symm (hB2_adj hu1') h1 (hB2_adj hy1).symm
    (h13 q hq w' hw') (hB2_ne hq hp4 hq4 hy2 hu2') (h13 p4 hp4 w' hw').symm hu12'.symm
    (h12 p4 hp4 y1 (mem_biUnion.mpr ⟨q, hq, hy1⟩))
    (h12 q hq u1' (mem_biUnion.mpr ⟨p4, hp4, hu1'⟩)).symm hy12

private lemma d3_R5
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x q p4 u1' u2' y1 y2 w' : V}
    (hq : q ∈ L1 M x) (hp4 : p4 ∈ L1 M x) (hq4 : q ≠ p4)
    (hu1' : u1' ∈ B2 M x p4) (hu2' : u2' ∈ B2 M x p4)
    (hy1 : y1 ∈ B2 M x q) (hy2 : y2 ∈ B2 M x q)
    (hw' : w' ∈ L3 M x) (h1 : M.Adj u1' y1) (h2 : M.Adj u2' y2) (h3 : M.Adj u1' w') : ¬ M.Adj w' y2 := by
  intro h4
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have h02 : ∀ v ∈ L2 M x, x ≠ v := fun v hv e => x_not_mem_L2 (e ▸ hv)
  have h12 : ∀ p ∈ L1 M x, ∀ v ∈ L2 M x, p ≠ v := fun p hp v hv e =>
    Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hv)
  have h23 : ∀ v ∈ L2 M x, ∀ u ∈ L3 M x, v ≠ u := fun v hv u hu e =>
    (mem_L3_iff.mp hu).2.2 (e ▸ hv)
  have hB2_ne : ∀ {q1 q2 a b : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      a ∈ B2 M x q1 → b ∈ B2 M x q2 → a ≠ b := fun hq1 hq2 hne ha hb e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) ha (e ▸ hb)
  exact c8_of_8 tri no4 no8 (mem_L1.mp hq) (hB2_adj hy1) h1.symm h3 h4 h2.symm
    (hB2_adj hu2').symm (mem_L1.mp hp4).symm
    (h02 y1 (mem_biUnion.mpr ⟨q, hq, hy1⟩)) (h12 q hq u1' (mem_biUnion.mpr ⟨p4, hp4, hu1'⟩))
    (h23 y1 (mem_biUnion.mpr ⟨q, hq, hy1⟩) w' hw') (hB2_ne hp4 hq hq4.symm hu1' hy2)
    (h23 u2' (mem_biUnion.mpr ⟨p4, hp4, hu2'⟩) w' hw').symm
    (h12 p4 hp4 y2 (mem_biUnion.mpr ⟨q, hq, hy2⟩)).symm
    (h02 u2' (mem_biUnion.mpr ⟨p4, hp4, hu2'⟩)).symm hq4.symm

private lemma d3_R6
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x q p4 u1' u2' y1 y2 w1 w2 : V}
    (hq : q ∈ L1 M x) (hp4 : p4 ∈ L1 M x) (hq4 : q ≠ p4)
    (hu1' : u1' ∈ B2 M x p4) (hu2' : u2' ∈ B2 M x p4) (hu12' : u1' ≠ u2')
    (hy1 : y1 ∈ B2 M x q) (hy2 : y2 ∈ B2 M x q) (hy12 : y1 ≠ y2)
    (hw1 : w1 ∈ L3 M x) (hw2 : w2 ∈ L3 M x)
    (h1 : M.Adj u1' w1) (h2 : M.Adj w1 y1) (h3 : M.Adj u2' w2) : ¬ M.Adj w2 y2 := by
  intro h4
  have hB2_adj : ∀ {p v : V}, v ∈ B2 M x p → M.Adj p v := fun hv =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hv).2
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have hB2_ne : ∀ {q1 q2 a b : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      a ∈ B2 M x q1 → b ∈ B2 M x q2 → a ≠ b := fun hq1 hq2 hne ha hb e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) ha (e ▸ hb)
  exact c8_of_8 tri no4 no8 (hB2_adj hy2) h4.symm h3.symm (hB2_adj hu2').symm (hB2_adj hu1') h1 h2 (hB2_adj hy1).symm
    (h13 q hq w2 hw2) (hB2_ne hq hp4 hq4 hy2 hu2') (h13 p4 hp4 w2 hw2).symm hu12'.symm
    (h13 p4 hp4 w1 hw1) (hB2_ne hp4 hq hq4.symm hu1' hy1) (h13 q hq w1 hw1).symm hy12

private lemma no_theta333_w_in_L3_d3
    (hcard : Fintype.card V ≤ 100)
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no7 : ¬ cycleGraph 7 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp14 : p1 ≠ p4)
    (hp23 : p2 ≠ p3) (hp24 : p2 ≠ p4) (hp34 : p3 ≠ p4)
    (hxp1 : M.Adj x p1) (hxp2 : M.Adj x p2) (hxp3 : M.Adj x p3) (hxp4 : M.Adj x p4)
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hw : w ∈ L3 M x)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hno4w : ∀ u ∈ B2 M x p4, ¬ M.Adj w u) : False := by
  have hp1 : p1 ∈ L1 M x := mem_L1.mpr hxp1
  have hp2 : p2 ∈ L1 M x := mem_L1.mpr hxp2
  have hp3 : p3 ∈ L1 M x := mem_L1.mpr hxp3
  have hp4 : p4 ∈ L1 M x := mem_L1.mpr hxp4
  have hL1 : L1 M x = {p1, p2, p3, p4} := by
    have hsub : ({p1, p2, p3, p4} : Finset V) ⊆ L1 M x := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({p1, p2, p3, p4} : Finset V).card = 4 := by simp [hp12, hp13, hp14, hp23, hp24, hp34]
    exact (eq_of_subset_of_card_le hsub (by rw [card_L1 reg x, h4])).symm
  have hB2_erase2 : ∀ {p z : V}, p ∈ L1 M x → z ∈ B2 M x p →
      ∃ a b : V, a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ (B2 M x p).erase z = {a, b} ∧ B2 M x p = {z, a, b} := by
    intro p z hp hz
    have hc : ((B2 M x p).erase z).card = 2 := by rw [card_erase_of_mem hz, card_B2 reg hp]
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hc
    have hza : z ≠ a := by
      intro h; subst h; exact (mem_erase.mp (heq.symm ▸ (by simp : z ∈ ({z, b} : Finset V)))).1 rfl
    have hzb : z ≠ b := by
      intro h; subst h; exact (mem_erase.mp (heq.symm ▸ (by simp : z ∈ ({a, z} : Finset V)))).1 rfl
    refine ⟨a, b, hab, hza, hzb, heq, ?_⟩
    rw [← insert_erase hz, heq]
  obtain ⟨a1, b1, ha1b1, hz1a1, hz1b1, hA1_eq, hB2_1⟩ := hB2_erase2 hp1 hz1
  obtain ⟨a2, b2, ha2b2, hz2a2, hz2b2, hA2_eq, hB2_2⟩ := hB2_erase2 hp2 hz2
  obtain ⟨a3, b3, ha3b3, hz3a3, hz3b3, hA3_eq, hB2_3⟩ := hB2_erase2 hp3 hz3
  obtain ⟨u1, u2, u3, hu12, hu13, hu23, hB2_4⟩ := card_three_eq (card_B2 reg hp4)
  have h12 : ∀ p ∈ L1 M x, ∀ y ∈ L2 M x, p ≠ y := fun p hp y hy e =>
    Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hp (e ▸ hy)
  have h13 : ∀ p ∈ L1 M x, ∀ v ∈ L3 M x, p ≠ v := fun p hp v hv e =>
    (mem_L3_iff.mp hv).2.1 (e ▸ hp)
  have hB2_L2 : ∀ {p y : V}, p ∈ L1 M x → y ∈ B2 M x p → y ∈ L2 M x := fun {p _} hp hy =>
    mem_biUnion.mpr ⟨p, hp, hy⟩
  have hB2_adj : ∀ {p y : V}, y ∈ B2 M x p → M.Adj p y := fun hy =>
    (M.mem_neighborFinset _ _).mp (mem_erase.mp hy).2
  have hB2_ne : ∀ {q1 q2 y1 y2 : V}, q1 ∈ L1 M x → q2 ∈ L1 M x → q1 ≠ q2 →
      y1 ∈ B2 M x q1 → y2 ∈ B2 M x q2 → y1 ≠ y2 := fun hq1 hq2 hne hy1 hy2 e =>
    Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq1 hq2 hne) hy1 (e ▸ hy2)
  have hL2_cases : ∀ {y : V}, y ∈ L2 M x →
      y ∈ B2 M x p1 ∨ y ∈ B2 M x p2 ∨ y ∈ B2 M x p3 ∨ y ∈ B2 M x p4 := by
    intro y hy
    obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp hy
    rw [hL1] at hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact Or.inl hyp
    · exact Or.inr (Or.inl hyp)
    · exact Or.inr (Or.inr (Or.inl hyp))
    · exact Or.inr (Or.inr (Or.inr hyp))
  set U := B2 M x p4
  set A1 := (B2 M x p1).erase z1
  set A2 := (B2 M x p2).erase z2
  set A3 := (B2 M x p3).erase z3
  set A := A1 ∪ A2 ∪ A3
  set Z : Finset V := {z1, z2, z3}
  have hz1L2 : z1 ∈ L2 M x := hB2_L2 hp1 hz1
  have hz2L2 : z2 ∈ L2 M x := hB2_L2 hp2 hz2
  have hz3L2 : z3 ∈ L2 M x := hB2_L2 hp3 hz3
  have hz12 : z1 ≠ z2 := hB2_ne hp1 hp2 hp12 hz1 hz2
  have hz13 : z1 ≠ z3 := hB2_ne hp1 hp3 hp13 hz1 hz3
  have hz23 : z2 ≠ z3 := hB2_ne hp2 hp3 hp23 hz2 hz3
  have hA_sub_L2 : A ⊆ L2 M x := by
    intro y hy; simp only [A, mem_union] at hy
    rcases hy with (h | h) | h
    · exact hB2_L2 hp1 (mem_of_mem_erase h)
    · exact hB2_L2 hp2 (mem_of_mem_erase h)
    · exact hB2_L2 hp3 (mem_of_mem_erase h)
  have hU_sub_L2 : U ⊆ L2 M x := fun y hy => hB2_L2 hp4 hy
  -- Step 1: d2 M x w = 3
  have h_w_nbrs : M.neighborFinset w ∩ L2 M x = Z := by
    ext y; simp only [mem_inter, mem_neighborFinset, Z, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hwy, hyL2⟩
      have huniq : ∀ {p z : V}, p ∈ L1 M x → z ∈ B2 M x p → M.Adj w z → y ∈ B2 M x p → y = z := by
        intro p z hp hz hwz hyp; by_contra hne
        exact no4 (shortSquare (hB2_adj hz) hwz.symm hwy (hB2_adj hyp).symm (h13 p hp w hw) (Ne.symm hne))
      rcases hL2_cases hyL2 with h | h | h | h
      · exact Or.inl (huniq hp1 hz1 hwz1 h)
      · exact Or.inr (Or.inl (huniq hp2 hz2 hwz2 h))
      · exact Or.inr (Or.inr (huniq hp3 hz3 hwz3 h))
      · exact absurd hwy (hno4w y h)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hwz1, hz1L2⟩
      · exact ⟨hwz2, hz2L2⟩
      · exact ⟨hwz3, hz3L2⟩
  have hd2_w : d2 M x w = 3 := by rw [d2, h_w_nbrs]; simp [Z, hz12, hz13, hz23]
  -- Step 2: Forbidden E(L2) and W edges
  have hno_z_e2 : ∀ z ∈ Z, ∀ y ∈ L2 M x, ¬ M.Adj z y := by
    intro z hz y hyL2
    simp only [Z, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact d3_no_z_e2 reg tri no4 no7 hp1 hp2 hp3 hp4 hp12 hp13 hp23 hp14 hp24 hp34 hz1 hz2 hz3 hw hwz1 hwz2 hwz3 hyL2
    · exact d3_no_z_e2 reg tri no4 no7 hp2 hp1 hp3 hp4 hp12.symm hp23 hp13 hp24 hp14 hp34 hz2 hz1 hz3 hw hwz2 hwz1 hwz3 hyL2
    · exact d3_no_z_e2 reg tri no4 no7 hp3 hp1 hp2 hp4 hp13.symm hp23.symm hp12 hp34 hp14 hp24 hz3 hz1 hz2 hw hwz3 hwz1 hwz2 hyL2
  have hno_A_A_e2 : ∀ y1 ∈ A, ∀ y2 ∈ A, ¬ M.Adj y1 y2 := by
    intro y1 hy1 y2 hy2 h12'
    simp only [A, mem_union] at hy1 hy2
    rcases hy1 with (h1 | h1) | h1 <;> rcases hy2 with (h2 | h2) | h2
    · exact tri p1 y1 y2 (hB2_adj (mem_of_mem_erase h1)) h12' (hB2_adj (mem_of_mem_erase h2)).symm
    · exact d3_no_AA_e2 tri no4 no7 hp1 hp2 hp12 hz1 hz2 hw hwz1 hwz2 h1 h2 h12'
    · exact d3_no_AA_e2 tri no4 no7 hp1 hp3 hp13 hz1 hz3 hw hwz1 hwz3 h1 h2 h12'
    · exact d3_no_AA_e2 tri no4 no7 hp2 hp1 hp12.symm hz2 hz1 hw hwz2 hwz1 h1 h2 h12'
    · exact tri p2 y1 y2 (hB2_adj (mem_of_mem_erase h1)) h12' (hB2_adj (mem_of_mem_erase h2)).symm
    · exact d3_no_AA_e2 tri no4 no7 hp2 hp3 hp23 hz2 hz3 hw hwz2 hwz3 h1 h2 h12'
    · exact d3_no_AA_e2 tri no4 no7 hp3 hp1 hp13.symm hz3 hz1 hw hwz3 hwz1 h1 h2 h12'
    · exact d3_no_AA_e2 tri no4 no7 hp3 hp2 hp23.symm hz3 hz2 hw hwz3 hwz2 h1 h2 h12'
    · exact tri p3 y1 y2 (hB2_adj (mem_of_mem_erase h1)) h12' (hB2_adj (mem_of_mem_erase h2)).symm
  have hno_U_U_e2 : ∀ y1 ∈ U, ∀ y2 ∈ U, ¬ M.Adj y1 y2 := fun y1 hy1 y2 hy2 h =>
    tri p4 y1 y2 (hB2_adj hy1) h (hB2_adj hy2).symm
  have hno_z_w : ∀ z ∈ Z, ∀ w' ∈ L3 M x, w' ≠ w → M.Adj w' z → d2 M x w' = 1 := by
    intro z hz w' hw' hw'ne hw'z
    have hzL2 : z ∈ L2 M x := by
      simp only [Z, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have heq : M.neighborFinset w' ∩ L2 M x = {z} := by
      ext y; simp only [mem_inter, mem_neighborFinset, mem_singleton]
      constructor
      · rintro ⟨hw'y, hyL2⟩; by_contra hne
        simp only [Z, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact d3_no_z_w reg tri no4 no8 hp1 hp2 hp3 hp4 hp12 hp13 hp23 hp14 hp24 hp34 hz1 hz2 hz3 hw hwz1 hwz2 hwz3 hw' hw'ne hw'z hyL2 hne hw'y
        · exact d3_no_z_w reg tri no4 no8 hp2 hp1 hp3 hp4 hp12.symm hp23 hp13 hp24 hp14 hp34 hz2 hz1 hz3 hw hwz2 hwz1 hwz3 hw' hw'ne hw'z hyL2 hne hw'y
        · exact d3_no_z_w reg tri no4 no8 hp3 hp1 hp2 hp4 hp13.symm hp23.symm hp12 hp34 hp14 hp24 hz3 hz1 hz2 hw hwz3 hwz1 hwz2 hw' hw'ne hw'z hyL2 hne hw'y
      · rintro rfl; exact ⟨hw'z, hzL2⟩
    rw [d2, heq, card_singleton]
  have hno_same_B2_w : ∀ {q y1 y2 w' : V}, q ∈ L1 M x → w' ∈ L3 M x →
      y1 ∈ B2 M x q → y2 ∈ B2 M x q → y1 ≠ y2 → M.Adj w' y1 → ¬ M.Adj w' y2 := fun {q _ _ w'} hq hw' hy1 hy2 hne h1 h2 =>
    no4 (shortSquare (hB2_adj hy1) h1.symm h2 (hB2_adj hy2).symm (h13 q hq w' hw') hne)
  have hno_A_A_w : ∀ w' ∈ L3 M x, ∀ y1 ∈ A, ∀ y2 ∈ A, y1 ≠ y2 → M.Adj w' y1 → ¬ M.Adj w' y2 := by
    intro w' hw' y1 hy1 y2 hy2 hne h1 h2
    simp only [A, mem_union] at hy1 hy2
    rcases hy1 with (h1' | h1') | h1' <;> rcases hy2 with (h2' | h2') | h2'
    · exact hno_same_B2_w hp1 hw' (mem_of_mem_erase h1') (mem_of_mem_erase h2') hne h1 h2
    · exact d3_no_AA_w tri no4 no8 hp1 hp2 hp12 hz1 hz2 hw hwz1 hwz2 hw' h1' h2' h1 h2
    · exact d3_no_AA_w tri no4 no8 hp1 hp3 hp13 hz1 hz3 hw hwz1 hwz3 hw' h1' h2' h1 h2
    · exact d3_no_AA_w tri no4 no8 hp2 hp1 hp12.symm hz2 hz1 hw hwz2 hwz1 hw' h1' h2' h1 h2
    · exact hno_same_B2_w hp2 hw' (mem_of_mem_erase h1') (mem_of_mem_erase h2') hne h1 h2
    · exact d3_no_AA_w tri no4 no8 hp2 hp3 hp23 hz2 hz3 hw hwz2 hwz3 hw' h1' h2' h1 h2
    · exact d3_no_AA_w tri no4 no8 hp3 hp1 hp13.symm hz3 hz1 hw hwz3 hwz1 hw' h1' h2' h1 h2
    · exact d3_no_AA_w tri no4 no8 hp3 hp2 hp23.symm hz3 hz2 hw hwz3 hwz2 hw' h1' h2' h1 h2
    · exact hno_same_B2_w hp3 hw' (mem_of_mem_erase h1') (mem_of_mem_erase h2') hne h1 h2
  -- Define W = {w' ∈ L3(x) | w' ≠ w ∧ 2 ≤ d2(w')}
  set W := (L3 M x).filter fun w' => w' ≠ w ∧ 2 ≤ d2 M x w'
  have hW_struct : ∀ w' ∈ W,
      (M.neighborFinset w' ∩ U).card = 1 ∧ (M.neighborFinset w' ∩ A).card = 1 ∧ d2 M x w' = 2 := by
    intro w' hw'W
    have hw' := (mem_filter.mp hw'W).1
    have hw'ne := (mem_filter.mp hw'W).2.1
    have hd2_ge := (mem_filter.mp hw'W).2.2
    have hU_le1 : (M.neighborFinset w' ∩ U).card ≤ 1 := by
      rw [card_le_one]; intro y1 hy1 y2 hy2; by_contra hne
      exact hno_same_B2_w hp4 hw' (mem_inter.mp hy1).2 (mem_inter.mp hy2).2 hne
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1)
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1)
    have hA_le1 : (M.neighborFinset w' ∩ A).card ≤ 1 := by
      rw [card_le_one]; intro y1 hy1 y2 hy2; by_contra hne
      exact hno_A_A_w w' hw' y1 (mem_inter.mp hy1).2 y2 (mem_inter.mp hy2).2 hne
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1)
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1)
    have hpart : M.neighborFinset w' ∩ L2 M x = (M.neighborFinset w' ∩ U) ∪ (M.neighborFinset w' ∩ A) := by
      ext y; simp only [mem_inter, mem_union, mem_neighborFinset]
      constructor
      · rintro ⟨hw'y, hyL2⟩
        rcases hL2_cases hyL2 with h | h | h | h
        · by_cases hz : y = z1
          · rw [hz] at hw'y; have := hno_z_w z1 (by simp [Z]) w' hw' hw'ne hw'y; omega
          · exact Or.inr ⟨hw'y, mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hz, h⟩))⟩
        · by_cases hz : y = z2
          · rw [hz] at hw'y; have := hno_z_w z2 (by simp [Z]) w' hw' hw'ne hw'y; omega
          · exact Or.inr ⟨hw'y, mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hz, h⟩))⟩
        · by_cases hz : y = z3
          · rw [hz] at hw'y; have := hno_z_w z3 (by simp [Z]) w' hw' hw'ne hw'y; omega
          · exact Or.inr ⟨hw'y, mem_union_right _ (mem_erase.mpr ⟨hz, h⟩)⟩
        · exact Or.inl ⟨hw'y, h⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, hU_sub_L2 h2⟩
        · exact ⟨h1, hA_sub_L2 h2⟩
    have hdisjUA : Disjoint (M.neighborFinset w' ∩ U) (M.neighborFinset w' ∩ A) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      have h1 := (mem_inter.mp hy1).2; have h2 := (mem_inter.mp hy2).2
      simp only [A, mem_union] at h2
      rcases h2 with (h | h) | h
      · exact hB2_ne hp4 hp1 hp14.symm h1 (mem_of_mem_erase h) rfl
      · exact hB2_ne hp4 hp2 hp24.symm h1 (mem_of_mem_erase h) rfl
      · exact hB2_ne hp4 hp3 hp34.symm h1 (mem_of_mem_erase h) rfl
    have hcard_eq : d2 M x w' = (M.neighborFinset w' ∩ U).card + (M.neighborFinset w' ∩ A).card := by
      rw [d2, hpart, card_union_of_disjoint hdisjUA]
    omega
  -- Step 3: Exact identities for two_e2, sL3, and C3 cardinalities
  let e := fun y => (M.neighborFinset y ∩ L2 M x).card
  let s := fun y => (M.neighborFinset y ∩ W).card
  have he_U : ∀ u ∈ U, M.neighborFinset u ∩ L2 M x = M.neighborFinset u ∩ A := by
    intro u hu; ext y; simp only [mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨huy, hyL2⟩
      rcases hL2_cases hyL2 with h | h | h | h
      · by_cases hz : y = z1
        · rw [hz] at huy; exact absurd huy.symm (hno_z_e2 z1 (by simp [Z]) u (hU_sub_L2 hu))
        · exact ⟨huy, mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hz, h⟩))⟩
      · by_cases hz : y = z2
        · rw [hz] at huy; exact absurd huy.symm (hno_z_e2 z2 (by simp [Z]) u (hU_sub_L2 hu))
        · exact ⟨huy, mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hz, h⟩))⟩
      · by_cases hz : y = z3
        · rw [hz] at huy; exact absurd huy.symm (hno_z_e2 z3 (by simp [Z]) u (hU_sub_L2 hu))
        · exact ⟨huy, mem_union_right _ (mem_erase.mpr ⟨hz, h⟩)⟩
      · exact absurd huy (hno_U_U_e2 u hu y h)
    · rintro ⟨huy, hyA⟩; exact ⟨huy, hA_sub_L2 hyA⟩
  have he_A : ∀ a ∈ A, M.neighborFinset a ∩ L2 M x = M.neighborFinset a ∩ U := by
    intro a ha; ext y; simp only [mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨hay, hyL2⟩
      rcases hL2_cases hyL2 with h | h | h | h
      · by_cases hz : y = z1
        · rw [hz] at hay; exact absurd hay.symm (hno_z_e2 z1 (by simp [Z]) a (hA_sub_L2 ha))
        · exact absurd hay (hno_A_A_e2 a ha y (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hz, h⟩))))
      · by_cases hz : y = z2
        · rw [hz] at hay; exact absurd hay.symm (hno_z_e2 z2 (by simp [Z]) a (hA_sub_L2 ha))
        · exact absurd hay (hno_A_A_e2 a ha y (mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hz, h⟩))))
      · by_cases hz : y = z3
        · rw [hz] at hay; exact absurd hay.symm (hno_z_e2 z3 (by simp [Z]) a (hA_sub_L2 ha))
        · exact absurd hay (hno_A_A_e2 a ha y (mem_union_right _ (mem_erase.mpr ⟨hz, h⟩)))
      · exact ⟨hay, h⟩
    · rintro ⟨hay, hyU⟩; exact ⟨hay, hU_sub_L2 hyU⟩
  have he_Z : ∀ z ∈ Z, e z = 0 := by
    intro z hz; dsimp only [e]; rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy; exact hno_z_e2 z hz y (mem_inter.mp hy).2 ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
  have hL2_part : L2 M x = Z ∪ A ∪ U := by
    ext y; simp only [mem_union, Z, mem_insert, mem_singleton]
    constructor
    · intro hy; rcases hL2_cases hy with h | h | h | h
      · by_cases hz : y = z1
        · exact Or.inl (Or.inl (Or.inl hz))
        · exact Or.inl (Or.inr (mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hz, h⟩))))
      · by_cases hz : y = z2
        · exact Or.inl (Or.inl (Or.inr (Or.inl hz)))
        · exact Or.inl (Or.inr (mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨hz, h⟩))))
      · by_cases hz : y = z3
        · exact Or.inl (Or.inl (Or.inr (Or.inr hz)))
        · exact Or.inl (Or.inr (mem_union_right _ (mem_erase.mpr ⟨hz, h⟩)))
      · exact Or.inr h
    · rintro (((rfl | rfl | rfl) | hA) | hU)
      · exact hz1L2
      · exact hz2L2
      · exact hz3L2
      · exact hA_sub_L2 hA
      · exact hU_sub_L2 hU
  have hdisj_ZA : Disjoint Z A := by
    rw [Finset.disjoint_left]; intro y hyZ hyA
    simp only [Z, mem_insert, mem_singleton] at hyZ; simp only [A, mem_union] at hyA
    rcases hyZ with rfl | rfl | rfl <;> rcases hyA with (h | h) | h
    · exact (mem_erase.mp h).1 rfl
    · exact hB2_ne hp1 hp2 hp12 hz1 (mem_of_mem_erase h) rfl
    · exact hB2_ne hp1 hp3 hp13 hz1 (mem_of_mem_erase h) rfl
    · exact hB2_ne hp2 hp1 hp12.symm hz2 (mem_of_mem_erase h) rfl
    · exact (mem_erase.mp h).1 rfl
    · exact hB2_ne hp2 hp3 hp23 hz2 (mem_of_mem_erase h) rfl
    · exact hB2_ne hp3 hp1 hp13.symm hz3 (mem_of_mem_erase h) rfl
    · exact hB2_ne hp3 hp2 hp23.symm hz3 (mem_of_mem_erase h) rfl
    · exact (mem_erase.mp h).1 rfl
  have hdisj_ZAU : Disjoint (Z ∪ A) U := by
    rw [disjoint_union_left]; constructor
    · rw [Finset.disjoint_left]; intro y hyZ hyU
      simp only [Z, mem_insert, mem_singleton] at hyZ
      rcases hyZ with rfl | rfl | rfl
      · exact hB2_ne hp1 hp4 hp14 hz1 hyU rfl
      · exact hB2_ne hp2 hp4 hp24 hz2 hyU rfl
      · exact hB2_ne hp3 hp4 hp34 hz3 hyU rfl
    · rw [Finset.disjoint_left]; intro y hyA hyU
      simp only [A, mem_union] at hyA
      rcases hyA with (h | h) | h
      · exact hB2_ne hp1 hp4 hp14 (mem_of_mem_erase h) hyU rfl
      · exact hB2_ne hp2 hp4 hp24 (mem_of_mem_erase h) hyU rfl
      · exact hB2_ne hp3 hp4 hp34 (mem_of_mem_erase h) hyU rfl
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro y h1 h2
    exact hB2_ne hp1 hp2 hp12 (mem_of_mem_erase h1) (mem_of_mem_erase h2) rfl
  have hdisj12_3 : Disjoint (A1 ∪ A2) A3 := by
    rw [disjoint_union_left]; constructor
    · rw [Finset.disjoint_left]; intro y h1 h2
      exact hB2_ne hp1 hp3 hp13 (mem_of_mem_erase h1) (mem_of_mem_erase h2) rfl
    · rw [Finset.disjoint_left]; intro y h1 h2
      exact hB2_ne hp2 hp3 hp23 (mem_of_mem_erase h1) (mem_of_mem_erase h2) rfl
  set e2 := ∑ u ∈ U, e u
  have he_sum_eq : ∑ a ∈ A, e a = e2 := by
    have h1 : ∑ a ∈ A, e a = ∑ a ∈ A, (M.neighborFinset a ∩ U).card :=
      sum_congr rfl fun a ha => by dsimp only [e]; rw [he_A a ha]
    have h2 : ∑ u ∈ U, e u = ∑ u ∈ U, (M.neighborFinset u ∩ A).card :=
      sum_congr rfl fun u hu => by dsimp only [e]; rw [he_U u hu]
    rw [h1, ← sum_bipartite_edges U A, ← h2]
  have htwo_e2 : two_e2 M x = 2 * e2 := by
    have h0 : two_e2 M x = ∑ y ∈ L2 M x, e y := rfl
    rw [h0, hL2_part, sum_union hdisj_ZAU, sum_union hdisj_ZA]
    have hZ0 : ∑ z ∈ Z, e z = 0 := sum_eq_zero fun z hz => he_Z z hz
    rw [hZ0, zero_add, he_sum_eq]; omega
  have hsL3_eq : sL3 M x = 2 + W.card := by
    rw [sL3]
    have hsub : insert w W ⊆ L3 M x := by
      intro v hv; simp only [mem_insert] at hv
      rcases hv with rfl | hvW
      · exact hw
      · exact (mem_filter.mp hvW).1
    have hzero : ∀ v ∈ L3 M x, v ∉ insert w W → d2 M x v - 1 = 0 := by
      intro v hv hnot
      simp only [mem_insert, W, mem_filter, not_or, not_and, not_le] at hnot
      have hlt := hnot.2 hv hnot.1; omega
    rw [← sum_subset hsub hzero, sum_insert (by simp [W]), hd2_w]
    have hW1 : ∑ v ∈ W, (d2 M x v - 1) = W.card := by
      calc ∑ v ∈ W, (d2 M x v - 1) = ∑ _v ∈ W, 1 := sum_congr rfl fun v hv => by rw [(hW_struct v hv).2.2]
      _ = W.card := by simp
    omega
  have hs_U_sum : ∑ u ∈ U, s u = W.card := by
    calc ∑ u ∈ U, (M.neighborFinset u ∩ W).card
        = ∑ w' ∈ W, (M.neighborFinset w' ∩ U).card := sum_bipartite_edges U W
      _ = ∑ _w' ∈ W, 1 := sum_congr rfl fun w' hw' => (hW_struct w' hw').1
      _ = W.card := by simp
  have hs_A_sum : ∑ a ∈ A, s a = W.card := by
    calc ∑ a ∈ A, (M.neighborFinset a ∩ W).card
        = ∑ w' ∈ W, (M.neighborFinset w' ∩ A).card := sum_bipartite_edges A W
      _ = ∑ _w' ∈ W, 1 := sum_congr rfl fun w' hw' => (hW_struct w' hw').2.1
      _ = W.card := by simp
  have hC3_Z : ∀ z ∈ Z, (C3 M x z).card = 2 := by
    intro z hz
    have hzL2 : z ∈ L2 M x := by
      simp only [Z, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hzw : M.Adj z w := by
      simp only [Z, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hwz1.symm
      · exact hwz2.symm
      · exact hwz3.symm
    have hpart := L2_neighbor_partition reg tri no4 hzL2
    have hze := he_Z z hz; dsimp only [e] at hze
    have hC3_eq : C3 M x z = (M.neighborFinset z ∩ L3 M x).erase w := by
      ext v; simp only [C3, mem_filter, mem_erase, mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hv3, hzv, hd1⟩; refine ⟨?_, hzv, hv3⟩; rintro rfl; omega
      · rintro ⟨hvne, hzv, hv3⟩; exact ⟨hv3, hzv, hno_z_w z hz v hv3 hvne hzv.symm⟩
    have hw_mem : w ∈ M.neighborFinset z ∩ L3 M x := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hzw, hw⟩
    rw [hC3_eq, card_erase_of_mem hw_mem]; omega
  have hC3_UA : ∀ y ∈ U ∪ A, e y + s y + (C3 M x y).card = 3 := by
    intro y hyUA
    have hyL2 : y ∈ L2 M x := by
      rcases mem_union.mp hyUA with h | h
      · exact hU_sub_L2 h
      · exact hA_sub_L2 h
    have hnw : ¬ M.Adj y w := by
      intro hyw
      have : y ∈ M.neighborFinset w ∩ L2 M x := mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hyw.symm, hyL2⟩
      rw [h_w_nbrs] at this
      rcases mem_union.mp hyUA with hU | hA
      · exact Finset.disjoint_left.mp hdisj_ZAU (mem_union_left _ this) hU
      · exact Finset.disjoint_left.mp hdisj_ZA this hA
    have hL3_part : M.neighborFinset y ∩ L3 M x = (M.neighborFinset y ∩ W) ∪ C3 M x y := by
      ext v; simp only [mem_inter, mem_union, mem_neighborFinset, W, C3, mem_filter]
      constructor
      · rintro ⟨hyv, hv3⟩
        have hne : v ≠ w := fun h => hnw (h ▸ hyv)
        have hd_pos := d2_pos hv3
        by_cases hd1 : d2 M x v = 1
        · exact Or.inr ⟨hv3, hyv, hd1⟩
        · exact Or.inl ⟨hyv, hv3, hne, by omega⟩
      · rintro (⟨hyv, hv3, _, _⟩ | ⟨hv3, hyv, _⟩) <;> exact ⟨hyv, hv3⟩
    have hdisj : Disjoint (M.neighborFinset y ∩ W) (C3 M x y) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (mem_filter.mp (mem_inter.mp h1).2).2.2
      have := (mem_filter.mp h2).2.2; omega
    have hpart := L2_neighbor_partition reg tri no4 hyL2
    rw [hL3_part, card_union_of_disjoint hdisj] at hpart
    dsimp only [e, s]; omega
  -- Step 4: Bounds on e(u), e(a), e2, and e(u) + s(u) ≤ 2
  have he_u_le1 : ∀ u ∈ U, e u ≤ 1 := by
    intro u hu; dsimp only [e]; rw [he_U u hu, card_le_one]
    intro y1 hy1 y2 hy2; by_contra hne
    have h1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1
    have h2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1
    have hA1 := (mem_inter.mp hy1).2; have hA2 := (mem_inter.mp hy2).2
    simp only [A, mem_union] at hA1 hA2
    rcases hA1 with (ha | ha) | ha <;> rcases hA2 with (hb | hb) | hb
    · exact no4 (shortSquare (hB2_adj (mem_of_mem_erase ha)) h1.symm h2 (hB2_adj (mem_of_mem_erase hb)).symm (h12 p1 hp1 u (hU_sub_L2 hu)) hne)
    · exact d3_R1 tri no4 no8 hp1 hp2 hp4 hp12 hz1 hz2 hw hwz1 hwz2 hu hu ha hb h1 h2
    · exact d3_R1 tri no4 no8 hp1 hp3 hp4 hp13 hz1 hz3 hw hwz1 hwz3 hu hu ha hb h1 h2
    · exact d3_R1 tri no4 no8 hp2 hp1 hp4 hp12.symm hz2 hz1 hw hwz2 hwz1 hu hu ha hb h1 h2
    · exact no4 (shortSquare (hB2_adj (mem_of_mem_erase ha)) h1.symm h2 (hB2_adj (mem_of_mem_erase hb)).symm (h12 p2 hp2 u (hU_sub_L2 hu)) hne)
    · exact d3_R1 tri no4 no8 hp2 hp3 hp4 hp23 hz2 hz3 hw hwz2 hwz3 hu hu ha hb h1 h2
    · exact d3_R1 tri no4 no8 hp3 hp1 hp4 hp13.symm hz3 hz1 hw hwz3 hwz1 hu hu ha hb h1 h2
    · exact d3_R1 tri no4 no8 hp3 hp2 hp4 hp23.symm hz3 hz2 hw hwz3 hwz2 hu hu ha hb h1 h2
    · exact no4 (shortSquare (hB2_adj (mem_of_mem_erase ha)) h1.symm h2 (hB2_adj (mem_of_mem_erase hb)).symm (h12 p3 hp3 u (hU_sub_L2 hu)) hne)
  have he_a_le1 : ∀ a ∈ A, e a ≤ 1 := by
    intro a ha; dsimp only [e]; rw [he_A a ha, card_le_one]
    intro u1 hu1 u2 hu2; by_contra hne
    exact no4 (shortSquare (hB2_adj (mem_inter.mp hu1).2) ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu1).1).symm
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu2).1) (hB2_adj (mem_inter.mp hu2).2).symm
      (h12 p4 hp4 a (hA_sub_L2 ha)) hne)
  have he2_le2 : e2 ≤ 2 := by
    have hsum_split : e2 = (∑ a ∈ A1, e a) + (∑ a ∈ A2, e a) + (∑ a ∈ A3, e a) := by
      rw [← he_sum_eq]; change ∑ a ∈ A1 ∪ A2 ∪ A3, e a = _
      rw [sum_union hdisj12_3, sum_union hdisj12]
    have hle1 : ∑ a ∈ A1, e a ≤ 2 := by
      rw [hA1_eq, sum_pair ha1b1]
      have := he_a_le1 a1 (mem_union_left _ (mem_union_left _ (by rw [hA1_eq]; simp)))
      have := he_a_le1 b1 (mem_union_left _ (mem_union_left _ (by rw [hA1_eq]; simp))); omega
    have hle2 : ∑ a ∈ A2, e a ≤ 2 := by
      rw [hA2_eq, sum_pair ha2b2]
      have := he_a_le1 a2 (mem_union_left _ (mem_union_right _ (by rw [hA2_eq]; simp)))
      have := he_a_le1 b2 (mem_union_left _ (mem_union_right _ (by rw [hA2_eq]; simp))); omega
    have hle3 : ∑ a ∈ A3, e a ≤ 2 := by
      rw [hA3_eq, sum_pair ha3b3]
      have := he_a_le1 a3 (mem_union_right _ (by rw [hA3_eq]; simp))
      have := he_a_le1 b3 (mem_union_right _ (by rw [hA3_eq]; simp)); omega
    have hpos_ex : ∀ {Ai : Finset V}, Ai ⊆ A → 0 < ∑ a ∈ Ai, e a → ∃ a ∈ Ai, ∃ u ∈ U, M.Adj u a := by
      intro Ai hAi hpos
      obtain ⟨a, ha, hea⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ a ∈ Ai, e a ≠ 0)
      dsimp only [e] at hea; rw [he_A a (hAi ha)] at hea
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hea)
      exact ⟨a, ha, u, (mem_inter.mp hu).2, ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).symm⟩
    by_cases h1 : 0 < ∑ a ∈ A1, e a
    · obtain ⟨y1, hy1, u, hu, huy1⟩ := hpos_ex (subset_union_left.trans subset_union_left) h1
      have h20 : ∑ a ∈ A2, e a = 0 := by
        by_contra h2; obtain ⟨y2, hy2, u', hu', hu'y2⟩ := hpos_ex (subset_union_right.trans subset_union_left) (Nat.pos_of_ne_zero h2)
        exact d3_R1 tri no4 no8 hp1 hp2 hp4 hp12 hz1 hz2 hw hwz1 hwz2 hu hu' hy1 hy2 huy1 hu'y2
      have h30 : ∑ a ∈ A3, e a = 0 := by
        by_contra h3; obtain ⟨y3, hy3, u', hu', hu'y3⟩ := hpos_ex subset_union_right (Nat.pos_of_ne_zero h3)
        exact d3_R1 tri no4 no8 hp1 hp3 hp4 hp13 hz1 hz3 hw hwz1 hwz3 hu hu' hy1 hy3 huy1 hu'y3
      omega
    · by_cases h2 : 0 < ∑ a ∈ A2, e a
      · obtain ⟨y2, hy2, u, hu, huy2⟩ := hpos_ex (subset_union_right.trans subset_union_left) h2
        have h30 : ∑ a ∈ A3, e a = 0 := by
          by_contra h3; obtain ⟨y3, hy3, u', hu', hu'y3⟩ := hpos_ex subset_union_right (Nat.pos_of_ne_zero h3)
          exact d3_R1 tri no4 no8 hp2 hp3 hp4 hp23 hz2 hz3 hw hwz2 hwz3 hu hu' hy2 hy3 huy2 hu'y3
        omega
      · omega
  -- Each u ∈ U reaches at most one A_i, and e u + s u ≤ 2
  have hR_u_bound : ∀ u ∈ U, ∃ i : Fin 3,
      (∀ y ∈ M.neighborFinset u ∩ A, y ∈ (if i = 0 then A1 else if i = 1 then A2 else A3)) ∧
      (∀ w' ∈ M.neighborFinset u ∩ W, ∀ y ∈ M.neighborFinset w' ∩ A,
        y ∈ (if i = 0 then A1 else if i = 1 then A2 else A3)) ∧
      e u + s u ≤ 2 := by
    intro u hu
    let Ru : Finset V := (M.neighborFinset u ∩ A) ∪ ((M.neighborFinset u ∩ W).biUnion fun w' => M.neighborFinset w' ∩ A)
    have hRu_sub_A : Ru ⊆ A := by
      intro y hy; simp only [Ru, mem_union, mem_biUnion, mem_inter] at hy
      rcases hy with ⟨_, hA⟩ | ⟨_, _, _, hA⟩ <;> exact hA
    have hRu_one_branch : ∀ y1 ∈ Ru, ∀ y2 ∈ Ru,
        (y1 ∈ A1 ∧ y2 ∈ A1) ∨ (y1 ∈ A2 ∧ y2 ∈ A2) ∨ (y1 ∈ A3 ∧ y2 ∈ A3) := by
      intro y1 hy1 y2 hy2
      have hdiff : ∀ {qi zi qj zj : V}, qi ∈ L1 M x → qj ∈ L1 M x → qi ≠ qj → qi ≠ p4 → qj ≠ p4 →
          zi ∈ B2 M x qi → zj ∈ B2 M x qj → M.Adj w zi → M.Adj w zj →
          y1 ∈ (B2 M x qi).erase zi → y2 ∈ (B2 M x qj).erase zj → False := by
        intro qi zi qj zj hqi hqj hqij hqi4 hqj4 hzi hzj hwzi' hwzj' h1 h2
        simp only [Ru, mem_union, mem_biUnion, mem_inter, mem_neighborFinset] at hy1 hy2
        rcases hy1 with ⟨huy1, _⟩ | ⟨w1, ⟨huw1, hw1W⟩, hw1y1, _⟩ <;>
        rcases hy2 with ⟨huy2, _⟩ | ⟨w2, ⟨huw2, hw2W⟩, hw2y2, _⟩
        · exact d3_R1 tri no4 no8 hqi hqj hp4 hqij hzi hzj hw hwzi' hwzj' hu hu h1 h2 huy1 huy2
        · exact d3_R3_ew tri no4 no7 hqi hqj hp4 hqij hqj4 hu (mem_of_mem_erase h1) (mem_of_mem_erase h2) (mem_filter.mp hw2W).1 huy1 huw2 hw2y2
        · exact d3_R3_ew tri no4 no7 hqj hqi hp4 hqij.symm hqi4 hu (mem_of_mem_erase h2) (mem_of_mem_erase h1) (mem_filter.mp hw1W).1 huy2 huw1 hw1y1
        · have hw12 : w1 ≠ w2 := by
            rintro rfl
            exact d3_no_AA_w tri no4 no8 hqi hqj hqij hzi hzj hw hwzi' hwzj' (mem_filter.mp hw1W).1 h1 h2 hw1y1 hw2y2
          exact d3_R3_ww tri no4 no8 hqi hqj hp4 hqij hqi4 hqj4 hu (mem_of_mem_erase h1) (mem_of_mem_erase h2) (mem_filter.mp hw1W).1 (mem_filter.mp hw2W).1 hw12 huw1 hw1y1 huw2 hw2y2
      have hA1' := hRu_sub_A hy1; have hA2' := hRu_sub_A hy2
      simp only [A, mem_union] at hA1' hA2'
      rcases hA1' with (h1 | h1) | h1 <;> rcases hA2' with (h2 | h2) | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd h2 (fun h => hdiff hp1 hp2 hp12 hp14 hp24 hz1 hz2 hwz1 hwz2 h1 h)
      · exact absurd h2 (fun h => hdiff hp1 hp3 hp13 hp14 hp34 hz1 hz3 hwz1 hwz3 h1 h)
      · exact absurd h2 (fun h => hdiff hp2 hp1 hp12.symm hp24 hp14 hz2 hz1 hwz2 hwz1 h1 h)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact absurd h2 (fun h => hdiff hp2 hp3 hp23 hp24 hp34 hz2 hz3 hwz2 hwz3 h1 h)
      · exact absurd h2 (fun h => hdiff hp3 hp1 hp13.symm hp34 hp14 hz3 hz1 hwz3 hwz1 h1 h)
      · exact absurd h2 (fun h => hdiff hp3 hp2 hp23.symm hp34 hp24 hz3 hz2 hwz3 hwz2 h1 h)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hRu_card : Ru.card = e u + s u := by
      dsimp only [Ru, e, s]; rw [he_U u hu]
      have hdisj : Disjoint (M.neighborFinset u ∩ A)
          ((M.neighborFinset u ∩ W).biUnion fun w' => M.neighborFinset w' ∩ A) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        obtain ⟨w', hw', hwy⟩ := mem_biUnion.mp hy2
        exact tri u y w' ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1)
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hwy).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw').1).symm
      rw [card_union_of_disjoint hdisj]; congr 1
      have hpw : (↑(M.neighborFinset u ∩ W) : Set V).PairwiseDisjoint fun w' => M.neighborFinset w' ∩ A := by
        intro w1 hw1 w2 hw2 hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
        exact no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).1)
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1)
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1).symm
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw2).1).symm
          (fun h => Finset.disjoint_left.mp hdisj_ZAU (mem_union_right _ (mem_inter.mp hy1).2) (h ▸ hu)) hne)
      rw [card_biUnion hpw]
      calc ∑ w' ∈ M.neighborFinset u ∩ W, (M.neighborFinset w' ∩ A).card
          = ∑ _w' ∈ M.neighborFinset u ∩ W, 1 := sum_congr rfl fun w' hw' => (hW_struct w' (mem_inter.mp hw').2).2.1
        _ = (M.neighborFinset u ∩ W).card := by simp
    by_cases hne : Ru.Nonempty
    · obtain ⟨y0, hy0⟩ := hne
      have hy0A := hRu_sub_A hy0; simp only [A, mem_union] at hy0A
      rcases hy0A with (h0 | h0) | h0
      · have hsub : Ru ⊆ A1 := fun y hy => by
          rcases hRu_one_branch y0 hy0 y hy with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact absurd (hB2_ne hp1 hp2 hp12 (mem_of_mem_erase h0) (mem_of_mem_erase h) rfl) id
          · exact absurd (hB2_ne hp1 hp3 hp13 (mem_of_mem_erase h0) (mem_of_mem_erase h) rfl) id
        refine ⟨0, fun y hy => by simp [hsub (mem_union_left _ hy)],
          fun w' hw' y hy => by simp [hsub (mem_union_right _ (mem_biUnion.mpr ⟨w', hw', hy⟩))], ?_⟩
        rw [← hRu_card]; exact (card_le_card hsub).trans (by rw [hA1_eq]; simp [ha1b1])
      · have hsub : Ru ⊆ A2 := fun y hy => by
          rcases hRu_one_branch y0 hy0 y hy with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
          · exact absurd (hB2_ne hp2 hp1 hp12.symm (mem_of_mem_erase h0) (mem_of_mem_erase h) rfl) id
          · exact h
          · exact absurd (hB2_ne hp2 hp3 hp23 (mem_of_mem_erase h0) (mem_of_mem_erase h) rfl) id
        refine ⟨1, fun y hy => by simp [hsub (mem_union_left _ hy)],
          fun w' hw' y hy => by simp [hsub (mem_union_right _ (mem_biUnion.mpr ⟨w', hw', hy⟩))], ?_⟩
        rw [← hRu_card]; exact (card_le_card hsub).trans (by rw [hA2_eq]; simp [ha2b2])
      · have hsub : Ru ⊆ A3 := fun y hy => by
          rcases hRu_one_branch y0 hy0 y hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd (hB2_ne hp3 hp1 hp13.symm (mem_of_mem_erase h0) (mem_of_mem_erase h) rfl) id
          · exact absurd (hB2_ne hp3 hp2 hp23.symm (mem_of_mem_erase h0) (mem_of_mem_erase h) rfl) id
          · exact h
        refine ⟨2, fun y hy => by simp [hsub (mem_union_left _ hy)],
          fun w' hw' y hy => by simp [hsub (mem_union_right _ (mem_biUnion.mpr ⟨w', hw', hy⟩))], ?_⟩
        rw [← hRu_card]; exact (card_le_card hsub).trans (by rw [hA3_eq]; simp [ha3b3])
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun y hy => by have h : y ∈ Ru := mem_union_left _ hy; rw [hne] at h; exact absurd h (by simp),
        fun w' hw' y hy => by have h : y ∈ Ru := mem_union_right _ (mem_biUnion.mpr ⟨w', hw', hy⟩); rw [hne] at h; exact absurd h (by simp), ?_⟩
      rw [← hRu_card, hne, card_empty]; omega
  have hes_le2 : ∀ u ∈ U, e u + s u ≤ 2 := fun u hu => (hR_u_bound u hu).choose_spec.2.2
  have hK_le6 : e2 + W.card ≤ 6 := by
    have : e2 + W.card = ∑ u ∈ U, (e u + s u) := by rw [sum_add_distrib, hs_U_sum]
    rw [this]
    calc ∑ u ∈ U, (e u + s u) ≤ ∑ _u ∈ U, 2 := sum_le_sum fun u hu => hes_le2 u hu
      _ = 2 * U.card := by simp [mul_comm]
      _ = 6 := by rw [card_B2 reg hp4]
  have hu1U : u1 ∈ U := by rw [hB2_4]; simp
  have hu2U : u2 ∈ U := by rw [hB2_4]; simp
  have hu3U : u3 ∈ U := by rw [hB2_4]; simp
  -- Corollary of R5: if e2 = 2 then W.card ≤ 2
  have he2_2_W : e2 = 2 → W.card ≤ 2 := by
    intro he2_eq
    have he_sum_U : e u1 + e u2 + e u3 = 2 := by
      have : e2 = e u1 + e u2 + e u3 := by
        dsimp only [e2]; rw [hB2_4, sum_insert (by simp [hu12, hu13]), sum_insert (by simp [hu23]), sum_singleton]; omega
      omega
    have hkill : ∀ {ua ub : V}, ua ∈ U → ub ∈ U → ua ≠ ub → e ua = 1 → e ub = 1 → s ua = 0 := by
      intro ua ub hua hub huab heua heub
      dsimp only [e] at heua heub; rw [he_U ua hua] at heua; rw [he_U ub hub] at heub
      obtain ⟨ya, hya⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset ua ∩ A).card)
      obtain ⟨yb, hyb⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset ub ∩ A).card)
      have huaya : M.Adj ua ya := (M.mem_neighborFinset _ _).mp (mem_inter.mp hya).1
      have hubyb : M.Adj ub yb := (M.mem_neighborFinset _ _).mp (mem_inter.mp hyb).1
      have hyaA := (mem_inter.mp hya).2; have hybA := (mem_inter.mp hyb).2
      have hyab : ya ≠ yb := fun h => by
        rw [h] at huaya; exact no4 (shortSquare (hB2_adj hua) huaya hubyb.symm (hB2_adj hub).symm (h12 p4 hp4 yb (hA_sub_L2 hybA)) huab)
      dsimp only [s]; rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro w' hw'
      have huaw' := (M.mem_neighborFinset _ _).mp (mem_inter.mp hw').1
      have hw'W := (mem_inter.mp hw').2
      obtain ⟨yw, hyw⟩ := Finset.card_pos.mp (by rw [(hW_struct w' hw'W).2.1]; omega)
      have hw'yw := (M.mem_neighborFinset _ _).mp (mem_inter.mp hyw).1
      have hywA := (mem_inter.mp hyw).2
      have hyw_ne_ya : yw ≠ ya := fun h => by rw [h] at hw'yw; exact tri ua ya w' huaya hw'yw.symm huaw'.symm
      have hsame : ∀ {q z : V}, q ∈ L1 M x → q ≠ p4 → z ∈ B2 M x q →
          ya ∈ (B2 M x q).erase z → yb ∈ (B2 M x q).erase z → yw ∈ (B2 M x q).erase z → False := by
        intro q z hq hq4 hz hya' hyb' hyw'
        have hcard2 : ((B2 M x q).erase z).card = 2 := by rw [card_erase_of_mem hz, card_B2 reg hq]
        have hyw_eq_yb : yw = yb := by
          obtain ⟨c, d, _, heq⟩ := Finset.card_eq_two.mp hcard2
          rw [heq] at hya' hyb' hyw'; simp only [mem_insert, mem_singleton] at hya' hyb' hyw'
          rcases hya' with rfl | rfl <;> rcases hyb' with rfl | rfl <;> rcases hyw' with rfl | rfl <;>
            first | rfl | exact absurd rfl hyab | exact absurd rfl hyw_ne_ya
        rw [hyw_eq_yb] at hw'yw
        exact d3_R5 tri no4 no8 hq hp4 hq4 hua hub (mem_of_mem_erase hya') (mem_of_mem_erase hyb') (mem_filter.mp hw'W).1 huaya hubyb huaw' hw'yw
      simp only [A, mem_union] at hyaA hybA hywA
      rcases hyaA with (h1 | h1) | h1
      · rcases hybA with (h2 | h2) | h2
        · rcases hywA with (h3 | h3) | h3
          · exact hsame hp1 hp14 hz1 h1 h2 h3
          · exact d3_R3_ew tri no4 no7 hp1 hp2 hp4 hp12 hp24 hua (mem_of_mem_erase h1) (mem_of_mem_erase h3) (mem_filter.mp hw'W).1 huaya huaw' hw'yw
          · exact d3_R3_ew tri no4 no7 hp1 hp3 hp4 hp13 hp34 hua (mem_of_mem_erase h1) (mem_of_mem_erase h3) (mem_filter.mp hw'W).1 huaya huaw' hw'yw
        · exact d3_R1 tri no4 no8 hp1 hp2 hp4 hp12 hz1 hz2 hw hwz1 hwz2 hua hub h1 h2 huaya hubyb
        · exact d3_R1 tri no4 no8 hp1 hp3 hp4 hp13 hz1 hz3 hw hwz1 hwz3 hua hub h1 h2 huaya hubyb
      · rcases hybA with (h2 | h2) | h2
        · exact d3_R1 tri no4 no8 hp2 hp1 hp4 hp12.symm hz2 hz1 hw hwz2 hwz1 hua hub h1 h2 huaya hubyb
        · rcases hywA with (h3 | h3) | h3
          · exact d3_R3_ew tri no4 no7 hp2 hp1 hp4 hp12.symm hp14 hua (mem_of_mem_erase h1) (mem_of_mem_erase h3) (mem_filter.mp hw'W).1 huaya huaw' hw'yw
          · exact hsame hp2 hp24 hz2 h1 h2 h3
          · exact d3_R3_ew tri no4 no7 hp2 hp3 hp4 hp23 hp34 hua (mem_of_mem_erase h1) (mem_of_mem_erase h3) (mem_filter.mp hw'W).1 huaya huaw' hw'yw
        · exact d3_R1 tri no4 no8 hp2 hp3 hp4 hp23 hz2 hz3 hw hwz2 hwz3 hua hub h1 h2 huaya hubyb
      · rcases hybA with (h2 | h2) | h2
        · exact d3_R1 tri no4 no8 hp3 hp1 hp4 hp13.symm hz3 hz1 hw hwz3 hwz1 hua hub h1 h2 huaya hubyb
        · exact d3_R1 tri no4 no8 hp3 hp2 hp4 hp23.symm hz3 hz2 hw hwz3 hwz2 hua hub h1 h2 huaya hubyb
        · rcases hywA with (h3 | h3) | h3
          · exact d3_R3_ew tri no4 no7 hp3 hp1 hp4 hp13.symm hp14 hua (mem_of_mem_erase h1) (mem_of_mem_erase h3) (mem_filter.mp hw'W).1 huaya huaw' hw'yw
          · exact d3_R3_ew tri no4 no7 hp3 hp2 hp4 hp23.symm hp24 hua (mem_of_mem_erase h1) (mem_of_mem_erase h3) (mem_filter.mp hw'W).1 huaya huaw' hw'yw
          · exact hsame hp3 hp34 hz3 h1 h2 h3
    have hs_sum_U : s u1 + s u2 + s u3 = W.card := by
      have : ∑ u ∈ U, s u = s u1 + s u2 + s u3 := by
        rw [hB2_4, sum_insert (by simp [hu12, hu13]), sum_insert (by simp [hu23]), sum_singleton]; omega
      omega
    have h1 := he_u_le1 u1 hu1U; have h2 := he_u_le1 u2 hu2U; have h3 := he_u_le1 u3 hu3U
    have hs1 := hes_le2 u1 hu1U; have hs2 := hes_le2 u2 hu2U; have hs3 := hes_le2 u3 hu3U
    by_cases he1 : e u1 = 1
    · by_cases he2' : e u2 = 1
      · have := hkill hu1U hu2U hu12 he1 he2'; have := hkill hu2U hu1U hu12.symm he2' he1; omega
      · have he3 : e u3 = 1 := by omega
        have := hkill hu1U hu3U hu13 he1 he3; have := hkill hu3U hu1U hu13.symm he3 he1; omega
    · have he2' : e u2 = 1 := by omega
      have he3 : e u3 = 1 := by omega
      have := hkill hu2U hu3U hu23 he2' he3; have := hkill hu3U hu2U hu23.symm he3 he2'; omega
  -- Step 5: Branch score bounds & final arithmetic (with Row-4 killer)
  have hsum_br := two_e3_add_tL4_eq_sum_branches tri no4 no7 no8 x
  rw [hL1, sum_insert (by simp [hp12, hp13, hp14]),
      sum_insert (by simp [hp23, hp24]),
      sum_insert (by simp [hp34]), sum_singleton] at hsum_br
  have hm1 := branch_score_le reg tri no4 no7 no8 hp1 hB2_1 hz1a1 hz1b1 ha1b1
  have hm2 := branch_score_le reg tri no4 no7 no8 hp2 hB2_2 hz2a2 hz2b2 ha2b2
  have hm3 := branch_score_le reg tri no4 no7 no8 hp3 hB2_3 hz3a3 hz3b3 ha3b3
  have hm4 := branch_score_le reg tri no4 no7 no8 hp4 hB2_4 hu12 hu13 hu23
  rw [hC3_Z z1 (by simp [Z])] at hm1
  rw [hC3_Z z2 (by simp [Z])] at hm2
  rw [hC3_Z z3 (by simp [Z])] at hm3
  have ha1A : a1 ∈ A := mem_union_left _ (mem_union_left _ (by rw [hA1_eq]; simp))
  have hb1A : b1 ∈ A := mem_union_left _ (mem_union_left _ (by rw [hA1_eq]; simp))
  have ha2A : a2 ∈ A := mem_union_left _ (mem_union_right _ (by rw [hA2_eq]; simp))
  have hb2A : b2 ∈ A := mem_union_left _ (mem_union_right _ (by rw [hA2_eq]; simp))
  have ha3A : a3 ∈ A := mem_union_right _ (by rw [hA3_eq]; simp)
  have hb3A : b3 ∈ A := mem_union_right _ (by rw [hA3_eq]; simp)
  have hca1 := C3_card_le_three reg tri no4 (hA_sub_L2 ha1A)
  have hcb1 := C3_card_le_three reg tri no4 (hA_sub_L2 hb1A)
  have hca2 := C3_card_le_three reg tri no4 (hA_sub_L2 ha2A)
  have hcb2 := C3_card_le_three reg tri no4 (hA_sub_L2 hb2A)
  have hca3 := C3_card_le_three reg tri no4 (hA_sub_L2 ha3A)
  have hcb3 := C3_card_le_three reg tri no4 (hA_sub_L2 hb3A)
  have hcu1 := C3_card_le_three reg tri no4 (hU_sub_L2 hu1U)
  have hcu2 := C3_card_le_three reg tri no4 (hU_sub_L2 hu2U)
  have hcu3 := C3_card_le_three reg tri no4 (hU_sub_L2 hu3U)
  have hcu1_pos : 1 ≤ (C3 M x u1).card := by have := hC3_UA u1 (mem_union_left _ hu1U); have := hes_le2 u1 hu1U; omega
  have hcu2_pos : 1 ≤ (C3 M x u2).card := by have := hC3_UA u2 (mem_union_left _ hu2U); have := hes_le2 u2 hu2U; omega
  have hcu3_pos : 1 ≤ (C3 M x u3).card := by have := hC3_UA u3 (mem_union_left _ hu3U); have := hes_le2 u3 hu3U; omega
  set s1 := (C3 M x a1).card + (C3 M x b1).card
  set s2 := (C3 M x a2).card + (C3 M x b2).card
  set s3 := (C3 M x a3).card + (C3 M x b3).card
  set s4 := (C3 M x u1).card + (C3 M x u2).card + (C3 M x u3).card
  have hsumU : s4 + e2 + W.card = 9 := by
    have h1 := hC3_UA u1 (mem_union_left _ hu1U)
    have h2 := hC3_UA u2 (mem_union_left _ hu2U)
    have h3 := hC3_UA u3 (mem_union_left _ hu3U)
    have heU : e u1 + e u2 + e u3 = e2 := by
      dsimp only [e2]; rw [hB2_4, sum_insert (by simp [hu12, hu13]), sum_insert (by simp [hu23]), sum_singleton]; omega
    have hsU : s u1 + s u2 + s u3 = W.card := by
      rw [← hs_U_sum, hB2_4, sum_insert (by simp [hu12, hu13]), sum_insert (by simp [hu23]), sum_singleton]; omega
    omega
  have hsumA : s1 + s2 + s3 + e2 + W.card = 18 := by
    have heA : e a1 + e b1 + e a2 + e b2 + e a3 + e b3 = e2 := by
      rw [← he_sum_eq]; change _ = ∑ a ∈ A1 ∪ A2 ∪ A3, e a
      rw [sum_union hdisj12_3, sum_union hdisj12, hA1_eq, hA2_eq, hA3_eq,
          sum_pair ha1b1, sum_pair ha2b2, sum_pair ha3b3]; omega
    have hsA : s a1 + s b1 + s a2 + s b2 + s a3 + s b3 = W.card := by
      rw [← hs_A_sum]; change _ = ∑ a ∈ A1 ∪ A2 ∪ A3, s a
      rw [sum_union hdisj12_3, sum_union hdisj12, hA1_eq, hA2_eq, hA3_eq,
          sum_pair ha1b1, sum_pair ha2b2, sum_pair ha3b3]; omega
    have ha1' := hC3_UA a1 (mem_union_right _ ha1A); have hb1' := hC3_UA b1 (mem_union_right _ hb1A)
    have ha2' := hC3_UA a2 (mem_union_right _ ha2A); have hb2' := hC3_UA b2 (mem_union_right _ hb2A)
    have ha3' := hC3_UA a3 (mem_union_right _ ha3A); have hb3' := hC3_UA b3 (mem_union_right _ hb3A)
    omega
  have hg1 := hm1.trans (Mbranch_two_le_gA hca1 hcb1)
  have hg2 := hm2.trans (Mbranch_two_le_gA hca2 hcb2)
  have hg3 := hm3.trans (Mbranch_two_le_gA hca3 hcb3)
  have hg4 := hm4.trans (Mbranch_pos_le_gU hcu1_pos hcu2_pos hcu3_pos hcu1 hcu2 hcu3)
  have hball := ball_card_identity reg tri no4 x
  by_cases hrow4 : e2 = 1 ∧ W.card = 5
  · obtain ⟨he2_1, hW_5⟩ := hrow4
    have hbr4_zero : two_e3_branch M x p4 = 0 ∧ t_branch M x p4 = 0 := by
      have hkill4 : ∀ {ua ub uc : V},
          B2 M x p4 = {ua, ub, uc} → ua ≠ ub → ua ≠ uc → ub ≠ uc →
          e ua = 1 → s ua = 1 → s ub = 2 → s uc = 2 →
          two_e3_branch M x p4 = 0 ∧ t_branch M x p4 = 0 := by
        intro ua ub uc hB4 hua_b hua_c hub_c heua hsua hsub hsuc
        have huaU : ua ∈ U := by change ua ∈ B2 M x p4; rw [hB4]; simp
        have hubU : ub ∈ U := by change ub ∈ B2 M x p4; rw [hB4]; simp
        have hucU : uc ∈ U := by change uc ∈ B2 M x p4; rw [hB4]; simp
        obtain ⟨ia, hia_e, hia_w, _⟩ := hR_u_bound ua huaU
        obtain ⟨ib, _, hib_w, _⟩ := hR_u_bound ub hubU
        obtain ⟨ic, _, hic_w, _⟩ := hR_u_bound uc hucU
        have hboth_w : ∀ {u : V} {i : Fin 3}, u ∈ U → s u = 2 →
            (∀ w' ∈ M.neighborFinset u ∩ W, ∀ y ∈ M.neighborFinset w' ∩ A,
              y ∈ (if i = 0 then A1 else if i = 1 then A2 else A3)) →
            ∀ y ∈ (if i = 0 then A1 else if i = 1 then A2 else A3),
              ∃ w' ∈ W, M.Adj u w' ∧ M.Adj w' y := by
          intro u i hu hsu hi_w y hyAi
          let f : V → Finset V := fun w' => M.neighborFinset w' ∩ A
          let T := (M.neighborFinset u ∩ W).biUnion f
          have hT_sub : T ⊆ (if i = 0 then A1 else if i = 1 then A2 else A3) := by
            intro v hv; obtain ⟨w', hw', hvw'⟩ := mem_biUnion.mp hv
            exact hi_w w' hw' v hvw'
          have hT_card : T.card = 2 := by
            have hpw : (↑(M.neighborFinset u ∩ W) : Set V).PairwiseDisjoint f := by
              intro w1 hw1 w2 hw2 hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro v hv1 hv2
              exact no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).1)
                ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv1).1)
                ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv2).1).symm
                ((M.mem_neighborFinset _ _).mp (mem_inter.mp hw2).1).symm
                (fun h => Finset.disjoint_left.mp hdisj_ZAU (mem_union_right _ (mem_inter.mp hv1).2) (h ▸ hu)) hne)
            rw [card_biUnion hpw]
            calc ∑ w' ∈ M.neighborFinset u ∩ W, (M.neighborFinset w' ∩ A).card
                = ∑ _w' ∈ M.neighborFinset u ∩ W, 1 := sum_congr rfl fun w' hw' => (hW_struct w' (mem_inter.mp hw').2).2.1
              _ = s u := by simp [s]
              _ = 2 := hsu
          have hAi_card : (if i = 0 then A1 else if i = 1 then A2 else A3).card = 2 := by
            fin_cases i
            · simp [hA1_eq, ha1b1]
            · simp [hA2_eq, ha2b2]
            · simp [hA3_eq, ha3b3]
          have hT_eq : T = (if i = 0 then A1 else if i = 1 then A2 else A3) :=
            eq_of_subset_of_card_le hT_sub (by rw [hT_card, hAi_card])
          rw [← hT_eq] at hyAi
          obtain ⟨w', hw', hwy⟩ := mem_biUnion.mp hyAi
          exact ⟨w', (mem_inter.mp hw').2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hw').1,
            (M.mem_neighborFinset _ _).mp (mem_inter.mp hwy).1⟩
        have heua' : (M.neighborFinset ua ∩ A).card = 1 := by dsimp only [e] at heua; rwa [he_U ua huaU] at heua
        obtain ⟨ya, hya⟩ := Finset.card_pos.mp (by omega : 0 < (M.neighborFinset ua ∩ A).card)
        have huaya : M.Adj ua ya := (M.mem_neighborFinset _ _).mp (mem_inter.mp hya).1
        have hya_Ai := hia_e ya hya
        obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by dsimp only [s] at hsua; omega : 0 < (M.neighborFinset ua ∩ W).card)
        have huaw1 : M.Adj ua w1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).1
        have hw1W := (mem_inter.mp hw1).2
        obtain ⟨yb, hyb⟩ := Finset.card_pos.mp (by rw [(hW_struct w1 hw1W).2.1]; omega)
        have hw1yb : M.Adj w1 yb := (M.mem_neighborFinset _ _).mp (mem_inter.mp hyb).1
        have hyb_Ai := hia_w w1 hw1 yb hyb
        have hyab : ya ≠ yb := fun h => by subst h; exact tri ua ya w1 huaya hw1yb.symm huaw1.symm
        have hiab : ia ≠ ib := by
          rintro rfl
          obtain ⟨w', hw'W, hubw', hw'yb⟩ := hboth_w hubU hsub hib_w yb hyb_Ai
          fin_cases ia
          · simp at hya_Ai hyb_Ai
            exact d3_R4 tri no4 no7 hp1 hp4 hp14 huaU hubU hua_b (mem_of_mem_erase hya_Ai) (mem_of_mem_erase hyb_Ai) hyab (mem_filter.mp hw'W).1 huaya hubw' hw'yb
          · simp at hya_Ai hyb_Ai
            exact d3_R4 tri no4 no7 hp2 hp4 hp24 huaU hubU hua_b (mem_of_mem_erase hya_Ai) (mem_of_mem_erase hyb_Ai) hyab (mem_filter.mp hw'W).1 huaya hubw' hw'yb
          · simp at hya_Ai hyb_Ai
            exact d3_R4 tri no4 no7 hp3 hp4 hp34 huaU hubU hua_b (mem_of_mem_erase hya_Ai) (mem_of_mem_erase hyb_Ai) hyab (mem_filter.mp hw'W).1 huaya hubw' hw'yb
        have hiac : ia ≠ ic := by
          rintro rfl
          obtain ⟨w', hw'W, hucw', hw'yb⟩ := hboth_w hucU hsuc hic_w yb hyb_Ai
          fin_cases ia
          · simp at hya_Ai hyb_Ai
            exact d3_R4 tri no4 no7 hp1 hp4 hp14 huaU hucU hua_c (mem_of_mem_erase hya_Ai) (mem_of_mem_erase hyb_Ai) hyab (mem_filter.mp hw'W).1 huaya hucw' hw'yb
          · simp at hya_Ai hyb_Ai
            exact d3_R4 tri no4 no7 hp2 hp4 hp24 huaU hucU hua_c (mem_of_mem_erase hya_Ai) (mem_of_mem_erase hyb_Ai) hyab (mem_filter.mp hw'W).1 huaya hucw' hw'yb
          · simp at hya_Ai hyb_Ai
            exact d3_R4 tri no4 no7 hp3 hp4 hp34 huaU hucU hua_c (mem_of_mem_erase hya_Ai) (mem_of_mem_erase hyb_Ai) hyab (mem_filter.mp hw'W).1 huaya hucw' hw'yb
        have hibc : ib ≠ ic := by
          rintro rfl
          fin_cases ib
          · obtain ⟨wb, hwbW, hubwb, hwba⟩ := hboth_w hubU hsub hib_w a1 (by dsimp; simp [hA1_eq])
            obtain ⟨wc, hwcW, hucwc, hwcb⟩ := hboth_w hucU hsuc hic_w b1 (by dsimp; simp [hA1_eq])
            exact d3_R6 tri no4 no8 hp1 hp4 hp14 hubU hucU hub_c (by rw [hB2_1]; simp) (by rw [hB2_1]; simp) ha1b1 (mem_filter.mp hwbW).1 (mem_filter.mp hwcW).1 hubwb hwba hucwc hwcb
          · obtain ⟨wb, hwbW, hubwb, hwba⟩ := hboth_w hubU hsub hib_w a2 (by dsimp; simp [hA2_eq])
            obtain ⟨wc, hwcW, hucwc, hwcb⟩ := hboth_w hucU hsuc hic_w b2 (by dsimp; simp [hA2_eq])
            exact d3_R6 tri no4 no8 hp2 hp4 hp24 hubU hucU hub_c (by rw [hB2_2]; simp) (by rw [hB2_2]; simp) ha2b2 (mem_filter.mp hwbW).1 (mem_filter.mp hwcW).1 hubwb hwba hucwc hwcb
          · obtain ⟨wb, hwbW, hubwb, hwba⟩ := hboth_w hubU hsub hib_w a3 (by dsimp; simp [hA3_eq])
            obtain ⟨wc, hwcW, hucwc, hwcb⟩ := hboth_w hucU hsuc hic_w b3 (by dsimp; simp [hA3_eq])
            exact d3_R6 tri no4 no8 hp3 hp4 hp34 hubU hucU hub_c (by rw [hB2_3]; simp) (by rw [hB2_3]; simp) ha3b3 (mem_filter.mp hwbW).1 (mem_filter.mp hwcW).1 hubwb hwba hucwc hwcb
        have hw_ne_of_u : ∀ {ux uy wx wy : V}, ux ∈ U → uy ∈ U → ux ≠ uy →
            wx ∈ W → wy ∈ W → M.Adj ux wx → M.Adj uy wy → wx ≠ wy := by
          intro ux uy wx wy hux huy hne hwxW _ h1 h2 heq
          subst heq
          have hU1 := (hW_struct wx hwxW).1; rw [card_eq_one] at hU1; obtain ⟨u0, hu0⟩ := hU1
          have hx0 : ux = u0 := mem_singleton.mp (hu0 ▸ mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr h1.symm, hux⟩)
          have hy0 : uy = u0 := mem_singleton.mp (hu0 ▸ mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr h2.symm, huy⟩)
          exact hne (hx0.trans hy0.symm)
        have happly : ∀ {qi zi qj zj qk zk bj bk : V},
            qi ≠ qj → qi ≠ qk → qi ≠ p4 → qj ≠ qk → qj ≠ p4 → qk ≠ p4 →
            M.Adj x qi → M.Adj x qj → M.Adj x qk →
            zi ∈ B2 M x qi → ya ∈ (B2 M x qi).erase zi → yb ∈ (B2 M x qi).erase zi →
            zj ∈ B2 M x qj → bj ∈ (B2 M x qj).erase zj →
            zk ∈ B2 M x qk → bk ∈ (B2 M x qk).erase zk →
            M.Adj w zi → M.Adj w zj → M.Adj w zk →
            (∃ w3 ∈ W, M.Adj ub w3 ∧ M.Adj w3 bj) →
            (∃ w5 ∈ W, M.Adj uc w5 ∧ M.Adj w5 bk) →
            two_e3_branch M x p4 = 0 ∧ t_branch M x p4 = 0 := by
          intro qi zi qj zj qk zk bj bk hqij hqik hqi4 hqjk hqj4 hqk4 hxqi hxqj hxqk
            hzi hya' hyb' hzj hbj hzk hbk hwzi' hwzj' hwzk' ⟨w3, hw3W, hubw3, hw3bj⟩ ⟨w5, hw5W, hucw5, hw5bk⟩
          exact row4_branch4_zero tri no4 no8 no16 hqij hqik hqi4 hqjk hqj4 hqk4
            hxqi hxqj hxqk hxp4 hzi (mem_of_mem_erase hya') (mem_of_mem_erase hyb')
            (Ne.symm (mem_erase.mp hya').1) (Ne.symm (mem_erase.mp hyb').1)
            hzj (mem_of_mem_erase hbj) (Ne.symm (mem_erase.mp hbj).1)
            hzk (mem_of_mem_erase hbk) hB4 hua_b hua_c hub_c hw hwzi' hwzj' hwzk'
            huaya (mem_filter.mp hw1W).1 (mem_filter.mp hw1W).2.1 huaw1.symm hw1yb
            (mem_filter.mp hw3W).1 (mem_filter.mp hw3W).2.1 hubw3.symm hw3bj
            (mem_filter.mp hw5W).1 (mem_filter.mp hw5W).2.1 hucw5.symm hw5bk
            (hw_ne_of_u huaU hubU hua_b hw1W hw3W huaw1 hubw3)
            (hw_ne_of_u huaU hucU hua_c hw1W hw5W huaw1 hucw5)
            (hw_ne_of_u hubU hucU hub_c hw3W hw5W hubw3 hucw5)
        have ha1_A1 : a1 ∈ (B2 M x p1).erase z1 := by change a1 ∈ A1; rw [hA1_eq]; simp
        have ha2_A2 : a2 ∈ (B2 M x p2).erase z2 := by change a2 ∈ A2; rw [hA2_eq]; simp
        have ha3_A3 : a3 ∈ (B2 M x p3).erase z3 := by change a3 ∈ A3; rw [hA3_eq]; simp
        have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i => by fin_cases i <;> simp
        rcases hfin3 ia with rfl | rfl | rfl
        · simp only [ite_true] at hya_Ai hyb_Ai
          rcases hfin3 ib with rfl | rfl | rfl
          · exact absurd rfl hiab
          · rcases hfin3 ic with rfl | rfl | rfl
            · exact absurd rfl hiac
            · exact absurd rfl hibc
            · exact happly hp12 hp13 hp14 hp23 hp24 hp34 hxp1 hxp2 hxp3 hz1 hya_Ai hyb_Ai hz2 ha2_A2 hz3 ha3_A3 hwz1 hwz2 hwz3 (hboth_w hubU hsub hib_w a2 (by simp [hA2_eq])) (hboth_w hucU hsuc hic_w a3 (by simp [hA3_eq]))
          · rcases hfin3 ic with rfl | rfl | rfl
            · exact absurd rfl hiac
            · exact happly hp13 hp12 hp14 hp23.symm hp34 hp24 hxp1 hxp3 hxp2 hz1 hya_Ai hyb_Ai hz3 ha3_A3 hz2 ha2_A2 hwz1 hwz3 hwz2 (hboth_w hubU hsub hib_w a3 (by simp [hA3_eq])) (hboth_w hucU hsuc hic_w a2 (by simp [hA2_eq]))
            · exact absurd rfl hibc
        · simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true] at hya_Ai hyb_Ai
          rcases hfin3 ib with rfl | rfl | rfl
          · rcases hfin3 ic with rfl | rfl | rfl
            · exact absurd rfl hibc
            · exact absurd rfl hiac
            · exact happly hp12.symm hp23 hp24 hp13 hp14 hp34 hxp2 hxp1 hxp3 hz2 hya_Ai hyb_Ai hz1 ha1_A1 hz3 ha3_A3 hwz2 hwz1 hwz3 (hboth_w hubU hsub hib_w a1 (by simp [hA1_eq])) (hboth_w hucU hsuc hic_w a3 (by simp [hA3_eq]))
          · exact absurd rfl hiab
          · rcases hfin3 ic with rfl | rfl | rfl
            · exact happly hp23 hp12.symm hp24 hp13.symm hp34 hp14 hxp2 hxp3 hxp1 hz2 hya_Ai hyb_Ai hz3 ha3_A3 hz1 ha1_A1 hwz2 hwz3 hwz1 (hboth_w hubU hsub hib_w a3 (by simp [hA3_eq])) (hboth_w hucU hsuc hic_w a1 (by simp [hA1_eq]))
            · exact absurd rfl hiac
            · exact absurd rfl hibc
        · simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false] at hya_Ai hyb_Ai
          rcases hfin3 ib with rfl | rfl | rfl
          · rcases hfin3 ic with rfl | rfl | rfl
            · exact absurd rfl hibc
            · exact happly hp13.symm hp23.symm hp34 hp12 hp14 hp24 hxp3 hxp1 hxp2 hz3 hya_Ai hyb_Ai hz1 ha1_A1 hz2 ha2_A2 hwz3 hwz1 hwz2 (hboth_w hubU hsub hib_w a1 (by simp [hA1_eq])) (hboth_w hucU hsuc hic_w a2 (by simp [hA2_eq]))
            · exact absurd rfl hiac
          · rcases hfin3 ic with rfl | rfl | rfl
            · exact happly hp23.symm hp13.symm hp34 hp12.symm hp24 hp14 hxp3 hxp2 hxp1 hz3 hya_Ai hyb_Ai hz2 ha2_A2 hz1 ha1_A1 hwz3 hwz2 hwz1 (hboth_w hubU hsub hib_w a2 (by simp [hA2_eq])) (hboth_w hucU hsuc hic_w a1 (by simp [hA1_eq]))
            · exact absurd rfl hibc
            · exact absurd rfl hiac
          · exact absurd rfl hiab
      have heU : e u1 + e u2 + e u3 = 1 := by
        have : e2 = e u1 + e u2 + e u3 := by
          dsimp only [e2]; rw [hB2_4, sum_insert (by simp [hu12, hu13]), sum_insert (by simp [hu23]), sum_singleton]; omega
        omega
      have hsU : s u1 + s u2 + s u3 = 5 := by
        have : ∑ u ∈ U, s u = s u1 + s u2 + s u3 := by
          rw [hB2_4, sum_insert (by simp [hu12, hu13]), sum_insert (by simp [hu23]), sum_singleton]; omega
        omega
      have h1 := hes_le2 u1 hu1U; have h2 := hes_le2 u2 hu2U; have h3 := hes_le2 u3 hu3U
      by_cases he1 : e u1 = 1
      · exact hkill4 hB2_4 hu12 hu13 hu23 he1 (by omega) (by omega) (by omega)
      · by_cases he2' : e u2 = 1
        · have hB2_4' : B2 M x p4 = {u2, u1, u3} := by
            change U = _; rw [hB2_4]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
          exact hkill4 hB2_4' hu12.symm hu23 hu13 he2' (by omega) (by omega) (by omega)
        · have he3 : e u3 = 1 := by omega
          have hB2_4' : B2 M x p4 = {u3, u1, u2} := by
            change U = _; rw [hB2_4]; ext z; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
          exact hkill4 hB2_4' hu13.symm hu23.symm hu12 he3 (by omega) (by omega) (by omega)
    have harith := d3_arith_row4 (by omega : s1 ≤ 6) (by omega : s2 ≤ 6) (by omega : s3 ≤ 6) (by omega : s1 + s2 + s3 = 12)
    dsimp only [s1, s2, s3] at harith
    omega
  · have harith := d3_arith_non_row4 he2_le2 hK_le6 he2_2_W hrow4
      (by omega : s1 ≤ 6) (by omega : s2 ≤ 6) (by omega : s3 ≤ 6) hsumA hsumU
    dsimp only [s1, s2, s3, s4] at harith
    omega

end Theta333BallClosure

theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ M _ S6 _hlo hhi hreg hno4 hno8 _hnbip htri _hC6 _hC5 hno7 _hdense _hE12 _htheta _hsum hth3
  by_contra hno
  have hno16 : ¬ cycleGraph 16 ⊑ M := fun h => hno (Or.inl h)
  obtain ⟨x, w, p1, p2, p3, z1, z2, z3, _hxw, hnxw, hp12, hp13, hp23,
    hxp1, hp1z1, hz1w, hxp2, hp2z2, hz2w, hxp3, hp3z3, hz3w⟩ := hth3
  have hz1x : z1 ≠ x := fun h => hnxw (h ▸ hz1w)
  have hz2x : z2 ≠ x := fun h => hnxw (h ▸ hz2w)
  have hz3x : z3 ≠ x := fun h => hnxw (h ▸ hz3w)
  have hz1 : z1 ∈ B2 M x p1 := mem_erase.mpr ⟨hz1x, (M.mem_neighborFinset _ _).mpr hp1z1⟩
  have hz2 : z2 ∈ B2 M x p2 := mem_erase.mpr ⟨hz2x, (M.mem_neighborFinset _ _).mpr hp2z2⟩
  have hz3 : z3 ∈ B2 M x p3 := mem_erase.mpr ⟨hz3x, (M.mem_neighborFinset _ _).mpr hp3z3⟩
  have hp1 : p1 ∈ L1 M x := mem_L1.mpr hxp1
  have hp2 : p2 ∈ L1 M x := mem_L1.mpr hxp2
  have hp3 : p3 ∈ L1 M x := mem_L1.mpr hxp3
  have hsub3 : ({p1, p2, p3} : Finset V) ⊆ L1 M x := by
    intro p hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hrem_pos : 0 < (L1 M x \ {p1, p2, p3}).card := by
    rw [card_sdiff, inter_eq_left.mpr hsub3, card_L1 hreg x]; simp [hp12, hp13, hp23]
  obtain ⟨p4, hp4_mem⟩ := Finset.card_pos.mp hrem_pos
  have hp4 : p4 ∈ L1 M x := (mem_sdiff.mp hp4_mem).1
  have hxp4 : M.Adj x p4 := mem_L1.mp hp4
  have hp4_not := (mem_sdiff.mp hp4_mem).2
  simp only [mem_insert, mem_singleton, not_or] at hp4_not
  have hp14 : p1 ≠ p4 := Ne.symm hp4_not.1
  have hp24 : p2 ≠ p4 := Ne.symm hp4_not.2.1
  have hp34 : p3 ≠ p4 := Ne.symm hp4_not.2.2
  have hL1 : L1 M x = {p1, p2, p3, p4} := by
    have hsub4 : ({p1, p2, p3, p4} : Finset V) ⊆ L1 M x := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption
    have h4 : ({p1, p2, p3, p4} : Finset V).card = 4 := by simp [hp12, hp13, hp14, hp23, hp24, hp34]
    exact (eq_of_subset_of_card_le hsub4 (by rw [card_L1 hreg x, h4])).symm
  by_cases hwL2 : w ∈ L2 M x
  · obtain ⟨p, hp, hwp⟩ := mem_biUnion.mp hwL2
    rw [hL1] at hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with hp | hp | hp | hp
    · rw [hp] at hwp; exact htri p1 z1 w hp1z1 hz1w ((M.mem_neighborFinset _ _).mp (mem_erase.mp hwp).2).symm
    · rw [hp] at hwp; exact htri p2 z2 w hp2z2 hz2w ((M.mem_neighborFinset _ _).mp (mem_erase.mp hwp).2).symm
    · rw [hp] at hwp; exact htri p3 z3 w hp3z3 hz3w ((M.mem_neighborFinset _ _).mp (mem_erase.mp hwp).2).symm
    · rw [hp] at hwp
      exact no_theta333_w_in_L2 hhi hreg htri hno4 hno7 hno8
        hp12 hp13 hp14 hp23 hp24 hp34 hxp1 hxp2 hxp3 hxp4 hz1 hz2 hz3 hwp hz1w.symm hz2w.symm hz3w.symm
  · have hwL3 : w ∈ L3 M x := mem_L3_iff.mpr ⟨⟨z1, mem_biUnion.mpr ⟨p1, hp1, hz1⟩, hz1w⟩,
      fun hw1 => hnxw (mem_L1.mp hw1), hwL2⟩
    by_cases h4w : ∃ z4 ∈ B2 M x p4, M.Adj w z4
    · obtain ⟨z4, hz4, hwz4⟩ := h4w
      exact no_theta333_w_in_L3_d4 hhi hreg htri hno4 hno7 hno8
        hp12 hp13 hp14 hp23 hp24 hp34 hxp1 hxp2 hxp3 hxp4 hz1 hz2 hz3 hz4 hwL3
        hz1w.symm hz2w.symm hz3w.symm hwz4
    · push Not at h4w
      exact no_theta333_w_in_L3_d3 hhi hreg htri hno4 hno7 hno8 hno16
        hp12 hp13 hp14 hp23 hp24 hp34 hxp1 hxp2 hxp3 hxp4 hz1 hz2 hz3 hwL3
        hz1w.symm hz2w.symm hz3w.symm h4w

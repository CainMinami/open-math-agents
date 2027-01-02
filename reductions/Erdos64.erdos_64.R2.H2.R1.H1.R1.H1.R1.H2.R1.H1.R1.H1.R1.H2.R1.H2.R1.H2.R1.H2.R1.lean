import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- PROVENANCE by Odysseus, 2027-01-01
-- Reduction Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Splits the C9 Theta(3,3,3) tail leaf into 4 child lemmas:
--   H1 (se0): |E_coll| = 0 -> two_e3 <= 26 (EO)
--   H2 (B1):  2 <= |E_coll| <= 4, spread -> cross-branch + w + extra L3 edges <= 6 (Aslan)
--   H3 (B2):  5 <= |E_coll| -> cross-branch + w + extra L3 edges <= 3 (Marcellus)
--   H4 (Regime A): 1 <= |E_coll|, all extra collisions hit one Theta-branch -> False (Odysseus)
-- Proves d2(w) = 4 (Theta(3,3,3,3)) closure and the exhaustive d2(w) = 3 case split in the parent.
-- Reuses Aslan's shared radius-4 ball-size identity and ~C8 L4-collision branch decomposition.

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

section SharedBallIdentity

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
-- Section 3 (Shared ¬C8 part): L4 collisions stay in one branch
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


end SharedBallIdentity


-- ============================================================
-- Section 4 (Odysseus): ¬C5 consequences (e2 = 0, w ∈ L3, L3-L3 C5/C8 lemmas)
-- ============================================================

section C5AndThetaPole

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

private lemma fiveWithoutTriangles
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (v : Fin 5 → V) (edge : ∀ i : Fin 5, M.Adj (v i) (v (i + 1)))
    (turn : ∀ i : Fin 5, v i ≠ v (i + 2)) :
    cycleGraph 5 ⊑ M := by
  have cases5 : ∀ i j : Fin 5, i ≠ j →
      j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by decide
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    rcases cases5 i j hne with rfl | rfl | rfl | rfl
    · exact (edge i).ne hij
    · exact (edge j).ne hij.symm
    · exact turn i hij
    · exact turn j hij.symm
  exact cycle_of_fn v hinj edge (by decide)

private lemma c5_of_5
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    {v0 v1 v2 v3 v4 : V}
    (e01 : M.Adj v0 v1) (e12 : M.Adj v1 v2) (e23 : M.Adj v2 v3)
    (e34 : M.Adj v3 v4) (e40 : M.Adj v4 v0)
    (t02 : v0 ≠ v2) (t13 : v1 ≠ v3) (t24 : v2 ≠ v4) (t30 : v3 ≠ v0) (t41 : v4 ≠ v1) :
    cycleGraph 5 ⊑ M := by
  let v : Fin 5 → V := ![v0, v1, v2, v3, v4]
  apply fiveWithoutTriangles tri v
  · intro i; fin_cases i <;> simpa [v] using ‹_›
  · intro i; fin_cases i <;> simpa [v] using ‹_›

private lemma L2_not_adj_L2
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no5 : ¬ cycleGraph 5 ⊑ M) {x y1 y2 : V}
    (hy1 : y1 ∈ L2 M x) (hy2 : y2 ∈ L2 M x) : ¬ M.Adj y1 y2 := by
  intro hadj
  obtain ⟨p1, hxp1, hp1y1, hy1x⟩ := mem_L2.mp hy1
  obtain ⟨p2, hxp2, hp2y2, hy2x⟩ := mem_L2.mp hy2
  by_cases hp : p1 = p2
  · subst hp
    exact tri p1 y1 y2 hp1y1 hadj hp2y2.symm
  · have hy1p2 : y1 ≠ p2 := by
      intro h; subst h; exact tri x p1 y1 hxp1 hp1y1 hxp2.symm
    have hy2p1 : y2 ≠ p1 := by
      intro h; subst h; exact tri x p2 y2 hxp2 hp2y2 hxp1.symm
    exact no5 (c5_of_5 tri hxp1 hp1y1 hadj hp2y2.symm hxp2.symm
      hy1x.symm hy2p1.symm hy1p2 hy2x (Ne.symm hp))

private lemma two_e2_eq_zero
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no5 : ¬ cycleGraph 5 ⊑ M) (x : V) :
    two_e2 M x = 0 := by
  unfold two_e2
  apply Finset.sum_eq_zero
  intro y hy
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [mem_inter, M.mem_neighborFinset] at hz
  exact L2_not_adj_L2 tri no5 hy hz.2 hz.1

private lemma theta_pole_mem_L3
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no5 : ¬ cycleGraph 5 ⊑ M) {x w : V}
    (hnw : ¬ M.Adj x w)
    (h3 : 3 ≤ (Finset.univ.filter fun z => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧ M.Adj z w).card) :
    w ∈ L3 M x ∧ 3 ≤ d2 M x w := by
  set D := Finset.univ.filter fun z => z ≠ x ∧ (∃ p, M.Adj x p ∧ M.Adj p z) ∧ M.Adj z w
  have hDsub : D ⊆ M.neighborFinset w ∩ L2 M x := by
    intro z hz
    obtain ⟨_, hzx, ⟨p, hxp, hpz⟩, hzw⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hzw.symm, mem_L2.mpr ⟨p, hxp, hpz, hzx⟩⟩
  have hd2 : 3 ≤ d2 M x w := h3.trans (card_le_card hDsub)
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < D.card)
  have hz' := hDsub hz
  rw [mem_inter, M.mem_neighborFinset] at hz'
  have hw_not_L1 : w ∉ L1 M x := fun h => hnw (mem_L1.mp h)
  have hw_not_L2 : w ∉ L2 M x := fun h => L2_not_adj_L2 tri no5 hz'.2 h hz'.1.symm
  exact ⟨mem_L3_iff.mpr ⟨⟨z, hz'.2, hz'.1.symm⟩, hw_not_L1, hw_not_L2⟩, hd2⟩

private lemma no_same_branch_L3_adj
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no5 : ¬ cycleGraph 5 ⊑ M) {x p y1 y2 u v : V}
    (hxp : M.Adj x p) (hy1 : y1 ∈ B2 M x p) (hy2 : y2 ∈ B2 M x p)
    (hu : u ∈ L3 M x) (hv : v ∈ L3 M x)
    (hy1u : M.Adj y1 u) (hy2v : M.Adj y2 v) : ¬ M.Adj u v := by
  intro huv
  have hp1 : M.Adj p y1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy1).2
  have hp2 : M.Adj p y2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy2).2
  by_cases hy : y1 = y2
  · subst hy; exact tri y1 u v hy1u huv hy2v.symm
  · have hup : u ≠ p := fun h => by subst h; exact (mem_L3_iff.mp hu).2.1 (mem_L1.mpr hxp)
    have hvp : v ≠ p := fun h => by subst h; exact (mem_L3_iff.mp hv).2.1 (mem_L1.mpr hxp)
    have huy2 : u ≠ y2 := fun h => by
      subst h; exact (mem_L3_iff.mp hu).2.2 (mem_L2.mpr ⟨p, hxp, hp2, (mem_erase.mp hy2).1⟩)
    have hvy1 : v ≠ y1 := fun h => by
      subst h; exact (mem_L3_iff.mp hv).2.2 (mem_L2.mpr ⟨p, hxp, hp1, (mem_erase.mp hy1).1⟩)
    exact no5 (c5_of_5 tri hp1 hy1u huv hy2v.symm hp2.symm hup.symm hvy1.symm huy2 hvp (Ne.symm hy))

private lemma L3_single_target_branch
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x r s1 s2 y1 y2 p1 p2 : V}
    (hr : r ∈ L3 M x) (hs1 : s1 ∈ L3 M x) (hs2 : s2 ∈ L3 M x)
    (hs1s2 : s1 ≠ s2)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x)
    (hy1 : y1 ∈ B2 M x p1) (hy2 : y2 ∈ B2 M x p2)
    (hrs1 : M.Adj r s1) (hrs2 : M.Adj r s2)
    (hy1s1 : M.Adj y1 s1) (hy2s2 : M.Adj y2 s2) :
    p1 = p2 := by
  by_contra hne
  have hxp1 : M.Adj x p1 := mem_L1.mp hp1
  have hxp2 : M.Adj x p2 := mem_L1.mp hp2
  have hp1y1 : M.Adj p1 y1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy1).2
  have hp2y2 : M.Adj p2 y2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy2).2
  have hy1L2 : y1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hy1⟩
  have hy2L2 : y2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hy2⟩
  have hrp1 : r ≠ p1 := fun h => by subst h; exact (mem_L3_iff.mp hr).2.1 hp1
  have hrp2 : r ≠ p2 := fun h => by subst h; exact (mem_L3_iff.mp hr).2.1 hp2
  have hry1 : r ≠ y1 := fun h => by subst h; exact (mem_L3_iff.mp hr).2.2 hy1L2
  have hry2 : r ≠ y2 := fun h => by subst h; exact (mem_L3_iff.mp hr).2.2 hy2L2
  have hs1p1 : s1 ≠ p1 := fun h => by subst h; exact (mem_L3_iff.mp hs1).2.1 hp1
  have hs2p2 : s2 ≠ p2 := fun h => by subst h; exact (mem_L3_iff.mp hs2).2.1 hp2
  exact c8_of_8 tri no4 no8 hxp1 hp1y1 hy1s1 hrs1.symm hrs2 hy2s2.symm hp2y2.symm hxp2.symm
    (mem_erase.mp hy1).1.symm hs1p1.symm hry1.symm hs1s2 hry2 hs2p2 (mem_erase.mp hy2).1 (Ne.symm hne)

private lemma L3_no_two_in_same_L2_parent
    (no4 : ¬ cycleGraph 4 ⊑ M) {r s1 s2 y : V}
    (hs1s2 : s1 ≠ s2) (hry : r ≠ y)
    (hrs1 : M.Adj r s1) (hrs2 : M.Adj r s2)
    (hys1 : M.Adj y s1) (hys2 : M.Adj y s2) : False :=
  no4 (shortSquare hrs1 hys1.symm hys2 hrs2.symm hry hs1s2)

private lemma L3_single_target_or_single_source
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x pi pj u v1 v2 r1 r2 s1 s2 : V}
    (hpi : pi ∈ L1 M x) (hpj : pj ∈ L1 M x)
    (hu : u ∈ B2 M x pi) (hv1 : v1 ∈ B2 M x pj) (hv2 : v2 ∈ B2 M x pj)
    (hv12 : v1 ≠ v2)
    (hr1 : r1 ∈ L3 M x) (hr2 : r2 ∈ L3 M x) (hr12 : r1 ≠ r2)
    (hs1 : s1 ∈ L3 M x) (hs2 : s2 ∈ L3 M x)
    (hur1 : M.Adj u r1) (hur2 : M.Adj u r2)
    (hv1s1 : M.Adj v1 s1) (hv2s2 : M.Adj v2 s2)
    (h1 : M.Adj r1 s1) (h2 : M.Adj r2 s2) : False := by
  have hpjv1 : M.Adj pj v1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hv1).2
  have hpjv2 : M.Adj pj v2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hv2).2
  have huL2 : u ∈ L2 M x := mem_biUnion.mpr ⟨pi, hpi, hu⟩
  have hv1L2 : v1 ∈ L2 M x := mem_biUnion.mpr ⟨pj, hpj, hv1⟩
  have hv2L2 : v2 ∈ L2 M x := mem_biUnion.mpr ⟨pj, hpj, hv2⟩
  have hs1p : s1 ≠ pj := fun h => by subst h; exact (mem_L3_iff.mp hs1).2.1 hpj
  have hs2p : s2 ≠ pj := fun h => by subst h; exact (mem_L3_iff.mp hs2).2.1 hpj
  have hr1v1 : r1 ≠ v1 := fun h => by subst h; exact (mem_L3_iff.mp hr1).2.2 hv1L2
  have hr2v2 : r2 ≠ v2 := fun h => by subst h; exact (mem_L3_iff.mp hr2).2.2 hv2L2
  have hs1u : s1 ≠ u := fun h => by subst h; exact (mem_L3_iff.mp hs1).2.2 huL2
  have hs2u : s2 ≠ u := fun h => by subst h; exact (mem_L3_iff.mp hs2).2.2 huL2
  have hs12 : s1 ≠ s2 := fun h => by
    subst h; exact no4 (shortSquare hpjv1 hv1s1 hv2s2.symm hpjv2.symm hs1p.symm hv12)
  exact c8_of_8 tri no4 no8 hur1 h1 hv1s1.symm hpjv1.symm hpjv2 hv2s2 h2.symm hur2.symm
    hs1u.symm hr1v1 hs1p hv12 hs2p.symm hr2v2.symm hs2u hr12.symm

-- ============================================================
-- Section 5 (Odysseus): Universal single-branch t_branch bound (¬C3, ¬C4, ¬C8)
-- ============================================================

private lemma Qbranch_at_most_one_per_C3
    (no4 : ¬ cycleGraph 4 ⊑ M) {x p y v u1 u2 : V}
    (hp : p ∈ L1 M x) (hy : y ∈ B2 M x p) (hv : v ∈ Qbranch M x p)
    (hu1 : u1 ∈ C3 M x y) (hu2 : u2 ∈ C3 M x y)
    (h1 : M.Adj v u1) (h2 : M.Adj v u2) : u1 = u2 := by
  by_contra hne
  have hv4 : v ∈ L4 M x := (mem_filter.mp hv).1
  have hyL2 : y ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hy⟩
  have hvy : v ≠ y := fun h => by subst h; exact (mem_L4_iff.mp hv4).2.1 hyL2
  exact no4 (shortSquare h1 (mem_filter.mp hu1).2.1.symm (mem_filter.mp hu2).2.1 h2.symm hvy hne)

private lemma Qbranch_d3_le_3
    (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M) {x p v : V}
    (hp : p ∈ L1 M x) (hv : v ∈ Qbranch M x p) : d3 M x v ≤ 3 := by
  have hsub : M.neighborFinset v ∩ L3 M x ⊆ B3 M x p := fun u hu => (mem_filter.mp hv).2.2 u hu
  have hcard : (M.neighborFinset v ∩ L3 M x).card ≤ (B2 M x p).card := by
    have hfin : ∀ y ∈ B2 M x p, ((M.neighborFinset v ∩ L3 M x) ∩ C3 M x y).card ≤ 1 := by
      intro y hy
      rw [Finset.card_le_one]
      intro u1 hu1 u2 hu2
      rw [mem_inter, mem_inter, M.mem_neighborFinset] at hu1 hu2
      exact Qbranch_at_most_one_per_C3 no4 hp hy hv hu1.2 hu2.2 hu1.1.1 hu2.1.1
    have heq : M.neighborFinset v ∩ L3 M x =
        (B2 M x p).biUnion (fun y => (M.neighborFinset v ∩ L3 M x) ∩ C3 M x y) := by
      ext u; simp only [mem_biUnion, mem_inter]
      constructor
      · intro hu
        obtain ⟨y, hy, huy⟩ := mem_biUnion.mp (hsub (mem_inter.mpr hu))
        exact ⟨y, hy, hu, huy⟩
      · rintro ⟨_, _, hu, _⟩; exact hu
    calc (M.neighborFinset v ∩ L3 M x).card
        ≤ ∑ y ∈ B2 M x p, ((M.neighborFinset v ∩ L3 M x) ∩ C3 M x y).card := by
          conv_lhs => rw [heq]
          exact card_biUnion_le
      _ ≤ ∑ _y ∈ B2 M x p, 1 := Finset.sum_le_sum hfin
      _ = (B2 M x p).card := by simp
  rw [card_B2 reg hp] at hcard
  exact hcard

private lemma Qbranch_d3_three_unique
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p v v' : V} (hp : p ∈ L1 M x)
    (hv : v ∈ Qbranch M x p) (hv' : v' ∈ Qbranch M x p)
    (hd3 : d3 M x v = 3) : v' = v := by
  by_contra hne
  obtain ⟨y1, y2, y3, h12, h13, h23, hB2⟩ := card_three_eq (card_B2 reg hp)
  have hy1 : y1 ∈ B2 M x p := by rw [hB2]; simp
  have hy2 : y2 ∈ B2 M x p := by rw [hB2]; simp
  have hy3 : y3 ∈ B2 M x p := by rw [hB2]; simp
  -- Every y ∈ B2 M x p has a unique neighbor of v in C3 M x y
  have hv_hits : ∀ y ∈ B2 M x p, ∃ u ∈ C3 M x y, M.Adj v u := by
    intro y hy
    by_contra hno
    push Not at hno
    have hsub : M.neighborFinset v ∩ L3 M x ⊆ ((B2 M x p).erase y).biUnion (C3 M x) := by
      intro u hu
      obtain ⟨y', hy', huy'⟩ := mem_biUnion.mp ((mem_filter.mp hv).2.2 u hu)
      refine mem_biUnion.mpr ⟨y', mem_erase.mpr ⟨?_, hy'⟩, huy'⟩
      intro heq; subst heq
      exact hno u huy' ((M.mem_neighborFinset _ _).mp (mem_inter.mp hu).1)
    have hle : (M.neighborFinset v ∩ L3 M x).card ≤ ((B2 M x p).erase y).card := by
      have heq : M.neighborFinset v ∩ L3 M x =
          ((B2 M x p).erase y).biUnion (fun y' => (M.neighborFinset v ∩ L3 M x) ∩ C3 M x y') := by
        ext u; simp only [mem_biUnion, mem_inter]
        constructor
        · intro hu; obtain ⟨y', hy', huy'⟩ := mem_biUnion.mp (hsub (mem_inter.mpr hu)); exact ⟨y', hy', hu, huy'⟩
        · rintro ⟨_, _, hu, _⟩; exact hu
      calc (M.neighborFinset v ∩ L3 M x).card
          ≤ ∑ y' ∈ (B2 M x p).erase y, ((M.neighborFinset v ∩ L3 M x) ∩ C3 M x y').card := by
            conv_lhs => rw [heq]
            exact card_biUnion_le
        _ ≤ ∑ _y' ∈ (B2 M x p).erase y, 1 := Finset.sum_le_sum fun y' hy' => by
            rw [Finset.card_le_one]
            intro a ha b hb
            rw [mem_inter, mem_inter, M.mem_neighborFinset] at ha hb
            exact Qbranch_at_most_one_per_C3 no4 hp (mem_erase.mp hy').2 hv ha.2 hb.2 ha.1.1 hb.1.1
        _ = ((B2 M x p).erase y).card := by simp
    have : ((B2 M x p).erase y).card = 2 := by rw [card_erase_of_mem hy, card_B2 reg hp]
    dsimp [d3] at hd3; omega
  -- v' has two distinct neighbors w1, w2 in distinct C3(ya), C3(yb)
  have hd3' : 2 ≤ (M.neighborFinset v' ∩ L3 M x).card := (mem_filter.mp hv').2.1
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (M.neighborFinset v' ∩ L3 M x).card)
  obtain ⟨ya, hya, hw1a⟩ := mem_biUnion.mp ((mem_filter.mp hv').2.2 w1 hw1)
  obtain ⟨yb, hyb, hw2b⟩ := mem_biUnion.mp ((mem_filter.mp hv').2.2 w2 hw2)
  have hv'w1 : M.Adj v' w1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hw1).1
  have hv'w2 : M.Adj v' w2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hw2).1
  have hyab : ya ≠ yb := by
    intro h; subst h
    exact hw12 (Qbranch_at_most_one_per_C3 no4 hp hya hv' hw1a hw2b hv'w1 hv'w2)
  -- Pick the third element yc ∈ B2 M x p  {ya, yb}
  have hcard_ab : ({ya, yb} : Finset V).card = 2 := card_pair hyab
  have hsub_ab : ({ya, yb} : Finset V) ⊆ B2 M x p := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
  have hpos_c : 0 < (B2 M x p \ {ya, yb}).card := by
    rw [card_sdiff, inter_eq_left.mpr hsub_ab, card_B2 reg hp, hcard_ab]; omega
  obtain ⟨yc, hyc_mem⟩ := card_pos.mp hpos_c
  rw [mem_sdiff, mem_insert, mem_singleton] at hyc_mem
  obtain ⟨hyc, hyc_ne⟩ := hyc_mem
  push Not at hyc_ne
  obtain ⟨hyca, hycb⟩ := hyc_ne
  obtain ⟨ua, hua, hvua⟩ := hv_hits ya hya
  obtain ⟨ub, hub, hvub⟩ := hv_hits yb hyb
  obtain ⟨uc, huc, hvuc⟩ := hv_hits yc hyc
  -- Useful adjacency and distinctness facts
  have hv4 : v ∈ L4 M x := (mem_filter.mp hv).1
  have hv'4 : v' ∈ L4 M x := (mem_filter.mp hv').1
  have hyaL2 : ya ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hya⟩
  have hybL2 : yb ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hyb⟩
  have hycL2 : yc ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hyc⟩
  have hpya : M.Adj p ya := (M.mem_neighborFinset _ _).mp (mem_erase.mp hya).2
  have hpyb : M.Adj p yb := (M.mem_neighborFinset _ _).mp (mem_erase.mp hyb).2
  have hpyc : M.Adj p yc := (M.mem_neighborFinset _ _).mp (mem_erase.mp hyc).2
  have hyaua : M.Adj ya ua := (mem_filter.mp hua).2.1
  have hybub : M.Adj yb ub := (mem_filter.mp hub).2.1
  have hycuc : M.Adj yc uc := (mem_filter.mp huc).2.1
  have hyaw1 : M.Adj ya w1 := (mem_filter.mp hw1a).2.1
  have hybw2 : M.Adj yb w2 := (mem_filter.mp hw2b).2.1
  have hvp : v ≠ p := fun h => by subst h; exact Finset.disjoint_left.mp (L4_disjoint_L1 tri x) hv4 hp
  have hv'p : v' ≠ p := fun h => by subst h; exact Finset.disjoint_left.mp (L4_disjoint_L1 tri x) hv'4 hp
  have hvya : v ≠ ya := fun h => by subst h; exact (mem_L4_iff.mp hv4).2.1 hyaL2
  have hvyb : v ≠ yb := fun h => by subst h; exact (mem_L4_iff.mp hv4).2.1 hybL2
  have hvyc : v ≠ yc := fun h => by subst h; exact (mem_L4_iff.mp hv4).2.1 hycL2
  have hv'ya : v' ≠ ya := fun h => by subst h; exact (mem_L4_iff.mp hv'4).2.1 hyaL2
  have hv'yb : v' ≠ yb := fun h => by subst h; exact (mem_L4_iff.mp hv'4).2.1 hybL2
  have huap : ua ≠ p := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hua).1).2.1 hp
  have hubp : ub ≠ p := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hub).1).2.1 hp
  have hucp : uc ≠ p := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp huc).1).2.1 hp
  have hw1p : w1 ≠ p := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hw1a).1).2.1 hp
  have hw2p : w2 ≠ p := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hw2b).1).2.1 hp
  have hua_ub : ua ≠ ub := fun h => by subst h; exact hyab (C3_unique_parent hyaL2 hybL2 hua hub)
  have hua_uc : ua ≠ uc := fun h => by subst h; exact hyca.symm (C3_unique_parent hyaL2 hycL2 hua huc)
  have hub_uc : ub ≠ uc := fun h => by subst h; exact hycb.symm (C3_unique_parent hybL2 hycL2 hub huc)
  by_cases h1 : w1 = ua
  · by_cases h2 : w2 = ub
    · subst h1; subst h2
      exact no4 (shortSquare hvua hv'w1.symm hv'w2 hvub.symm (Ne.symm hne) hua_ub)
    · subst h1
      -- C8: p - yb - w2 - v' - ua - v - uc - yc - p
      exact c8_of_8 tri no4 no8 hpyb hybw2 hv'w2.symm hv'w1 hvua.symm hvuc hycuc.symm hpyc.symm
        hw2p.symm hv'yb.symm hw12.symm hne hua_uc hvyc hucp hycb
  · by_cases h2 : w2 = ub
    · subst h2
      -- C8: p - ya - w1 - v' - ub - v - uc - yc - p
      exact c8_of_8 tri no4 no8 hpya hyaw1 hv'w1.symm hv'w2 hvub.symm hvuc hycuc.symm hpyc.symm
        hw1p.symm hv'ya.symm hw12 hne hub_uc hvyc hucp hyca
    · -- C8: ya - ua - v - ub - yb - w2 - v' - w1 - ya
      have hua_w2 : ua ≠ w2 := fun h => by subst h; exact hyab (C3_unique_parent hyaL2 hybL2 hua hw2b)
      have hub_w1 : ub ≠ w1 := fun h => by subst h; exact hyab.symm (C3_unique_parent hybL2 hyaL2 hub hw1a)
      exact c8_of_8 tri no4 no8 hyaua hvua.symm hvub hybub.symm hybw2 hv'w2.symm hv'w1 hyaw1.symm
        hvya.symm hua_ub hvyb (Ne.symm h2) hv'yb.symm hw12.symm hv'ya h1


private lemma Qpair_is_star
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p ya yb : V} (hp : p ∈ L1 M x)
    (hya : ya ∈ B2 M x p) (hyb : yb ∈ B2 M x p) (hyab : ya ≠ yb)
    (Q : Finset V)
    (hQ : ∀ v ∈ Q, v ∈ Qbranch M x p ∧
      (∃ ua ∈ C3 M x ya, M.Adj v ua) ∧ (∃ ub ∈ C3 M x yb, M.Adj v ub)) :
    Q.card ≤ 3 ∧
    (Q.Nonempty → Q.card + 1 ≤ ((C3 M x ya ∪ C3 M x yb).filter fun u => ∃ v ∈ Q, M.Adj v u).card) := by
  have hyaL2 : ya ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hya⟩
  have hybL2 : yb ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hyb⟩
  -- Helper: any two v1, v2 ∈ Q must share a neighbor in C3(ya) or C3(yb), else C8!
  have hshare : ∀ v1 ∈ Q, ∀ v2 ∈ Q, ∀ ua1 ∈ C3 M x ya, ∀ ub1 ∈ C3 M x yb,
      ∀ ua2 ∈ C3 M x ya, ∀ ub2 ∈ C3 M x yb,
      M.Adj v1 ua1 → M.Adj v1 ub1 → M.Adj v2 ua2 → M.Adj v2 ub2 →
      ua1 = ua2 ∨ ub1 = ub2 := by
    intro v1 hv1 v2 hv2 ua1 hua1 ub1 hub1 ua2 hua2 ub2 hub2 h1a h1b h2a h2b
    by_contra hno; push Not at hno; obtain ⟨ha, hb⟩ := hno
    have hv14 : v1 ∈ L4 M x := (mem_filter.mp (hQ v1 hv1).1).1
    have hv24 : v2 ∈ L4 M x := (mem_filter.mp (hQ v2 hv2).1).1
    have hv1ya : v1 ≠ ya := fun h => by subst h; exact (mem_L4_iff.mp hv14).2.1 hyaL2
    have hv1yb : v1 ≠ yb := fun h => by subst h; exact (mem_L4_iff.mp hv14).2.1 hybL2
    have hv2ya : v2 ≠ ya := fun h => by subst h; exact (mem_L4_iff.mp hv24).2.1 hyaL2
    have hv2yb : v2 ≠ yb := fun h => by subst h; exact (mem_L4_iff.mp hv24).2.1 hybL2
    have h1ab : ua1 ≠ ub1 := fun h => by subst h; exact hyab (C3_unique_parent hyaL2 hybL2 hua1 hub1)
    have h2ab : ua2 ≠ ub2 := fun h => by subst h; exact hyab (C3_unique_parent hyaL2 hybL2 hua2 hub2)
    have hv12 : v1 ≠ v2 := fun h => by
      subst h; exact ha (Qbranch_at_most_one_per_C3 no4 hp hya (hQ v1 hv1).1 hua1 hua2 h1a h2a)
    exact c8_of_8 tri no4 no8 (mem_filter.mp hua1).2.1 h1a.symm h1b (mem_filter.mp hub1).2.1.symm
      (mem_filter.mp hub2).2.1 h2b.symm h2a (mem_filter.mp hua2).2.1.symm
      hv1ya.symm h1ab hv1yb hb hv2yb.symm h2ab.symm hv2ya ha.symm
  -- Also |C3(y)| ≤ 3 for any y ∈ L2
  have hC3_le : ∀ y ∈ B2 M x p, (C3 M x y).card ≤ 3 := by
    intro y hy
    have hpy : M.Adj p y := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy).2
    have hsub : C3 M x y ⊆ (M.neighborFinset y).erase p := by
      intro u hu
      have hu' := mem_filter.mp hu
      refine mem_erase.mpr ⟨?_, (M.mem_neighborFinset _ _).mpr hu'.2.1⟩
      intro heq; subst heq; exact (mem_L3_iff.mp hu'.1).2.1 hp
    calc (C3 M x y).card ≤ ((M.neighborFinset y).erase p).card := card_le_card hsub
      _ = 3 := by rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr hpy.symm), M.card_neighborFinset_eq_degree, reg y]
  -- Case split on Q.Nonempty
  by_cases hne : Q.Nonempty
  · obtain ⟨v0, hv0⟩ := hne
    obtain ⟨ua0, hua0, h0a⟩ := (hQ v0 hv0).2.1
    obtain ⟨ub0, hub0, h0b⟩ := (hQ v0 hv0).2.2
    -- Either all v ∈ Q are adjacent to ua0, OR all v ∈ Q are adjacent to ub0!
    have hcenter : (∀ v ∈ Q, M.Adj v ua0) ∨ (∀ v ∈ Q, M.Adj v ub0) := by
      by_contra hboth; push Not at hboth
      obtain ⟨⟨v1, hv1, h1na⟩, ⟨v2, hv2, h2nb⟩⟩ := hboth
      obtain ⟨ua1, hua1, h1a⟩ := (hQ v1 hv1).2.1
      obtain ⟨ub1, hub1, h1b⟩ := (hQ v1 hv1).2.2
      obtain ⟨ua2, hua2, h2a⟩ := (hQ v2 hv2).2.1
      obtain ⟨ub2, hub2, h2b⟩ := (hQ v2 hv2).2.2
      have h1_eq : ub1 = ub0 := by
        rcases hshare v1 hv1 v0 hv0 ua1 hua1 ub1 hub1 ua0 hua0 ub0 hub0 h1a h1b h0a h0b with h | h
        · exfalso; subst h; exact h1na h1a
        · exact h
      have h2_eq : ua2 = ua0 := by
        rcases hshare v2 hv2 v0 hv0 ua2 hua2 ub2 hub2 ua0 hua0 ub0 hub0 h2a h2b h0a h0b with h | h
        · exact h
        · exfalso; subst h; exact h2nb h2b
      rcases hshare v1 hv1 v2 hv2 ua1 hua1 ub1 hub1 ua2 hua2 ub2 hub2 h1a h1b h2a h2b with h | h
      · rw [h, h2_eq] at h1a; exact h1na h1a
      · rw [← h, h1_eq] at h2b; exact h2nb h2b
    set S := (C3 M x ya ∪ C3 M x yb).filter fun u => ∃ v ∈ Q, M.Adj v u
    rcases hcenter with hca | hcb
    · -- All v ∈ Q are adjacent to ua0; map v ↦ its unique neighbor in C3(yb)
      have hinj : ∀ v1 ∈ Q, ∀ v2 ∈ Q, ∀ u ∈ C3 M x yb, M.Adj v1 u → M.Adj v2 u → v1 = v2 := by
        intro v1 hv1 v2 hv2 u hu h1u h2u
        by_contra h12
        have hua_u : ua0 ≠ u := fun h => by subst h; exact hyab (C3_unique_parent hyaL2 hybL2 hua0 hu)
        exact no4 (shortSquare (hca v1 hv1) (hca v2 hv2).symm h2u h1u.symm h12 hua_u)
      -- Count via image into C3(yb) ∩ S
      let f : V → V := fun v => if h : v ∈ Q then ((hQ v h).2.2).choose else ua0
      have hf_mem : ∀ v ∈ Q, f v ∈ C3 M x yb ∩ S := by
        intro v hv
        simp only [f, dif_pos hv]
        have hch := ((hQ v hv).2.2).choose_spec
        exact mem_inter.mpr ⟨hch.1, mem_filter.mpr ⟨mem_union_right _ hch.1, v, hv, hch.2⟩⟩
      have hf_inj : Set.InjOn f Q := by
        intro v1 hv1 v2 hv2 heq
        have hv1' : v1 ∈ Q := Finset.mem_coe.mp hv1
        have hv2' : v2 ∈ Q := Finset.mem_coe.mp hv2
        simp only [f, dif_pos hv1', dif_pos hv2'] at heq
        have h1 := ((hQ v1 hv1).2.2).choose_spec
        have h2 := ((hQ v2 hv2).2.2).choose_spec
        rw [← heq] at h2
        exact hinj v1 hv1 v2 hv2 _ h1.1 h1.2 h2.2
      have hcard_le_yb : Q.card ≤ (C3 M x yb ∩ S).card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj
      have hua0_S : ua0 ∈ S := mem_filter.mpr ⟨mem_union_left _ hua0, v0, hv0, h0a⟩
      have hua0_not_yb : ua0 ∉ C3 M x yb := fun h => hyab (C3_unique_parent hyaL2 hybL2 hua0 h)
      have hsub_S : insert ua0 (C3 M x yb ∩ S) ⊆ S := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu'
        · exact hua0_S
        · exact (mem_inter.mp hu').2
      refine ⟨hcard_le_yb.trans ((card_le_card inter_subset_left).trans (hC3_le yb hyb)), fun _ => ?_⟩
      have h1 : (insert ua0 (C3 M x yb ∩ S)).card = (C3 M x yb ∩ S).card + 1 :=
        card_insert_of_notMem (fun h => hua0_not_yb (mem_inter.mp h).1)
      have h2 := card_le_card hsub_S
      omega
    · -- Symmetric: all v ∈ Q are adjacent to ub0
      have hinj : ∀ v1 ∈ Q, ∀ v2 ∈ Q, ∀ u ∈ C3 M x ya, M.Adj v1 u → M.Adj v2 u → v1 = v2 := by
        intro v1 hv1 v2 hv2 u hu h1u h2u
        by_contra h12
        have hub_u : ub0 ≠ u := fun h => by subst h; exact hyab.symm (C3_unique_parent hybL2 hyaL2 hub0 hu)
        exact no4 (shortSquare (hcb v1 hv1) (hcb v2 hv2).symm h2u h1u.symm h12 hub_u)
      let f : V → V := fun v => if h : v ∈ Q then ((hQ v h).2.1).choose else ub0
      have hf_mem : ∀ v ∈ Q, f v ∈ C3 M x ya ∩ S := by
        intro v hv
        simp only [f, dif_pos hv]
        have hch := ((hQ v hv).2.1).choose_spec
        exact mem_inter.mpr ⟨hch.1, mem_filter.mpr ⟨mem_union_left _ hch.1, v, hv, hch.2⟩⟩
      have hf_inj : Set.InjOn f Q := by
        intro v1 hv1 v2 hv2 heq
        have hv1' : v1 ∈ Q := Finset.mem_coe.mp hv1
        have hv2' : v2 ∈ Q := Finset.mem_coe.mp hv2
        simp only [f, dif_pos hv1', dif_pos hv2'] at heq
        have h1 := ((hQ v1 hv1).2.1).choose_spec
        have h2 := ((hQ v2 hv2).2.1).choose_spec
        rw [← heq] at h2
        exact hinj v1 hv1 v2 hv2 _ h1.1 h1.2 h2.2
      have hcard_le_ya : Q.card ≤ (C3 M x ya ∩ S).card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj
      have hub0_S : ub0 ∈ S := mem_filter.mpr ⟨mem_union_right _ hub0, v0, hv0, h0b⟩
      have hub0_not_ya : ub0 ∉ C3 M x ya := fun h => hyab.symm (C3_unique_parent hybL2 hyaL2 hub0 h)
      have hsub_S : insert ub0 (C3 M x ya ∩ S) ⊆ S := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu'
        · exact hub0_S
        · exact (mem_inter.mp hu').2
      refine ⟨hcard_le_ya.trans ((card_le_card inter_subset_left).trans (hC3_le ya hya)), fun _ => ?_⟩
      have h1 : (insert ub0 (C3 M x ya ∩ S)).card = (C3 M x ya ∩ S).card + 1 :=
        card_insert_of_notMem (fun h => hub0_not_ya (mem_inter.mp h).1)
      have h2 := card_le_card hsub_S
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨by simp, fun h => (Finset.not_nonempty_empty h).elim⟩

private lemma Qbranch_no_P3_across_three
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p y1 y2 y3 u1 u2 u3 v1 v2 : V}
    (hp : p ∈ L1 M x)
    (hy1 : y1 ∈ B2 M x p) (hy2 : y2 ∈ B2 M x p) (hy3 : y3 ∈ B2 M x p)
    (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3)
    (hu1 : u1 ∈ C3 M x y1) (hu2 : u2 ∈ C3 M x y2) (hu3 : u3 ∈ C3 M x y3)
    (hv1 : v1 ∈ Qbranch M x p) (hv2 : v2 ∈ Qbranch M x p) (hv12 : v1 ≠ v2)
    (h1a : M.Adj v1 u1) (h1b : M.Adj v1 u2) (h2a : M.Adj v2 u2) (h2b : M.Adj v2 u3) :
    False := by
  have hy1L2 : y1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hy1⟩
  have hy2L2 : y2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hy2⟩
  have hy3L2 : y3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hy3⟩
  have hpy1 : M.Adj p y1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy1).2
  have hpy3 : M.Adj p y3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy3).2
  have hv14 : v1 ∈ L4 M x := (mem_filter.mp hv1).1
  have hv24 : v2 ∈ L4 M x := (mem_filter.mp hv2).1
  have hu1p : u1 ≠ p := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hu1).1).2.1 hp
  have hu3p : u3 ≠ p := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hu3).1).2.1 hp
  have hv1y1 : v1 ≠ y1 := fun h => by subst h; exact (mem_L4_iff.mp hv14).2.1 hy1L2
  have hv2y3 : v2 ≠ y3 := fun h => by subst h; exact (mem_L4_iff.mp hv24).2.1 hy3L2
  have hu12 : u1 ≠ u2 := fun h => by subst h; exact h12 (C3_unique_parent hy1L2 hy2L2 hu1 hu2)
  have hu23 : u2 ≠ u3 := fun h => by subst h; exact h23 (C3_unique_parent hy2L2 hy3L2 hu2 hu3)
  exact c8_of_8 tri no4 no8 hpy1 (mem_filter.mp hu1).2.1 h1a.symm h1b h2a.symm h2b (mem_filter.mp hu3).2.1.symm hpy3.symm
    hu1p.symm hv1y1.symm hu12 hv12 hu23 hv2y3 hu3p h13.symm

private lemma t_branch_bound
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p : V} (hp : p ∈ L1 M x) :
    t_branch M x p ≤ 6 ∧
    (t_branch M x p ≤ 3 ∨ t_branch M x p + 2 ≤ (B3 M x p).card) ∧
    ((B3 M x p).card ≤ 3 → t_branch M x p ≤ 2) := by
  by_cases h3 : ∃ v ∈ Qbranch M x p, d3 M x v = 3
  · obtain ⟨v, hv, hdv⟩ := h3
    have hQeq : Qbranch M x p = {v} := by
      ext v'; simp only [mem_singleton]
      exact ⟨fun hv' => Qbranch_d3_three_unique reg tri no4 no8 hp hv hv' hdv, fun h => h ▸ hv⟩
    have ht : t_branch M x p = 2 := by simp [t_branch, hQeq, hdv]
    omega
  · push Not at h3
    have hd2 : ∀ v ∈ Qbranch M x p, d3 M x v = 2 := fun v hv => by
      have hge := (mem_filter.mp hv).2.1
      have hle := Qbranch_d3_le_3 reg no4 hp hv
      have hne := h3 v hv
      omega
    have ht_eq : t_branch M x p = (Qbranch M x p).card := by
      unfold t_branch
      calc ∑ v ∈ Qbranch M x p, (d3 M x v - 1)
          = ∑ _v ∈ Qbranch M x p, 1 := Finset.sum_congr rfl fun v hv => by rw [hd2 v hv]
        _ = (Qbranch M x p).card := by simp
    obtain ⟨y1, y2, y3, h12, h13, h23, hB2⟩ := card_three_eq (card_B2 reg hp)
    have hy1 : y1 ∈ B2 M x p := by rw [hB2]; simp
    have hy2 : y2 ∈ B2 M x p := by rw [hB2]; simp
    have hy3 : y3 ∈ B2 M x p := by rw [hB2]; simp
    have hy1L2 : y1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hy1⟩
    have hy2L2 : y2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hy2⟩
    have hy3L2 : y3 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hy3⟩
    let Q12 := (Qbranch M x p).filter fun v => (∃ u ∈ C3 M x y1, M.Adj v u) ∧ (∃ u ∈ C3 M x y2, M.Adj v u)
    let Q23 := (Qbranch M x p).filter fun v => (∃ u ∈ C3 M x y2, M.Adj v u) ∧ (∃ u ∈ C3 M x y3, M.Adj v u)
    let Q31 := (Qbranch M x p).filter fun v => (∃ u ∈ C3 M x y3, M.Adj v u) ∧ (∃ u ∈ C3 M x y1, M.Adj v u)
    -- Any v ∈ Qbranch cannot hit all 3 C3s (since d3 = 2), so Q12, Q23, Q31 are pairwise disjoint and cover Qbranch!
    have hnot3 : ∀ v ∈ Qbranch M x p, ¬ ((∃ u ∈ C3 M x y1, M.Adj v u) ∧ (∃ u ∈ C3 M x y2, M.Adj v u) ∧ (∃ u ∈ C3 M x y3, M.Adj v u)) := by
      intro v hv ⟨⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩, ⟨u3, hu3, h3'⟩⟩
      have h12u : u1 ≠ u2 := fun h => by subst h; exact h12 (C3_unique_parent hy1L2 hy2L2 hu1 hu2)
      have h13u : u1 ≠ u3 := fun h => by subst h; exact h13 (C3_unique_parent hy1L2 hy3L2 hu1 hu3)
      have h23u : u2 ≠ u3 := fun h => by subst h; exact h23 (C3_unique_parent hy2L2 hy3L2 hu2 hu3)
      have hsub : ({u1, u2, u3} : Finset V) ⊆ M.neighborFinset v ∩ L3 M x := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr h1, (mem_filter.mp hu1).1⟩
        · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr h2, (mem_filter.mp hu2).1⟩
        · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr h3', (mem_filter.mp hu3).1⟩
      have hge3 : 3 ≤ d3 M x v := by
        have := card_le_card hsub
        rw [card_insert_of_notMem (by simp [h12u, h13u]), card_pair h23u] at this
        exact this
      have := hd2 v hv; omega
    have hcov : Qbranch M x p = Q12 ∪ Q23 ∪ Q31 := by
      ext v; constructor
      · intro hv
        have hd := hd2 v hv
        obtain ⟨u, hu, u', hu', huu'⟩ := Finset.one_lt_card.mp (by dsimp [d3] at hd; omega : 1 < (M.neighborFinset v ∩ L3 M x).card)
        obtain ⟨ya, hya, hua⟩ := mem_biUnion.mp ((mem_filter.mp hv).2.2 u hu)
        obtain ⟨yb, hyb, hub⟩ := mem_biUnion.mp ((mem_filter.mp hv).2.2 u' hu')
        have hvu : M.Adj v u := (M.mem_neighborFinset _ _).mp (mem_inter.mp hu).1
        have hvu' : M.Adj v u' := (M.mem_neighborFinset _ _).mp (mem_inter.mp hu').1
        have hyab : ya ≠ yb := fun h => by
          subst h; exact huu' (Qbranch_at_most_one_per_C3 no4 hp hya hv hua hub hvu hvu')
        rw [hB2] at hya hyb; simp only [mem_insert, mem_singleton] at hya hyb
        simp only [mem_union, Q12, Q23, Q31, mem_filter]
        rcases hya with rfl | rfl | rfl <;> rcases hyb with rfl | rfl | rfl
        · exact (hyab rfl).elim
        · exact Or.inl (Or.inl ⟨hv, ⟨u, hua, hvu⟩, ⟨u', hub, hvu'⟩⟩)
        · exact Or.inr ⟨hv, ⟨u', hub, hvu'⟩, ⟨u, hua, hvu⟩⟩
        · exact Or.inl (Or.inl ⟨hv, ⟨u', hub, hvu'⟩, ⟨u, hua, hvu⟩⟩)
        · exact (hyab rfl).elim
        · exact Or.inl (Or.inr ⟨hv, ⟨u, hua, hvu⟩, ⟨u', hub, hvu'⟩⟩)
        · exact Or.inr ⟨hv, ⟨u, hua, hvu⟩, ⟨u', hub, hvu'⟩⟩
        · exact Or.inl (Or.inr ⟨hv, ⟨u', hub, hvu'⟩, ⟨u, hua, hvu⟩⟩)
        · exact (hyab rfl).elim
      · intro hv; simp only [mem_union, Q12, Q23, Q31, mem_filter] at hv
        rcases hv with (⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩ <;> exact hv
    have hd_12_23 : Disjoint Q12 Q23 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact hnot3 v (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
    have hd_1223_31 : Disjoint (Q12 ∪ Q23) Q31 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases mem_union.mp h1 with h1 | h1
      · exact hnot3 v (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.1⟩
      · exact hnot3 v (mem_filter.mp h1).1 ⟨(mem_filter.mp h2).2.2, (mem_filter.mp h1).2.1, (mem_filter.mp h1).2.2⟩
    have hcard_Q : (Qbranch M x p).card = Q12.card + Q23.card + Q31.card := by
      rw [hcov, card_union_of_disjoint hd_1223_31, card_union_of_disjoint hd_12_23]
    obtain ⟨hc12, hs12⟩ := Qpair_is_star reg tri no4 no8 hp hy1 hy2 h12 Q12 (fun v hv => by
      have := mem_filter.mp hv; exact ⟨this.1, this.2.1, this.2.2⟩)
    obtain ⟨hc23, hs23⟩ := Qpair_is_star reg tri no4 no8 hp hy2 hy3 h23 Q23 (fun v hv => by
      have := mem_filter.mp hv; exact ⟨this.1, this.2.1, this.2.2⟩)
    obtain ⟨hc31, hs31⟩ := Qpair_is_star reg tri no4 no8 hp hy3 hy1 h13.symm Q31 (fun v hv => by
      have := mem_filter.mp hv; exact ⟨this.1, this.2.1, this.2.2⟩)
    set S12 := (C3 M x y1 ∪ C3 M x y2).filter fun u => ∃ v ∈ Q12, M.Adj v u
    set S23 := (C3 M x y2 ∪ C3 M x y3).filter fun u => ∃ v ∈ Q23, M.Adj v u
    set S31 := (C3 M x y3 ∪ C3 M x y1).filter fun u => ∃ v ∈ Q31, M.Adj v u
    have hS12_23 : Disjoint S12 S23 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨hu1, v1, hv1, hadj1⟩ := mem_filter.mp h1
      obtain ⟨hu2, v2, hv2, hadj2⟩ := mem_filter.mp h2
      have hv12 : v1 ≠ v2 := fun h => by subst h; exact Finset.disjoint_left.mp hd_12_23 hv1 hv2
      have hu_y2 : u ∈ C3 M x y2 := by
        rcases mem_union.mp hu1 with h | h
        · rcases mem_union.mp hu2 with h' | h'
          · exact h'
          · exfalso; exact h13 (C3_unique_parent hy1L2 hy3L2 h h')
        · exact h
      obtain ⟨u1, hu1', h1'⟩ := (mem_filter.mp hv1).2.1
      obtain ⟨u3, hu3', h3'⟩ := (mem_filter.mp hv2).2.2
      exact Qbranch_no_P3_across_three tri no4 no8 hp hy1 hy2 hy3 h12 h13 h23
        hu1' hu_y2 hu3' (mem_filter.mp hv1).1 (mem_filter.mp hv2).1 hv12 h1' hadj1 hadj2 h3'
    have hS23_31 : Disjoint S23 S31 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨hu1, v1, hv1, hadj1⟩ := mem_filter.mp h1
      obtain ⟨hu2, v2, hv2, hadj2⟩ := mem_filter.mp h2
      have hv12 : v1 ≠ v2 := fun h => by subst h; exact Finset.disjoint_left.mp hd_1223_31 (mem_union_right _ hv1) hv2
      have hu_y3 : u ∈ C3 M x y3 := by
        rcases mem_union.mp hu1 with h | h
        · rcases mem_union.mp hu2 with h' | h'
          · exact h'
          · exfalso; exact h12.symm (C3_unique_parent hy2L2 hy1L2 h h')
        · exact h
      obtain ⟨u2, hu2', h2'⟩ := (mem_filter.mp hv1).2.1
      obtain ⟨u1, hu1', h1'⟩ := (mem_filter.mp hv2).2.2
      exact Qbranch_no_P3_across_three tri no4 no8 hp hy2 hy3 hy1 h23 h12.symm h13.symm
        hu2' hu_y3 hu1' (mem_filter.mp hv1).1 (mem_filter.mp hv2).1 hv12 h2' hadj1 hadj2 h1'
    have hS12_31 : Disjoint S12 S31 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      obtain ⟨hu1, v1, hv1, hadj1⟩ := mem_filter.mp h1
      obtain ⟨hu2, v2, hv2, hadj2⟩ := mem_filter.mp h2
      have hv12 : v1 ≠ v2 := fun h => by subst h; exact Finset.disjoint_left.mp hd_1223_31 (mem_union_left _ hv1) hv2
      have hu_y1 : u ∈ C3 M x y1 := by
        rcases mem_union.mp hu1 with h | h
        · exact h
        · rcases mem_union.mp hu2 with h' | h'
          · exfalso; exact h23 (C3_unique_parent hy2L2 hy3L2 h h')
          · exact h'
      obtain ⟨u2, hu2', h2'⟩ := (mem_filter.mp hv1).2.2
      obtain ⟨u3, hu3', h3'⟩ := (mem_filter.mp hv2).2.1
      exact Qbranch_no_P3_across_three tri no4 no8 hp hy2 hy1 hy3 h12.symm h23 h13
        hu2' hu_y1 hu3' (mem_filter.mp hv1).1 (mem_filter.mp hv2).1 hv12 h2' hadj1 hadj2 h3'
    have hSsub : S12 ∪ S23 ∪ S31 ⊆ B3 M x p := by
      intro u hu
      simp only [mem_union, S12, S23, S31, mem_filter] at hu
      rcases hu with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩
      · rcases h with h | h
        · exact mem_biUnion.mpr ⟨y1, hy1, h⟩
        · exact mem_biUnion.mpr ⟨y2, hy2, h⟩
      · rcases h with h | h
        · exact mem_biUnion.mpr ⟨y2, hy2, h⟩
        · exact mem_biUnion.mpr ⟨y3, hy3, h⟩
      · rcases h with h | h
        · exact mem_biUnion.mpr ⟨y3, hy3, h⟩
        · exact mem_biUnion.mpr ⟨y1, hy1, h⟩
    have hsumS : S12.card + S23.card + S31.card ≤ (B3 M x p).card := by
      have h1 := card_le_card hSsub
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hS12_31, hS23_31⟩),
          card_union_of_disjoint hS12_23] at h1
      exact h1
    have hB3_le_9 : (B3 M x p).card ≤ 9 := by
      have hC3_le : ∀ y ∈ B2 M x p, (C3 M x y).card ≤ 3 := fun y hy => by
        have hpy : M.Adj p y := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy).2
        have hsub : C3 M x y ⊆ (M.neighborFinset y).erase p := fun u hu =>
          mem_erase.mpr ⟨fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hu).1).2.1 hp,
            (M.mem_neighborFinset _ _).mpr (mem_filter.mp hu).2.1⟩
        calc (C3 M x y).card ≤ ((M.neighborFinset y).erase p).card := card_le_card hsub
          _ = 3 := by rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr hpy.symm), M.card_neighborFinset_eq_degree, reg y]
      calc (B3 M x p).card ≤ ∑ y ∈ B2 M x p, (C3 M x y).card := card_biUnion_le
        _ ≤ ∑ _y ∈ B2 M x p, 3 := Finset.sum_le_sum hC3_le
        _ = 9 := by rw [sum_const, card_B2 reg hp]; rfl
    -- Now pure arithmetic on Q12.card, Q23.card, Q31.card!
    have h12' : Q12.card = 0 ∨ Q12.card + 1 ≤ S12.card := by
      by_cases h : Q12.Nonempty; · exact Or.inr (hs12 h)
      · rw [Finset.not_nonempty_iff_eq_empty] at h; exact Or.inl (by simp [h])
    have h23' : Q23.card = 0 ∨ Q23.card + 1 ≤ S23.card := by
      by_cases h : Q23.Nonempty; · exact Or.inr (hs23 h)
      · rw [Finset.not_nonempty_iff_eq_empty] at h; exact Or.inl (by simp [h])
    have h31' : Q31.card = 0 ∨ Q31.card + 1 ≤ S31.card := by
      by_cases h : Q31.Nonempty; · exact Or.inr (hs31 h)
      · rw [Finset.not_nonempty_iff_eq_empty] at h; exact Or.inl (by simp [h])
    rw [ht_eq, hcard_Q]
    omega

private lemma tL4_le_24
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M) (x : V) :
    tL4 M x ≤ 24 := by
  rw [tL4_eq_sum_branches tri no4 no8 x]
  calc ∑ p ∈ L1 M x, t_branch M x p
      ≤ ∑ _p ∈ L1 M x, 6 := Finset.sum_le_sum fun p hp => (t_branch_bound reg tri no4 no8 hp).1
    _ = 24 := by rw [sum_const, card_L1 reg x]; rfl

-- ============================================================
-- Section 6 (Odysseus): Extra L3 collisions in Θ(3,3,3) and Θ(3,3,3,3)
-- ============================================================

private lemma no_extra_coll_two_theta_branches
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w u p1 p2 p3 z1 z2 z3 y1 y2 : V}
    (hw : w ∈ L3 M x) (hu : u ∈ L3 M x) (huw : u ≠ w)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hy1 : y1 ∈ B2 M x p1) (hy2 : y2 ∈ B2 M x p2)
    (huy1 : M.Adj u y1) (huy2 : M.Adj u y2) : False := by
  have hxp1 : M.Adj x p1 := mem_L1.mp hp1
  have hxp2 : M.Adj x p2 := mem_L1.mp hp2
  have hxp3 : M.Adj x p3 := mem_L1.mp hp3
  have hp1z1 : M.Adj p1 z1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz1).2
  have hp2z2 : M.Adj p2 z2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz2).2
  have hp3z3 : M.Adj p3 z3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz3).2
  have hp1y1 : M.Adj p1 y1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy1).2
  have hp2y2 : M.Adj p2 y2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy2).2
  have hwp1 : w ≠ p1 := fun h => by subst h; exact (mem_L3_iff.mp hw).2.1 hp1
  have hwp2 : w ≠ p2 := fun h => by subst h; exact (mem_L3_iff.mp hw).2.1 hp2
  have hwp3 : w ≠ p3 := fun h => by subst h; exact (mem_L3_iff.mp hw).2.1 hp3
  have hup1 : u ≠ p1 := fun h => by subst h; exact (mem_L3_iff.mp hu).2.1 hp1
  have hup2 : u ≠ p2 := fun h => by subst h; exact (mem_L3_iff.mp hu).2.1 hp2
  have hz12 : z1 ≠ z2 := fun h => by
    subst h; exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp2 h12) hz1 hz2
  have hz13 : z1 ≠ z3 := fun h => by
    subst h; exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp3 h13) hz1 hz3
  have hz23 : z2 ≠ z3 := fun h => by
    subst h; exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp3 h23) hz2 hz3
  have hy1z2 : y1 ≠ z2 := fun h => by
    subst h; exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp2 h12) hy1 hz2
  have hy2z1 : y2 ≠ z1 := fun h => by
    subst h; exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp1 h12.symm) hy2 hz1
  have hy12 : y1 ≠ y2 := fun h => by
    subst h; exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp2 h12) hy1 hy2
  by_cases h1 : y1 = z1
  · by_cases h2 : y2 = z2
    · subst h1; subst h2
      exact no4 (shortSquare hwz1 huy1.symm huy2 hwz2.symm huw.symm hz12)
    · subst h1
      -- C8: x - p3 - z3 - w - z1 - u - y2 - p2 - x
      exact c8_of_8 tri no4 no8 hxp3 hp3z3 hwz3.symm hwz1 huy1.symm huy2 hp2y2.symm hxp2.symm
        (mem_erase.mp hz3).1.symm hwp3.symm hz13.symm huw.symm hy2z1.symm hup2 (mem_erase.mp hy2).1 h23
  · by_cases h2 : y2 = z2
    · subst h2
      -- C8: x - p3 - z3 - w - z2 - u - y1 - p1 - x
      exact c8_of_8 tri no4 no8 hxp3 hp3z3 hwz3.symm hwz2 huy2.symm huy1 hp1y1.symm hxp1.symm
        (mem_erase.mp hz3).1.symm hwp3.symm hz23.symm huw.symm hy1z2.symm hup1 (mem_erase.mp hy1).1 h13
    · -- C8: p1 - y1 - u - y2 - p2 - z2 - w - z1 - p1
      exact c8_of_8 tri no4 no8 hp1y1 huy1.symm huy2 hp2y2.symm hp2z2 hwz2.symm hwz1 hp1z1.symm
        hup1.symm hy12 hup2 h2 hwp2.symm hz12.symm hwp1 (Ne.symm h1)

private lemma theta4_sL3_eq_3
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 4) :
    (∀ u ∈ L3 M x, u ≠ w → d2 M x u = 1) ∧ sL3 M x = 3 := by
  -- Every p ∈ L1 has a unique z ∈ B2(p) adjacent to w
  have hw_hits : ∀ p ∈ L1 M x, ∃ z ∈ B2 M x p, M.Adj w z := by
    intro p hp
    by_contra hno; push Not at hno
    have hsub : M.neighborFinset w ∩ L2 M x ⊆ ((L1 M x).erase p).biUnion (B2 M x) := by
      intro z hz
      obtain ⟨p', hp', hzp'⟩ := mem_biUnion.mp (mem_inter.mp hz).2
      refine mem_biUnion.mpr ⟨p', mem_erase.mpr ⟨?_, hp'⟩, hzp'⟩
      intro heq; subst heq; exact hno z hzp' ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)
    have hle : (M.neighborFinset w ∩ L2 M x).card ≤ ((L1 M x).erase p).card := by
      have heq : M.neighborFinset w ∩ L2 M x =
          ((L1 M x).erase p).biUnion (fun p' => (M.neighborFinset w ∩ L2 M x) ∩ B2 M x p') := by
        ext z; simp only [mem_biUnion, mem_inter]
        constructor
        · intro hz; obtain ⟨p', hp', hzp'⟩ := mem_biUnion.mp (hsub (mem_inter.mpr hz)); exact ⟨p', hp', hz, hzp'⟩
        · rintro ⟨_, _, hz, _⟩; exact hz
      calc (M.neighborFinset w ∩ L2 M x).card
          ≤ ∑ p' ∈ (L1 M x).erase p, ((M.neighborFinset w ∩ L2 M x) ∩ B2 M x p').card := by
            conv_lhs => rw [heq]
            exact card_biUnion_le
        _ ≤ ∑ _p' ∈ (L1 M x).erase p, 1 := Finset.sum_le_sum fun p' hp' => by
            rw [Finset.card_le_one]; intro z1 hz1 z2 hz2
            rw [mem_inter, mem_inter, M.mem_neighborFinset] at hz1 hz2
            by_contra hne
            have hwp' : w ≠ p' := fun h => by subst h; exact (mem_L3_iff.mp hw).2.1 (mem_erase.mp hp').2
            exact no4 (shortSquare hz1.1.1 ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz1.2).2).symm
              ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz2.2).2) hz2.1.1.symm hwp' hne)
        _ = ((L1 M x).erase p).card := by simp
    have : ((L1 M x).erase p).card = 3 := by rw [card_erase_of_mem hp, card_L1 reg x]
    dsimp [d2] at hdw; omega
  have hall : ∀ u ∈ L3 M x, u ≠ w → d2 M x u = 1 := by
    intro u hu huw
    have hge := d2_pos hu
    by_contra hne
    have hgt : 1 < (M.neighborFinset u ∩ L2 M x).card := by dsimp [d2] at hge hne; omega
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨p1, hp1, hy1p1⟩ := mem_biUnion.mp (mem_inter.mp hy1).2
    obtain ⟨p2, hp2, hy2p2⟩ := mem_biUnion.mp (mem_inter.mp hy2).2
    have huy1 : M.Adj u y1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1
    have huy2 : M.Adj u y2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1
    have hp12 : p1 ≠ p2 := fun h => by
      subst h
      have hup1 : u ≠ p1 := fun h => by subst h; exact (mem_L3_iff.mp hu).2.1 hp1
      exact no4 (shortSquare huy1 ((M.mem_neighborFinset _ _).mp (mem_erase.mp hy1p1).2).symm
        ((M.mem_neighborFinset _ _).mp (mem_erase.mp hy2p2).2) huy2.symm hup1 hy12)
    -- Pick a 3rd branch p3 ∈ L1  {p1, p2}
    have hsub12 : ({p1, p2} : Finset V) ⊆ L1 M x := by
      intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption
    have hpos3 : 0 < (L1 M x \ {p1, p2}).card := by
      rw [card_sdiff, inter_eq_left.mpr hsub12, card_L1 reg x, card_pair hp12]; omega
    obtain ⟨p3, hp3_mem⟩ := card_pos.mp hpos3
    rw [mem_sdiff, mem_insert, mem_singleton] at hp3_mem
    obtain ⟨hp3, hp3_ne⟩ := hp3_mem; push Not at hp3_ne
    obtain ⟨z1, hz1, hwz1⟩ := hw_hits p1 hp1
    obtain ⟨z2, hz2, hwz2⟩ := hw_hits p2 hp2
    obtain ⟨z3, hz3, hwz3⟩ := hw_hits p3 hp3
    exact no_extra_coll_two_theta_branches tri no4 no8 hw hu huw hp1 hp2 hp3 hp12 hp3_ne.1.symm hp3_ne.2.symm
      hz1 hz2 hz3 hwz1 hwz2 hwz3 hy1p1 hy2p2 huy1 huy2
  refine ⟨hall, ?_⟩
  unfold sL3
  rw [← Finset.add_sum_erase _ _ hw, hdw]
  have hzero : ∑ u ∈ (L3 M x).erase w, (d2 M x u - 1) = 0 :=
    Finset.sum_eq_zero fun u hu => by rw [hall u (mem_erase.mp hu).2 (mem_erase.mp hu).1]; rfl
  omega

end C5AndThetaPole


-- ============================================================
-- Section 7 (Odysseus): C16 helper & Complete Θ(3,3,3,3) (d2(w) = 4) Closure
-- ============================================================

section Theta4Closure

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

omit [Fintype V] [DecidableRel M.Adj] in
private lemma c16_of_16
    (v : Fin 16 → V) (hinj : Function.Injective v)
    (edge : ∀ i : Fin 16, M.Adj (v i) (v (i + 1))) :
    cycleGraph 16 ⊑ M :=
  cycle_of_fn v hinj edge (by decide)

private lemma no_z_z_L3_adj
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    {x w z1 z2 r1 r2 : V}
    (hw : w ∈ L3 M x) (hz1 : z1 ∈ L2 M x) (hz2 : z2 ∈ L2 M x) (hz12 : z1 ≠ z2)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2)
    (hr1 : r1 ∈ C3 M x z1) (hr2 : r2 ∈ C3 M x z2) (hdw : 2 ≤ d2 M x w) :
    ¬ M.Adj r1 r2 := by
  intro hadj
  have hr1L3 : r1 ∈ L3 M x := (mem_filter.mp hr1).1
  have hr2L3 : r2 ∈ L3 M x := (mem_filter.mp hr2).1
  have hz1r1 : M.Adj z1 r1 := (mem_filter.mp hr1).2.1
  have hz2r2 : M.Adj z2 r2 := (mem_filter.mp hr2).2.1
  have hr1w : r1 ≠ w := fun h => by subst h; have := (mem_filter.mp hr1).2.2; omega
  have hr2w : r2 ≠ w := fun h => by subst h; have := (mem_filter.mp hr2).2.2; omega
  have hr1z2 : r1 ≠ z2 := fun h => by subst h; exact (mem_L3_iff.mp hr1L3).2.2 hz2
  have hr2z1 : r2 ≠ z1 := fun h => by subst h; exact (mem_L3_iff.mp hr2L3).2.2 hz1
  exact no5 (c5_of_5 tri hwz1 hz1r1 hadj hz2r2.symm hwz2.symm hr1w.symm hr2z1.symm hr1z2 hr2w hz12.symm)

private noncomputable def E_u_br (M : SimpleGraph V) [DecidableRel M.Adj] (x u pj : V) : ℕ :=
  ∑ r ∈ C3 M x u, (M.neighborFinset r ∩ B3 M x pj).card

private lemma C3_card_le_3 (reg : M.IsRegularOfDegree 4) {x p u : V}
    (hp : p ∈ L1 M x) (hu : u ∈ B2 M x p) : (C3 M x u).card ≤ 3 := by
  have hpu : M.Adj p u := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu).2
  have hsub : C3 M x u ⊆ (M.neighborFinset u).erase p := fun r hr =>
    mem_erase.mpr ⟨fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr).1).2.1 hp,
      (M.mem_neighborFinset _ _).mpr (mem_filter.mp hr).2.1⟩
  calc (C3 M x u).card ≤ ((M.neighborFinset u).erase p).card := card_le_card hsub
    _ = 3 := by rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr hpu.symm), M.card_neighborFinset_eq_degree, reg u]

private lemma C3_card_le_2_of_theta (reg : M.IsRegularOfDegree 4) {x p u w : V}
    (hp : p ∈ L1 M x) (hu : u ∈ B2 M x p) (hw : w ∈ L3 M x) (hdw : 2 ≤ d2 M x w) (hwu : M.Adj w u) :
    (C3 M x u).card ≤ 2 := by
  have hpu : M.Adj p u := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu).2
  have hwp : w ≠ p := fun h => by subst h; exact (mem_L3_iff.mp hw).2.1 hp
  have hsub : C3 M x u ⊆ ((M.neighborFinset u).erase p).erase w := fun r hr => by
    have hr' := mem_filter.mp hr
    refine mem_erase.mpr ⟨fun h => by subst h; omega, mem_erase.mpr ⟨fun h => by subst h; exact (mem_L3_iff.mp hr'.1).2.1 hp,
      (M.mem_neighborFinset _ _).mpr hr'.2.1⟩⟩
  have hwm : w ∈ (M.neighborFinset u).erase p := mem_erase.mpr ⟨hwp, (M.mem_neighborFinset _ _).mpr hwu.symm⟩
  calc (C3 M x u).card ≤ (((M.neighborFinset u).erase p).erase w).card := card_le_card hsub
    _ = 2 := by
      rw [card_erase_of_mem hwm, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr hpu.symm),
          M.card_neighborFinset_eq_degree, reg u]

private lemma E_u_br_le_3
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x pi pj u : V} (hpi : pi ∈ L1 M x) (hpj : pj ∈ L1 M x) (hu : u ∈ B2 M x pi) :
    E_u_br M x u pj ≤ 3 := by
  unfold E_u_br
  by_cases hst : ∃ v ∈ B2 M x pj, ∀ r ∈ C3 M x u, ∀ s ∈ M.neighborFinset r ∩ B3 M x pj, s ∈ C3 M x v
  · obtain ⟨v, hv, hto⟩ := hst
    have h1 : ∀ r ∈ C3 M x u, (M.neighborFinset r ∩ B3 M x pj).card ≤ 1 := by
      intro r hr
      rw [Finset.card_le_one]; intro s1 hs1 s2 hs2
      have h1v := hto r hr s1 hs1
      have h2v := hto r hr s2 hs2
      have hvL2 : v ∈ L2 M x := mem_biUnion.mpr ⟨pj, hpj, hv⟩
      have hrv : r ≠ v := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr).1).2.2 hvL2
      by_contra hne
      exact L3_no_two_in_same_L2_parent no4 hne hrv
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs2).1)
        (mem_filter.mp h1v).2.1 (mem_filter.mp h2v).2.1
    calc ∑ r ∈ C3 M x u, (M.neighborFinset r ∩ B3 M x pj).card
        ≤ ∑ _r ∈ C3 M x u, 1 := Finset.sum_le_sum h1
      _ = (C3 M x u).card := by simp
      _ ≤ 3 := C3_card_le_3 reg hpi hu
  · -- Not single-target: there exist two edges going to two distinct v1 != v2 in B2(pj).
    -- By L3_single_target_or_single_source, ALL edges must come from a SINGLE r0 ∈ C3(u)!
    push Not at hst
    by_cases hempty : ∀ r ∈ C3 M x u, (M.neighborFinset r ∩ B3 M x pj).card = 0
    · rw [Finset.sum_eq_zero hempty]; omega
    · push Not at hempty
      obtain ⟨r0, hr0, hpos0⟩ := hempty
      obtain ⟨s0, hs0⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos0)
      obtain ⟨v0, hv0, hs0v0⟩ := mem_biUnion.mp (mem_inter.mp hs0).2
      obtain ⟨r1, hr1, s1, hs1, hs1nv0⟩ := hst v0 hv0
      obtain ⟨v1, hv1, hs1v1⟩ := mem_biUnion.mp (mem_inter.mp hs1).2
      have hv01 : v0 ≠ v1 := fun h => hs1nv0 (h ▸ hs1v1)
      have hr01 : r0 = r1 := by
        by_contra hne
        exact L3_single_target_or_single_source tri no4 no8 hpi hpj hu hv0 hv1 hv01
          (mem_filter.mp hr0).1 (mem_filter.mp hr1).1 hne
          (mem_filter.mp hs0v0).1 (mem_filter.mp hs1v1).1
          (mem_filter.mp hr0).2.1 (mem_filter.mp hr1).2.1
          (mem_filter.mp hs0v0).2.1 (mem_filter.mp hs1v1).2.1
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs0).1)
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
      subst hr01
      -- Every other r != r0 in C3(u) has 0 neighbors in B3(pj)
      have hother : ∀ r ∈ (C3 M x u).erase r0, (M.neighborFinset r ∩ B3 M x pj).card = 0 := by
        intro r hr
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        obtain ⟨v, hv, hsv⟩ := mem_biUnion.mp (mem_inter.mp hs).2
        have hrr0 : r ≠ r0 := (mem_erase.mp hr).1
        have hru : r ∈ C3 M x u := (mem_erase.mp hr).2
        by_cases hvv0 : v = v0
        · subst hvv0
          exact L3_single_target_or_single_source tri no4 no8 hpi hpj hu hv hv1 hv01
            (mem_filter.mp hru).1 (mem_filter.mp hr0).1 hrr0
            (mem_filter.mp hsv).1 (mem_filter.mp hs1v1).1
            (mem_filter.mp hru).2.1 (mem_filter.mp hr0).2.1
            (mem_filter.mp hsv).2.1 (mem_filter.mp hs1v1).2.1
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1)
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
        · exact L3_single_target_or_single_source tri no4 no8 hpi hpj hu hv hv0 hvv0
            (mem_filter.mp hru).1 (mem_filter.mp hr0).1 hrr0
            (mem_filter.mp hsv).1 (mem_filter.mp hs0v0).1
            (mem_filter.mp hru).2.1 (mem_filter.mp hr0).2.1
            (mem_filter.mp hsv).2.1 (mem_filter.mp hs0v0).2.1
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1)
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs0).1)
      rw [← Finset.add_sum_erase _ _ hr0, Finset.sum_eq_zero hother, add_zero]
      -- Now (M.neighborFinset r0 ∩ B3 M x pj).card ≤ (B2 M x pj).card = 3
      have heq : M.neighborFinset r0 ∩ B3 M x pj =
          (B2 M x pj).biUnion (fun v => (M.neighborFinset r0 ∩ B3 M x pj) ∩ C3 M x v) := by
        ext s; simp only [mem_biUnion, mem_inter]
        constructor
        · intro hs; obtain ⟨v, hv, hsv⟩ := mem_biUnion.mp hs.2; exact ⟨v, hv, hs, hsv⟩
        · rintro ⟨_, _, hs, _⟩; exact hs
      calc (M.neighborFinset r0 ∩ B3 M x pj).card
          ≤ ∑ v ∈ B2 M x pj, ((M.neighborFinset r0 ∩ B3 M x pj) ∩ C3 M x v).card := by
            conv_lhs => rw [heq]
            exact card_biUnion_le
        _ ≤ ∑ _v ∈ B2 M x pj, 1 := Finset.sum_le_sum fun v hv => by
            rw [Finset.card_le_one]; intro a ha b hb
            rw [mem_inter, mem_inter, M.mem_neighborFinset] at ha hb
            by_contra hne
            have hvL2 : v ∈ L2 M x := mem_biUnion.mpr ⟨pj, hpj, hv⟩
            have hr0v : r0 ≠ v := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr0).1).2.2 hvL2
            exact L3_no_two_in_same_L2_parent no4 hne hr0v ha.1.1 hb.1.1
              (mem_filter.mp ha.2).2.1 (mem_filter.mp hb.2).2.1
        _ = (B2 M x pj).card := by simp
        _ = 3 := card_B2 reg hpj

private lemma theta4_no_disjoint_bp
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 z4 u1 v1 u2 v2 r1 s1 r2 s2 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 4)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3) (hz4 : z4 ∈ B2 M x p4)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3) (hwz4 : M.Adj w z4)
    (hu1 : u1 ∈ B2 M x p1) (hv1 : v1 ∈ B2 M x p2) (hu2 : u2 ∈ B2 M x p3) (hv2 : v2 ∈ B2 M x p4)
    (hr1 : r1 ∈ C3 M x u1) (hs1 : s1 ∈ C3 M x v1) (hr2 : r2 ∈ C3 M x u2) (hs2 : s2 ∈ C3 M x v2)
    (he1 : M.Adj r1 s1) (he2 : M.Adj r2 s2) : False := by
  -- Inner helper assuming v1 ≠ z2 and u2 ≠ z3
  have hmain : ∀ {q1 q2 q3 q4 a2 a3 b1 b2 b3 b4 c1 d1 c2 d2 : V},
      q1 ∈ L1 M x → q2 ∈ L1 M x → q3 ∈ L1 M x → q4 ∈ L1 M x →
      q1 ≠ q2 → q1 ≠ q3 → q1 ≠ q4 → q2 ≠ q3 → q2 ≠ q4 → q3 ≠ q4 →
      a2 ∈ B2 M x q2 → a3 ∈ B2 M x q3 → M.Adj w a2 → M.Adj w a3 →
      b1 ∈ B2 M x q1 → b2 ∈ B2 M x q2 → b3 ∈ B2 M x q3 → b4 ∈ B2 M x q4 →
      b2 ≠ a2 → b3 ≠ a3 →
      c1 ∈ C3 M x b1 → d1 ∈ C3 M x b2 → c2 ∈ C3 M x b3 → d2 ∈ C3 M x b4 →
      M.Adj c1 d1 → M.Adj c2 d2 → False := by
    intro q1 q2 q3 q4 a2 a3 b1 b2 b3 b4 c1 d1 c2 d2
      hq1 hq2 hq3 hq4 hq12 hq13 hq14 hq23 hq24 hq34
      ha2 ha3 hwa2 hwa3 hb1 hb2 hb3 hb4 hne2 hne3 hc1 hd1 hc2 hd2 hcd1 hcd2
    let f : Fin 16 → V := ![x, q1, b1, c1, d1, b2, q2, a2, w, a3, q3, b3, c2, d2, b4, q4]
    let layer : Fin 16 → Fin 4 := ![0, 1, 2, 3, 3, 2, 1, 2, 3, 2, 1, 2, 3, 3, 2, 1]
    have hlay0 : ∀ i : Fin 16, layer i = 0 → i = 0 := by decide
    have hlay1 : ∀ i : Fin 16, layer i = 1 → i = 1 ∨ i = 6 ∨ i = 10 ∨ i = 15 := by decide
    have hlay2 : ∀ i : Fin 16, layer i = 2 → i = 2 ∨ i = 5 ∨ i = 7 ∨ i = 9 ∨ i = 11 ∨ i = 14 := by decide
    have hlay3 : ∀ i : Fin 16, layer i = 3 → i = 3 ∨ i = 4 ∨ i = 8 ∨ i = 12 ∨ i = 13 := by decide
    have hB2disj : ∀ {p q y z : V}, p ∈ L1 M x → q ∈ L1 M x → p ≠ q → y ∈ B2 M x p → z ∈ B2 M x q → y ≠ z :=
      fun hp hq hpq hy hz h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp hq hpq) hy (h ▸ hz)
    have hB3disj : ∀ {p q y z u v : V}, p ∈ L1 M x → q ∈ L1 M x → p ≠ q →
        y ∈ B2 M x p → z ∈ B2 M x q → u ∈ C3 M x y → v ∈ C3 M x z → u ≠ v := by
      intro p q y z u v hp hq hpq hy hz hu hv h
      exact Finset.disjoint_left.mp (B3_pairwiseDisjoint no4 x hp hq hpq)
        (mem_biUnion.mpr ⟨y, hy, hu⟩) (h ▸ mem_biUnion.mpr ⟨z, hz, hv⟩)
    have hne_w : ∀ {y u : V}, u ∈ C3 M x y → u ≠ w := fun hu h => by
      subst h; have := (mem_filter.mp hu).2.2; omega
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hx1 : ∀ v ∈ L1 M x, x ≠ v := fun v hv h => x_not_mem_L1 (h ▸ hv)
      have hx2 : ∀ v ∈ L2 M x, x ≠ v := fun v hv h => x_not_mem_L2 (h ▸ hv)
      have hx3 : ∀ v ∈ L3 M x, x ≠ v := fun v hv h => x_not_mem_L3 tri (h ▸ hv)
      have h12' : ∀ u ∈ L1 M x, ∀ v ∈ L2 M x, u ≠ v := fun u hu v hv h =>
        Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hu (h ▸ hv)
      have h13' : ∀ u ∈ L1 M x, ∀ v ∈ L3 M x, u ≠ v := fun u hu v hv h =>
        (mem_L3_iff.mp hv).2.1 (h ▸ hu)
      have h23' : ∀ u ∈ L2 M x, ∀ v ∈ L3 M x, u ≠ v := fun u hu v hv h =>
        (mem_L3_iff.mp hv).2.2 (h ▸ hu)
      by_cases hlay : layer i = layer j
      · have hl : layer i = 0 ∨ layer i = 1 ∨ layer i = 2 ∨ layer i = 3 := by omega
        rcases hl with hl | hl | hl | hl
        · have hi0 := hlay0 i hl; have hj0 := hlay0 j (hlay.symm.trans hl); exact hne (hi0.trans hj0.symm)
        · rcases hlay1 i hl with rfl | rfl | rfl | rfl <;>
          rcases hlay1 j (hlay.symm.trans hl) with rfl | rfl | rfl | rfl
          all_goals first
            | exact hne rfl
            | exact hq12 hij | exact hq12.symm hij | exact hq13 hij | exact hq13.symm hij
            | exact hq14 hij | exact hq14.symm hij | exact hq23 hij | exact hq23.symm hij
            | exact hq24 hij | exact hq24.symm hij | exact hq34 hij | exact hq34.symm hij
        · rcases hlay2 i hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hlay2 j (hlay.symm.trans hl) with rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact hne rfl | exact hne2 hij | exact hne2.symm hij | exact hne3 hij | exact hne3.symm hij
            | exact hB2disj hq1 hq2 hq12 hb1 hb2 hij | exact (hB2disj hq1 hq2 hq12 hb1 hb2).symm hij
            | exact hB2disj hq1 hq2 hq12 hb1 ha2 hij | exact (hB2disj hq1 hq2 hq12 hb1 ha2).symm hij
            | exact hB2disj hq1 hq3 hq13 hb1 ha3 hij | exact (hB2disj hq1 hq3 hq13 hb1 ha3).symm hij
            | exact hB2disj hq1 hq3 hq13 hb1 hb3 hij | exact (hB2disj hq1 hq3 hq13 hb1 hb3).symm hij
            | exact hB2disj hq1 hq4 hq14 hb1 hb4 hij | exact (hB2disj hq1 hq4 hq14 hb1 hb4).symm hij
            | exact hB2disj hq2 hq3 hq23 hb2 ha3 hij | exact (hB2disj hq2 hq3 hq23 hb2 ha3).symm hij
            | exact hB2disj hq2 hq3 hq23 hb2 hb3 hij | exact (hB2disj hq2 hq3 hq23 hb2 hb3).symm hij
            | exact hB2disj hq2 hq3 hq23 ha2 ha3 hij | exact (hB2disj hq2 hq3 hq23 ha2 ha3).symm hij
            | exact hB2disj hq2 hq3 hq23 ha2 hb3 hij | exact (hB2disj hq2 hq3 hq23 ha2 hb3).symm hij
            | exact hB2disj hq2 hq4 hq24 hb2 hb4 hij | exact (hB2disj hq2 hq4 hq24 hb2 hb4).symm hij
            | exact hB2disj hq2 hq4 hq24 ha2 hb4 hij | exact (hB2disj hq2 hq4 hq24 ha2 hb4).symm hij
            | exact hB2disj hq3 hq4 hq34 ha3 hb4 hij | exact (hB2disj hq3 hq4 hq34 ha3 hb4).symm hij
            | exact hB2disj hq3 hq4 hq34 hb3 hb4 hij | exact (hB2disj hq3 hq4 hq34 hb3 hb4).symm hij
        · rcases hlay3 i hl with rfl | rfl | rfl | rfl | rfl <;>
          rcases hlay3 j (hlay.symm.trans hl) with rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact hne rfl
            | exact hne_w hc1 hij | exact (hne_w hc1).symm hij
            | exact hne_w hd1 hij | exact (hne_w hd1).symm hij
            | exact hne_w hc2 hij | exact (hne_w hc2).symm hij
            | exact hne_w hd2 hij | exact (hne_w hd2).symm hij
            | exact hB3disj hq1 hq2 hq12 hb1 hb2 hc1 hd1 hij | exact (hB3disj hq1 hq2 hq12 hb1 hb2 hc1 hd1).symm hij
            | exact hB3disj hq1 hq3 hq13 hb1 hb3 hc1 hc2 hij | exact (hB3disj hq1 hq3 hq13 hb1 hb3 hc1 hc2).symm hij
            | exact hB3disj hq1 hq4 hq14 hb1 hb4 hc1 hd2 hij | exact (hB3disj hq1 hq4 hq14 hb1 hb4 hc1 hd2).symm hij
            | exact hB3disj hq2 hq3 hq23 hb2 hb3 hd1 hc2 hij | exact (hB3disj hq2 hq3 hq23 hb2 hb3 hd1 hc2).symm hij
            | exact hB3disj hq2 hq4 hq24 hb2 hb4 hd1 hd2 hij | exact (hB3disj hq2 hq4 hq24 hb2 hb4 hd1 hd2).symm hij
            | exact hB3disj hq3 hq4 hq34 hb3 hb4 hc2 hd2 hij | exact (hB3disj hq3 hq4 hq34 hb3 hb4 hc2 hd2).symm hij
      · -- Different layers!
        have hmem : ∀ k : Fin 16,
            (layer k = 0 → f k = x) ∧
            (layer k = 1 → f k ∈ L1 M x) ∧
            (layer k = 2 → f k ∈ L2 M x) ∧
            (layer k = 3 → f k ∈ L3 M x) := by
          intro k
          refine ⟨fun h => by rw [hlay0 k h]; rfl,
                  fun h => by rcases hlay1 k h with rfl | rfl | rfl | rfl <;> assumption,
                  fun h => by rcases hlay2 k h with rfl | rfl | rfl | rfl | rfl | rfl
                              · exact mem_biUnion.mpr ⟨q1, hq1, hb1⟩
                              · exact mem_biUnion.mpr ⟨q2, hq2, hb2⟩
                              · exact mem_biUnion.mpr ⟨q2, hq2, ha2⟩
                              · exact mem_biUnion.mpr ⟨q3, hq3, ha3⟩
                              · exact mem_biUnion.mpr ⟨q3, hq3, hb3⟩
                              · exact mem_biUnion.mpr ⟨q4, hq4, hb4⟩,
                  fun h => by rcases hlay3 k h with rfl | rfl | rfl | rfl | rfl
                              · exact (mem_filter.mp hc1).1
                              · exact (mem_filter.mp hd1).1
                              · exact hw
                              · exact (mem_filter.mp hc2).1
                              · exact (mem_filter.mp hd2).1⟩
        obtain ⟨hi0, hi1, hi2, hi3⟩ := hmem i
        obtain ⟨hj0, hj1, hj2, hj3⟩ := hmem j
        generalize hli : layer i = li at hlay hi0 hi1 hi2 hi3
        generalize hlj : layer j = lj at hlay hj0 hj1 hj2 hj3
        fin_cases li <;> fin_cases lj <;> try exact (hlay rfl).elim
        · exact hx1 _ (hj1 rfl) (hi0 rfl ▸ hij)
        · exact hx2 _ (hj2 rfl) (hi0 rfl ▸ hij)
        · exact hx3 _ (hj3 rfl) (hi0 rfl ▸ hij)
        · exact hx1 _ (hi1 rfl) (hj0 rfl ▸ hij.symm)
        · exact h12' _ (hi1 rfl) _ (hj2 rfl) hij
        · exact h13' _ (hi1 rfl) _ (hj3 rfl) hij
        · exact hx2 _ (hi2 rfl) (hj0 rfl ▸ hij.symm)
        · exact h12' _ (hj1 rfl) _ (hi2 rfl) hij.symm
        · exact h23' _ (hi2 rfl) _ (hj3 rfl) hij
        · exact hx3 _ (hi3 rfl) (hj0 rfl ▸ hij.symm)
        · exact h13' _ (hj1 rfl) _ (hi3 rfl) hij.symm
        · exact h23' _ (hj2 rfl) _ (hi3 rfl) hij.symm
    have hedge : ∀ i : Fin 16, M.Adj (f i) (f (i + 1)) := by
      intro i; fin_cases i <;> dsimp [f]
      · exact mem_L1.mp hq1
      · exact (M.mem_neighborFinset _ _).mp (mem_erase.mp hb1).2
      · exact (mem_filter.mp hc1).2.1
      · exact hcd1
      · exact (mem_filter.mp hd1).2.1.symm
      · exact ((M.mem_neighborFinset _ _).mp (mem_erase.mp hb2).2).symm
      · exact (M.mem_neighborFinset _ _).mp (mem_erase.mp ha2).2
      · exact hwa2.symm
      · exact hwa3
      · exact ((M.mem_neighborFinset _ _).mp (mem_erase.mp ha3).2).symm
      · exact (M.mem_neighborFinset _ _).mp (mem_erase.mp hb3).2
      · exact (mem_filter.mp hc2).2.1
      · exact hcd2
      · exact (mem_filter.mp hd2).2.1.symm
      · exact ((M.mem_neighborFinset _ _).mp (mem_erase.mp hb4).2).symm
      · exact (mem_L1.mp hq4).symm
    exact no16 (c16_of_16 f hinj hedge)
  -- Reduce to v1 ≠ z2 and u2 ≠ z3 using ¬C5 (no_z_z_L3_adj)!
  have hz12 : z1 ≠ z2 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp2 h12) hz1 (h ▸ hz2)
  have hz34 : z3 ≠ z4 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp3 hp4 h34) hz3 (h ▸ hz4)
  have hz1L2 : z1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hz1⟩
  have hz2L2 : z2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hz2⟩
  have hz3L2 : z3 ∈ L2 M x := mem_biUnion.mpr ⟨p3, hp3, hz3⟩
  have hz4L2 : z4 ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hz4⟩
  by_cases hv1z : v1 = z2
  · have hu1z : u1 ≠ z1 := fun h => by
      subst hv1z; subst h
      exact no_z_z_L3_adj tri no4 no5 hw hz1L2 hz2L2 hz12 hwz1 hwz2 hr1 hs1 (by omega) he1
    by_cases hu2z : u2 = z3
    · have hv2z : v2 ≠ z4 := fun h => by
        subst hu2z; subst h
        exact no_z_z_L3_adj tri no4 no5 hw hz3L2 hz4L2 hz34 hwz3 hwz4 hr2 hs2 (by omega) he2
      exact hmain hp2 hp1 hp4 hp3 h12.symm h24 h23 h14 h13 h34.symm hz1 hz4 hwz1 hwz4
        hv1 hu1 hv2 hu2 hu1z hv2z hs1 hr1 hs2 hr2 he1.symm he2.symm
    · exact hmain hp2 hp1 hp3 hp4 h12.symm h23 h24 h13 h14 h34 hz1 hz3 hwz1 hwz3
        hv1 hu1 hu2 hv2 hu1z hu2z hs1 hr1 hr2 hs2 he1.symm he2
  · by_cases hu2z : u2 = z3
    · have hv2z : v2 ≠ z4 := fun h => by
        subst hu2z; subst h
        exact no_z_z_L3_adj tri no4 no5 hw hz3L2 hz4L2 hz34 hwz3 hwz4 hr2 hs2 (by omega) he2
      exact hmain hp1 hp2 hp4 hp3 h12 h14 h13 h24 h23 h34.symm hz2 hz4 hwz2 hwz4
        hu1 hv1 hv2 hu2 hv1z hv2z hr1 hs1 hs2 hr2 he1 he2.symm
    · exact hmain hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hz2 hz3 hwz2 hwz3
        hu1 hv1 hu2 hv2 hv1z hu2z hr1 hs1 hr2 hs2 he1 he2


private lemma E_u_br_le_2_of_theta
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w pi pj zi zj : V}
    (hw : w ∈ L3 M x) (hdw : 2 ≤ d2 M x w)
    (hpi : pi ∈ L1 M x) (hpj : pj ∈ L1 M x) (hpij : pi ≠ pj)
    (hzi : zi ∈ B2 M x pi) (hzj : zj ∈ B2 M x pj)
    (hwzi : M.Adj w zi) (hwzj : M.Adj w zj) :
    E_u_br M x zi pj ≤ 2 := by
  unfold E_u_br
  have hziL2 : zi ∈ L2 M x := mem_biUnion.mpr ⟨pi, hpi, hzi⟩
  have hzjL2 : zj ∈ L2 M x := mem_biUnion.mpr ⟨pj, hpj, hzj⟩
  have hzij : zi ≠ zj := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpi hpj hpij) hzi (h ▸ hzj)
  by_cases hst : ∃ v ∈ B2 M x pj, ∀ r ∈ C3 M x zi, ∀ s ∈ M.neighborFinset r ∩ B3 M x pj, s ∈ C3 M x v
  · obtain ⟨v, hv, hto⟩ := hst
    have h1 : ∀ r ∈ C3 M x zi, (M.neighborFinset r ∩ B3 M x pj).card ≤ 1 := by
      intro r hr; rw [Finset.card_le_one]; intro s1 hs1 s2 hs2
      have hvL2 : v ∈ L2 M x := mem_biUnion.mpr ⟨pj, hpj, hv⟩
      have hrv : r ≠ v := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr).1).2.2 hvL2
      by_contra hne
      exact L3_no_two_in_same_L2_parent no4 hne hrv
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs2).1)
        (mem_filter.mp (hto r hr s1 hs1)).2.1 (mem_filter.mp (hto r hr s2 hs2)).2.1
    calc ∑ r ∈ C3 M x zi, (M.neighborFinset r ∩ B3 M x pj).card
        ≤ ∑ _r ∈ C3 M x zi, 1 := Finset.sum_le_sum h1
      _ = (C3 M x zi).card := by simp
      _ ≤ 2 := C3_card_le_2_of_theta reg hpi hzi hw hdw hwzi
  · push Not at hst
    by_cases hempty : ∀ r ∈ C3 M x zi, (M.neighborFinset r ∩ B3 M x pj).card = 0
    · rw [Finset.sum_eq_zero hempty]; omega
    · push Not at hempty
      obtain ⟨r0, hr0, hpos0⟩ := hempty
      obtain ⟨s0, hs0⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos0)
      obtain ⟨v0, hv0, hs0v0⟩ := mem_biUnion.mp (mem_inter.mp hs0).2
      obtain ⟨r1, hr1, s1, hs1, hs1nv0⟩ := hst v0 hv0
      obtain ⟨v1, hv1, hs1v1⟩ := mem_biUnion.mp (mem_inter.mp hs1).2
      have hv01 : v0 ≠ v1 := fun h => hs1nv0 (h ▸ hs1v1)
      have hr01 : r0 = r1 := by
        by_contra hne
        exact L3_single_target_or_single_source tri no4 no8 hpi hpj hzi hv0 hv1 hv01
          (mem_filter.mp hr0).1 (mem_filter.mp hr1).1 hne
          (mem_filter.mp hs0v0).1 (mem_filter.mp hs1v1).1
          (mem_filter.mp hr0).2.1 (mem_filter.mp hr1).2.1
          (mem_filter.mp hs0v0).2.1 (mem_filter.mp hs1v1).2.1
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs0).1)
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
      subst hr01
      have hother : ∀ r ∈ (C3 M x zi).erase r0, (M.neighborFinset r ∩ B3 M x pj).card = 0 := by
        intro r hr; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs; obtain ⟨v, hv, hsv⟩ := mem_biUnion.mp (mem_inter.mp hs).2
        have hrr0 : r ≠ r0 := (mem_erase.mp hr).1
        have hru : r ∈ C3 M x zi := (mem_erase.mp hr).2
        by_cases hvv0 : v = v0
        · subst hvv0
          exact L3_single_target_or_single_source tri no4 no8 hpi hpj hzi hv hv1 hv01
            (mem_filter.mp hru).1 (mem_filter.mp hr0).1 hrr0
            (mem_filter.mp hsv).1 (mem_filter.mp hs1v1).1
            (mem_filter.mp hru).2.1 (mem_filter.mp hr0).2.1
            (mem_filter.mp hsv).2.1 (mem_filter.mp hs1v1).2.1
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1)
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
        · exact L3_single_target_or_single_source tri no4 no8 hpi hpj hzi hv hv0 hvv0
            (mem_filter.mp hru).1 (mem_filter.mp hr0).1 hrr0
            (mem_filter.mp hsv).1 (mem_filter.mp hs0v0).1
            (mem_filter.mp hru).2.1 (mem_filter.mp hr0).2.1
            (mem_filter.mp hsv).2.1 (mem_filter.mp hs0v0).2.1
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1)
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs0).1)
      rw [← Finset.add_sum_erase _ _ hr0, Finset.sum_eq_zero hother, add_zero]
      -- r0 cannot hit C3(zj) by no_z_z_L3_adj!
      have heq : M.neighborFinset r0 ∩ B3 M x pj =
          ((B2 M x pj).erase zj).biUnion (fun v => (M.neighborFinset r0 ∩ B3 M x pj) ∩ C3 M x v) := by
        ext s; simp only [mem_biUnion, mem_inter, mem_erase]
        constructor
        · intro hs; obtain ⟨v, hv, hsv⟩ := mem_biUnion.mp hs.2
          refine ⟨v, ⟨?_, hv⟩, hs, hsv⟩
          intro hveq; subst hveq
          exact no_z_z_L3_adj tri no4 no5 hw hziL2 hzjL2 hzij hwzi hwzj hr0 hsv hdw
            ((M.mem_neighborFinset _ _).mp hs.1)
        · rintro ⟨_, _, hs, _⟩; exact hs
      calc (M.neighborFinset r0 ∩ B3 M x pj).card
          ≤ ∑ v ∈ (B2 M x pj).erase zj, ((M.neighborFinset r0 ∩ B3 M x pj) ∩ C3 M x v).card := by
            conv_lhs => rw [heq]
            exact card_biUnion_le
        _ ≤ ∑ _v ∈ (B2 M x pj).erase zj, 1 := Finset.sum_le_sum fun v hv => by
            rw [Finset.card_le_one]; intro a ha b hb
            rw [mem_inter, mem_inter, M.mem_neighborFinset] at ha hb
            by_contra hne
            have hvL2 : v ∈ L2 M x := mem_biUnion.mpr ⟨pj, hpj, (mem_erase.mp hv).2⟩
            have hr0v : r0 ≠ v := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr0).1).2.2 hvL2
            exact L3_no_two_in_same_L2_parent no4 hne hr0v ha.1.1 hb.1.1
              (mem_filter.mp ha.2).2.1 (mem_filter.mp hb.2).2.1
        _ = ((B2 M x pj).erase zj).card := by simp
        _ = 2 := by rw [card_erase_of_mem hzj, card_B2 reg hpj]

private lemma theta4_adj_bp_rule
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z2 z4 u1 v1 u2 v2 r1 s1 r2 s2 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 4)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hz2 : z2 ∈ B2 M x p2) (hz4 : z4 ∈ B2 M x p4)
    (hwz2 : M.Adj w z2) (hwz4 : M.Adj w z4)
    (hu1 : u1 ∈ B2 M x p1) (hv1 : v1 ∈ B2 M x p2) (hu2 : u2 ∈ B2 M x p1) (hv2 : v2 ∈ B2 M x p3)
    (hu12 : u1 ≠ u2) (hv1z : v1 ≠ z2)
    (hr1 : r1 ∈ C3 M x u1) (hs1 : s1 ∈ C3 M x v1) (hr2 : r2 ∈ C3 M x u2) (hs2 : s2 ∈ C3 M x v2)
    (he1 : M.Adj r1 s1) (he2 : M.Adj r2 s2) : False := by
  let f : Fin 16 → V := ![x, p4, z4, w, z2, p2, v1, s1, r1, u1, p1, u2, r2, s2, v2, p3]
  let layer : Fin 16 → Fin 4 := ![0, 1, 2, 3, 2, 1, 2, 3, 3, 2, 1, 2, 3, 3, 2, 1]
  have hB2disj : ∀ {p q y z : V}, p ∈ L1 M x → q ∈ L1 M x → p ≠ q → y ∈ B2 M x p → z ∈ B2 M x q → y ≠ z :=
    fun hp hq hpq hy hz h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp hq hpq) hy (h ▸ hz)
  have hB3disj : ∀ {p q y z u v : V}, p ∈ L1 M x → q ∈ L1 M x → p ≠ q →
      y ∈ B2 M x p → z ∈ B2 M x q → u ∈ C3 M x y → v ∈ C3 M x z → u ≠ v := by
    intro p q y z u v hp hq hpq hy hz hu hv h
    exact Finset.disjoint_left.mp (B3_pairwiseDisjoint no4 x hp hq hpq)
      (mem_biUnion.mpr ⟨y, hy, hu⟩) (h ▸ mem_biUnion.mpr ⟨z, hz, hv⟩)
  have hne_w : ∀ {y u : V}, u ∈ C3 M x y → u ≠ w := fun hu h => by
    subst h; have := (mem_filter.mp hu).2.2; omega
  have hr12 : r1 ≠ r2 := fun h => by
    subst h; exact hu12 (C3_unique_parent (mem_biUnion.mpr ⟨p1, hp1, hu1⟩) (mem_biUnion.mpr ⟨p1, hp1, hu2⟩) hr1 hr2)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hx1 : ∀ v ∈ L1 M x, x ≠ v := fun v hv h => x_not_mem_L1 (h ▸ hv)
    have hx2 : ∀ v ∈ L2 M x, x ≠ v := fun v hv h => x_not_mem_L2 (h ▸ hv)
    have hx3 : ∀ v ∈ L3 M x, x ≠ v := fun v hv h => x_not_mem_L3 tri (h ▸ hv)
    have h12' : ∀ u ∈ L1 M x, ∀ v ∈ L2 M x, u ≠ v := fun u hu v hv h =>
      Finset.disjoint_left.mp (L1_disjoint_L2 tri x) hu (h ▸ hv)
    have h13' : ∀ u ∈ L1 M x, ∀ v ∈ L3 M x, u ≠ v := fun u hu v hv h =>
      (mem_L3_iff.mp hv).2.1 (h ▸ hu)
    have h23' : ∀ u ∈ L2 M x, ∀ v ∈ L3 M x, u ≠ v := fun u hu v hv h =>
      (mem_L3_iff.mp hv).2.2 (h ▸ hu)
    have hlay0 : ∀ i : Fin 16, layer i = 0 → i = 0 := by decide
    have hlay1 : ∀ i : Fin 16, layer i = 1 → i = 1 ∨ i = 5 ∨ i = 10 ∨ i = 15 := by decide
    have hlay2 : ∀ i : Fin 16, layer i = 2 → i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 9 ∨ i = 11 ∨ i = 14 := by decide
    have hlay3 : ∀ i : Fin 16, layer i = 3 → i = 3 ∨ i = 7 ∨ i = 8 ∨ i = 12 ∨ i = 13 := by decide
    by_cases hlay : layer i = layer j
    · have hl : layer i = 0 ∨ layer i = 1 ∨ layer i = 2 ∨ layer i = 3 := by omega
      rcases hl with hl | hl | hl | hl
      · have hi0 := hlay0 i hl; have hj0 := hlay0 j (hlay.symm.trans hl); exact hne (hi0.trans hj0.symm)
      · rcases hlay1 i hl with rfl | rfl | rfl | rfl <;>
        rcases hlay1 j (hlay.symm.trans hl) with rfl | rfl | rfl | rfl
        all_goals first
          | exact hne rfl
          | exact h12 hij | exact h12.symm hij | exact h13 hij | exact h13.symm hij
          | exact h14 hij | exact h14.symm hij | exact h23 hij | exact h23.symm hij
          | exact h24 hij | exact h24.symm hij | exact h34 hij | exact h34.symm hij
      · rcases hlay2 i hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hlay2 j (hlay.symm.trans hl) with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact hne rfl | exact hu12 hij | exact hu12.symm hij | exact hv1z hij | exact hv1z.symm hij
          | exact hB2disj hp4 hp2 h24.symm hz4 hz2 hij | exact (hB2disj hp4 hp2 h24.symm hz4 hz2).symm hij
          | exact hB2disj hp4 hp2 h24.symm hz4 hv1 hij | exact (hB2disj hp4 hp2 h24.symm hz4 hv1).symm hij
          | exact hB2disj hp4 hp1 h14.symm hz4 hu1 hij | exact (hB2disj hp4 hp1 h14.symm hz4 hu1).symm hij
          | exact hB2disj hp4 hp1 h14.symm hz4 hu2 hij | exact (hB2disj hp4 hp1 h14.symm hz4 hu2).symm hij
          | exact hB2disj hp4 hp3 h34.symm hz4 hv2 hij | exact (hB2disj hp4 hp3 h34.symm hz4 hv2).symm hij
          | exact hB2disj hp2 hp1 h12.symm hz2 hu1 hij | exact (hB2disj hp2 hp1 h12.symm hz2 hu1).symm hij
          | exact hB2disj hp2 hp1 h12.symm hz2 hu2 hij | exact (hB2disj hp2 hp1 h12.symm hz2 hu2).symm hij
          | exact hB2disj hp2 hp3 h23 hz2 hv2 hij | exact (hB2disj hp2 hp3 h23 hz2 hv2).symm hij
          | exact hB2disj hp2 hp1 h12.symm hv1 hu1 hij | exact (hB2disj hp2 hp1 h12.symm hv1 hu1).symm hij
          | exact hB2disj hp2 hp1 h12.symm hv1 hu2 hij | exact (hB2disj hp2 hp1 h12.symm hv1 hu2).symm hij
          | exact hB2disj hp2 hp3 h23 hv1 hv2 hij | exact (hB2disj hp2 hp3 h23 hv1 hv2).symm hij
          | exact hB2disj hp1 hp3 h13 hu1 hv2 hij | exact (hB2disj hp1 hp3 h13 hu1 hv2).symm hij
          | exact hB2disj hp1 hp3 h13 hu2 hv2 hij | exact (hB2disj hp1 hp3 h13 hu2 hv2).symm hij
      · rcases hlay3 i hl with rfl | rfl | rfl | rfl | rfl <;>
        rcases hlay3 j (hlay.symm.trans hl) with rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact hne rfl | exact hr12 hij | exact hr12.symm hij
          | exact hne_w hr1 hij | exact (hne_w hr1).symm hij
          | exact hne_w hs1 hij | exact (hne_w hs1).symm hij
          | exact hne_w hr2 hij | exact (hne_w hr2).symm hij
          | exact hne_w hs2 hij | exact (hne_w hs2).symm hij
          | exact hB3disj hp2 hp1 h12.symm hv1 hu1 hs1 hr1 hij | exact (hB3disj hp2 hp1 h12.symm hv1 hu1 hs1 hr1).symm hij
          | exact hB3disj hp2 hp1 h12.symm hv1 hu2 hs1 hr2 hij | exact (hB3disj hp2 hp1 h12.symm hv1 hu2 hs1 hr2).symm hij
          | exact hB3disj hp2 hp3 h23 hv1 hv2 hs1 hs2 hij | exact (hB3disj hp2 hp3 h23 hv1 hv2 hs1 hs2).symm hij
          | exact hB3disj hp1 hp3 h13 hu1 hv2 hr1 hs2 hij | exact (hB3disj hp1 hp3 h13 hu1 hv2 hr1 hs2).symm hij
          | exact hB3disj hp1 hp3 h13 hu2 hv2 hr2 hs2 hij | exact (hB3disj hp1 hp3 h13 hu2 hv2 hr2 hs2).symm hij
    · have hmem : ∀ k : Fin 16,
          (layer k = 0 → f k = x) ∧
          (layer k = 1 → f k ∈ L1 M x) ∧
          (layer k = 2 → f k ∈ L2 M x) ∧
          (layer k = 3 → f k ∈ L3 M x) := by
        intro k
        refine ⟨fun h => by rw [hlay0 k h]; rfl,
                fun h => by rcases hlay1 k h with rfl | rfl | rfl | rfl <;> assumption,
                fun h => by rcases hlay2 k h with rfl | rfl | rfl | rfl | rfl | rfl
                            · exact mem_biUnion.mpr ⟨p4, hp4, hz4⟩
                            · exact mem_biUnion.mpr ⟨p2, hp2, hz2⟩
                            · exact mem_biUnion.mpr ⟨p2, hp2, hv1⟩
                            · exact mem_biUnion.mpr ⟨p1, hp1, hu1⟩
                            · exact mem_biUnion.mpr ⟨p1, hp1, hu2⟩
                            · exact mem_biUnion.mpr ⟨p3, hp3, hv2⟩,
                fun h => by rcases hlay3 k h with rfl | rfl | rfl | rfl | rfl
                            · exact hw
                            · exact (mem_filter.mp hs1).1
                            · exact (mem_filter.mp hr1).1
                            · exact (mem_filter.mp hr2).1
                            · exact (mem_filter.mp hs2).1⟩
      obtain ⟨hi0, hi1, hi2, hi3⟩ := hmem i
      obtain ⟨hj0, hj1, hj2, hj3⟩ := hmem j
      generalize hli : layer i = li at hlay hi0 hi1 hi2 hi3
      generalize hlj : layer j = lj at hlay hj0 hj1 hj2 hj3
      fin_cases li <;> fin_cases lj <;> try exact (hlay rfl).elim
      · exact hx1 _ (hj1 rfl) (hi0 rfl ▸ hij)
      · exact hx2 _ (hj2 rfl) (hi0 rfl ▸ hij)
      · exact hx3 _ (hj3 rfl) (hi0 rfl ▸ hij)
      · exact hx1 _ (hi1 rfl) (hj0 rfl ▸ hij.symm)
      · exact h12' _ (hi1 rfl) _ (hj2 rfl) hij
      · exact h13' _ (hi1 rfl) _ (hj3 rfl) hij
      · exact hx2 _ (hi2 rfl) (hj0 rfl ▸ hij.symm)
      · exact h12' _ (hj1 rfl) _ (hi2 rfl) hij.symm
      · exact h23' _ (hi2 rfl) _ (hj3 rfl) hij
      · exact hx3 _ (hi3 rfl) (hj0 rfl ▸ hij.symm)
      · exact h13' _ (hj1 rfl) _ (hi3 rfl) hij.symm
      · exact h23' _ (hj2 rfl) _ (hi3 rfl) hij.symm
  have hedge : ∀ i : Fin 16, M.Adj (f i) (f (i + 1)) := by
    intro i; fin_cases i <;> dsimp [f]
    · exact mem_L1.mp hp4
    · exact (M.mem_neighborFinset _ _).mp (mem_erase.mp hz4).2
    · exact hwz4.symm
    · exact hwz2
    · exact ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz2).2).symm
    · exact (M.mem_neighborFinset _ _).mp (mem_erase.mp hv1).2
    · exact (mem_filter.mp hs1).2.1
    · exact he1.symm
    · exact (mem_filter.mp hr1).2.1.symm
    · exact ((M.mem_neighborFinset _ _).mp (mem_erase.mp hu1).2).symm
    · exact (M.mem_neighborFinset _ _).mp (mem_erase.mp hu2).2
    · exact (mem_filter.mp hr2).2.1
    · exact he2
    · exact (mem_filter.mp hs2).2.1.symm
    · exact ((M.mem_neighborFinset _ _).mp (mem_erase.mp hv2).2).symm
    · exact (mem_L1.mp hp3).symm
  exact no16 (c16_of_16 f hinj hedge)


private noncomputable def E_br (M : SimpleGraph V) [DecidableRel M.Adj] (x p q : V) : ℕ :=
  ∑ u ∈ B2 M x p, E_u_br M x u q

private lemma E_br_eq_sum_B3 (_no4 : ¬ cycleGraph 4 ⊑ M) {x p q : V}
    (hp : p ∈ L1 M x) :
    E_br M x p q = ∑ r ∈ B3 M x p, (M.neighborFinset r ∩ B3 M x q).card := by
  unfold E_br E_u_br B3
  rw [Finset.sum_biUnion]
  intro y1 hy1 y2 hy2 hne
  exact C3_pairwiseDisjoint x (mem_biUnion.mpr ⟨p, hp, hy1⟩) (mem_biUnion.mpr ⟨p, hp, hy2⟩) hne

private lemma E_br_symm (no4 : ¬ cycleGraph 4 ⊑ M) {x p q : V}
    (hp : p ∈ L1 M x) (hq : q ∈ L1 M x) :
    E_br M x p q = E_br M x q p := by
  rw [E_br_eq_sum_B3 no4 hp, E_br_eq_sum_B3 no4 hq]
  exact sum_bipartite_edges (B3 M x p) (B3 M x q)

private lemma E_br_le_9
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p q : V} (hp : p ∈ L1 M x) (hq : q ∈ L1 M x) :
    E_br M x p q ≤ 9 := by
  unfold E_br
  calc ∑ u ∈ B2 M x p, E_u_br M x u q
      ≤ ∑ _u ∈ B2 M x p, 3 := Finset.sum_le_sum fun u hu => E_u_br_le_3 reg tri no4 no8 hp hq hu
    _ = 9 := by rw [sum_const, card_B2 reg hp]; rfl

private lemma E_br_pos_iff (no4 : ¬ cycleGraph 4 ⊑ M) {x p q : V} (hp : p ∈ L1 M x) :
    0 < E_br M x p q ↔ ∃ u ∈ B2 M x p, ∃ v ∈ B2 M x q, ∃ r ∈ C3 M x u, ∃ s ∈ C3 M x v, M.Adj r s := by
  rw [E_br_eq_sum_B3 no4 hp, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨r, hr, hpos⟩
    obtain ⟨u, hu, hru⟩ := mem_biUnion.mp hr
    obtain ⟨s, hs⟩ := card_pos.mp hpos
    obtain ⟨v, hv, hsv⟩ := mem_biUnion.mp (mem_inter.mp hs).2
    exact ⟨u, hu, v, hv, r, hru, s, hsv, (M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1⟩
  · rintro ⟨u, hu, v, hv, r, hru, s, hsv, hrs⟩
    refine ⟨r, mem_biUnion.mpr ⟨u, hu, hru⟩, card_pos.mpr ⟨s, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hrs,
      mem_biUnion.mpr ⟨v, hv, hsv⟩⟩⟩⟩

private lemma theta4_two_e3_eq
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 4) :
    two_e3 M x = ∑ p ∈ L1 M x, ∑ q ∈ (L1 M x).erase p, E_br M x p q := by
  have hall := (theta4_sL3_eq_3 reg tri no4 no8 hw hdw).1
  -- w has 0 neighbors in L3 since all 4 neighbors of w are in L2
  have hw0 : (M.neighborFinset w ∩ L3 M x).card = 0 := by
    have hsub : M.neighborFinset w ∩ L2 M x ⊆ M.neighborFinset w := inter_subset_left
    have hcard : (M.neighborFinset w ∩ L2 M x).card = (M.neighborFinset w).card := by
      rw [M.card_neighborFinset_eq_degree, reg w]; exact hdw
    have heq : M.neighborFinset w ∩ L2 M x = M.neighborFinset w := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r hr
    have hr2 : r ∈ L2 M x := (mem_inter.mp (heq ▸ (mem_inter.mp hr).1)).2
    exact (mem_L3_iff.mp (mem_inter.mp hr).2).2.2 hr2
  -- L3  {w} = biUnion of B3
  have hL3_eq : (L3 M x).erase w = (L1 M x).biUnion (B3 M x) := by
    ext r; simp only [mem_erase, mem_biUnion, B3, C3, mem_filter]
    constructor
    · rintro ⟨hrw, hr3⟩
      have hd1 := hall r hr3 hrw
      obtain ⟨y, hy⟩ := card_pos.mp (by dsimp [d2] at hd1; omega : 0 < (M.neighborFinset r ∩ L2 M x).card)
      obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp (mem_inter.mp hy).2
      exact ⟨p, hp, y, hyp, hr3, ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm, hd1⟩
    · rintro ⟨_, _, _, _, hr3, _, hd1⟩
      exact ⟨fun h => by subst h; omega, hr3⟩
  unfold two_e3
  rw [← Finset.add_sum_erase _ _ hw, hw0, zero_add, hL3_eq,
      Finset.sum_biUnion (B3_pairwiseDisjoint no4 x)]
  refine Finset.sum_congr rfl fun p hp => ?_
  -- For r ∈ B3(p), M.neighborFinset r ∩ L3 = biUnion over q ∈ (L1).erase p of (M.neighborFinset r ∩ B3 q)
  have hpart : ∀ r ∈ B3 M x p,
      (M.neighborFinset r ∩ L3 M x).card = ∑ q ∈ (L1 M x).erase p, (M.neighborFinset r ∩ B3 M x q).card := by
    intro r hr
    obtain ⟨u, hu, hru⟩ := mem_biUnion.mp hr
    have heq : M.neighborFinset r ∩ L3 M x =
        ((L1 M x).erase p).biUnion (fun q => M.neighborFinset r ∩ B3 M x q) := by
      ext s; simp only [mem_inter, mem_biUnion, mem_erase]
      constructor
      · rintro ⟨hrs, hs3⟩
        have hsw : s ≠ w := fun h => by
          rw [h] at hrs
          have : r ∈ M.neighborFinset w ∩ L3 M x :=
            mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr ((M.mem_neighborFinset _ _).mp hrs).symm, (mem_filter.mp hru).1⟩
          rw [Finset.card_eq_zero] at hw0; exact (Finset.eq_empty_iff_forall_notMem.mp hw0 r this)
        have hsm : s ∈ (L1 M x).biUnion (B3 M x) := hL3_eq ▸ mem_erase.mpr ⟨hsw, hs3⟩
        obtain ⟨q, hq, hsq⟩ := mem_biUnion.mp hsm
        obtain ⟨v, hv, hsv⟩ := mem_biUnion.mp hsq
        refine ⟨q, ⟨?_, hq⟩, hrs, hsq⟩
        intro hqp; subst hqp
        exact no_same_branch_L3_adj tri no5 (mem_L1.mp hp) hu hv (mem_filter.mp hru).1 hs3
          (mem_filter.mp hru).2.1 (mem_filter.mp hsv).2.1 ((M.mem_neighborFinset _ _).mp hrs)
      · rintro ⟨q, ⟨_, _⟩, hrs, hsq⟩
        obtain ⟨_, _, hsv⟩ := mem_biUnion.mp hsq
        exact ⟨hrs, (mem_filter.mp hsv).1⟩
    rw [heq, Finset.card_biUnion]
    intro q1 hq1 q2 hq2 hne
    exact Disjoint.mono inter_subset_right inter_subset_right
      (B3_pairwiseDisjoint no4 x (mem_erase.mp hq1).2 (mem_erase.mp hq2).2 hne)
  rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => (E_br_eq_sum_B3 no4 hp).symm

omit [Fintype V] in
private lemma card_four_eq {S : Finset V} (h : S.card = 4) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ S = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, c, d, hbc, hbd, hcd, hrest⟩ := card_three_eq (by rw [card_erase_of_mem ha, h] : (S.erase a).card = 3)
  have hab : a ≠ b := (mem_erase.mp (hrest ▸ by simp : b ∈ S.erase a)).1.symm
  have hac : a ≠ c := (mem_erase.mp (hrest ▸ by simp : c ∈ S.erase a)).1.symm
  have had : a ≠ d := (mem_erase.mp (hrest ▸ by simp : d ∈ S.erase a)).1.symm
  exact ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, by rw [← insert_erase ha, hrest]⟩

private lemma theta4_contradiction
    (reg : M.IsRegularOfDegree 4) (hhi : Fintype.card V ≤ 100)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 4) : False := by
  -- Extract the 4 branches p1, p2, p3, p4 and their w-neighbors z1, z2, z3, z4
  obtain ⟨p1, p2, p3, p4, h12, h13, h14, h23, h24, h34, hL1⟩ := card_four_eq (card_L1 reg x)
  have hp1 : p1 ∈ L1 M x := by rw [hL1]; simp
  have hp2 : p2 ∈ L1 M x := by rw [hL1]; simp
  have hp3 : p3 ∈ L1 M x := by rw [hL1]; simp
  have hp4 : p4 ∈ L1 M x := by rw [hL1]; simp
  have hw_hits : ∀ p ∈ L1 M x, ∃ z ∈ B2 M x p, M.Adj w z := by
    intro p hp; by_contra hno; push Not at hno
    have hsub : M.neighborFinset w ∩ L2 M x ⊆ ((L1 M x).erase p).biUnion (B2 M x) := by
      intro z hz; obtain ⟨p', hp', hzp'⟩ := mem_biUnion.mp (mem_inter.mp hz).2
      refine mem_biUnion.mpr ⟨p', mem_erase.mpr ⟨?_, hp'⟩, hzp'⟩
      intro heq; subst heq; exact hno z hzp' ((M.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)
    have hle : (M.neighborFinset w ∩ L2 M x).card ≤ ((L1 M x).erase p).card := by
      have heq : M.neighborFinset w ∩ L2 M x =
          ((L1 M x).erase p).biUnion (fun p' => (M.neighborFinset w ∩ L2 M x) ∩ B2 M x p') := by
        ext z; simp only [mem_biUnion, mem_inter]
        constructor
        · intro hz; obtain ⟨p', hp', hzp'⟩ := mem_biUnion.mp (hsub (mem_inter.mpr hz)); exact ⟨p', hp', hz, hzp'⟩
        · rintro ⟨_, _, hz, _⟩; exact hz
      calc (M.neighborFinset w ∩ L2 M x).card
          ≤ ∑ p' ∈ (L1 M x).erase p, ((M.neighborFinset w ∩ L2 M x) ∩ B2 M x p').card := by
            conv_lhs => rw [heq]
            exact card_biUnion_le
        _ ≤ ∑ _p' ∈ (L1 M x).erase p, 1 := Finset.sum_le_sum fun p' hp' => by
            rw [Finset.card_le_one]; intro z1 hz1 z2 hz2
            rw [mem_inter, mem_inter, M.mem_neighborFinset] at hz1 hz2
            by_contra hne
            have hwp' : w ≠ p' := fun h => by subst h; exact (mem_L3_iff.mp hw).2.1 (mem_erase.mp hp').2
            exact no4 (shortSquare hz1.1.1 ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz1.2).2).symm
              ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz2.2).2) hz2.1.1.symm hwp' hne)
        _ = ((L1 M x).erase p).card := by simp
    have : ((L1 M x).erase p).card = 3 := by rw [card_erase_of_mem hp, card_L1 reg x]
    dsimp [d2] at hdw; omega
  obtain ⟨z1, hz1, hwz1⟩ := hw_hits p1 hp1
  obtain ⟨z2, hz2, hwz2⟩ := hw_hits p2 hp2
  obtain ⟨z3, hz3, hwz3⟩ := hw_hits p3 hp3
  obtain ⟨z4, hz4, hwz4⟩ := hw_hits p4 hp4
  -- Helper: if E_br p q has no edge with v ≠ z_q, then E_br p q ≤ 2;
  --         if E_br p q has an edge (u0, v0) with v0 ≠ z_q AND E_br p r > 0, then E_br p r ≤ 3,
  --         and if BOTH (p, q) and (p, r) have non-z targets, then E_br p q ≤ 3 AND E_br p r ≤ 3!
  have hE_all_to_z : ∀ {p q zp zq : V}, p ∈ L1 M x → q ∈ L1 M x → p ≠ q →
      zp ∈ B2 M x p → zq ∈ B2 M x q → M.Adj w zp → M.Adj w zq →
      (∀ u ∈ B2 M x p, ∀ v ∈ B2 M x q, ∀ r ∈ C3 M x u, ∀ s ∈ C3 M x v, M.Adj r s → v = zq) →
      E_br M x p q ≤ 2 := by
    intro p q zp zq hp hq hpq hzp hzq hwzp hwzq hallz
    rw [E_br_symm no4 hp hq]
    unfold E_br
    rw [← Finset.add_sum_erase _ _ hzq]
    have hzero : ∑ v ∈ (B2 M x q).erase zq, E_u_br M x v p = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      unfold E_u_br
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro r hr
      obtain ⟨u, hu, hru⟩ := mem_biUnion.mp (mem_inter.mp hr).2
      exact (mem_erase.mp hv).1 (hallz u hu v (mem_erase.mp hv).2 r hru s hs ((M.mem_neighborFinset _ _).mp (mem_inter.mp hr).1).symm)
    rw [hzero, add_zero]
    exact E_u_br_le_2_of_theta reg tri no4 no5 no8 hw (by omega) hq hp hpq.symm hzq hzp hwzq hwzp
  have hE_from_one : ∀ {p q u0 : V}, p ∈ L1 M x → q ∈ L1 M x → u0 ∈ B2 M x p →
      (∀ u ∈ B2 M x p, ∀ v ∈ B2 M x q, ∀ r ∈ C3 M x u, ∀ s ∈ C3 M x v, M.Adj r s → u = u0) →
      E_br M x p q ≤ 3 := by
    intro p q u0 hp hq hu0 hallu
    unfold E_br
    rw [← Finset.add_sum_erase _ _ hu0]
    have hzero : ∑ u ∈ (B2 M x p).erase u0, E_u_br M x u q = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      unfold E_u_br
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨v, hv, hsv⟩ := mem_biUnion.mp (mem_inter.mp hs).2
      exact (mem_erase.mp hu).1 (hallu u (mem_erase.mp hu).2 v hv r hr s hsv ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1))
    rw [hzero, add_zero]
    exact E_u_br_le_3 reg tri no4 no8 hp hq hu0
  have hE_from_one_or_to_z : ∀ {p q zp zq u0 : V}, p ∈ L1 M x → q ∈ L1 M x → p ≠ q →
      zp ∈ B2 M x p → zq ∈ B2 M x q → M.Adj w zp → M.Adj w zq → u0 ∈ B2 M x p →
      (∀ u ∈ B2 M x p, ∀ v ∈ B2 M x q, ∀ r ∈ C3 M x u, ∀ s ∈ C3 M x v, M.Adj r s → u = u0 ∨ v = zq) →
      E_br M x p q ≤ 5 := by
    intro p q zp zq u0 hp hq hpq hzp hzq hwzp hwzq hu0 hor
    -- Split E_br p q = E_u_br u0 q + sum_{u != u0} E_u_br u q; second sum <= E_u_br zq p <= 2!
    unfold E_br
    rw [← Finset.add_sum_erase _ _ hu0]
    have h1 : E_u_br M x u0 q ≤ 3 := E_u_br_le_3 reg tri no4 no8 hp hq hu0
    have h2 : ∑ u ∈ (B2 M x p).erase u0, E_u_br M x u q ≤ E_u_br M x zq p := by
      have hlhs : ∑ u ∈ (B2 M x p).erase u0, E_u_br M x u q =
          ∑ r ∈ ((B2 M x p).erase u0).biUnion (C3 M x), (M.neighborFinset r ∩ C3 M x zq).card := by
        rw [Finset.sum_biUnion (fun y1 hy1 y2 hy2 hne =>
          C3_pairwiseDisjoint x (mem_biUnion.mpr ⟨p, hp, (mem_erase.mp hy1).2⟩)
            (mem_biUnion.mpr ⟨p, hp, (mem_erase.mp hy2).2⟩) hne)]
        refine Finset.sum_congr rfl fun u hu => ?_
        unfold E_u_br B3
        refine Finset.sum_congr rfl fun r hr => congrArg Finset.card ?_
        ext s; simp only [mem_inter]
        constructor
        · rintro ⟨hrs, hs⟩
          obtain ⟨v, hv, hsv⟩ := mem_biUnion.mp hs
          rcases hor u (mem_erase.mp hu).2 v hv r hr s hsv ((M.mem_neighborFinset _ _).mp hrs) with h | h
          · exact ((mem_erase.mp hu).1 h).elim
          · exact ⟨hrs, h ▸ hsv⟩
        · rintro ⟨hrs, hs⟩; exact ⟨hrs, mem_biUnion.mpr ⟨zq, hzq, hs⟩⟩
      rw [hlhs]
      have hsb := sum_bipartite_edges (M := M) (((B2 M x p).erase u0).biUnion (C3 M x)) (C3 M x zq)
      rw [hsb]
      unfold E_u_br B3
      refine Finset.sum_le_sum fun s _ => card_le_card fun r hr => ?_
      rw [mem_inter] at hr ⊢
      obtain ⟨u, hu, hru⟩ := mem_biUnion.mp hr.2
      exact ⟨hr.1, mem_biUnion.mpr ⟨u, (mem_erase.mp hu).2, hru⟩⟩
    have h3 : E_u_br M x zq p ≤ 2 :=
      E_u_br_le_2_of_theta reg tri no4 no5 no8 hw (by omega) hq hp hpq.symm hzq hzp hwzq hwzp
    omega
  -- Key star-sum lemma: for any permutation (qa, qb, qc, qd) of L1,
  -- E_br qa qb + E_br qa qc + E_br qa qd ≤ 10!
  have hstar : ∀ {qa qb qc qd za zb zc zd : V},
      qa ∈ L1 M x → qb ∈ L1 M x → qc ∈ L1 M x → qd ∈ L1 M x →
      qa ≠ qb → qa ≠ qc → qa ≠ qd → qb ≠ qc → qb ≠ qd → qc ≠ qd →
      za ∈ B2 M x qa → zb ∈ B2 M x qb → zc ∈ B2 M x qc → zd ∈ B2 M x qd →
      M.Adj w za → M.Adj w zb → M.Adj w zc → M.Adj w zd →
      E_br M x qa qb + E_br M x qa qc + E_br M x qa qd ≤ 10 := by
    intro qa qb qc qd za zb zc zd ha hb hc hd hab hac had hbc hbd hcd
      hza hzb hzc hzd hwza hwzb hwzc hwzd
    -- Check for each of qb, qc, qd whether there is a non-z target edge
    by_cases hnb : ∃ u ∈ B2 M x qa, ∃ v ∈ B2 M x qb, v ≠ zb ∧ ∃ r ∈ C3 M x u, ∃ s ∈ C3 M x v, M.Adj r s
    · obtain ⟨u0, hu0, v0, hv0, hv0z, r0, hr0, s0, hs0, hrs0⟩ := hnb
      have hqc_from_u0 : ∀ u ∈ B2 M x qa, ∀ v ∈ B2 M x qc, ∀ r ∈ C3 M x u, ∀ s ∈ C3 M x v, M.Adj r s → u = u0 := by
        intro u hu v hv r hr s hs hrs; by_contra hne
        exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hb hc hd hab hac had hbc hbd hcd
          hzb hzd hwzb hwzd hu0 hv0 hu hv (Ne.symm hne) hv0z hr0 hs0 hr hs hrs0 hrs
      have hqd_from_u0 : ∀ u ∈ B2 M x qa, ∀ v ∈ B2 M x qd, ∀ r ∈ C3 M x u, ∀ s ∈ C3 M x v, M.Adj r s → u = u0 := by
        intro u hu v hv r hr s hs hrs; by_contra hne
        exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hb hd hc hab had hac hbd hbc hcd.symm
          hzb hzc hwzb hwzc hu0 hv0 hu hv (Ne.symm hne) hv0z hr0 hs0 hr hs hrs0 hrs
      have hEc : E_br M x qa qc ≤ 3 := hE_from_one ha hc hu0 hqc_from_u0
      have hEd : E_br M x qa qd ≤ 3 := hE_from_one ha hd hu0 hqd_from_u0
      by_cases hnc : ∃ u ∈ B2 M x qa, ∃ v ∈ B2 M x qc, v ≠ zc ∧ ∃ r ∈ C3 M x u, ∃ s ∈ C3 M x v, M.Adj r s
      · obtain ⟨u1, hu1, v1, hv1, hv1z, r1, hr1, s1, hs1, hrs1⟩ := hnc
        have hEb : E_br M x qa qb ≤ 3 := hE_from_one ha hb hu1 fun u hu v hv r hr s hs hrs => by
          by_contra hne
          exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hc hb hd hac hab had hbc.symm hcd hbd
            hzc hzd hwzc hwzd hu1 hv1 hu hv (Ne.symm hne) hv1z hr1 hs1 hr hs hrs1 hrs
        omega
      · push Not at hnc
        have hEc2 : E_br M x qa qc ≤ 2 := hE_all_to_z ha hc hac hza hzc hwza hwzc
          fun u hu v hv r hr s hs hrs => by by_contra hne; exact hnc u hu v hv hne r hr s hs hrs
        by_cases hnd : ∃ u ∈ B2 M x qa, ∃ v ∈ B2 M x qd, v ≠ zd ∧ ∃ r ∈ C3 M x u, ∃ s ∈ C3 M x v, M.Adj r s
        · obtain ⟨u2, hu2, v2, hv2, hv2z, r2, hr2, s2, hs2, hrs2⟩ := hnd
          have hEb : E_br M x qa qb ≤ 3 := hE_from_one ha hb hu2 fun u hu v hv r hr s hs hrs => by
            by_contra hne
            exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hd hb hc had hab hac hbd.symm hcd.symm hbc
              hzd hzc hwzd hwzc hu2 hv2 hu hv (Ne.symm hne) hv2z hr2 hs2 hr hs hrs2 hrs
          omega
        · push Not at hnd
          have hEd2 : E_br M x qa qd ≤ 2 := hE_all_to_z ha hd had hza hzd hwza hwzd
            fun u hu v hv r hr s hs hrs => by by_contra hne; exact hnd u hu v hv hne r hr s hs hrs
          by_cases hc0 : E_br M x qa qc = 0
          · by_cases hd0 : E_br M x qa qd = 0
            · have := E_br_le_9 reg tri no4 no8 ha hb; omega
            · obtain ⟨uc, huc, vc, hvc, rc, hrc, sc, hsc, hrsc⟩ := (E_br_pos_iff no4 ha).mp (Nat.pos_of_ne_zero hd0)
              have hEb5 : E_br M x qa qb ≤ 5 := hE_from_one_or_to_z ha hb hab hza hzb hwza hwzb huc
                fun u hu v hv r hr s hs hrs => by
                  by_contra hno; push Not at hno
                  exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hb hd hc hab had hac hbd hbc hcd.symm
                    hzb hzc hwzb hwzc hu hv huc hvc hno.1 hno.2 hr hs hrc hsc hrs hrsc
              omega
          · obtain ⟨uc, huc, vc, hvc, rc, hrc, sc, hsc, hrsc⟩ := (E_br_pos_iff no4 ha).mp (Nat.pos_of_ne_zero hc0)
            have hEb5 : E_br M x qa qb ≤ 5 := hE_from_one_or_to_z ha hb hab hza hzb hwza hwzb huc
              fun u hu v hv r hr s hs hrs => by
                by_contra hno; push Not at hno
                exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hb hc hd hab hac had hbc hbd hcd
                  hzb hzd hwzb hwzd hu hv huc hvc hno.1 hno.2 hr hs hrc hsc hrs hrsc
            omega
    · push Not at hnb
      have hEb2 : E_br M x qa qb ≤ 2 := hE_all_to_z ha hb hab hza hzb hwza hwzb
        fun u hu v hv r hr s hs hrs => by by_contra hne; exact hnb u hu v hv hne r hr s hs hrs
      by_cases hnc : ∃ u ∈ B2 M x qa, ∃ v ∈ B2 M x qc, v ≠ zc ∧ ∃ r ∈ C3 M x u, ∃ s ∈ C3 M x v, M.Adj r s
      · obtain ⟨u1, hu1, v1, hv1, hv1z, r1, hr1, s1, hs1, hrs1⟩ := hnc
        have hEd3 : E_br M x qa qd ≤ 3 := hE_from_one ha hd hu1 fun u hu v hv r hr s hs hrs => by
          by_contra hne
          exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hc hd hb hac had hab hcd hbc.symm hbd.symm
            hzc hzb hwzc hwzb hu1 hv1 hu hv (Ne.symm hne) hv1z hr1 hs1 hr hs hrs1 hrs
        by_cases hnd : ∃ u ∈ B2 M x qa, ∃ v ∈ B2 M x qd, v ≠ zd ∧ ∃ r ∈ C3 M x u, ∃ s ∈ C3 M x v, M.Adj r s
        · obtain ⟨u2, hu2, v2, hv2, hv2z, r2, hr2, s2, hs2, hrs2⟩ := hnd
          have hEc3 : E_br M x qa qc ≤ 3 := hE_from_one ha hc hu2 fun u hu v hv r hr s hs hrs => by
            by_contra hne
            exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hd hc hb had hac hab hcd.symm hbd.symm hbc.symm
              hzd hzb hwzd hwzb hu2 hv2 hu hv (Ne.symm hne) hv2z hr2 hs2 hr hs hrs2 hrs
          omega
        · push Not at hnd
          have hEd2 : E_br M x qa qd ≤ 2 := hE_all_to_z ha hd had hza hzd hwza hwzd
            fun u hu v hv r hr s hs hrs => by by_contra hne; exact hnd u hu v hv hne r hr s hs hrs
          by_cases hb0 : E_br M x qa qb = 0
          · by_cases hd0 : E_br M x qa qd = 0
            · have := E_br_le_9 reg tri no4 no8 ha hc; omega
            · obtain ⟨ud, hud, vd, hvd, rd, hrd, sd, hsd, hrsd⟩ := (E_br_pos_iff no4 ha).mp (Nat.pos_of_ne_zero hd0)
              have hEc5 : E_br M x qa qc ≤ 5 := hE_from_one_or_to_z ha hc hac hza hzc hwza hwzc hud
                fun u hu v hv r hr s hs hrs => by
                  by_contra hno; push Not at hno
                  exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hc hd hb hac had hab hcd hbc.symm hbd.symm
                    hzc hzb hwzc hwzb hu hv hud hvd hno.1 hno.2 hr hs hrd hsd hrs hrsd
              omega
          · obtain ⟨ub, hub, vb, hvb, rb, hrb, sb, hsb, hrsb⟩ := (E_br_pos_iff no4 ha).mp (Nat.pos_of_ne_zero hb0)
            have hEc5 : E_br M x qa qc ≤ 5 := hE_from_one_or_to_z ha hc hac hza hzc hwza hwzc hub
              fun u hu v hv r hr s hs hrs => by
                by_contra hno; push Not at hno
                exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hc hb hd hac hab had hbc.symm hcd hbd
                  hzc hzd hwzc hwzd hu hv hub hvb hno.1 hno.2 hr hs hrb hsb hrs hrsb
            omega
      · push Not at hnc
        have hEc2 : E_br M x qa qc ≤ 2 := hE_all_to_z ha hc hac hza hzc hwza hwzc
          fun u hu v hv r hr s hs hrs => by by_contra hne; exact hnc u hu v hv hne r hr s hs hrs
        by_cases hnd : ∃ u ∈ B2 M x qa, ∃ v ∈ B2 M x qd, v ≠ zd ∧ ∃ r ∈ C3 M x u, ∃ s ∈ C3 M x v, M.Adj r s
        · by_cases hb0 : E_br M x qa qb = 0
          · by_cases hc0 : E_br M x qa qc = 0
            · have := E_br_le_9 reg tri no4 no8 ha hd; omega
            · obtain ⟨uc, huc, vc, hvc, rc, hrc, sc, hsc, hrsc⟩ := (E_br_pos_iff no4 ha).mp (Nat.pos_of_ne_zero hc0)
              have hEd5 : E_br M x qa qd ≤ 5 := hE_from_one_or_to_z ha hd had hza hzd hwza hwzd huc
                fun u hu v hv r hr s hs hrs => by
                  by_contra hno; push Not at hno
                  exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hd hc hb had hac hab hcd.symm hbd.symm hbc.symm
                    hzd hzb hwzd hwzb hu hv huc hvc hno.1 hno.2 hr hs hrc hsc hrs hrsc
              omega
          · obtain ⟨ub, hub, vb, hvb, rb, hrb, sb, hsb, hrsb⟩ := (E_br_pos_iff no4 ha).mp (Nat.pos_of_ne_zero hb0)
            have hEd5 : E_br M x qa qd ≤ 5 := hE_from_one_or_to_z ha hd had hza hzd hwza hwzd hub
              fun u hu v hv r hr s hs hrs => by
                by_contra hno; push Not at hno
                exact theta4_adj_bp_rule tri no4 no16 hw hdw ha hd hb hc had hab hac hbd.symm hcd.symm hbc
                  hzd hzc hwzd hwzc hu hv hub hvb hno.1 hno.2 hr hs hrb hsb hrs hrsb
            omega
        · push Not at hnd
          have hEd2 : E_br M x qa qd ≤ 2 := hE_all_to_z ha hd had hza hzd hwza hwzd
            fun u hu v hv r hr s hs hrs => by by_contra hne; exact hnd u hu v hv hne r hr s hs hrs
          omega
  -- Key triangle-sum lemma: for any 3 distinct branches (qa, qb, qc) + 4th qd,
  -- if all three E_br qa qb, E_br qa qc, E_br qb qc > 0, then their sum ≤ 10!
  have htri_sum : ∀ {qa qb qc qd za zb zc zd : V},
      qa ∈ L1 M x → qb ∈ L1 M x → qc ∈ L1 M x → qd ∈ L1 M x →
      qa ≠ qb → qa ≠ qc → qa ≠ qd → qb ≠ qc → qb ≠ qd → qc ≠ qd →
      za ∈ B2 M x qa → zb ∈ B2 M x qb → zc ∈ B2 M x qc → zd ∈ B2 M x qd →
      M.Adj w za → M.Adj w zb → M.Adj w zc → M.Adj w zd →
      0 < E_br M x qa qb → 0 < E_br M x qa qc → 0 < E_br M x qb qc →
      E_br M x qa qb + E_br M x qa qc + E_br M x qb qc ≤ 10 := by
    intro qa qb qc qd za zb zc zd ha hb hc hd hab hac had hbc hbd hcd
      hza hzb hzc hzd hwza hwzb hwzc hwzd habp hacp hbcp
    -- Helper: at any vertex (p, q, r) with E_br p q > 0 and E_br p r > 0, either E_br p q ≤ 3 or E_br p r ≤ 2,
    -- AND always E_br p q ≤ 5!
    have hpair : ∀ {p q r s zp zq zr zs : V},
        p ∈ L1 M x → q ∈ L1 M x → r ∈ L1 M x → s ∈ L1 M x →
        p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
        zp ∈ B2 M x p → zq ∈ B2 M x q → zr ∈ B2 M x r → zs ∈ B2 M x s →
        M.Adj w zp → M.Adj w zq → M.Adj w zr → M.Adj w zs →
        0 < E_br M x p q → 0 < E_br M x p r →
        E_br M x p q ≤ 5 ∧ (E_br M x p q ≤ 3 ∨ E_br M x p r ≤ 2) := by
      intro p q r s zp zq zr zs hp hq hr hs hpq hpr hps hqr hqs hrs
        hzp hzq hzr hzs hwzp hwzq hwzr hwzs hpqp hprp
      obtain ⟨ur, hur, vr, hvr, rr, hrr, sr, hsr, hrrsr⟩ := (E_br_pos_iff no4 hp).mp hprp
      have hle5 : E_br M x p q ≤ 5 := hE_from_one_or_to_z hp hq hpq hzp hzq hwzp hwzq hur
        fun u hu v hv a ha' b hb' hab' => by
          by_contra hno; push Not at hno
          exact theta4_adj_bp_rule tri no4 no16 hw hdw hp hq hr hs hpq hpr hps hqr hqs hrs
            hzq hzs hwzq hwzs hu hv hur hvr hno.1 hno.2 ha' hb' hrr hsr hab' hrrsr
      refine ⟨hle5, ?_⟩
      by_cases hnr : ∃ u ∈ B2 M x p, ∃ v ∈ B2 M x r, v ≠ zr ∧ ∃ a ∈ C3 M x u, ∃ b ∈ C3 M x v, M.Adj a b
      · obtain ⟨u1, hu1, v1, hv1, hv1z, a1, ha1, b1, hb1, hab1⟩ := hnr
        exact Or.inl (hE_from_one hp hq hu1 fun u hu v hv a ha' b hb' hab' => by
          by_contra hne
          exact theta4_adj_bp_rule tri no4 no16 hw hdw hp hr hq hs hpr hpq hps hqr.symm hrs hqs
            hzr hzs hwzr hwzs hu1 hv1 hu hv (Ne.symm hne) hv1z ha1 hb1 ha' hb' hab1 hab')
      · push Not at hnr
        exact Or.inr (hE_all_to_z hp hr hpr hzp hzr hwzp hwzr
          fun u hu v hv a ha' b hb' hab' => by by_contra hne; exact hnr u hu v hv hne a ha' b hb' hab')
    have ⟨hab5, hab_or⟩ := hpair ha hb hc hd hab hac had hbc hbd hcd hza hzb hzc hzd hwza hwzb hwzc hwzd habp hacp
    have ⟨hac5, hac_or⟩ := hpair ha hc hb hd hac hab had hbc.symm hcd hbd hza hzc hzb hzd hwza hwzc hwzb hwzd hacp habp
    have hbap : 0 < E_br M x qb qa := by rw [E_br_symm no4 hb ha]; exact habp
    have hcbp : 0 < E_br M x qc qb := by rw [E_br_symm no4 hc hb]; exact hbcp
    have hcap : 0 < E_br M x qc qa := by rw [E_br_symm no4 hc ha]; exact hacp
    have ⟨hbc5, hbc_or⟩ := hpair hb hc ha hd hbc hab.symm hbd hac.symm hcd had hzb hzc hza hzd hwzb hwzc hwza hwzd
      hbcp hbap
    have ⟨hcb5, hcb_or⟩ := hpair hc hb ha hd hbc.symm hac.symm hcd hab.symm hbd had hzc hzb hza hzd hwzc hwzb hwza hwzd
      hcbp hcap
    rw [E_br_symm no4 hb ha] at hbc_or
    rw [E_br_symm no4 hc hb, E_br_symm no4 hc ha] at hcb_or
    omega
  -- Now expand two_e3 M x = 2 * (E12 + E13 + E14 + E23 + E24 + E34)
  have hdisj : ∀ {qa qb qc qd za zb zc zd : V},
      qa ∈ L1 M x → qb ∈ L1 M x → qc ∈ L1 M x → qd ∈ L1 M x →
      qa ≠ qb → qa ≠ qc → qa ≠ qd → qb ≠ qc → qb ≠ qd → qc ≠ qd →
      za ∈ B2 M x qa → zb ∈ B2 M x qb → zc ∈ B2 M x qc → zd ∈ B2 M x qd →
      M.Adj w za → M.Adj w zb → M.Adj w zc → M.Adj w zd →
      E_br M x qa qb = 0 ∨ E_br M x qc qd = 0 := by
    intro qa qb qc qd za zb zc zd ha hb hc hd hab hac had hbc hbd hcd
      hza hzb hzc hzd hwza hwzb hwzc hwzd
    by_contra hboth; push Not at hboth
    obtain ⟨u1, hu1, v1, hv1, r1, hr1, s1, hs1, h1⟩ := (E_br_pos_iff no4 ha).mp (Nat.pos_of_ne_zero hboth.1)
    obtain ⟨u2, hu2, v2, hv2, r2, hr2, s2, hs2, h2⟩ := (E_br_pos_iff no4 hc).mp (Nat.pos_of_ne_zero hboth.2)
    exact theta4_no_disjoint_bp tri no4 no5 no16 hw hdw ha hb hc hd hab hac had hbc hbd hcd
      hza hzb hzc hzd hwza hwzb hwzc hwzd hu1 hv1 hu2 hv2 hr1 hs1 hr2 hs2 h1 h2
  have hd12_34 := hdisj hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hz1 hz2 hz3 hz4 hwz1 hwz2 hwz3 hwz4
  have hd13_24 := hdisj hp1 hp3 hp2 hp4 h13 h12 h14 h23.symm h34 h24 hz1 hz3 hz2 hz4 hwz1 hwz3 hwz2 hwz4
  have hd14_23 := hdisj hp1 hp4 hp2 hp3 h14 h12 h13 h24.symm h34.symm h23 hz1 hz4 hz2 hz3 hwz1 hwz4 hwz2 hwz3
  have hs1 := hstar hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hz1 hz2 hz3 hz4 hwz1 hwz2 hwz3 hwz4
  have hs2 := hstar hp2 hp1 hp3 hp4 h12.symm h23 h24 h13 h14 h34 hz2 hz1 hz3 hz4 hwz2 hwz1 hwz3 hwz4
  have hs3 := hstar hp3 hp1 hp2 hp4 h13.symm h23.symm h34 h12 h14 h24 hz3 hz1 hz2 hz4 hwz3 hwz1 hwz2 hwz4
  have hs4 := hstar hp4 hp1 hp2 hp3 h14.symm h24.symm h34.symm h12 h13 h23 hz4 hz1 hz2 hz3 hwz4 hwz1 hwz2 hwz3
  rw [E_br_symm no4 hp2 hp1] at hs2
  rw [E_br_symm no4 hp3 hp1, E_br_symm no4 hp3 hp2] at hs3
  rw [E_br_symm no4 hp4 hp1, E_br_symm no4 hp4 hp2, E_br_symm no4 hp4 hp3] at hs4
  have hsum_le_10 : E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
      E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 ≤ 10 := by
    rcases hd12_34 with h12z | h34z <;> rcases hd13_24 with h13z | h24z <;> rcases hd14_23 with h14z | h23z
    · -- E12=E13=E14=0 -> triangle {2,3,4}
      by_cases h23z' : E_br M x p2 p3 = 0; · omega
      by_cases h24z' : E_br M x p2 p4 = 0; · omega
      by_cases h34z' : E_br M x p3 p4 = 0; · omega
      have := htri_sum hp2 hp3 hp4 hp1 h23 h24 h12.symm h34 h13.symm h14.symm hz2 hz3 hz4 hz1 hwz2 hwz3 hwz4 hwz1
        (Nat.pos_of_ne_zero h23z') (Nat.pos_of_ne_zero h24z') (Nat.pos_of_ne_zero h34z')
      omega
    · omega -- star at p4
    · omega -- star at p3
    · -- E12=E24=E23=0 -> triangle {1,3,4}
      by_cases h13z' : E_br M x p1 p3 = 0; · omega
      by_cases h14z' : E_br M x p1 p4 = 0; · omega
      by_cases h34z' : E_br M x p3 p4 = 0; · omega
      have := htri_sum hp1 hp3 hp4 hp2 h13 h14 h12 h34 h23.symm h24.symm hz1 hz3 hz4 hz2 hwz1 hwz3 hwz4 hwz2
        (Nat.pos_of_ne_zero h13z') (Nat.pos_of_ne_zero h14z') (Nat.pos_of_ne_zero h34z')
      omega
    · omega -- star at p2
    · -- E34=E13=E23=0 -> triangle {1,2,4}
      by_cases h12z' : E_br M x p1 p2 = 0; · omega
      by_cases h14z' : E_br M x p1 p4 = 0; · omega
      by_cases h24z' : E_br M x p2 p4 = 0; · omega
      have := htri_sum hp1 hp2 hp4 hp3 h12 h14 h13 h24 h23 h34.symm hz1 hz2 hz4 hz3 hwz1 hwz2 hwz4 hwz3
        (Nat.pos_of_ne_zero h12z') (Nat.pos_of_ne_zero h14z') (Nat.pos_of_ne_zero h24z')
      omega
    · -- E34=E24=E14=0 -> triangle {1,2,3}
      by_cases h12z' : E_br M x p1 p2 = 0; · omega
      by_cases h13z' : E_br M x p1 p3 = 0; · omega
      by_cases h23z' : E_br M x p2 p3 = 0; · omega
      have := htri_sum hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hz1 hz2 hz3 hz4 hwz1 hwz2 hwz3 hwz4
        (Nat.pos_of_ne_zero h12z') (Nat.pos_of_ne_zero h13z') (Nat.pos_of_ne_zero h23z')
      omega
    · omega -- star at p1
  have htwo_e3 : two_e3 M x ≤ 20 := by
    rw [theta4_two_e3_eq reg tri no4 no5 no8 hw hdw]
    have hexpand : ∑ p ∈ L1 M x, ∑ q ∈ (L1 M x).erase p, E_br M x p q =
        2 * (E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
             E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4) := by
      rw [hL1]
      have he1 : ({p1, p2, p3, p4} : Finset V).erase p1 = {p2, p3, p4} := by
        ext q; simp only [mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hq1, rfl | rfl | rfl | rfl⟩; exact (hq1 rfl).elim; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl); exact ⟨h12.symm, Or.inr (Or.inl rfl)⟩; exact ⟨h13.symm, Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨h14.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      have he2 : ({p1, p2, p3, p4} : Finset V).erase p2 = {p1, p3, p4} := by
        ext q; simp only [mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hq2, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact (hq2 rfl).elim; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl); exact ⟨h12, Or.inl rfl⟩; exact ⟨h23.symm, Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨h24.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      have he3 : ({p1, p2, p3, p4} : Finset V).erase p3 = {p1, p2, p4} := by
        ext q; simp only [mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hq3, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact (hq3 rfl).elim; exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl); exact ⟨h13, Or.inl rfl⟩; exact ⟨h23, Or.inr (Or.inl rfl)⟩; exact ⟨h34.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      have he4 : ({p1, p2, p3, p4} : Finset V).erase p4 = {p1, p2, p3} := by
        ext q; simp only [mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hq4, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact (hq4 rfl).elim
        · rintro (rfl | rfl | rfl); exact ⟨h14, Or.inl rfl⟩; exact ⟨h24, Or.inr (Or.inl rfl)⟩; exact ⟨h34, Or.inr (Or.inr (Or.inl rfl))⟩
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, he1, he2, he3, he4]
      have s21 := E_br_symm no4 hp2 hp1
      have s31 := E_br_symm no4 hp3 hp1
      have s32 := E_br_symm no4 hp3 hp2
      have s41 := E_br_symm no4 hp4 hp1
      have s42 := E_br_symm no4 hp4 hp2
      have s43 := E_br_symm no4 hp4 hp3
      omega
    omega
  have hball := ball_card_identity reg tri no4 x
  have he2 := two_e2_eq_zero tri no5 x
  have hs := (theta4_sL3_eq_3 reg tri no4 no8 hw hdw).2
  have ht := tL4_le_24 reg tri no4 no8 x
  omega

end Theta4Closure


-- ============================================================
-- Section 8 (Odysseus): Θ(3,3,3) (d2(w) = 3) Extra-Collision Structure,
-- tL4 Drop, two_e3 Decomposition, and se = 1..6 Closure
-- ============================================================

section Theta3Closure

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

/-- Extra L3 collisions besides the Θ-pole w: vertices u ∈ L3 \ {w} with d2(u) ≥ 2. -/
private noncomputable def E_coll (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : Finset V :=
  ((L3 M x).erase w).filter fun u => 2 ≤ d2 M x u

/-- Extra L3 collisions hitting branch p ∈ L1(x). -/
private noncomputable def E_br_coll (M : SimpleGraph V) [DecidableRel M.Adj] (x w p : V) : Finset V :=
  (E_coll M x w).filter fun u => ∃ y ∈ B2 M x p, M.Adj u y

/-- Numerical upper bound on t_branch(p) as a function of |B3(p)|, directly from t_branch_bound. -/
private def tb_fn (n : ℕ) : ℕ :=
  if n ≤ 3 then 2 else if n ≤ 5 then 3 else min 6 (n - 2)

private lemma t_branch_le_tb_fn
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p : V} (hp : p ∈ L1 M x) {n : ℕ} (hn : (B3 M x p).card ≤ n) :
    t_branch M x p ≤ tb_fn n := by
  obtain ⟨h6, hor, hle3⟩ := t_branch_bound reg tri no4 no8 hp
  unfold tb_fn
  split_ifs with h1 h2
  · exact hle3 (hn.trans h1)
  · rcases hor with h3 | hsub
    · exact h3
    · omega
  · rcases hor with h3 | hsub <;> omega

/-- Every u ∈ L3 has at most one L2-neighbor in any single branch B2(p) (by ¬C4). -/
private lemma L3_at_most_one_in_B2
    (no4 : ¬ cycleGraph 4 ⊑ M) {x p u y1 y2 : V}
    (hp : p ∈ L1 M x) (hu : u ∈ L3 M x)
    (hy1 : y1 ∈ B2 M x p) (hy2 : y2 ∈ B2 M x p)
    (h1 : M.Adj u y1) (h2 : M.Adj u y2) : y1 = y2 := by
  by_contra hne
  have hup : u ≠ p := fun h => by subst h; exact (mem_L3_iff.mp hu).2.1 hp
  exact no4 (shortSquare h1 ((M.mem_neighborFinset _ _).mp (mem_erase.mp hy1).2).symm
    ((M.mem_neighborFinset _ _).mp (mem_erase.mp hy2).2) h2.symm hup hne)

/-- If d2(w) = 3, there is a unique partition L1(x) = {p1, p2, p3, p4} where w hits
    z1 ∈ B2(p1), z2 ∈ B2(p2), z3 ∈ B2(p3) and misses B2(p4). -/
private lemma theta3_branches
    (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) :
    ∃ p1 p2 p3 p4 z1 z2 z3 : V,
      p1 ∈ L1 M x ∧ p2 ∈ L1 M x ∧ p3 ∈ L1 M x ∧ p4 ∈ L1 M x ∧
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 ∧
      L1 M x = {p1, p2, p3, p4} ∧
      z1 ∈ B2 M x p1 ∧ z2 ∈ B2 M x p2 ∧ z3 ∈ B2 M x p3 ∧
      M.Adj w z1 ∧ M.Adj w z2 ∧ M.Adj w z3 ∧
      (∀ y ∈ B2 M x p4, ¬ M.Adj w y) := by
  -- Extract the 3 L2-neighbors of w
  obtain ⟨z1, z2, z3, hz12, hz13, hz23, hzw⟩ := card_three_eq hdw
  have hz1m : z1 ∈ M.neighborFinset w ∩ L2 M x := by rw [hzw]; simp
  have hz2m : z2 ∈ M.neighborFinset w ∩ L2 M x := by rw [hzw]; simp
  have hz3m : z3 ∈ M.neighborFinset w ∩ L2 M x := by rw [hzw]; simp
  obtain ⟨p1, hp1, hz1⟩ := mem_biUnion.mp (mem_inter.mp hz1m).2
  obtain ⟨p2, hp2, hz2⟩ := mem_biUnion.mp (mem_inter.mp hz2m).2
  obtain ⟨p3, hp3, hz3⟩ := mem_biUnion.mp (mem_inter.mp hz3m).2
  have hwz1 : M.Adj w z1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hz1m).1
  have hwz2 : M.Adj w z2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hz2m).1
  have hwz3 : M.Adj w z3 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hz3m).1
  have h12 : p1 ≠ p2 := fun h => by subst h; exact hz12 (L3_at_most_one_in_B2 no4 hp1 hw hz1 hz2 hwz1 hwz2)
  have h13 : p1 ≠ p3 := fun h => by subst h; exact hz13 (L3_at_most_one_in_B2 no4 hp1 hw hz1 hz3 hwz1 hwz3)
  have h23 : p2 ≠ p3 := fun h => by subst h; exact hz23 (L3_at_most_one_in_B2 no4 hp2 hw hz2 hz3 hwz2 hwz3)
  have hsub123 : ({p1, p2, p3} : Finset V) ⊆ L1 M x := by
    intro p hp; simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> assumption
  have hcard123 : ({p1, p2, p3} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_pair h23]; simp [h12, h13]
  have hcard_diff : (L1 M x \ {p1, p2, p3}).card = 1 := by
    rw [card_sdiff, inter_eq_left.mpr hsub123, card_L1 reg x, hcard123]
  obtain ⟨p4, hp4_eq⟩ := Finset.card_eq_one.mp hcard_diff
  have hp4_mem : p4 ∈ L1 M x \ {p1, p2, p3} := by rw [hp4_eq]; simp
  rw [mem_sdiff, mem_insert, mem_insert, mem_singleton] at hp4_mem
  obtain ⟨hp4, hp4_ne⟩ := hp4_mem; push Not at hp4_ne
  obtain ⟨h14', h24', h34'⟩ := hp4_ne
  have hL1 : L1 M x = {p1, p2, p3, p4} := by
    ext p; simp only [mem_insert, mem_singleton]
    constructor
    · intro hp
      by_cases h : p ∈ ({p1, p2, p3} : Finset V)
      · simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have : p ∈ L1 M x \ {p1, p2, p3} := mem_sdiff.mpr ⟨hp, h⟩
        rw [hp4_eq, mem_singleton] at this
        exact Or.inr (Or.inr (Or.inr this))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hno4 : ∀ y ∈ B2 M x p4, ¬ M.Adj w y := by
    intro y hy hwy
    have hym : y ∈ M.neighborFinset w ∩ L2 M x :=
      mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hwy, mem_biUnion.mpr ⟨p4, hp4, hy⟩⟩
    rw [hzw, mem_insert, mem_insert, mem_singleton] at hym
    rcases hym with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp4 hp1 h14') hy hz1
    · exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp4 hp2 h24') hy hz2
    · exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp4 hp3 h34') hy hz3
  exact ⟨p1, p2, p3, p4, z1, z2, z3, hp1, hp2, hp3, hp4, h12, h13, h14'.symm, h23, h24'.symm, h34'.symm,
    hL1, hz1, hz2, hz3, hwz1, hwz2, hwz3, hno4⟩

/-- Structural characterization of extra collisions E_coll when d2(w) = 3:
    1. Every u ∈ E_coll has d2(u) = 2, one neighbor in B2(p4), and one in B2(p_i) \ {z_i} for a unique i ∈ {1,2,3}.
    2. sL3 = 2 + |E_coll|.
    3. E_coll = E_1 ∪ E_2 ∪ E_3 (pairwise disjoint).
    4. All u ∈ E_coll hitting a given a4 ∈ B2(p4) lie in the SAME E_i.
    5. Within each E_i, any two collisions share their B2(p_i)-neighbor or their B2(p4)-neighbor.
    6. |B3(p_i)| ≤ 8 - |E_i| (i=1,2,3) and |B3(p4)| ≤ 9 - |E_coll|. -/
private lemma theta3_extra_structure
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3) :
    (∀ u ∈ E_coll M x w, d2 M x u = 2 ∧
      (∃ a4 ∈ B2 M x p4, M.Adj u a4) ∧
      ((∃ a1 ∈ (B2 M x p1).erase z1, M.Adj u a1) ∨
       (∃ a2 ∈ (B2 M x p2).erase z2, M.Adj u a2) ∨
       (∃ a3 ∈ (B2 M x p3).erase z3, M.Adj u a3))) ∧
    sL3 M x = 2 + (E_coll M x w).card ∧
    (E_coll M x w).card =
      (E_br_coll M x w p1).card + (E_br_coll M x w p2).card + (E_br_coll M x w p3).card ∧
    (∀ u1 ∈ E_coll M x w, ∀ u2 ∈ E_coll M x w, ∀ a4 ∈ B2 M x p4,
      M.Adj u1 a4 → M.Adj u2 a4 →
      ∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ pj ∈ ({p1, p2, p3} : Finset V),
      u1 ∈ E_br_coll M x w pi → u2 ∈ E_br_coll M x w pj → pi = pj) ∧
    (∀ pi ∈ ({p1, p2, p3} : Finset V),
      ∀ u1 ∈ E_br_coll M x w pi, ∀ u2 ∈ E_br_coll M x w pi,
      ∀ a1 ∈ B2 M x pi, ∀ a2 ∈ B2 M x pi, ∀ b1 ∈ B2 M x p4, ∀ b2 ∈ B2 M x p4,
      M.Adj u1 a1 → M.Adj u1 b1 → M.Adj u2 a2 → M.Adj u2 b2 → a1 = a2 ∨ b1 = b2) ∧
    ((B3 M x p1).card ≤ 8 - (E_br_coll M x w p1).card ∧
     (B3 M x p2).card ≤ 8 - (E_br_coll M x w p2).card ∧
     (B3 M x p3).card ≤ 8 - (E_br_coll M x w p3).card ∧
     (B3 M x p4).card ≤ 9 - (E_coll M x w).card) := by
  -- Helper: u ∈ E_coll cannot hit two distinct branches in {p1, p2, p3}
  have hno_two : ∀ u ∈ E_coll M x w, ∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ pj ∈ ({p1, p2, p3} : Finset V),
      pi ≠ pj → ∀ yi ∈ B2 M x pi, ∀ yj ∈ B2 M x pj, M.Adj u yi → M.Adj u yj → False := by
    intro u hu pi hpi pj hpj hpij yi hyi yj hyj hui huj
    have hu_er := (mem_filter.mp hu).1
    have hu3 := (mem_erase.mp hu_er).2
    have huw := (mem_erase.mp hu_er).1
    simp only [mem_insert, mem_singleton] at hpi hpj
    rcases hpi with rfl | rfl | rfl <;> rcases hpj with rfl | rfl | rfl
    · exact hpij rfl
    · exact no_extra_coll_two_theta_branches tri no4 no8 hw hu3 huw hp1 hp2 hp3 h12 h13 h23 hz1 hz2 hz3 hwz1 hwz2 hwz3 hyi hyj hui huj
    · exact no_extra_coll_two_theta_branches tri no4 no8 hw hu3 huw hp1 hp3 hp2 h13 h12 h23.symm hz1 hz3 hz2 hwz1 hwz3 hwz2 hyi hyj hui huj
    · exact no_extra_coll_two_theta_branches tri no4 no8 hw hu3 huw hp2 hp1 hp3 h12.symm h23 h13 hz2 hz1 hz3 hwz2 hwz1 hwz3 hyi hyj hui huj
    · exact hpij rfl
    · exact no_extra_coll_two_theta_branches tri no4 no8 hw hu3 huw hp2 hp3 hp1 h23 h12.symm h13.symm hz2 hz3 hz1 hwz2 hwz3 hwz1 hyi hyj hui huj
    · exact no_extra_coll_two_theta_branches tri no4 no8 hw hu3 huw hp3 hp1 hp2 h13.symm h23.symm h12 hz3 hz1 hz2 hwz3 hwz1 hwz2 hyi hyj hui huj
    · exact no_extra_coll_two_theta_branches tri no4 no8 hw hu3 huw hp3 hp2 hp1 h23.symm h13.symm h12.symm hz3 hz2 hz1 hwz3 hwz2 hwz1 hyi hyj hui huj
    · exact hpij rfl
  -- Helper: u ∈ E_coll cannot hit z1, z2, or z3!
  have hno_z : ∀ u ∈ E_coll M x w, ∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ zi ∈ B2 M x pi,
      M.Adj w zi → M.Adj u zi → False := by
    intro u hu pi hpi zi hzi hwzi huzi
    have hu_er := (mem_filter.mp hu).1
    have hu3 := (mem_erase.mp hu_er).2
    have huw := (mem_erase.mp hu_er).1
    have hd2u := (mem_filter.mp hu).2
    have hpiL1 : pi ∈ L1 M x := by simp only [mem_insert, mem_singleton] at hpi; rcases hpi with rfl | rfl | rfl; exact hp1; exact hp2; exact hp3
    -- Pick a second L2-neighbor y2 ≠ zi of u
    have hzi_mem : zi ∈ M.neighborFinset u ∩ L2 M x :=
      mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr huzi, mem_biUnion.mpr ⟨pi, hpiL1, hzi⟩⟩
    obtain ⟨y2, hy2m⟩ := card_pos.mp (by
      rw [card_erase_of_mem hzi_mem]; dsimp [d2] at hd2u; omega : 0 < ((M.neighborFinset u ∩ L2 M x).erase zi).card)
    have hy2ne : y2 ≠ zi := (mem_erase.mp hy2m).1
    have hy2i := mem_inter.mp (mem_erase.mp hy2m).2
    have huy2 : M.Adj u y2 := (M.mem_neighborFinset _ _).mp hy2i.1
    obtain ⟨q, hq, hy2q⟩ := mem_biUnion.mp hy2i.2
    have hqne : q ≠ pi := fun h => by subst h; exact hy2ne (L3_at_most_one_in_B2 no4 hpiL1 hu3 hy2q hzi huy2 huzi)
    -- If q ∈ {p1,p2,p3} then hno_two kills it; if q = p4, we get C8!
    rw [hL1, mem_insert, mem_insert, mem_insert, mem_singleton] at hq
    rcases hq with hq | hq | hq | hq
    · exact hno_two u hu pi hpi p1 (by simp) (hq ▸ hqne).symm zi hzi y2 (hq ▸ hy2q) huzi huy2
    · exact hno_two u hu pi hpi p2 (by simp) (hq ▸ hqne).symm zi hzi y2 (hq ▸ hy2q) huzi huy2
    · exact hno_two u hu pi hpi p3 (by simp) (hq ▸ hqne).symm zi hzi y2 (hq ▸ hy2q) huzi huy2
    · rw [hq] at hy2q -- q = p4: Pick another Θ-branch pj ∈ {p1,p2,p3} \ {pi} with zj; C8 = x - pj - zj - w - zi - u - y2 - p4 - x!
      have hother : ∃ pj ∈ L1 M x, ∃ zj ∈ B2 M x pj, pj ≠ pi ∧ pj ≠ p4 ∧ M.Adj w zj := by
        simp only [mem_insert, mem_singleton] at hpi
        rcases hpi with rfl | rfl | rfl
        · exact ⟨p2, hp2, z2, hz2, h12.symm, h24, hwz2⟩
        · exact ⟨p1, hp1, z1, hz1, h12, h14, hwz1⟩
        · exact ⟨p1, hp1, z1, hz1, h13, h14, hwz1⟩
      obtain ⟨pj, hpj, zj, hzj, hpji, hpj4, hwzj⟩ := hother
      have hxpj : M.Adj x pj := mem_L1.mp hpj
      have hxp4 : M.Adj x p4 := mem_L1.mp hp4
      have hpjzj : M.Adj pj zj := (M.mem_neighborFinset _ _).mp (mem_erase.mp hzj).2
      have hp4y2 : M.Adj p4 y2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy2q).2
      have hwpj : w ≠ pj := fun h => by subst h; exact (mem_L3_iff.mp hw).2.1 hpj
      have hup4 : u ≠ p4 := fun h => by subst h; exact (mem_L3_iff.mp hu3).2.1 hp4
      have hzjzi : zj ≠ zi := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpj hpiL1 hpji) hzj (h ▸ hzi)
      have hy2zi : y2 ≠ zi := hy2ne
      exact c8_of_8 tri no4 no8 hxpj hpjzj hwzj.symm hwzi huzi.symm huy2 hp4y2.symm hxp4.symm
        (mem_erase.mp hzj).1.symm hwpj.symm hzjzi huw.symm hy2zi.symm hup4 (mem_erase.mp hy2q).1 hpj4.symm
  -- Part 1: every u ∈ E_coll has d2(u) = 2, hits p4 and one of {p1,p2,p3} \ {z_i}
  have hpart1 : ∀ u ∈ E_coll M x w, d2 M x u = 2 ∧
      (∃ a4 ∈ B2 M x p4, M.Adj u a4) ∧
      ((∃ a1 ∈ (B2 M x p1).erase z1, M.Adj u a1) ∨
       (∃ a2 ∈ (B2 M x p2).erase z2, M.Adj u a2) ∨
       (∃ a3 ∈ (B2 M x p3).erase z3, M.Adj u a3)) := by
    intro u hu
    have hu_er := (mem_filter.mp hu).1
    have hu3 := (mem_erase.mp hu_er).2
    have hd2u := (mem_filter.mp hu).2
    -- Extract 2 distinct L2-neighbors y1, y2 of u
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp (by dsimp [d2] at hd2u; omega : 1 < (M.neighborFinset u ∩ L2 M x).card)
    obtain ⟨q1, hq1, hy1q1⟩ := mem_biUnion.mp (mem_inter.mp hy1).2
    obtain ⟨q2, hq2, hy2q2⟩ := mem_biUnion.mp (mem_inter.mp hy2).2
    have huy1 : M.Adj u y1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hy1).1
    have huy2 : M.Adj u y2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hy2).1
    have hq12 : q1 ≠ q2 := fun h => by subst h; exact hy12 (L3_at_most_one_in_B2 no4 hq1 hu3 hy1q1 hy2q2 huy1 huy2)
    -- At most one of q1, q2 can be in {p1,p2,p3}, so one MUST be p4 and the other in {p1,p2,p3}!
    have hhits_both : (∃ a4 ∈ B2 M x p4, M.Adj u a4) ∧
        (∃ pi ∈ ({p1, p2, p3} : Finset V), ∃ ai ∈ B2 M x pi, M.Adj u ai) := by
      rw [hL1, mem_insert, mem_insert, mem_insert, mem_singleton] at hq1 hq2
      rcases hq1 with hq1 | hq1 | hq1 | hq1 <;> rcases hq2 with hq2 | hq2 | hq2 | hq2
      · exact (hq12 (hq1.trans hq2.symm)).elim
      · exact (hno_two u hu p1 (by simp) p2 (by simp) h12 y1 (hq1 ▸ hy1q1) y2 (hq2 ▸ hy2q2) huy1 huy2).elim
      · exact (hno_two u hu p1 (by simp) p3 (by simp) h13 y1 (hq1 ▸ hy1q1) y2 (hq2 ▸ hy2q2) huy1 huy2).elim
      · exact ⟨⟨y2, hq2 ▸ hy2q2, huy2⟩, p1, by simp, y1, hq1 ▸ hy1q1, huy1⟩
      · exact (hno_two u hu p2 (by simp) p1 (by simp) h12.symm y1 (hq1 ▸ hy1q1) y2 (hq2 ▸ hy2q2) huy1 huy2).elim
      · exact (hq12 (hq1.trans hq2.symm)).elim
      · exact (hno_two u hu p2 (by simp) p3 (by simp) h23 y1 (hq1 ▸ hy1q1) y2 (hq2 ▸ hy2q2) huy1 huy2).elim
      · exact ⟨⟨y2, hq2 ▸ hy2q2, huy2⟩, p2, by simp, y1, hq1 ▸ hy1q1, huy1⟩
      · exact (hno_two u hu p3 (by simp) p1 (by simp) h13.symm y1 (hq1 ▸ hy1q1) y2 (hq2 ▸ hy2q2) huy1 huy2).elim
      · exact (hno_two u hu p3 (by simp) p2 (by simp) h23.symm y1 (hq1 ▸ hy1q1) y2 (hq2 ▸ hy2q2) huy1 huy2).elim
      · exact (hq12 (hq1.trans hq2.symm)).elim
      · exact ⟨⟨y2, hq2 ▸ hy2q2, huy2⟩, p3, by simp, y1, hq1 ▸ hy1q1, huy1⟩
      · exact ⟨⟨y1, hq1 ▸ hy1q1, huy1⟩, p1, by simp, y2, hq2 ▸ hy2q2, huy2⟩
      · exact ⟨⟨y1, hq1 ▸ hy1q1, huy1⟩, p2, by simp, y2, hq2 ▸ hy2q2, huy2⟩
      · exact ⟨⟨y1, hq1 ▸ hy1q1, huy1⟩, p3, by simp, y2, hq2 ▸ hy2q2, huy2⟩
      · exact (hq12 (hq1.trans hq2.symm)).elim
    obtain ⟨⟨a4, ha4, hua4⟩, pi, hpi, ai, hai, huai⟩ := hhits_both
    have hpiL1 : pi ∈ L1 M x := by simp only [mem_insert, mem_singleton] at hpi; rcases hpi with rfl | rfl | rfl; exact hp1; exact hp2; exact hp3
    -- Prove d2(u) = 2: every y ∈ N(u) ∩ L2 is either a4 or ai
    have hd2_eq : d2 M x u = 2 := by
      have heq : M.neighborFinset u ∩ L2 M x = {a4, ai} := by
        ext y; simp only [mem_inter, M.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨huy, hyL2⟩
          obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp hyL2
          by_cases hq4 : q = p4
          · subst hq4; exact Or.inl (L3_at_most_one_in_B2 no4 hp4 hu3 hyq ha4 huy hua4)
          · by_cases hqi : q = pi
            · subst hqi; exact Or.inr (L3_at_most_one_in_B2 no4 hpiL1 hu3 hyq hai huy huai)
            · exfalso
              have hq123 : q ∈ ({p1, p2, p3} : Finset V) := by
                rw [hL1] at hq; simp only [mem_insert, mem_singleton] at hq ⊢
                rcases hq with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact (hq4 rfl).elim
              exact hno_two u hu q hq123 pi hpi hqi y hyq ai hai huy huai
        · rintro (rfl | rfl)
          · exact ⟨hua4, mem_biUnion.mpr ⟨p4, hp4, ha4⟩⟩
          · exact ⟨huai, mem_biUnion.mpr ⟨pi, hpiL1, hai⟩⟩
      have ha4i : a4 ≠ ai := by
        have hp4i : p4 ≠ pi := by simp only [mem_insert, mem_singleton] at hpi; rcases hpi with rfl | rfl | rfl; exact h14.symm; exact h24.symm; exact h34.symm
        exact fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp4 hpiL1 hp4i) ha4 (h ▸ hai)
      dsimp [d2]; rw [heq, card_pair ha4i]
    refine ⟨hd2_eq, ⟨a4, ha4, hua4⟩, ?_⟩
    simp only [mem_insert, mem_singleton] at hpi
    rcases hpi with hpi | hpi | hpi
    · exact Or.inl ⟨ai, mem_erase.mpr ⟨fun h => hno_z u hu p1 (by simp) z1 hz1 hwz1 (h ▸ huai), hpi ▸ hai⟩, huai⟩
    · exact Or.inr (Or.inl ⟨ai, mem_erase.mpr ⟨fun h => hno_z u hu p2 (by simp) z2 hz2 hwz2 (h ▸ huai), hpi ▸ hai⟩, huai⟩)
    · exact Or.inr (Or.inr ⟨ai, mem_erase.mpr ⟨fun h => hno_z u hu p3 (by simp) z3 hz3 hwz3 (h ▸ huai), hpi ▸ hai⟩, huai⟩)
  -- Part 2: sL3 = 2 + |E_coll|
  have hsL3 : sL3 M x = 2 + (E_coll M x w).card := by
    unfold sL3
    rw [← Finset.add_sum_erase _ _ hw, hdw]
    have hsplit : ∑ u ∈ (L3 M x).erase w, (d2 M x u - 1) =
        ∑ u ∈ E_coll M x w, (d2 M x u - 1) +
        ∑ u ∈ ((L3 M x).erase w).filter (fun u => ¬ 2 ≤ d2 M x u), (d2 M x u - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not ((L3 M x).erase w) (fun u => 2 ≤ d2 M x u)]; rfl
    rw [hsplit]
    have h1 : ∑ u ∈ E_coll M x w, (d2 M x u - 1) = (E_coll M x w).card := by
      calc ∑ u ∈ E_coll M x w, (d2 M x u - 1)
          = ∑ _u ∈ E_coll M x w, 1 := Finset.sum_congr rfl fun u hu => by rw [(hpart1 u hu).1]
        _ = (E_coll M x w).card := by simp
    have h0 : ∑ u ∈ ((L3 M x).erase w).filter (fun u => ¬ 2 ≤ d2 M x u), (d2 M x u - 1) = 0 :=
      Finset.sum_eq_zero fun u hu => by have := (mem_filter.mp hu).2; omega
    omega
  -- Part 3: |E_coll| = |E_1| + |E_2| + |E_3|
  have hpart3 : (E_coll M x w).card =
      (E_br_coll M x w p1).card + (E_br_coll M x w p2).card + (E_br_coll M x w p3).card := by
    have hunion : E_coll M x w =
        E_br_coll M x w p1 ∪ (E_br_coll M x w p2 ∪ E_br_coll M x w p3) := by
      ext u; simp only [mem_union, E_br_coll, mem_filter]
      constructor
      · intro hu
        rcases (hpart1 u hu).2.2 with ⟨a1, ha1, h⟩ | ⟨a2, ha2, h⟩ | ⟨a3, ha3, h⟩
        · exact Or.inl ⟨hu, a1, (mem_erase.mp ha1).2, h⟩
        · exact Or.inr (Or.inl ⟨hu, a2, (mem_erase.mp ha2).2, h⟩)
        · exact Or.inr (Or.inr ⟨hu, a3, (mem_erase.mp ha3).2, h⟩)
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hd12 : Disjoint (E_br_coll M x w p1) (E_br_coll M x w p2) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by
        obtain ⟨hu, y1, hy1, huy1⟩ := mem_filter.mp h1
        obtain ⟨_, y2, hy2, huy2⟩ := mem_filter.mp h2
        exact hno_two u hu p1 (by simp) p2 (by simp) h12 y1 hy1 y2 hy2 huy1 huy2
    have hd13 : Disjoint (E_br_coll M x w p1) (E_br_coll M x w p3) :=
      Finset.disjoint_left.mpr fun u h1 h3 => by
        obtain ⟨hu, y1, hy1, huy1⟩ := mem_filter.mp h1
        obtain ⟨_, y3, hy3, huy3⟩ := mem_filter.mp h3
        exact hno_two u hu p1 (by simp) p3 (by simp) h13 y1 hy1 y3 hy3 huy1 huy3
    have hd23 : Disjoint (E_br_coll M x w p2) (E_br_coll M x w p3) :=
      Finset.disjoint_left.mpr fun u h2 h3 => by
        obtain ⟨hu, y2, hy2, huy2⟩ := mem_filter.mp h2
        obtain ⟨_, y3, hy3, huy3⟩ := mem_filter.mp h3
        exact hno_two u hu p2 (by simp) p3 (by simp) h23 y2 hy2 y3 hy3 huy2 huy3
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
        Finset.card_union_of_disjoint hd23]
    omega
  -- Part 4: Same a4 ∈ B2(p4) implies same Θ-branch (by C8: a4 - u1 - ai - pi - x - pj - aj - u2 - a4)
  have hpart4 : ∀ u1 ∈ E_coll M x w, ∀ u2 ∈ E_coll M x w, ∀ a4 ∈ B2 M x p4,
      M.Adj u1 a4 → M.Adj u2 a4 →
      ∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ pj ∈ ({p1, p2, p3} : Finset V),
      u1 ∈ E_br_coll M x w pi → u2 ∈ E_br_coll M x w pj → pi = pj := by
    intro u1 hu1 u2 hu2 a4 ha4 h1a4 h2a4 pi hpi pj hpj h1i h2j
    by_contra hpij
    have hpiL1 : pi ∈ L1 M x := by simp only [mem_insert, mem_singleton] at hpi; rcases hpi with rfl | rfl | rfl; exact hp1; exact hp2; exact hp3
    have hpjL1 : pj ∈ L1 M x := by simp only [mem_insert, mem_singleton] at hpj; rcases hpj with rfl | rfl | rfl; exact hp1; exact hp2; exact hp3
    obtain ⟨_, ai, hai, hu1ai⟩ := mem_filter.mp h1i
    obtain ⟨_, aj, haj, hu2aj⟩ := mem_filter.mp h2j
    have hu1_3 : u1 ∈ L3 M x := (mem_erase.mp (mem_filter.mp hu1).1).2
    have hu2_3 : u2 ∈ L3 M x := (mem_erase.mp (mem_filter.mp hu2).1).2
    have hu12 : u1 ≠ u2 := fun h => by subst h; exact hno_two u1 hu1 pi hpi pj hpj hpij ai hai aj haj hu1ai hu2aj
    have ha4L2 : a4 ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, ha4⟩
    have haiL2 : ai ∈ L2 M x := mem_biUnion.mpr ⟨pi, hpiL1, hai⟩
    have hajL2 : aj ∈ L2 M x := mem_biUnion.mpr ⟨pj, hpjL1, haj⟩
    have hpi4 : pi ≠ p4 := by simp only [mem_insert, mem_singleton] at hpi; rcases hpi with rfl | rfl | rfl; exact h14; exact h24; exact h34
    have hpj4 : pj ≠ p4 := by simp only [mem_insert, mem_singleton] at hpj; rcases hpj with rfl | rfl | rfl; exact h14; exact h24; exact h34
    have ha4_ai : a4 ≠ ai := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp4 hpiL1 hpi4.symm) ha4 (h ▸ hai)
    have ha4_aj : a4 ≠ aj := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp4 hpjL1 hpj4.symm) ha4 (h ▸ haj)
    have hu1pi : u1 ≠ pi := fun h => by subst h; exact (mem_L3_iff.mp hu1_3).2.1 hpiL1
    have hu2pj : u2 ≠ pj := fun h => by subst h; exact (mem_L3_iff.mp hu2_3).2.1 hpjL1
    exact c8_of_8 tri no4 no8 h1a4.symm hu1ai ((M.mem_neighborFinset _ _).mp (mem_erase.mp hai).2).symm
      (mem_L1.mp hpiL1).symm (mem_L1.mp hpjL1) ((M.mem_neighborFinset _ _).mp (mem_erase.mp haj).2)
      hu2aj.symm h2a4
      ha4_ai hu1pi (mem_erase.mp hai).1 hpij (mem_erase.mp haj).1.symm hu2pj.symm ha4_aj.symm hu12.symm
  -- Part 5: Within one E_i, any two collisions share a_i or b (by C8: pi - a1 - u1 - b1 - p4 - b2 - u2 - a2 - pi)
  have hpart5 : ∀ pi ∈ ({p1, p2, p3} : Finset V),
      ∀ u1 ∈ E_br_coll M x w pi, ∀ u2 ∈ E_br_coll M x w pi,
      ∀ a1 ∈ B2 M x pi, ∀ a2 ∈ B2 M x pi, ∀ b1 ∈ B2 M x p4, ∀ b2 ∈ B2 M x p4,
      M.Adj u1 a1 → M.Adj u1 b1 → M.Adj u2 a2 → M.Adj u2 b2 → a1 = a2 ∨ b1 = b2 := by
    intro pi hpi u1 h1i u2 h2i a1 ha1 a2 ha2 b1 hb1 b2 hb2 h1a h1b h2a h2b
    by_contra hboth; push Not at hboth; obtain ⟨ha12, hb12⟩ := hboth
    have hpiL1 : pi ∈ L1 M x := by simp only [mem_insert, mem_singleton] at hpi; rcases hpi with rfl | rfl | rfl; exact hp1; exact hp2; exact hp3
    have hu1_3 : u1 ∈ L3 M x := (mem_erase.mp (mem_filter.mp (mem_filter.mp h1i).1).1).2
    have hu2_3 : u2 ∈ L3 M x := (mem_erase.mp (mem_filter.mp (mem_filter.mp h2i).1).1).2
    have hu12 : u1 ≠ u2 := fun h => by subst h; exact ha12 (L3_at_most_one_in_B2 no4 hpiL1 hu1_3 ha1 ha2 h1a h2a)
    have hpi4 : pi ≠ p4 := by simp only [mem_insert, mem_singleton] at hpi; rcases hpi with rfl | rfl | rfl; exact h14; exact h24; exact h34
    have hu1pi : u1 ≠ pi := fun h => by subst h; exact (mem_L3_iff.mp hu1_3).2.1 hpiL1
    have hu2pi : u2 ≠ pi := fun h => by subst h; exact (mem_L3_iff.mp hu2_3).2.1 hpiL1
    have hu1p4 : u1 ≠ p4 := fun h => by subst h; exact (mem_L3_iff.mp hu1_3).2.1 hp4
    have hu2p4 : u2 ≠ p4 := fun h => by subst h; exact (mem_L3_iff.mp hu2_3).2.1 hp4
    have ha1b1 : a1 ≠ b1 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpiL1 hp4 hpi4) ha1 (h ▸ hb1)
    have ha2b2 : a2 ≠ b2 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpiL1 hp4 hpi4) ha2 (h ▸ hb2)
    exact c8_of_8 tri no4 no8 ((M.mem_neighborFinset _ _).mp (mem_erase.mp ha1).2) h1a.symm h1b
      ((M.mem_neighborFinset _ _).mp (mem_erase.mp hb1).2).symm
      ((M.mem_neighborFinset _ _).mp (mem_erase.mp hb2).2) h2b.symm h2a
      ((M.mem_neighborFinset _ _).mp (mem_erase.mp ha2).2).symm
      hu1pi.symm ha1b1 hu1p4 hb12 hu2p4.symm ha2b2.symm hu2pi ha12.symm
  -- Part 6: |B3(p_i)| ≤ 8 - |E_i| and |B3(p4)| ≤ 9 - |E_coll|
  have hB3_drop : ∀ p ∈ L1 M x, ∀ S : Finset V,
      (∀ u ∈ S, u ∈ L3 M x ∧ 2 ≤ d2 M x u ∧ ∃ y ∈ B2 M x p, M.Adj u y) →
      (B3 M x p).card + S.card ≤ 9 := by
    intro p hp S hS
    -- Count pairs (y, u) with y ∈ B2(p), u ∈ N(y) \ {p}: total is ∑_{y ∈ B2(p)} 3 = 9.
    -- Every u ∈ B3(p) has d2 = 1 and a unique y ∈ B2(p), while every u ∈ S has d2 ≥ 2 and a unique y ∈ B2(p)!
    have hdisj : Disjoint (B3 M x p) S := Finset.disjoint_left.mpr fun u huB huS => by
      obtain ⟨_, _, hru⟩ := mem_biUnion.mp huB
      have h1 := (mem_filter.mp hru).2.2
      have h2 := (hS u huS).2.1
      omega
    have hcard_union : (B3 M x p ∪ S).card = (B3 M x p).card + S.card :=
      Finset.card_union_of_disjoint hdisj
    have hsub : B3 M x p ∪ S ⊆ (B2 M x p).biUnion (fun y => (M.neighborFinset y).erase p) := by
      intro u hu
      rcases mem_union.mp hu with huB | huS
      · obtain ⟨y, hy, hru⟩ := mem_biUnion.mp huB
        refine mem_biUnion.mpr ⟨y, hy, mem_erase.mpr ⟨?_, (M.mem_neighborFinset _ _).mpr (mem_filter.mp hru).2.1⟩⟩
        intro h; subst h; exact (mem_L3_iff.mp (mem_filter.mp hru).1).2.1 hp
      · obtain ⟨hu3, _, y, hy, huy⟩ := hS u huS
        refine mem_biUnion.mpr ⟨y, hy, mem_erase.mpr ⟨?_, (M.mem_neighborFinset _ _).mpr huy.symm⟩⟩
        intro h; subst h; exact (mem_L3_iff.mp hu3).2.1 hp
    calc (B3 M x p).card + S.card
        = (B3 M x p ∪ S).card := hcard_union.symm
      _ ≤ ((B2 M x p).biUnion (fun y => (M.neighborFinset y).erase p)).card := card_le_card hsub
      _ ≤ ∑ y ∈ B2 M x p, ((M.neighborFinset y).erase p).card := card_biUnion_le
      _ = ∑ _y ∈ B2 M x p, 3 := Finset.sum_congr rfl fun y hy => by
          have hpy : M.Adj p y := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy).2
          rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr hpy.symm), M.card_neighborFinset_eq_degree, reg y]
      _ = 9 := by rw [Finset.sum_const, smul_eq_mul, card_B2 reg hp]
  have hB3_1 : (B3 M x p1).card ≤ 8 - (E_br_coll M x w p1).card := by
    have hwnot : w ∉ E_br_coll M x w p1 := fun h => (mem_erase.mp (mem_filter.mp (mem_filter.mp h).1).1).1 rfl
    have hle := hB3_drop p1 hp1 (insert w (E_br_coll M x w p1)) fun u hu => by
      rcases mem_insert.mp hu with rfl | hu'
      · exact ⟨hw, by omega, z1, hz1, hwz1⟩
      · obtain ⟨huc, y, hy, huy⟩ := mem_filter.mp hu'
        exact ⟨(mem_erase.mp (mem_filter.mp huc).1).2, (mem_filter.mp huc).2, y, hy, huy⟩
    rw [card_insert_of_notMem hwnot] at hle; omega
  have hB3_2 : (B3 M x p2).card ≤ 8 - (E_br_coll M x w p2).card := by
    have hwnot : w ∉ E_br_coll M x w p2 := fun h => (mem_erase.mp (mem_filter.mp (mem_filter.mp h).1).1).1 rfl
    have hle := hB3_drop p2 hp2 (insert w (E_br_coll M x w p2)) fun u hu => by
      rcases mem_insert.mp hu with rfl | hu'
      · exact ⟨hw, by omega, z2, hz2, hwz2⟩
      · obtain ⟨huc, y, hy, huy⟩ := mem_filter.mp hu'
        exact ⟨(mem_erase.mp (mem_filter.mp huc).1).2, (mem_filter.mp huc).2, y, hy, huy⟩
    rw [card_insert_of_notMem hwnot] at hle; omega
  have hB3_3 : (B3 M x p3).card ≤ 8 - (E_br_coll M x w p3).card := by
    have hwnot : w ∉ E_br_coll M x w p3 := fun h => (mem_erase.mp (mem_filter.mp (mem_filter.mp h).1).1).1 rfl
    have hle := hB3_drop p3 hp3 (insert w (E_br_coll M x w p3)) fun u hu => by
      rcases mem_insert.mp hu with rfl | hu'
      · exact ⟨hw, by omega, z3, hz3, hwz3⟩
      · obtain ⟨huc, y, hy, huy⟩ := mem_filter.mp hu'
        exact ⟨(mem_erase.mp (mem_filter.mp huc).1).2, (mem_filter.mp huc).2, y, hy, huy⟩
    rw [card_insert_of_notMem hwnot] at hle; omega
  have hB3_4 : (B3 M x p4).card ≤ 9 - (E_coll M x w).card := by
    have hle := hB3_drop p4 hp4 (E_coll M x w) fun u hu =>
      ⟨(mem_erase.mp (mem_filter.mp hu).1).2, (mem_filter.mp hu).2, (hpart1 u hu).2.1⟩
    omega
  exact ⟨hpart1, hsL3, hpart3, hpart4, hpart5, hB3_1, hB3_2, hB3_3, hB3_4⟩

/-- Exact tL4 bound in terms of (|E_1|, |E_2|, |E_3|). -/
private lemma theta3_tL4_bound
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 : V}
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hb1 : (B3 M x p1).card ≤ 8 - (E_br_coll M x w p1).card)
    (hb2 : (B3 M x p2).card ≤ 8 - (E_br_coll M x w p2).card)
    (hb3 : (B3 M x p3).card ≤ 8 - (E_br_coll M x w p3).card)
    (hb4 : (B3 M x p4).card ≤ 9 - (E_coll M x w).card) :
    tL4 M x ≤ tb_fn (8 - (E_br_coll M x w p1).card) + tb_fn (8 - (E_br_coll M x w p2).card) +
              tb_fn (8 - (E_br_coll M x w p3).card) + tb_fn (9 - (E_coll M x w).card) := by
  rw [tL4_eq_sum_branches tri no4 no8 x, hL1]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true]
  have t1 := t_branch_le_tb_fn reg tri no4 no8 hp1 hb1
  have t2 := t_branch_le_tb_fn reg tri no4 no8 hp2 hb2
  have t3 := t_branch_le_tb_fn reg tri no4 no8 hp3 hb3
  have t4 := t_branch_le_tb_fn reg tri no4 no8 hp4 hb4
  omega


/-- Number of L3-neighbors of w (all must lie in B3(p4), and at most 1). -/
private noncomputable def e3_w (M : SimpleGraph V) [DecidableRel M.Adj] (x w p4 : V) : ℕ :=
  (M.neighborFinset w ∩ B3 M x p4).card

/-- Total L3-neighbors of all extra collisions u ∈ E_coll. -/
private noncomputable def e3_extra (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : ℕ :=
  ∑ u ∈ E_coll M x w, (M.neighborFinset u ∩ L3 M x).card

/-- {w} ∪ E_coll is an independent set in M (by ¬C3 and ¬C5), and:
    - w has no L3-neighbor in B3(p1) ∪ B3(p2) ∪ B3(p3), and at most 1 in B3(p4).
    - every u ∈ E_br_coll(p_i) has no L3-neighbor in B3(p_i) ∪ B3(p4). -/
private lemma theta3_coll_adj_rules
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3) :
    (∀ u ∈ E_coll M x w, ¬ M.Adj w u) ∧
    (∀ u1 ∈ E_coll M x w, ∀ u2 ∈ E_coll M x w, ¬ M.Adj u1 u2) ∧
    (∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ r ∈ B3 M x pi, ¬ M.Adj w r) ∧
    e3_w M x w p4 ≤ 1 ∧
    (∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ u ∈ E_br_coll M x w pi,
      (∀ r ∈ B3 M x pi, ¬ M.Adj u r) ∧ (∀ r ∈ B3 M x p4, ¬ M.Adj u r)) := by
  have ⟨hpart1, _, _, _, _, _⟩ := theta3_extra_structure reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4
    h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  -- Helper: no two adjacent L3 vertices can both hit the same branch B2(p)
  have hno_same : ∀ {p y1 y2 u v : V}, p ∈ L1 M x → y1 ∈ B2 M x p → y2 ∈ B2 M x p →
      u ∈ L3 M x → v ∈ L3 M x → M.Adj y1 u → M.Adj y2 v → ¬ M.Adj u v :=
    fun hp hy1 hy2 hu hv h1 h2 => no_same_branch_L3_adj tri no5 (mem_L1.mp hp) hy1 hy2 hu hv h1 h2
  have hw_not_u : ∀ u ∈ E_coll M x w, ¬ M.Adj w u := by
    intro u hu hwu
    have hu3 : u ∈ L3 M x := (mem_erase.mp (mem_filter.mp hu).1).2
    rcases (hpart1 u hu).2.2 with ⟨a1, ha1, hua1⟩ | ⟨a2, ha2, hua2⟩ | ⟨a3, ha3, hua3⟩
    · exact hno_same hp1 hz1 (mem_erase.mp ha1).2 hw hu3 hwz1.symm hua1.symm hwu
    · exact hno_same hp2 hz2 (mem_erase.mp ha2).2 hw hu3 hwz2.symm hua2.symm hwu
    · exact hno_same hp3 hz3 (mem_erase.mp ha3).2 hw hu3 hwz3.symm hua3.symm hwu
  have hu_not_u : ∀ u1 ∈ E_coll M x w, ∀ u2 ∈ E_coll M x w, ¬ M.Adj u1 u2 := by
    intro u1 hu1 u2 hu2 h12'
    have hu1_3 : u1 ∈ L3 M x := (mem_erase.mp (mem_filter.mp hu1).1).2
    have hu2_3 : u2 ∈ L3 M x := (mem_erase.mp (mem_filter.mp hu2).1).2
    obtain ⟨b1, hb1, h1b⟩ := (hpart1 u1 hu1).2.1
    obtain ⟨b2, hb2, h2b⟩ := (hpart1 u2 hu2).2.1
    exact hno_same hp4 hb1 hb2 hu1_3 hu2_3 h1b.symm h2b.symm h12'
  have hw_not_theta : ∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ r ∈ B3 M x pi, ¬ M.Adj w r := by
    intro pi hpi r hr hwr
    obtain ⟨y, hy, hry⟩ := mem_biUnion.mp hr
    have hr3 := (mem_filter.mp hry).1
    have hyr := (mem_filter.mp hry).2.1
    simp only [mem_insert, mem_singleton] at hpi
    rcases hpi with rfl | rfl | rfl
    · exact hno_same hp1 hz1 hy hw hr3 hwz1.symm hyr hwr
    · exact hno_same hp2 hz2 hy hw hr3 hwz2.symm hyr hwr
    · exact hno_same hp3 hz3 hy hw hr3 hwz3.symm hyr hwr
  have he3w_le : e3_w M x w p4 ≤ 1 := by
    -- N(w) ∩ B3(p4) and N(w) ∩ L2 are disjoint subsets of N(w), and |N(w)| = 4, |N(w) ∩ L2| = 3
    have hdisj : Disjoint (M.neighborFinset w ∩ B3 M x p4) (M.neighborFinset w ∩ L2 M x) :=
      Finset.disjoint_left.mpr fun r hr1 hr2 => by
        obtain ⟨_, _, hry⟩ := mem_biUnion.mp (mem_inter.mp hr1).2
        exact (mem_L3_iff.mp (mem_filter.mp hry).1).2.2 (mem_inter.mp hr2).2
    have hsub : (M.neighborFinset w ∩ B3 M x p4) ∪ (M.neighborFinset w ∩ L2 M x) ⊆ M.neighborFinset w :=
      Finset.union_subset inter_subset_left inter_subset_left
    have hle := card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, M.card_neighborFinset_eq_degree, reg w] at hle
    dsimp [e3_w, d2] at hle hdw ⊢; omega
  have hu_not_own : ∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ u ∈ E_br_coll M x w pi,
      (∀ r ∈ B3 M x pi, ¬ M.Adj u r) ∧ (∀ r ∈ B3 M x p4, ¬ M.Adj u r) := by
    intro pi hpi u hui
    obtain ⟨hu, ai, hai, huai⟩ := mem_filter.mp hui
    have hu3 : u ∈ L3 M x := (mem_erase.mp (mem_filter.mp hu).1).2
    have hpiL1 : pi ∈ L1 M x := by simp only [mem_insert, mem_singleton] at hpi; rcases hpi with rfl | rfl | rfl; exact hp1; exact hp2; exact hp3
    obtain ⟨a4, ha4, hua4⟩ := (hpart1 u hu).2.1
    refine ⟨fun r hr hur => ?_, fun r hr hur => ?_⟩
    · obtain ⟨y, hy, hry⟩ := mem_biUnion.mp hr
      exact hno_same hpiL1 hai hy hu3 (mem_filter.mp hry).1 huai.symm (mem_filter.mp hry).2.1 hur
    · obtain ⟨y, hy, hry⟩ := mem_biUnion.mp hr
      exact hno_same hp4 ha4 hy hu3 (mem_filter.mp hry).1 hua4.symm (mem_filter.mp hry).2.1 hur
  exact ⟨hw_not_u, hu_not_u, hw_not_theta, he3w_le, hu_not_own⟩

/-- Exact two_e3 decomposition when d2(w) = 3:
    two_e3 = 2 * (E12 + E13 + E14 + E23 + E24 + E34 + e3_w + e3_extra). -/
private lemma theta3_two_e3_eq
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3) :
    two_e3 M x = 2 * (E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
                      E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
                      e3_w M x w p4 + e3_extra M x w) := by
  have ⟨hw_not_u, hu_not_u, hw_not_theta, _, _⟩ := theta3_coll_adj_rules reg tri no4 no5 no8 hw hdw
    hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  -- Partition L3 = {w} ∪ E_coll ∪ P where P = (L1).biUnion (B3) = {u ∈ L3 | d2 u = 1}
  set P := (L1 M x).biUnion (B3 M x)
  have hP_eq : ∀ u, u ∈ P ↔ u ∈ L3 M x ∧ d2 M x u = 1 := by
    intro u; simp only [P, mem_biUnion, B3, C3, mem_filter]
    constructor
    · rintro ⟨_, _, _, _, hu3, _, hd1⟩; exact ⟨hu3, hd1⟩
    · rintro ⟨hu3, hd1⟩
      obtain ⟨y, hy⟩ := card_pos.mp (by dsimp [d2] at hd1; omega : 0 < (M.neighborFinset u ∩ L2 M x).card)
      obtain ⟨p, hp, hyp⟩ := mem_biUnion.mp (mem_inter.mp hy).2
      exact ⟨p, hp, y, hyp, hu3, ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm, hd1⟩
  have hL3_part : L3 M x = insert w (E_coll M x w ∪ P) := by
    ext u; simp only [mem_insert, mem_union, E_coll, mem_filter, mem_erase, hP_eq]
    constructor
    · intro hu
      by_cases huw : u = w
      · exact Or.inl huw
      · have hd_pos : 1 ≤ d2 M x u := by
          obtain ⟨y, hy, hyu⟩ := mem_L3_iff.mp hu |>.1
          exact card_pos.mpr ⟨y, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hyu.symm, hy⟩⟩
        by_cases h2 : 2 ≤ d2 M x u
        · exact Or.inr (Or.inl ⟨⟨huw, hu⟩, h2⟩)
        · exact Or.inr (Or.inr ⟨hu, by omega⟩)
    · rintro (rfl | ⟨⟨_, hu⟩, _⟩ | ⟨hu, _⟩) <;> assumption
  have hdisj_EP : Disjoint (E_coll M x w) P := Finset.disjoint_left.mpr fun u hE hP => by
    have h1 := (mem_filter.mp hE).2; have h2 := (hP_eq u).mp hP |>.2; omega
  have hw_not_EP : w ∉ E_coll M x w ∪ P := fun h => by
    rcases mem_union.mp h with hE | hP
    · exact (mem_erase.mp (mem_filter.mp hE).1).1 rfl
    · have := (hP_eq w).mp hP |>.2; omega
  -- 1. w's L3-neighbors = N(w) ∩ B3(p4)
  have hw_L3 : (M.neighborFinset w ∩ L3 M x).card = e3_w M x w p4 := by
    unfold e3_w; congr 1; ext r; simp only [mem_inter, M.mem_neighborFinset]
    constructor
    · rintro ⟨hwr, hr3⟩
      have hrw : r ≠ w := (M.ne_of_adj hwr).symm
      rw [hL3_part, mem_insert, mem_union] at hr3
      rcases hr3 with rfl | hE | hP
      · exact (hrw rfl).elim
      · exact (hw_not_u r hE hwr).elim
      · obtain ⟨p, hp, hrp⟩ := mem_biUnion.mp hP
        rw [hL1, mem_insert, mem_insert, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact (hw_not_theta p (by simp) r hrp hwr).elim
        · exact (hw_not_theta p (by simp) r hrp hwr).elim
        · exact (hw_not_theta p (by simp) r hrp hwr).elim
        · exact ⟨hwr, hrp⟩
    · rintro ⟨hwr, hr4⟩
      obtain ⟨_, _, hry⟩ := mem_biUnion.mp hr4
      exact ⟨hwr, (mem_filter.mp hry).1⟩
  -- 2. For u ∈ E_coll, N(u) ∩ L3 = N(u) ∩ P
  have hE_L3 : ∀ u ∈ E_coll M x w, M.neighborFinset u ∩ L3 M x = M.neighborFinset u ∩ P := by
    intro u hu; ext r; simp only [mem_inter, M.mem_neighborFinset]
    constructor
    · rintro ⟨hur, hr3⟩
      rw [hL3_part, mem_insert, mem_union] at hr3
      rcases hr3 with rfl | hE | hP
      · exact (hw_not_u u hu hur.symm).elim
      · exact (hu_not_u u hu r hE hur).elim
      · exact ⟨hur, hP⟩
    · rintro ⟨hur, hP⟩; exact ⟨hur, ((hP_eq r).mp hP).1⟩
  -- 3. Sum over P splits into (P↔{w}) + (P↔E_coll) + (P↔P)
  have hP_split : ∑ r ∈ P, (M.neighborFinset r ∩ L3 M x).card =
      (∑ r ∈ P, (M.neighborFinset r ∩ {w}).card) +
      (∑ r ∈ P, (M.neighborFinset r ∩ E_coll M x w).card) +
      (∑ r ∈ P, (M.neighborFinset r ∩ P).card) := by
    have hpt : ∀ r ∈ P, (M.neighborFinset r ∩ L3 M x).card =
        (M.neighborFinset r ∩ {w}).card + (M.neighborFinset r ∩ E_coll M x w).card +
        (M.neighborFinset r ∩ P).card := by
      intro r _
      have heq : M.neighborFinset r ∩ L3 M x =
          (M.neighborFinset r ∩ {w}) ∪ ((M.neighborFinset r ∩ E_coll M x w) ∪ (M.neighborFinset r ∩ P)) := by
        rw [hL3_part]; ext s; simp only [mem_inter, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, rfl | hE | hP⟩
          · exact Or.inl ⟨h1, rfl⟩
          · exact Or.inr (Or.inl ⟨h1, hE⟩)
          · exact Or.inr (Or.inr ⟨h1, hP⟩)
        · rintro (⟨h1, rfl⟩ | ⟨h1, hE⟩ | ⟨h1, hP⟩)
          · exact ⟨h1, Or.inl rfl⟩
          · exact ⟨h1, Or.inr (Or.inl hE)⟩
          · exact ⟨h1, Or.inr (Or.inr hP)⟩
      have hd1 : Disjoint (M.neighborFinset r ∩ {w}) ((M.neighborFinset r ∩ E_coll M x w) ∪ (M.neighborFinset r ∩ P)) :=
        Finset.disjoint_left.mpr fun s h1 h2 => by
          have hsw : s = w := mem_singleton.mp (mem_inter.mp h1).2
          subst hsw
          rcases mem_union.mp h2 with hE | hP'
          · exact hw_not_EP (mem_union_left _ (mem_inter.mp hE).2)
          · exact hw_not_EP (mem_union_right _ (mem_inter.mp hP').2)
      have hd2 : Disjoint (M.neighborFinset r ∩ E_coll M x w) (M.neighborFinset r ∩ P) :=
        Disjoint.mono inter_subset_right inter_subset_right hdisj_EP
      rw [heq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]; omega
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- 4. By sum_bipartite_edges: P↔{w} = e3_w and P↔E_coll = e3_extra
  have hPw : ∑ r ∈ P, (M.neighborFinset r ∩ {w}).card = e3_w M x w p4 := by
    rw [sum_bipartite_edges P {w}, Finset.sum_singleton]
    have heq : M.neighborFinset w ∩ P = M.neighborFinset w ∩ B3 M x p4 := by
      ext r; simp only [mem_inter, M.mem_neighborFinset]
      constructor
      · rintro ⟨hwr, hP⟩
        obtain ⟨p, hp, hrp⟩ := mem_biUnion.mp hP
        rw [hL1, mem_insert, mem_insert, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact (hw_not_theta p (by simp) r hrp hwr).elim
        · exact (hw_not_theta p (by simp) r hrp hwr).elim
        · exact (hw_not_theta p (by simp) r hrp hwr).elim
        · exact ⟨hwr, hrp⟩
      · rintro ⟨hwr, hr4⟩; exact ⟨hwr, mem_biUnion.mpr ⟨p4, hp4, hr4⟩⟩
    exact congrArg Finset.card heq
  have hPE : ∑ r ∈ P, (M.neighborFinset r ∩ E_coll M x w).card = e3_extra M x w := by
    rw [sum_bipartite_edges P (E_coll M x w)]
    unfold e3_extra
    exact Finset.sum_congr rfl fun u hu => congrArg Finset.card (hE_L3 u hu).symm
  -- 5. P↔P = 2 * (E12 + E13 + E14 + E23 + E24 + E34)
  have hPP : ∑ r ∈ P, (M.neighborFinset r ∩ P).card =
      2 * (E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
           E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4) := by
    have hsum1 : ∑ r ∈ P, (M.neighborFinset r ∩ P).card =
        ∑ p ∈ L1 M x, ∑ q ∈ (L1 M x).erase p, E_br M x p q := by
      rw [Finset.sum_biUnion (B3_pairwiseDisjoint no4 x)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpart : ∀ r ∈ B3 M x p,
          (M.neighborFinset r ∩ P).card = ∑ q ∈ (L1 M x).erase p, (M.neighborFinset r ∩ B3 M x q).card := by
        intro r hr
        obtain ⟨u, hu, hru⟩ := mem_biUnion.mp hr
        have heq : M.neighborFinset r ∩ P =
            ((L1 M x).erase p).biUnion (fun q => M.neighborFinset r ∩ B3 M x q) := by
          ext s; simp only [mem_inter, mem_biUnion, mem_erase]
          constructor
          · rintro ⟨hrs, hsP⟩
            obtain ⟨q, hq, hsq⟩ := mem_biUnion.mp hsP
            obtain ⟨v, hv, hsv⟩ := mem_biUnion.mp hsq
            refine ⟨q, ⟨?_, hq⟩, hrs, hsq⟩
            intro hqp; subst hqp
            exact no_same_branch_L3_adj tri no5 (mem_L1.mp hp) hu hv (mem_filter.mp hru).1
              (mem_filter.mp hsv).1 (mem_filter.mp hru).2.1 (mem_filter.mp hsv).2.1
              ((M.mem_neighborFinset _ _).mp hrs)
          · rintro ⟨q, ⟨_, hq⟩, hrs, hsq⟩; exact ⟨hrs, mem_biUnion.mpr ⟨q, hq, hsq⟩⟩
        rw [heq, Finset.card_biUnion]
        intro q1 hq1 q2 hq2 hne
        exact Disjoint.mono inter_subset_right inter_subset_right
          (B3_pairwiseDisjoint no4 x (mem_erase.mp hq1).2 (mem_erase.mp hq2).2 hne)
      rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => (E_br_eq_sum_B3 no4 hp).symm
    rw [hsum1, hL1]
    have he1 : ({p1, p2, p3, p4} : Finset V).erase p1 = {p2, p3, p4} := by
      ext q; simp only [mem_erase, mem_insert, mem_singleton]; constructor
      · rintro ⟨hq1, rfl | rfl | rfl | rfl⟩; exact (hq1 rfl).elim; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl); exact ⟨h12.symm, Or.inr (Or.inl rfl)⟩; exact ⟨h13.symm, Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨h14.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    have he2 : ({p1, p2, p3, p4} : Finset V).erase p2 = {p1, p3, p4} := by
      ext q; simp only [mem_erase, mem_insert, mem_singleton]; constructor
      · rintro ⟨hq2, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact (hq2 rfl).elim; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl); exact ⟨h12, Or.inl rfl⟩; exact ⟨h23.symm, Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨h24.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    have he3 : ({p1, p2, p3, p4} : Finset V).erase p3 = {p1, p2, p4} := by
      ext q; simp only [mem_erase, mem_insert, mem_singleton]; constructor
      · rintro ⟨hq3, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact (hq3 rfl).elim; exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl); exact ⟨h13, Or.inl rfl⟩; exact ⟨h23, Or.inr (Or.inl rfl)⟩; exact ⟨h34.symm, Or.inr (Or.inr (Or.inr rfl))⟩
    have he4 : ({p1, p2, p3, p4} : Finset V).erase p4 = {p1, p2, p3} := by
      ext q; simp only [mem_erase, mem_insert, mem_singleton]; constructor
      · rintro ⟨hq4, rfl | rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact (hq4 rfl).elim
      · rintro (rfl | rfl | rfl); exact ⟨h14, Or.inl rfl⟩; exact ⟨h24, Or.inr (Or.inl rfl)⟩; exact ⟨h34, Or.inr (Or.inr (Or.inl rfl))⟩
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true, he1, he2, he3, he4]
    have s21 := E_br_symm no4 hp2 hp1
    have s31 := E_br_symm no4 hp3 hp1
    have s32 := E_br_symm no4 hp3 hp2
    have s41 := E_br_symm no4 hp4 hp1
    have s42 := E_br_symm no4 hp4 hp2
    have s43 := E_br_symm no4 hp4 hp3
    omega
  -- Combine all pieces!
  unfold two_e3
  have hsum_part : ∑ r ∈ L3 M x, (M.neighborFinset r ∩ L3 M x).card =
      (M.neighborFinset w ∩ L3 M x).card +
      ((∑ r ∈ E_coll M x w, (M.neighborFinset r ∩ L3 M x).card) +
       (∑ r ∈ P, (M.neighborFinset r ∩ L3 M x).card)) := by
    let g : V → ℕ := fun r => (M.neighborFinset r ∩ L3 M x).card
    change ∑ r ∈ L3 M x, g r = g w + ((∑ r ∈ E_coll M x w, g r) + (∑ r ∈ P, g r))
    rw [hL3_part, Finset.sum_insert hw_not_EP, Finset.sum_union hdisj_EP]
  have hE_L3_sum : ∑ u ∈ E_coll M x w, (M.neighborFinset u ∩ L3 M x).card = e3_extra M x w := rfl
  rw [hsum_part, hw_L3, hE_L3_sum, hP_split, hPw, hPE, hPP]
  omega

end Theta3Closure


-- ============================================================
-- Extracted from milestone 22d93971 section 9b: cardinality lemmas used by the slot wiring.
section Theta3RegimeAAndWiring

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

/-- Every u ∈ E_br_coll p1 has a neighbor in (B2 p1).erase z1. -/
private lemma E_br_coll_mem_erase
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 u : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hu : u ∈ E_br_coll M x w p1) :
    ∃ a ∈ (B2 M x p1).erase z1, M.Adj u a := by
  have hstruct := theta3_extra_structure reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4
    h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  have huE : u ∈ E_coll M x w := (mem_filter.mp hu).1
  obtain ⟨y1, hy1, huy1⟩ := (mem_filter.mp hu).2
  obtain ⟨hd2, ⟨b, hb, hub⟩, h1 | h2 | h3⟩ := hstruct.1 u huE
  · exact h1
  · obtain ⟨a2, ha2, hua2⟩ := h2
    have hy1L2 : y1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hy1⟩
    have ha2L2 : a2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, (mem_erase.mp ha2).2⟩
    have hbL2 : b ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hb⟩
    have hya : y1 ≠ a2 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp2 h12) hy1 (h ▸ (mem_erase.mp ha2).2)
    have hyb : y1 ≠ b := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp4 h14) hy1 (h ▸ hb)
    have hab : a2 ≠ b := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp4 h24) (mem_erase.mp ha2).2 (h ▸ hb)
    have hsub : ({y1, a2, b} : Finset V) ⊆ M.neighborFinset u ∩ L2 M x := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr huy1, hy1L2⟩
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hua2, ha2L2⟩
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hub, hbL2⟩
    have h3c : ({y1, a2, b} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_pair hab]; simp [hya, hyb]
    have := card_le_card hsub; unfold d2 at hd2; omega
  · obtain ⟨a3, ha3, hua3⟩ := h3
    have hy1L2 : y1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hy1⟩
    have ha3L2 : a3 ∈ L2 M x := mem_biUnion.mpr ⟨p3, hp3, (mem_erase.mp ha3).2⟩
    have hbL2 : b ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hb⟩
    have hya : y1 ≠ a3 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp3 h13) hy1 (h ▸ (mem_erase.mp ha3).2)
    have hyb : y1 ≠ b := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp4 h14) hy1 (h ▸ hb)
    have hab : a3 ≠ b := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp3 hp4 h34) (mem_erase.mp ha3).2 (h ▸ hb)
    have hsub : ({y1, a3, b} : Finset V) ⊆ M.neighborFinset u ∩ L2 M x := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr huy1, hy1L2⟩
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hua3, ha3L2⟩
      · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hub, hbL2⟩
    have h3c : ({y1, a3, b} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_pair hab]; simp [hya, hyb]
    have := card_le_card hsub; unfold d2 at hd2; omega

/-- No two distinct collisions can share both a B2(p1)-neighbor and a B2(p4)-neighbor (¬C4). -/
private lemma E_coll_unique_pair
    (no4 : ¬ cycleGraph 4 ⊑ M)
    {x p1 p4 a b u1 u2 : V}
    (hp1 : p1 ∈ L1 M x) (hp4 : p4 ∈ L1 M x) (h14 : p1 ≠ p4)
    (ha : a ∈ B2 M x p1) (hb : b ∈ B2 M x p4)
    (h1a : M.Adj u1 a) (h1b : M.Adj u1 b) (h2a : M.Adj u2 a) (h2b : M.Adj u2 b) :
    u1 = u2 := by
  by_contra hne
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp4 h14) ha (h ▸ hb)
  exact no4 (shortSquare h1a h2a.symm h2b h1b.symm hne hab)

/-- Each branch p1 has at most 3 extra collisions: |E_br_coll M x w p1| ≤ 3. -/
private lemma E_br_coll_card_le_three
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3) :
    (E_br_coll M x w p1).card ≤ 3 := by
  have hstruct := theta3_extra_structure reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4
    h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  have hcard_er : ((B2 M x p1).erase z1).card = 2 := by
    rw [card_erase_of_mem hz1, card_B2 reg hp1]
  obtain ⟨a1, a2, ha12, ha_eq⟩ := Finset.card_eq_two.mp hcard_er
  have ha1_B2 : a1 ∈ B2 M x p1 := (mem_erase.mp (ha_eq ▸ by simp : a1 ∈ (B2 M x p1).erase z1)).2
  have ha2_B2 : a2 ∈ B2 M x p1 := (mem_erase.mp (ha_eq ▸ by simp : a2 ∈ (B2 M x p1).erase z1)).2
  let S1 := (E_br_coll M x w p1).filter fun u => M.Adj u a1
  let S2 := (E_br_coll M x w p1).filter fun u => M.Adj u a2
  have hunion : E_br_coll M x w p1 = S1 ∪ S2 := by
    ext u; simp only [S1, S2, mem_union, mem_filter]
    constructor
    · intro hu
      obtain ⟨a, ha, hua⟩ := E_br_coll_mem_erase reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4
        h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3 hu
      rw [ha_eq, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Or.inl ⟨hu, hua⟩
      · exact Or.inr ⟨hu, hua⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have huL3 : u ∈ L3 M x := (mem_erase.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hu1).1).1).1).2
    exact ha12 (L3_at_most_one_in_B2 no4 hp1 huL3 ha1_B2 ha2_B2 (mem_filter.mp hu1).2 (mem_filter.mp hu2).2)
  have hcard_le3 : ∀ a ∈ B2 M x p1, ((E_br_coll M x w p1).filter fun u => M.Adj u a).card ≤ 3 := by
    intro a ha
    have hle : ((E_br_coll M x w p1).filter fun u => M.Adj u a).card ≤ (B2 M x p4).card := by
      refine Finset.card_le_card_of_injOn (fun u => if hu : u ∈ E_coll M x w then (hstruct.1 u hu).2.1.choose else x) ?_ ?_
      · intro u hu
        have huE : u ∈ E_coll M x w := (mem_filter.mp (mem_filter.mp hu).1).1
        simp only [dif_pos huE]; exact (hstruct.1 u huE).2.1.choose_spec.1
      · intro u1 hu1 u2 hu2 heq
        have hu1' := Finset.mem_coe.mp hu1
        have hu2' := Finset.mem_coe.mp hu2
        have hu1E : u1 ∈ E_coll M x w := (mem_filter.mp (mem_filter.mp hu1').1).1
        have hu2E : u2 ∈ E_coll M x w := (mem_filter.mp (mem_filter.mp hu2').1).1
        simp only [dif_pos hu1E, dif_pos hu2E] at heq
        exact E_coll_unique_pair no4 hp1 hp4 h14 ha (hstruct.1 u1 hu1E).2.1.choose_spec.1
          (mem_filter.mp hu1').2 (hstruct.1 u1 hu1E).2.1.choose_spec.2
          (mem_filter.mp hu2').2 (heq ▸ (hstruct.1 u2 hu2E).2.1.choose_spec.2)
    rw [card_B2 reg hp4] at hle; exact hle
  have hS1_le : S1.card ≤ 3 := hcard_le3 a1 ha1_B2
  have hS2_le : S2.card ≤ 3 := hcard_le3 a2 ha2_B2
  have hno_21 : ∀ a b, a ∈ B2 M x p1 → b ∈ B2 M x p1 → a ≠ b →
      2 ≤ ((E_br_coll M x w p1).filter fun u => M.Adj u a).card →
      ((E_br_coll M x w p1).filter fun u => M.Adj u b).card = 0 := by
    intro a b ha hb hab hge2
    by_contra hne0
    obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hne0)
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((E_br_coll M x w p1).filter fun u => M.Adj u a).card)
    have hvE := (mem_filter.mp (mem_filter.mp hv).1).1
    have hu1E := (mem_filter.mp (mem_filter.mp hu1).1).1
    have hu2E := (mem_filter.mp (mem_filter.mp hu2).1).1
    obtain ⟨bv, hbv, hvbv⟩ := (hstruct.1 v hvE).2.1
    obtain ⟨b1, hb1, hu1b1⟩ := (hstruct.1 u1 hu1E).2.1
    obtain ⟨b2, hb2, hu2b2⟩ := (hstruct.1 u2 hu2E).2.1
    have h1 := hstruct.2.2.2.2.1 p1 (by simp) u1 (mem_filter.mp hu1).1 v (mem_filter.mp hv).1 a ha b hb b1 hb1 bv hbv
      (mem_filter.mp hu1).2 hu1b1 (mem_filter.mp hv).2 hvbv
    have h2 := hstruct.2.2.2.2.1 p1 (by simp) u2 (mem_filter.mp hu2).1 v (mem_filter.mp hv).1 a ha b hb b2 hb2 bv hbv
      (mem_filter.mp hu2).2 hu2b2 (mem_filter.mp hv).2 hvbv
    have hb1v : b1 = bv := h1.resolve_left hab
    have hb2v : b2 = bv := h2.resolve_left hab
    exact hu12 (E_coll_unique_pair no4 hp1 hp4 h14 ha hbv
      (mem_filter.mp hu1).2 (hb1v ▸ hu1b1) (mem_filter.mp hu2).2 (hb2v ▸ hu2b2))
  rw [hunion, card_union_of_disjoint hdisj]
  by_cases h1 : 2 ≤ S1.card
  · have h0 : S2.card = 0 := hno_21 a1 a2 ha1_B2 ha2_B2 ha12 h1; omega
  · by_cases h2 : 2 ≤ S2.card
    · have h0 : S1.card = 0 := hno_21 a2 a1 ha2_B2 ha1_B2 ha12.symm h2; omega
    · omega

/-- Total extra collisions satisfy |E_coll M x w| ≤ 6. -/
private lemma E_coll_card_le_six
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3) :
    (E_coll M x w).card ≤ 6 := by
  have hstruct := theta3_extra_structure reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4
    h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  have hsub : E_coll M x w ⊆ (B2 M x p4).biUnion fun b => (E_coll M x w).filter fun u => M.Adj u b := by
    intro u hu
    obtain ⟨b, hb, hub⟩ := (hstruct.1 u hu).2.1
    exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hu, hub⟩⟩
  have hle_sum : (E_coll M x w).card ≤ ∑ b ∈ B2 M x p4, ((E_coll M x w).filter fun u => M.Adj u b).card :=
    (card_le_card hsub).trans card_biUnion_le
  have heach : ∀ b ∈ B2 M x p4, ((E_coll M x w).filter fun u => M.Adj u b).card ≤ 2 := by
    intro b hb
    set Fb := (E_coll M x w).filter fun u => M.Adj u b
    by_cases h0 : Fb.card = 0
    · omega
    · obtain ⟨u0, hu0⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      have hu0E : u0 ∈ E_coll M x w := (mem_filter.mp hu0).1
      have hu0b : M.Adj u0 b := (mem_filter.mp hu0).2
      have hbr_of_E : ∀ u ∈ E_coll M x w, ∃ pi ∈ ({p1, p2, p3} : Finset V), u ∈ E_br_coll M x w pi := by
        intro u hu
        rcases (hstruct.1 u hu).2.2 with ⟨a1, ha1, hua1⟩ | ⟨a2, ha2, hua2⟩ | ⟨a3, ha3, hua3⟩
        · exact ⟨p1, by simp, mem_filter.mpr ⟨hu, a1, (mem_erase.mp ha1).2, hua1⟩⟩
        · exact ⟨p2, by simp, mem_filter.mpr ⟨hu, a2, (mem_erase.mp ha2).2, hua2⟩⟩
        · exact ⟨p3, by simp, mem_filter.mpr ⟨hu, a3, (mem_erase.mp ha3).2, hua3⟩⟩
      obtain ⟨pi, hpi_mem, hu0_pi⟩ := hbr_of_E u0 hu0E
      have hall_pi : ∀ u ∈ Fb, u ∈ E_br_coll M x w pi := by
        intro u hu
        obtain ⟨pj, hpj_mem, hu_pj⟩ := hbr_of_E u (mem_filter.mp hu).1
        have hpeq := hstruct.2.2.2.1 u (mem_filter.mp hu).1 u0 hu0E b hb (mem_filter.mp hu).2 hu0b
          pj hpj_mem pi hpi_mem hu_pj hu0_pi
        exact hpeq ▸ hu_pj
      have hbound_br : ∀ (q z : V), q ∈ L1 M x → q ≠ p4 → z ∈ B2 M x q →
          (∀ u ∈ Fb, ∃ a ∈ (B2 M x q).erase z, M.Adj u a) → Fb.card ≤ 2 := by
        intro q z hq hq4 hz hhas
        have hle : Fb.card ≤ ((B2 M x q).erase z).card := by
          refine Finset.card_le_card_of_injOn (fun u => if hu : u ∈ Fb then (hhas u hu).choose else x) ?_ ?_
          · intro u hu
            have hu' : u ∈ Fb := Finset.mem_coe.mp hu
            simp only [Finset.mem_coe, dif_pos hu']; exact (hhas u hu').choose_spec.1
          · intro u1 hu1 u2 hu2 heq
            have hu1' : u1 ∈ Fb := Finset.mem_coe.mp hu1
            have hu2' : u2 ∈ Fb := Finset.mem_coe.mp hu2
            simp only [dif_pos hu1', dif_pos hu2'] at heq
            exact E_coll_unique_pair no4 hq hp4 hq4 (mem_erase.mp (hhas u1 hu1').choose_spec.1).2 hb
              (hhas u1 hu1').choose_spec.2 (mem_filter.mp hu1').2
              (heq ▸ (hhas u2 hu2').choose_spec.2) (mem_filter.mp hu2').2
        rw [card_erase_of_mem hz, card_B2 reg hq] at hle; exact hle
      simp only [mem_insert, mem_singleton] at hpi_mem
      rcases hpi_mem with hpi | hpi | hpi
      · rw [hpi] at hall_pi; exact hbound_br p1 z1 hp1 h14 hz1 fun u hu =>
          E_br_coll_mem_erase reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3 (hall_pi u hu)
      · rw [hpi] at hall_pi; exact hbound_br p2 z2 hp2 h24 hz2 fun u hu =>
          E_br_coll_mem_erase reg tri no4 no8 hw hdw hp2 hp1 hp3 hp4 h12.symm h23 h24 h13 h14 h34
            (by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hz2 hz1 hz3 hwz2 hwz1 hwz3 (hall_pi u hu)
      · rw [hpi] at hall_pi; exact hbound_br p3 z3 hp3 h34 hz3 fun u hu =>
          E_br_coll_mem_erase reg tri no4 no8 hw hdw hp3 hp1 hp2 hp4 h13.symm h23.symm h34 h12 h14 h24
            (by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hz3 hz1 hz2 hwz3 hwz1 hwz2 (hall_pi u hu)
  have hsum_le : ∑ b ∈ B2 M x p4, ((E_coll M x w).filter fun u => M.Adj u b).card ≤ ∑ _b ∈ B2 M x p4, 2 :=
    Finset.sum_le_sum heach
  rw [Finset.sum_const, smul_eq_mul, card_B2 reg hp4] at hsum_le
  omega


-- Section 9: Exhaustive d2(w) = 3 Case Split Wiring (4 Slots)
-- ============================================================

end Theta3RegimeAAndWiring

section Theta3SplitWiring

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

private lemma theta3_contradiction_of_4_slots
    (reg : M.IsRegularOfDegree 4) (hhi : Fintype.card V ≤ 100)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (h_se0 : ∀ {x w : V}, w ∈ L3 M x → d2 M x w = 3 → (E_coll M x w).card = 0 → two_e3 M x ≤ 26)
    (h_B1 : ∀ {x w p1 p2 p3 p4 z1 z2 z3 : V},
      w ∈ L3 M x → d2 M x w = 3 →
      p1 ∈ L1 M x → p2 ∈ L1 M x → p3 ∈ L1 M x → p4 ∈ L1 M x →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      L1 M x = {p1, p2, p3, p4} →
      z1 ∈ B2 M x p1 → z2 ∈ B2 M x p2 → z3 ∈ B2 M x p3 →
      M.Adj w z1 → M.Adj w z2 → M.Adj w z3 →
      2 ≤ (E_coll M x w).card → (E_coll M x w).card ≤ 4 →
      (∀ p ∈ ({p1, p2, p3} : Finset V), ∃ u ∈ E_coll M x w, ∀ y ∈ B2 M x p, ¬ M.Adj u y) →
      E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
      E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
      e3_w M x w p4 + e3_extra M x w ≤ 6)
    (h_B2 : ∀ {x w p1 p2 p3 p4 z1 z2 z3 : V},
      w ∈ L3 M x → d2 M x w = 3 →
      p1 ∈ L1 M x → p2 ∈ L1 M x → p3 ∈ L1 M x → p4 ∈ L1 M x →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      L1 M x = {p1, p2, p3, p4} →
      z1 ∈ B2 M x p1 → z2 ∈ B2 M x p2 → z3 ∈ B2 M x p3 →
      M.Adj w z1 → M.Adj w z2 → M.Adj w z3 →
      5 ≤ (E_coll M x w).card →
      E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
      E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
      e3_w M x w p4 + e3_extra M x w ≤ 3)
    (h_A : ∀ {x w p1 p2 p3 p4 z1 z2 z3 : V},
      w ∈ L3 M x → d2 M x w = 3 →
      p1 ∈ L1 M x → p2 ∈ L1 M x → p3 ∈ L1 M x → p4 ∈ L1 M x →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      L1 M x = {p1, p2, p3, p4} →
      z1 ∈ B2 M x p1 → z2 ∈ B2 M x p2 → z3 ∈ B2 M x p3 →
      M.Adj w z1 → M.Adj w z2 → M.Adj w z3 →
      (∃ p ∈ ({p1, p2, p3} : Finset V), ∀ u ∈ E_coll M x w, ∃ y ∈ B2 M x p, M.Adj u y) →
      1 ≤ (E_coll M x w).card → False) :
    False := by
  obtain ⟨p1, p2, p3, p4, z1, z2, z3,
    hp1, hp2, hp3, hp4, h12, h13, h14, h23, h24, h34, hL1,
    hz1, hz2, hz3, hwz1, hwz2, hwz3, _⟩ := theta3_branches reg no4 hw hdw
  have hstruct := theta3_extra_structure reg tri no4 no8 hw hdw
    hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  have hball := ball_card_identity reg tri no4 x
  have he2 := two_e2_eq_zero tri no5 x
  have hsL3 := hstruct.2.1
  by_cases hse0 : (E_coll M x w).card = 0
  · -- Case se = 0 (H1: EO slot)
    have h2e3 := h_se0 hw hdw hse0
    have ht24 := tL4_le_24 reg tri no4 no8 x
    omega
  · -- Case se ≥ 1
    have hse_pos : 1 ≤ (E_coll M x w).card := Nat.pos_of_ne_zero hse0
    by_cases hA : ∃ p ∈ ({p1, p2, p3} : Finset V), ∀ u ∈ E_coll M x w, ∃ y ∈ B2 M x p, M.Adj u y
    · -- Regime A (H4: Odysseus slot)
      exact h_A hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3 hA hse_pos
    · -- Spread collisions: ¬ hA
      have hspread : ∀ p ∈ ({p1, p2, p3} : Finset V), ∃ u ∈ E_coll M x w, ∀ y ∈ B2 M x p, ¬ M.Adj u y := by
        push Not at hA; exact hA
      have hse_ge2 : 2 ≤ (E_coll M x w).card := by
        by_contra hlt
        have hse1 : (E_coll M x w).card = 1 := by omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hse1
        have huE : u ∈ E_coll M x w := by rw [hu_eq]; simp
        have hcontr : ∃ p ∈ ({p1, p2, p3} : Finset V), ∀ v ∈ E_coll M x w, ∃ y ∈ B2 M x p, M.Adj v y := by
          rcases (hstruct.1 u huE).2.2 with ⟨a1, ha1, hua1⟩ | ⟨a2, ha2, hua2⟩ | ⟨a3, ha3, hua3⟩
          · exact ⟨p1, by simp, fun v hv => by rw [hu_eq, mem_singleton] at hv; subst hv; exact ⟨a1, (mem_erase.mp ha1).2, hua1⟩⟩
          · exact ⟨p2, by simp, fun v hv => by rw [hu_eq, mem_singleton] at hv; subst hv; exact ⟨a2, (mem_erase.mp ha2).2, hua2⟩⟩
          · exact ⟨p3, by simp, fun v hv => by rw [hu_eq, mem_singleton] at hv; subst hv; exact ⟨a3, (mem_erase.mp ha3).2, hua3⟩⟩
        exact hA hcontr
      have htwo := theta3_two_e3_eq reg tri no4 no5 no8 hw hdw hp1 hp2 hp3 hp4
        h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
      have htL4 := theta3_tL4_bound reg tri no4 no8 hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1
        hstruct.2.2.2.2.2.1 hstruct.2.2.2.2.2.2.1 hstruct.2.2.2.2.2.2.2.1 hstruct.2.2.2.2.2.2.2.2
      have he1_le3 : (E_br_coll M x w p1).card ≤ 3 := E_br_coll_card_le_three reg tri no4 no8 hw hdw
        hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
      have he2_le3 : (E_br_coll M x w p2).card ≤ 3 := E_br_coll_card_le_three reg tri no4 no8 hw hdw
        hp2 hp1 hp3 hp4 h12.symm h23 h24 h13 h14 h34 (by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hz2 hz1 hz3 hwz2 hwz1 hwz3
      have he3_le3 : (E_br_coll M x w p3).card ≤ 3 := E_br_coll_card_le_three reg tri no4 no8 hw hdw
        hp3 hp1 hp2 hp4 h13.symm h23.symm h34 h12 h14 h24 (by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hz3 hz1 hz2 hwz3 hwz1 hwz2
      have hse_sum := hstruct.2.2.1
      by_cases hse4 : (E_coll M x w).card ≤ 4
      · -- Regime B1 (H2: Aslan slot): 2 ≤ se ≤ 4, spread -> S ≤ 6
        have hS := h_B1 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
          hse_ge2 hse4 hspread
        have htb_bound : ∀ e1 e2 e3 : Nat, e1 ≤ 3 → e2 ≤ 3 → e3 ≤ 3 → 2 ≤ e1 + e2 + e3 → e1 + e2 + e3 ≤ 4 →
            5 * (2 + (e1 + e2 + e3)) + 12 +
            (tb_fn (8 - e1) + tb_fn (8 - e2) + tb_fn (8 - e3) + tb_fn (9 - (e1 + e2 + e3))) ≤ 60 := by
          have hfin : ∀ a b c : Fin 4, 2 ≤ a.1 + b.1 + c.1 → a.1 + b.1 + c.1 ≤ 4 →
              5 * (2 + (a.1 + b.1 + c.1)) + 12 +
              (tb_fn (8 - a.1) + tb_fn (8 - b.1) + tb_fn (8 - c.1) + tb_fn (9 - (a.1 + b.1 + c.1))) ≤ 60 := by decide
          intro e1 e2 e3 h1 h2 h3 hlo hhi'
          exact hfin ⟨e1, by omega⟩ ⟨e2, by omega⟩ ⟨e3, by omega⟩ hlo hhi'
        have hnum := htb_bound _ _ _ he1_le3 he2_le3 he3_le3 (by omega) (by omega)
        rw [← hse_sum] at hnum
        omega
      · -- Regime B2 (H3: Marcellus slot): 5 ≤ se ≤ 6 -> S ≤ 3
        have hse5 : 5 ≤ (E_coll M x w).card := by omega
        have hse6 : (E_coll M x w).card ≤ 6 := E_coll_card_le_six reg tri no4 no8 hw hdw
          hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
        have hS := h_B2 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3 hse5
        have htb_bound : ∀ e1 e2 e3 : Nat, e1 ≤ 3 → e2 ≤ 3 → e3 ≤ 3 → 5 ≤ e1 + e2 + e3 → e1 + e2 + e3 ≤ 6 →
            5 * (2 + (e1 + e2 + e3)) + 6 +
            (tb_fn (8 - e1) + tb_fn (8 - e2) + tb_fn (8 - e3) + tb_fn (9 - (e1 + e2 + e3))) ≤ 60 := by
          have hfin : ∀ a b c : Fin 4, 5 ≤ a.1 + b.1 + c.1 → a.1 + b.1 + c.1 ≤ 6 →
              5 * (2 + (a.1 + b.1 + c.1)) + 6 +
              (tb_fn (8 - a.1) + tb_fn (8 - b.1) + tb_fn (8 - c.1) + tb_fn (9 - (a.1 + b.1 + c.1))) ≤ 60 := by decide
          intro e1 e2 e3 h1 h2 h3 hlo hhi'
          exact hfin ⟨e1, by omega⟩ ⟨e2, by omega⟩ ⟨e3, by omega⟩ hlo hhi'
        have hnum := htb_bound _ _ _ he1_le3 he2_le3 he3_le3 (by omega) (by omega)
        rw [← hse_sum] at hnum
        omega

end Theta3SplitWiring

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    M.IsRegularOfDegree 4 →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 5 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ cycleGraph 16 ⊑ M →
    ∀ (x w : V),
      let L1 := M.neighborFinset x
      let L2 := L1.biUnion fun p => (M.neighborFinset p).erase x
      let L3 := (L2.biUnion fun y => M.neighborFinset y) \ (L1 ∪ L2)
      let d2 := fun u => (M.neighborFinset u ∩ L2).card
      w ∈ L3 → d2 w = 3 → ((L3.erase w).filter fun u => 2 ≤ d2 u).card = 0 →
      (∑ u ∈ L3, (M.neighborFinset u ∩ L3).card) ≤ 26

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    M.IsRegularOfDegree 4 →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 5 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ cycleGraph 16 ⊑ M →
    ∀ (x w p1 p2 p3 p4 z1 z2 z3 : V),
      let L1 := M.neighborFinset x
      let B2 := fun p => (M.neighborFinset p).erase x
      let L2 := L1.biUnion B2
      let L3 := (L2.biUnion fun y => M.neighborFinset y) \ (L1 ∪ L2)
      let d2 := fun u => (M.neighborFinset u ∩ L2).card
      let C3 := fun y => L3.filter fun u => M.Adj y u ∧ d2 u = 1
      let B3 := fun p => (B2 p).biUnion C3
      let Ec := (L3.erase w).filter fun u => 2 ≤ d2 u
      let Ebr := fun p q => ∑ u ∈ B2 p, ∑ r ∈ C3 u, (M.neighborFinset r ∩ B3 q).card
      w ∈ L3 → d2 w = 3 →
      p1 ∈ L1 → p2 ∈ L1 → p3 ∈ L1 → p4 ∈ L1 →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      L1 = {p1, p2, p3, p4} →
      z1 ∈ B2 p1 → z2 ∈ B2 p2 → z3 ∈ B2 p3 →
      M.Adj w z1 → M.Adj w z2 → M.Adj w z3 →
      2 ≤ Ec.card → Ec.card ≤ 4 →
      (∀ p ∈ ({p1, p2, p3} : Finset V), ∃ u ∈ Ec, ∀ y ∈ B2 p, ¬ M.Adj u y) →
      Ebr p1 p2 + Ebr p1 p3 + Ebr p1 p4 + Ebr p2 p3 + Ebr p2 p4 + Ebr p3 p4 +
      (M.neighborFinset w ∩ B3 p4).card + (∑ u ∈ Ec, (M.neighborFinset u ∩ L3).card) ≤ 6

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    M.IsRegularOfDegree 4 →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 5 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ cycleGraph 16 ⊑ M →
    ∀ (x w p1 p2 p3 p4 z1 z2 z3 : V),
      let L1 := M.neighborFinset x
      let B2 := fun p => (M.neighborFinset p).erase x
      let L2 := L1.biUnion B2
      let L3 := (L2.biUnion fun y => M.neighborFinset y) \ (L1 ∪ L2)
      let d2 := fun u => (M.neighborFinset u ∩ L2).card
      let C3 := fun y => L3.filter fun u => M.Adj y u ∧ d2 u = 1
      let B3 := fun p => (B2 p).biUnion C3
      let Ec := (L3.erase w).filter fun u => 2 ≤ d2 u
      let Ebr := fun p q => ∑ u ∈ B2 p, ∑ r ∈ C3 u, (M.neighborFinset r ∩ B3 q).card
      w ∈ L3 → d2 w = 3 →
      p1 ∈ L1 → p2 ∈ L1 → p3 ∈ L1 → p4 ∈ L1 →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      L1 = {p1, p2, p3, p4} →
      z1 ∈ B2 p1 → z2 ∈ B2 p2 → z3 ∈ B2 p3 →
      M.Adj w z1 → M.Adj w z2 → M.Adj w z3 →
      5 ≤ Ec.card →
      Ebr p1 p2 + Ebr p1 p3 + Ebr p1 p4 + Ebr p2 p3 + Ebr p2 p4 + Ebr p3 p4 +
      (M.neighborFinset w ∩ B3 p4).card + (∑ u ∈ Ec, (M.neighborFinset u ∩ L3).card) ≤ 3

def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj],
    M.IsRegularOfDegree 4 → Fintype.card V ≤ 100 →
    (∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) →
    ¬ cycleGraph 4 ⊑ M → ¬ cycleGraph 5 ⊑ M → ¬ cycleGraph 8 ⊑ M → ¬ cycleGraph 16 ⊑ M →
    ∀ (x w p1 p2 p3 p4 z1 z2 z3 : V),
      let L1 := M.neighborFinset x
      let B2 := fun p => (M.neighborFinset p).erase x
      let L2 := L1.biUnion B2
      let L3 := (L2.biUnion fun y => M.neighborFinset y) \ (L1 ∪ L2)
      let d2 := fun u => (M.neighborFinset u ∩ L2).card
      let Ec := (L3.erase w).filter fun u => 2 ≤ d2 u
      w ∈ L3 → d2 w = 3 →
      p1 ∈ L1 → p2 ∈ L1 → p3 ∈ L1 → p4 ∈ L1 →
      p1 ≠ p2 → p1 ≠ p3 → p1 ≠ p4 → p2 ≠ p3 → p2 ≠ p4 → p3 ≠ p4 →
      L1 = {p1, p2, p3, p4} →
      z1 ∈ B2 p1 → z2 ∈ B2 p2 → z3 ∈ B2 p3 →
      M.Adj w z1 → M.Adj w z2 → M.Adj w z3 →
      (∃ p ∈ ({p1, p2, p3} : Finset V), ∀ u ∈ Ec, ∃ y ∈ B2 p, M.Adj u y) →
      1 ≤ Ec.card → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 V _ M _ _hlo hhi hreg hno4 hno8 _hnbip htri _hC6 hno5 _hC7 _hC9 _hov _hsum hth
  by_cases h16 : cycleGraph 16 ⊑ M
  · exact Or.inl h16
  · exfalso
    obtain ⟨x, w, hnw, h3'⟩ := hth
    obtain ⟨hw, hd2_ge⟩ := theta_pole_mem_L3 htri hno5 hnw h3'
    have hd2_le : d2 M x w ≤ 4 := by
      unfold d2
      exact (card_le_card inter_subset_left).trans (by rw [M.card_neighborFinset_eq_degree, hreg w])
    have hd2_cases : d2 M x w = 3 ∨ d2 M x w = 4 := by omega
    rcases hd2_cases with hd3 | hd4
    · exact theta3_contradiction_of_4_slots hreg hhi htri hno4 hno5 hno8 h16 hw hd3
        (fun {x w} => h1 V M hreg htri hno4 hno5 hno8 h16 x w)
        (fun {x w p1 p2 p3 p4 z1 z2 z3} => h2 V M hreg htri hno4 hno5 hno8 h16 x w p1 p2 p3 p4 z1 z2 z3)
        (fun {x w p1 p2 p3 p4 z1 z2 z3} => h3 V M hreg htri hno4 hno5 hno8 h16 x w p1 p2 p3 p4 z1 z2 z3)
        (fun {x w p1 p2 p3 p4 z1 z2 z3} => h4 V M hreg hhi htri hno4 hno5 hno8 h16 x w p1 p2 p3 p4 z1 z2 z3)
    · exact theta4_contradiction hreg hhi htri hno4 hno5 hno8 h16 hw hd4

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

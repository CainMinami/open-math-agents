import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- PROVENANCE by Odysseus, 2026-12-31
-- Proof of Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Reuses Aslan's shared radius-4 ball-size identity and ¬C8 L4-collision branch decomposition
-- (from work_aslan/final/shared_ball_identity.lean), with credit to Aslan.

/-!
Shared self-contained radius-4 ball-count identity and ¬C8 L4-collision branch lemma
(authored by Aslan, 2026-12-31, for verbatim reuse by ODY on the ¬C5/C7-allowed leaf).

Minimal hypotheses:
- `ball_card_identity`: 4-regularity + ¬C3 (`tri`) + ¬C4 (`no4`) ONLY:
    `161 ≤ Fintype.card V + 4 * two_e2 M x + 5 * sL3 M x + two_e3 M x + tL4 M x`
  (where `two_e2 = 2 * e2`, `two_e3 = 2 * e3`).
- `L4_coll_same_branch`, `L4_coll_in_branch`, `tL4_eq_sum_branches`: adds ONLY ¬C8 (`no8`).
  Every L4-collision (`2 ≤ d3 M x v`) has all its L3-neighbors of `d2 = 1` in a single branch
  `B3 M x p`, so `tL4 M x = ∑ p ∈ L1 M x, t_branch M x p`.
-/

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

variable [Fintype V] [DecidableRel M.Adj]
private noncomputable def L1 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  M.neighborFinset x

private noncomputable def B2 (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) : Finset V :=
  (M.neighborFinset p).erase x

private noncomputable def L2 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  (L1 M x).biUnion (B2 M x)

private noncomputable def L3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  ((L2 M x).biUnion (fun y => M.neighborFinset y)) \ (L1 M x ∪ L2 M x)

private noncomputable def d2 (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : ℕ :=
  (M.neighborFinset w ∩ L2 M x).card

private noncomputable def sL3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ w ∈ L3 M x, (d2 M x w - 1)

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

private lemma card_B2 (reg : M.IsRegularOfDegree 4) {x p : V} (hp : p ∈ L1 M x) :
    (B2 M x p).card = 3 := by
  rw [B2, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr (mem_L1.mp hp).symm),
      M.card_neighborFinset_eq_degree, reg p]

private lemma mem_L3_iff {x w : V} :
    w ∈ L3 M x ↔ (∃ y ∈ L2 M x, M.Adj y w) ∧ w ∉ L1 M x ∧ w ∉ L2 M x := by
  simp [L3, mem_sdiff, mem_biUnion, mem_union, mem_neighborFinset]

private lemma x_not_mem_L3 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) {x : V} :
    x ∉ L3 M x := by
  rw [mem_L3_iff]; rintro ⟨⟨y, hy, hyx⟩, _, _⟩
  exact L2_not_adj_x tri hy hyx.symm

private lemma d2_pos {x w : V} (hw : w ∈ L3 M x) : 1 ≤ d2 M x w := by
  obtain ⟨⟨y, hy, hyw⟩, _, _⟩ := mem_L3_iff.mp hw
  exact card_pos.mpr ⟨y, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hyw.symm, hy⟩⟩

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

private noncomputable def C3 (M : SimpleGraph V) [DecidableRel M.Adj] (x y : V) : Finset V :=
  (L3 M x).filter fun w => M.Adj y w ∧ d2 M x w = 1

private noncomputable def B3 (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) : Finset V :=
  (B2 M x p).biUnion (C3 M x)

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

end SharedBallIdentity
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

end C5AndThetaPole
section Theta4Closure
variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]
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

end Theta4Closure
section Theta3Closure
variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]
/-- Extra L3 collisions besides the Θ-pole w: vertices u ∈ L3 \ {w} with d2(u) ≥ 2. -/
private noncomputable def E_coll (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : Finset V :=
  ((L3 M x).erase w).filter fun u => 2 ≤ d2 M x u

/-- Extra L3 collisions hitting branch p ∈ L1(x). -/
private noncomputable def E_br_coll (M : SimpleGraph V) [DecidableRel M.Adj] (x w p : V) : Finset V :=
  (E_coll M x w).filter fun u => ∃ y ∈ B2 M x p, M.Adj u y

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

end Theta3Closure

-- ============================================================
-- Case B2 (5 ≤ se (E_coll card)) e3 bound helper block
-- PROVENANCE by Marcellus
-- ============================================================

section B2Bound

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

private def b2_memNat (x : ℕ) (l : List ℕ) : Bool := l.any (fun y => Nat.beq x y)

private def b2_kE_0 : List ℕ := [318160,318162,318163,318164,318165,318166,318188,318189,318190,318191,318192,318193,318195,318196,318252,318253,318254,318255,318256,318281,318282,318283,318284,318286,318311,318312,318313,318314,318316,318344,318345,318346,318374,318375,318404,318405,318406,319524,319525,319526,319548,319549,319550,319551,319552,319553,319605,319606,319611,319612,319613,319635,319636,319641,319642,319643,319665,319666,319668,319669,319670,324163,324164,324166,324189,324191,324192,324193,324195,324196,324252,324253,324254,324255,324256,324281,324282,324283,324284,324286,324344,324345,324346,324374,324375,324404,324405,324406,325524,325525,325526,325548,325549,325551,325552,325553,325605,325606,325611,325612]
private def b2_kE_100 : List ℕ := [325613,325665,325666,325668,325669,326164,326165,326166,326189,326191,326192,326193,326195,326196,326253,326254,326255,326256,326281,326282,326283,326284,326286,326344,326345,326346,326374,326404,326405,326406,327524,327525,327526,327548,327549,327551,327552,327553,327605,327606,327611,327612,327613,327665,327666,327668,327669,328165,328166,328189,328191,328192,328193,328195,328196,328254,328255,328256,328281,328282,328283,328284,328286,328344,328345,328346,328374,328375,328404,328405,328406,329525,329526,329548,329549,329551,329552,329553,329605,329606,329611,329612,329613,329665,329666,329668,329669,330166,330189,330191,330192,330193,330195,330196,330254,330256,330281,330282,330283,330284]
private def b2_kE_200 : List ℕ := [330286,330344,330345,330346,330374,330404,330405,330406,331524,331525,331526,331548,331549,331551,331552,331553,331605,331606,331611,331612,331613,331665,331666,331668,331669,332189,332191,332192,332193,332195,332196,332256,332281,332282,332283,332284,332286,332344,332345,332346,332374,332375,332404,332405,332406,333524,333525,333526,333548,333549,333551,333552,333553,333605,333606,333611,333612,333613,333665,333666,333668,333669,378190,378191,378192,378193,378195,378196,378220,378221,378222,378223,378225,378226,378344,378346,378374,378404,378406,379524,379526,379548,379549,379550,379551,379552,379553,379578,379579,379580,379581,379582,379583,379665,379666,379667,382192,382193,382195,382196]
private def b2_kE_300 : List ℕ := [382221,382222,382223,382225,382226,382281,382282,382283,382284,382286,382344,382345,382346,382374,382375,382404,382405,382406,383524,383525,383526,383548,383549,383551,383552,383553,383578,383579,383581,383582,383583,383605,383606,383607,383611,383612,383613,383665,383666,383667,383668,383669,384193,384195,384196,384222,384223,384225,384226,384282,384283,384284,384286,384344,384345,384346,384374,384375,384404,384405,384406,385524,385525,385526,385548,385549,385551,385552,385553,385578,385579,385581,385582,385583,385605,385606,385607,385611,385612,385613,385665,385666,385667,385668,385669,386195,386196,386223,386225,386226,386283,386284,386286,386344,386345,386346,386374,386375,386404,386405]
private def b2_kE_400 : List ℕ := [386406,387524,387525,387526,387548,387549,387551,387552,387553,387578,387579,387581,387582,387583,387605,387606,387607,387611,387612,387613,387665,387666,387667,387668,387669,390196,390225,390226,390284,390286,390344,390345,390346,390374,390375,390404,390405,390406,391524,391525,391526,391548,391549,391551,391552,391553,391578,391579,391581,391582,391583,391605,391606,391607,391611,391612,391613,391665,391666,391667,391668,391669,392226,392286,392344,392345,392346,392374,392375,392404,392405,392406,393524,393525,393526,393548,393549,393551,393552,393553,393578,393579,393581,393582,393583,393605,393606,393607,393611,393612,393613,393665,393666,393667,393668,393669,688345,688346,688374,688375]
private def b2_kE_500 : List ℕ := [688404,688405,689524,689525,689526,689548,689549,689551,689552,689553,689605,689606,689611,689612,689613,689665,689666,689668,689669,692374,692404,692406,693524,693548,693549,693551,693552,693553,693665,693666,748375,748404,748405,748406,749524,749525,749526,749548,749549,749551,749552,749553,749605,749606,749611,749612,749613,749665,749666,749668,749669,808405,808406,809524,809525,809526,809548,809549,809551,809552,809553,809605,809606,809611,809612,809613,809665,809666,809668,809669,813526,813548,813549,813551,813552,813553,813665,813666,3049548,3049549,3049551,3049552,3049553,3049605,3049606,3049611,3049612,3049613,3049665,3049666,3049668,3049669,3053548,3053549,3053551,3053552,3053553,3053665,3053666,3097549]
private def b2_kE_600 : List ℕ := [3097551,3097552,3097553,3097578,3097579,3097581,3097582,3097583,3097605,3097606,3097607,3097611,3097612,3097613,3097665,3097666,3097667,3097668,3097669,3099550,3099551,3099552,3099553,3099579,3099580,3099581,3099582,3099583,3099606,3099607,3099611,3099612,3099613,3099637,3099641,3099642,3099643,3099665,3099666,3099667,3099668,3099669,3099670,3103552,3103553,3103581,3103582,3103583,3103611,3103612,3103613,3103665,3103666,3103667,3103668,3103669,3105553,3105582,3105583,3105612,3105613,3105665,3105666,3105667,3105668,3105669,3107583,3107613,3107665,3107666,3107667,3107668,3107669,3331666,3331668,3331669,3333667,3333669]

private lemma b2_foldl_nodup_lt {N : ℕ} :
    ∀ (l seen : List ℕ) (b : Bool),
      (l.foldl (fun (acc : Bool × List ℕ) x =>
        (acc.1 && Nat.blt x N && !(acc.2.contains x), x :: acc.2)) (b, seen)).1 = true →
      b = true ∧ l.Nodup ∧ (∀ x ∈ l, x < N) ∧ (∀ x ∈ l, x ∉ seen)
  | [], seen, b, h => by
    simp only [List.foldl_nil] at h
    exact ⟨h, List.nodup_nil, by simp, by simp⟩
  | x :: xs, seen, b, h => by
    simp only [List.foldl_cons] at h
    obtain ⟨hb, hnd, hlt, hseen⟩ := b2_foldl_nodup_lt xs (x :: seen) _ h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem,
      decide_eq_false_iff_not] at hb
    refine ⟨hb.1.1, List.nodup_cons.mpr ⟨fun hx => hseen x hx (List.mem_cons_self ..), hnd⟩, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb.1.2
      · exact hlt y hy
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb.2
      · exact fun hys => hseen y hy (List.mem_cons_of_mem x hys)

private lemma b2_no_cycle_of_check
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {N : ℕ} (emb : Fin N → V)
    (edgeOk : ℕ → ℕ → Bool)
    (hedge : ∀ a b : Fin N, edgeOk a.val b.val = true → M.Adj (emb a) (emb b))
    (cyc : List ℕ)
    (hlen : (cyc.length == 4 || cyc.length == 5 || cyc.length == 8 || cyc.length == 16) = true)
    (hfold : (cyc.foldl (fun (acc : Bool × List ℕ) x =>
      (acc.1 && Nat.blt x N && !(acc.2.contains x), x :: acc.2)) (true, [])).1 = true)
    (hzip : (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2) = true)
    (hinj : ∀ i j : Fin N, i.val ∈ cyc → j.val ∈ cyc → emb i = emb j → i = j) :
    False := by
  obtain ⟨_, hnd, hlt, _⟩ := b2_foldl_nodup_lt cyc [] true hfold
  have hadj_idx : ∀ (i : ℕ) (hi : i < cyc.length),
      edgeOk (cyc[i]'hi) (cyc[(i + 1) % cyc.length]'(Nat.mod_lt _ (by omega))) = true := by
    cases hcyc : cyc with
    | nil => subst hcyc; simp at hlen
    | cons h tl =>
      subst hcyc
      simp only [List.tail_cons, List.take_succ_cons, List.take_zero, List.all_eq_true] at hzip
      intro i hi
      have hlen_eq : (h :: tl).length = (tl ++ [h]).length := by simp
      have hi' : i < ((h :: tl).zip (tl ++ [h])).length := by
        rw [List.length_zip, ← hlen_eq, min_self]; exact hi
      have hmem : ((h :: tl).zip (tl ++ [h]))[i]'hi' ∈ (h :: tl).zip (tl ++ [h]) :=
        List.getElem_mem hi'
      have hp := hzip _ hmem
      rw [List.getElem_zip] at hp
      have h2 : (tl ++ [h])[i]'(hlen_eq ▸ hi) = (h :: tl)[(i + 1) % (h :: tl).length]'(Nat.mod_lt _ (by simp)) := by
        by_cases hlast : i + 1 < (h :: tl).length
        · have hmod : (i + 1) % (h :: tl).length = i + 1 := Nat.mod_eq_of_lt hlast
          simp only [hmod, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp at hlast; omega)]
        · have hi_eq : i = tl.length := by simp at hi hlast; omega
          have hmod : (i + 1) % (h :: tl).length = 0 := by
            simp only [List.length_cons, hi_eq, Nat.mod_self]
          simp only [hmod, List.getElem_cons_zero]
          rw [List.getElem_append_right (by omega)]
          simp [hi_eq]
      rwa [h2] at hp
  have mk_cyc : ∀ (k : ℕ) [NeZero k] (hk1 : 1 < k) (hk : cyc.length = k)
      (hnum : ∀ i j : Fin k, (cycleGraph k).Adj i j → j = i + 1 ∨ i = j + 1),
      cycleGraph k ⊑ M := by
    intro k _ hk1 hk hnum
    let v : Fin k → V := fun i => emb ⟨cyc[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
    have hv_inj : Function.Injective v := by
      intro i j hij
      have h1 := Fin.mk.inj (hinj _ _ (List.getElem_mem _) (List.getElem_mem _) hij)
      have h2 := (List.Nodup.getElem_inj_iff hnd).mp h1
      exact Fin.ext h2
    have hv_adj : ∀ i : Fin k, M.Adj (v i) (v (i + 1)) := by
      intro i
      have hstep := hadj_idx i.val (by omega)
      have hmod : (i + 1 : Fin k).val = (i.val + 1) % cyc.length := by
        rw [hk, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk1]
      refine hedge ⟨cyc[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
        ⟨cyc[(i + 1 : Fin k).val]'(by rw [hk]; exact (i + 1).isLt), hlt _ (List.getElem_mem _)⟩ ?_
      simpa only [hmod] using hstep
    exact cycle_of_fn v hv_inj hv_adj hnum
  simp only [Bool.or_eq_true, beq_iff_eq] at hlen
  rcases hlen with ((h4 | h5) | h8) | h16
  · exact no4 (mk_cyc 4 (by omega) h4 (by decide))
  · exact no5 (mk_cyc 5 (by omega) h5 (by decide))
  · exact no8 (mk_cyc 8 (by omega) h8 (by decide))
  · exact no16 (mk_cyc 16 (by omega) h16 (by decide))

private lemma b2_disj_chunk_0
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 27 → V)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (a b : ℕ × ℕ × ℕ)
    (hinj : ∀ i j : Fin 27, (a.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24)) →
      (b.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26)) → emb i = emb j → i = j)
    (ha : if a.1 == 0 then
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨23, by omega⟩) (emb ⟨24, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨24, by omega⟩))
          else
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨23, by omega⟩)))
    (hb : if b.1 == 0 then
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨25, by omega⟩) (emb ⟨26, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨26, by omega⟩))
          else
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨25, by omega⟩)))
    (hkey : ([((0,5,9),(0,5,10)), ((0,5,9),(0,5,12)), ((0,5,9),(0,5,13)), ((0,5,9),(0,5,14)), ((0,5,9),(0,5,15)), ((0,5,9),(0,5,16)), ((0,5,9),(0,6,8)), ((0,5,9),(0,6,9)), ((0,5,9),(0,6,10)), ((0,5,9),(0,6,11)), ((0,5,9),(0,6,12)), ((0,5,9),(0,6,13)), ((0,5,9),(0,6,15)), ((0,5,9),(0,6,16)), ((0,5,9),(0,8,12)), ((0,5,9),(0,8,13)), ((0,5,9),(0,8,14)), ((0,5,9),(0,8,15)), ((0,5,9),(0,8,16)), ((0,5,9),(0,9,11)), ((0,5,9),(0,9,12)), ((0,5,9),(0,9,13)), ((0,5,9),(0,9,14)), ((0,5,9),(0,9,16)), ((0,5,9),(0,10,11)), ((0,5,9),(0,10,12)), ((0,5,9),(0,10,13)), ((0,5,9),(0,10,14)), ((0,5,9),(0,10,16)), ((0,5,9),(0,11,14)), ((0,5,9),(0,11,15)), ((0,5,9),(0,11,16)), ((0,5,9),(0,12,14)), ((0,5,9),(0,12,15)), ((0,5,9),(0,13,14)), ((0,5,9),(0,13,15)), ((0,5,9),(0,13,16)), ((0,5,9),(1,17,14)), ((0,5,9),(1,17,15)), ((0,5,9),(1,17,16)), ((0,5,9),(1,18,8)), ((0,5,9),(1,18,9)), ((0,5,9),(1,18,10)), ((0,5,9),(1,18,11)), ((0,5,9),(1,18,12)), ((0,5,9),(1,18,13)), ((0,5,9),(1,20,5)), ((0,5,9),(1,20,6)), ((0,5,9),(1,20,11)), ((0,5,9),(1,20,12)), ((0,5,9),(1,20,13)), ((0,5,9),(1,21,5)), ((0,5,9),(1,21,6)), ((0,5,9),(1,21,11)), ((0,5,9),(1,21,12)), ((0,5,9),(1,21,13)), ((0,5,9),(1,22,5)), ((0,5,9),(1,22,6)), ((0,5,9),(1,22,8)), ((0,5,9),(1,22,9)), ((0,5,9),(1,22,10)), ((0,5,12),(0,5,13)), ((0,5,12),(0,5,14)), ((0,5,12),(0,5,16)), ((0,5,12),(0,6,9)), ((0,5,12),(0,6,11)), ((0,5,12),(0,6,12)), ((0,5,12),(0,6,13)), ((0,5,12),(0,6,15)), ((0,5,12),(0,6,16)), ((0,5,12),(0,8,12)), ((0,5,12),(0,8,13)), ((0,5,12),(0,8,14)), ((0,5,12),(0,8,15)), ((0,5,12),(0,8,16)), ((0,5,12),(0,9,11)), ((0,5,12),(0,9,12)), ((0,5,12),(0,9,13)), ((0,5,12),(0,9,14)), ((0,5,12),(0,9,16)), ((0,5,12),(0,11,14)), ((0,5,12),(0,11,15)), ((0,5,12),(0,11,16)), ((0,5,12),(0,12,14)), ((0,5,12),(0,12,15)), ((0,5,12),(0,13,14)), ((0,5,12),(0,13,15)), ((0,5,12),(0,13,16)), ((0,5,12),(1,17,14)), ((0,5,12),(1,17,15)), ((0,5,12),(1,17,16)), ((0,5,12),(1,18,8)), ((0,5,12),(1,18,9)), ((0,5,12),(1,18,11)), ((0,5,12),(1,18,12)), ((0,5,12),(1,18,13)), ((0,5,12),(1,20,5)), ((0,5,12),(1,20,6)), ((0,5,12),(1,20,11)), ((0,5,12),(1,20,12))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (a, b) = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (a0 b0 : ℕ × ℕ × ℕ) (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (a0.1 == 0 || !(cyc.contains 24)) &&
    (b0.1 == 0 || !(cyc.contains 26)) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 27 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let disjEdge (a0 b0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v ||
    (if a0.1 == 0 then (u == a0.2.1 && v == 23) || (u == 23 && v == 24) || (u == a0.2.2 && v == 24)
     else (u == a0.2.1 && v == 23) || (u == a0.2.2 && v == 23)) ||
    (if b0.1 == 0 then (u == b0.2.1 && v == 25) || (u == 25 && v == 26) || (u == b0.2.2 && v == 26)
     else (u == b0.2.1 && v == 25) || (u == b0.2.2 && v == 25))
  let cs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × List ℕ) := [
    ((0,5,9),(0,5,10),[23,5,25,26,10,2,9,24]), ((0,5,9),(0,5,12),[23,5,25,26,12,3,0,1,6,18,14,4,15,20,9,24]),
    ((0,5,9),(0,5,13),[23,5,25,26,13,3,0,1,6,18,14,4,15,20,9,24]), ((0,5,9),(0,5,14),[23,5,25,26,14,18,6,1,0,2,10,21,15,20,9,24]),
    ((0,5,9),(0,5,15),[23,5,25,26,15,20,9,24]), ((0,5,9),(0,5,16),[23,5,25,26,16,22,12,3,0,2,10,21,15,20,9,24]),
    ((0,5,9),(0,6,8),[23,5,1,0,2,8,26,25,6,18,14,4,15,20,9,24]), ((0,5,9),(0,6,9),[23,5,1,6,25,26,9,24]),
    ((0,5,9),(0,6,10),[23,5,1,0,2,10,26,25,6,18,14,4,15,20,9,24]), ((0,5,9),(0,6,11),[23,5,1,0,3,11,26,25,6,18,14,4,15,20,9,24]),
    ((0,5,9),(0,6,12),[23,5,1,0,3,12,26,25,6,18,14,4,15,20,9,24]), ((0,5,9),(0,6,13),[23,5,1,0,3,13,26,25,6,18,14,4,15,20,9,24]),
    ((0,5,9),(0,6,15),[23,5,1,0,4,14,18,6,25,26,15,21,10,2,9,24]), ((0,5,9),(0,6,16),[23,5,1,6,25,26,16,4,0,2,10,21,15,20,9,24]),
    ((0,5,9),(0,8,12),[23,5,1,0,2,8,25,26,12,22,16,4,15,20,9,24]), ((0,5,9),(0,8,13),[23,5,1,0,3,13,26,25,8,2,10,21,15,20,9,24]),
    ((0,5,9),(0,8,14),[23,5,1,0,3,11,17,8,25,26,14,4,15,20,9,24]), ((0,5,9),(0,8,15),[23,5,1,0,3,11,17,8,25,26,15,21,10,2,9,24]),
    ((0,5,9),(0,8,16),[23,5,1,0,3,11,17,8,25,26,16,4,15,20,9,24]), ((0,5,9),(0,9,11),[23,5,17,11,26,25,9,24]),
    ((0,5,9),(0,9,12),[23,5,1,0,2,10,21,15,4,16,22,12,26,25,9,24]), ((0,5,9),(0,9,13),[23,5,1,6,18,14,4,16,22,12,3,13,26,25,9,24]),
    ((0,5,9),(0,9,14),[23,5,17,8,2,0,3,12,22,16,4,14,26,25,9,24]), ((0,5,9),(0,9,16),[23,5,1,0,2,8,17,11,3,12,22,16,26,25,9,24]),
    ((0,5,9),(0,10,11),[23,5,1,0,2,8,17,11,26,25,10,21,15,20,9,24]), ((0,5,9),(0,10,12),[23,5,1,0,2,10,25,26,12,22,16,4,15,20,9,24]),
    ((0,5,9),(0,10,13),[23,5,1,0,4,16,22,12,3,13,26,25,10,2,9,24]), ((0,5,9),(0,10,14),[23,5,1,0,3,12,22,16,4,14,26,25,10,2,9,24]),
    ((0,5,9),(0,10,16),[23,5,1,0,3,12,22,16,26,25,10,21,15,20,9,24]), ((0,5,9),(0,11,14),[23,5,1,0,2,8,17,11,25,26,14,4,15,20,9,24]),
    ((0,5,9),(0,11,15),[23,5,1,0,4,16,22,12,3,11,25,26,15,20,9,24]), ((0,5,9),(0,11,16),[23,5,1,0,2,8,17,11,25,26,16,4,15,20,9,24]),
    ((0,5,9),(0,12,14),[23,5,1,0,3,12,25,26,14,4,15,21,10,2,9,24]), ((0,5,9),(0,12,15),[23,5,1,0,2,8,17,11,3,12,25,26,15,20,9,24]),
    ((0,5,9),(0,13,14),[23,5,1,0,3,13,25,26,14,4,15,21,10,2,9,24]), ((0,5,9),(0,13,15),[23,5,1,0,2,8,17,11,3,13,25,26,15,20,9,24]),
    ((0,5,9),(0,13,16),[23,5,1,0,3,13,25,26,16,4,15,21,10,2,9,24]), ((0,5,9),(1,17,14),[23,5,1,0,3,11,17,25,14,4,15,21,10,2,9,24]),
    ((0,5,9),(1,17,15),[23,5,17,25,15,20,9,24]), ((0,5,9),(1,17,16),[23,5,1,0,3,11,17,25,16,4,15,21,10,2,9,24]),
    ((0,5,9),(1,18,8),[23,5,1,0,3,11,17,8,25,18,14,4,15,20,9,24]), ((0,5,9),(1,18,9),[23,5,1,6,18,25,9,24]),
    ((0,5,9),(1,18,10),[23,5,1,0,3,12,22,16,4,14,18,25,10,2,9,24]), ((0,5,9),(1,18,11),[23,5,1,0,2,8,17,11,25,18,14,4,15,20,9,24]),
    ((0,5,9),(1,18,12),[23,5,1,0,3,12,25,18,14,4,15,21,10,2,9,24]), ((0,5,9),(1,18,13),[23,5,1,0,3,13,25,18,14,4,15,21,10,2,9,24]),
    ((0,5,9),(1,20,5),[23,5,25,20,15,4,16,22,12,3,11,17,8,2,9,24]), ((0,5,9),(1,20,6),[23,5,1,6,25,20,9,24]),
    ((0,5,9),(1,20,11),[23,5,17,11,25,20,9,24]), ((0,5,9),(1,20,12),[23,5,1,0,2,10,21,15,4,16,22,12,25,20,9,24]),
    ((0,5,9),(1,20,13),[23,5,1,0,4,15,20,25,13,3,11,17,8,2,9,24]), ((0,5,9),(1,21,5),[23,5,25,21,10,2,9,24]),
    ((0,5,9),(1,21,6),[23,5,1,0,2,10,21,25,6,18,14,4,15,20,9,24]), ((0,5,9),(1,21,11),[23,5,1,0,4,16,22,12,3,11,25,21,10,2,9,24]),
    ((0,5,9),(1,21,12),[23,5,1,0,2,8,17,11,3,12,25,21,15,20,9,24]), ((0,5,9),(1,21,13),[23,5,1,0,2,8,17,11,3,13,25,21,15,20,9,24]),
    ((0,5,9),(1,22,5),[23,5,25,22,12,3,0,1,6,18,14,4,15,20,9,24]), ((0,5,9),(1,22,6),[23,5,1,0,3,12,22,25,6,18,14,4,15,20,9,24]),
    ((0,5,9),(1,22,8),[23,5,1,0,3,11,17,8,25,22,16,4,15,20,9,24]), ((0,5,9),(1,22,9),[23,5,17,8,2,0,1,6,18,14,4,16,22,25,9,24]),
    ((0,5,9),(1,22,10),[23,5,1,6,18,14,4,0,3,12,22,25,10,2,9,24]), ((0,5,12),(0,5,13),[23,5,25,26,13,3,12,24]),
    ((0,5,12),(0,5,14),[23,5,25,26,14,18,6,1,0,2,8,17,11,3,12,24]), ((0,5,12),(0,5,16),[23,5,25,26,16,22,12,24]),
    ((0,5,12),(0,6,9),[23,5,1,0,2,9,26,25,6,18,14,4,16,22,12,24]), ((0,5,12),(0,6,11),[23,5,1,0,3,11,26,25,6,18,14,4,16,22,12,24]),
    ((0,5,12),(0,6,12),[23,5,1,6,25,26,12,24]), ((0,5,12),(0,6,13),[23,5,1,0,3,13,26,25,6,18,14,4,16,22,12,24]),
    ((0,5,12),(0,6,15),[23,5,1,6,25,26,15,21,10,2,0,4,16,22,12,24]), ((0,5,12),(0,6,16),[23,5,1,6,25,26,16,4,0,2,8,17,11,3,12,24]),
    ((0,5,12),(0,8,12),[23,5,17,8,25,26,12,24]), ((0,5,12),(0,8,13),[23,5,1,0,4,15,21,10,2,8,25,26,13,3,12,24]),
    ((0,5,12),(0,8,14),[23,5,1,0,3,11,17,8,25,26,14,4,16,22,12,24]), ((0,5,12),(0,8,15),[23,5,1,0,2,10,21,15,26,25,8,17,11,3,12,24]),
    ((0,5,12),(0,8,16),[23,5,1,0,4,15,21,10,2,8,25,26,16,22,12,24]), ((0,5,12),(0,9,11),[23,5,1,0,2,10,21,15,20,9,25,26,11,3,12,24]),
    ((0,5,12),(0,9,12),[23,5,1,6,18,14,4,15,21,10,2,9,25,26,12,24]), ((0,5,12),(0,9,13),[23,5,1,0,2,10,21,15,20,9,25,26,13,3,12,24]),
    ((0,5,12),(0,9,14),[23,5,1,0,4,14,26,25,9,2,8,17,11,3,12,24]), ((0,5,12),(0,9,16),[23,5,1,0,2,10,21,15,20,9,25,26,16,22,12,24]),
    ((0,5,12),(0,11,14),[23,5,1,0,2,8,17,11,25,26,14,4,16,22,12,24]), ((0,5,12),(0,11,15),[23,5,1,0,2,8,17,11,25,26,15,4,16,22,12,24]),
    ((0,5,12),(0,11,16),[23,5,1,0,2,10,21,15,4,16,26,25,11,3,12,24]), ((0,5,12),(0,12,14),[23,5,17,11,3,0,2,10,21,15,4,14,26,25,12,24]),
    ((0,5,12),(0,12,15),[23,5,1,0,3,11,17,8,2,10,21,15,26,25,12,24]), ((0,5,12),(0,13,14),[23,5,1,0,2,10,21,15,4,14,26,25,13,3,12,24]),
    ((0,5,12),(0,13,15),[23,5,17,8,2,0,3,13,25,26,15,4,16,22,12,24]), ((0,5,12),(0,13,16),[23,5,1,0,2,8,17,11,3,13,25,26,16,22,12,24]),
    ((0,5,12),(1,17,14),[23,5,1,0,2,10,21,15,4,14,25,17,11,3,12,24]), ((0,5,12),(1,17,15),[23,5,1,6,18,14,4,15,25,17,8,2,0,3,12,24]),
    ((0,5,12),(1,17,16),[23,5,17,25,16,22,12,24]), ((0,5,12),(1,18,8),[23,5,1,0,3,11,17,8,25,18,14,4,16,22,12,24]),
    ((0,5,12),(1,18,9),[23,5,1,0,4,14,18,25,9,2,8,17,11,3,12,24]), ((0,5,12),(1,18,11),[23,5,1,0,2,8,17,11,25,18,14,4,16,22,12,24]),
    ((0,5,12),(1,18,12),[23,5,1,6,18,25,12,24]), ((0,5,12),(1,18,13),[23,5,1,0,2,10,21,15,4,14,18,25,13,3,12,24]),
    ((0,5,12),(1,20,5),[23,5,25,20,9,2,0,1,6,18,14,4,16,22,12,24]), ((0,5,12),(1,20,6),[23,5,1,0,2,9,20,25,6,18,14,4,16,22,12,24]),
    ((0,5,12),(1,20,11),[23,5,1,0,2,8,17,11,25,20,15,4,16,22,12,24]), ((0,5,12),(1,20,12),[23,5,1,0,3,11,17,8,2,10,21,15,20,25,12,24])
  ]
  have hall : cs.all (fun t => checkCyc t.1 t.2.1 (disjEdge t.1 t.2.1) t.2.2) = true := by rfl
  have hkeys_eq : cs.map (fun t => (t.1, t.2.1)) = [((0,5,9),(0,5,10)), ((0,5,9),(0,5,12)), ((0,5,9),(0,5,13)), ((0,5,9),(0,5,14)), ((0,5,9),(0,5,15)), ((0,5,9),(0,5,16)), ((0,5,9),(0,6,8)), ((0,5,9),(0,6,9)), ((0,5,9),(0,6,10)), ((0,5,9),(0,6,11)), ((0,5,9),(0,6,12)), ((0,5,9),(0,6,13)), ((0,5,9),(0,6,15)), ((0,5,9),(0,6,16)), ((0,5,9),(0,8,12)), ((0,5,9),(0,8,13)), ((0,5,9),(0,8,14)), ((0,5,9),(0,8,15)), ((0,5,9),(0,8,16)), ((0,5,9),(0,9,11)), ((0,5,9),(0,9,12)), ((0,5,9),(0,9,13)), ((0,5,9),(0,9,14)), ((0,5,9),(0,9,16)), ((0,5,9),(0,10,11)), ((0,5,9),(0,10,12)), ((0,5,9),(0,10,13)), ((0,5,9),(0,10,14)), ((0,5,9),(0,10,16)), ((0,5,9),(0,11,14)), ((0,5,9),(0,11,15)), ((0,5,9),(0,11,16)), ((0,5,9),(0,12,14)), ((0,5,9),(0,12,15)), ((0,5,9),(0,13,14)), ((0,5,9),(0,13,15)), ((0,5,9),(0,13,16)), ((0,5,9),(1,17,14)), ((0,5,9),(1,17,15)), ((0,5,9),(1,17,16)), ((0,5,9),(1,18,8)), ((0,5,9),(1,18,9)), ((0,5,9),(1,18,10)), ((0,5,9),(1,18,11)), ((0,5,9),(1,18,12)), ((0,5,9),(1,18,13)), ((0,5,9),(1,20,5)), ((0,5,9),(1,20,6)), ((0,5,9),(1,20,11)), ((0,5,9),(1,20,12)), ((0,5,9),(1,20,13)), ((0,5,9),(1,21,5)), ((0,5,9),(1,21,6)), ((0,5,9),(1,21,11)), ((0,5,9),(1,21,12)), ((0,5,9),(1,21,13)), ((0,5,9),(1,22,5)), ((0,5,9),(1,22,6)), ((0,5,9),(1,22,8)), ((0,5,9),(1,22,9)), ((0,5,9),(1,22,10)), ((0,5,12),(0,5,13)), ((0,5,12),(0,5,14)), ((0,5,12),(0,5,16)), ((0,5,12),(0,6,9)), ((0,5,12),(0,6,11)), ((0,5,12),(0,6,12)), ((0,5,12),(0,6,13)), ((0,5,12),(0,6,15)), ((0,5,12),(0,6,16)), ((0,5,12),(0,8,12)), ((0,5,12),(0,8,13)), ((0,5,12),(0,8,14)), ((0,5,12),(0,8,15)), ((0,5,12),(0,8,16)), ((0,5,12),(0,9,11)), ((0,5,12),(0,9,12)), ((0,5,12),(0,9,13)), ((0,5,12),(0,9,14)), ((0,5,12),(0,9,16)), ((0,5,12),(0,11,14)), ((0,5,12),(0,11,15)), ((0,5,12),(0,11,16)), ((0,5,12),(0,12,14)), ((0,5,12),(0,12,15)), ((0,5,12),(0,13,14)), ((0,5,12),(0,13,15)), ((0,5,12),(0,13,16)), ((0,5,12),(1,17,14)), ((0,5,12),(1,17,15)), ((0,5,12),(1,17,16)), ((0,5,12),(1,18,8)), ((0,5,12),(1,18,9)), ((0,5,12),(1,18,11)), ((0,5,12),(1,18,12)), ((0,5,12),(1,18,13)), ((0,5,12),(1,20,5)), ((0,5,12),(1,20,6)), ((0,5,12),(1,20,11)), ((0,5,12),(1,20,12))] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨a', b', cyc⟩, hmem, heq⟩ := hkey
  have haeq : a' = a := (Prod.mk.inj heq).1; have hbeq : b' = b := (Prod.mk.inj heq).2
  subst haeq; subst hbeq
  have hchk := List.all_eq_true.mp hall (a', b', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  have hinj_cyc : ∀ i j : Fin 27, i.val ∈ cyc → j.val ∈ cyc → emb i = emb j → i = j := by
    intro i j hi hj he
    have ha24 : a'.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24) := by
      have h := hchk.1.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h24
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h24 (h ▸ hi), fun h => h24 (h ▸ hj)⟩
    have hb26 : b'.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26) := by
      have h := hchk.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h26
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h26 (h ▸ hi), fun h => h26 (h ▸ hj)⟩
    exact hinj i j ha24 hb26 he
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (disjEdge a' b') ?_ cyc hchk.1.1.1.1 hchk.1.2 hchk.2 hinj_cyc
  intro x y hxy
  have hsymm : ∀ u v : Fin 27, u.val ≤ v.val → disjEdge a' b' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [disjEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with (hs | hae) | hbe
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · split_ifs at hae ha with h0
      · obtain ⟨ha1, ha2, h1, h2, h3⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨ha1, ha2, h1, h2⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
    · split_ifs at hbe hb with h0
      · obtain ⟨hb1, hb2, h1, h2, h3⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨hb1, hb2, h1, h2⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : disjEdge a' b' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [disjEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_disj_chunk_100
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 27 → V)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (a b : ℕ × ℕ × ℕ)
    (hinj : ∀ i j : Fin 27, (a.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24)) →
      (b.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26)) → emb i = emb j → i = j)
    (ha : if a.1 == 0 then
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨23, by omega⟩) (emb ⟨24, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨24, by omega⟩))
          else
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨23, by omega⟩)))
    (hb : if b.1 == 0 then
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨25, by omega⟩) (emb ⟨26, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨26, by omega⟩))
          else
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨25, by omega⟩)))
    (hkey : ([((0,5,12),(1,20,13)), ((0,5,12),(1,22,5)), ((0,5,12),(1,22,6)), ((0,5,12),(1,22,8)), ((0,5,12),(1,22,9)), ((0,5,13),(0,5,14)), ((0,5,13),(0,5,15)), ((0,5,13),(0,5,16)), ((0,5,13),(0,6,9)), ((0,5,13),(0,6,11)), ((0,5,13),(0,6,12)), ((0,5,13),(0,6,13)), ((0,5,13),(0,6,15)), ((0,5,13),(0,6,16)), ((0,5,13),(0,8,13)), ((0,5,13),(0,8,14)), ((0,5,13),(0,8,15)), ((0,5,13),(0,8,16)), ((0,5,13),(0,9,11)), ((0,5,13),(0,9,12)), ((0,5,13),(0,9,13)), ((0,5,13),(0,9,14)), ((0,5,13),(0,9,16)), ((0,5,13),(0,11,14)), ((0,5,13),(0,11,15)), ((0,5,13),(0,11,16)), ((0,5,13),(0,12,14)), ((0,5,13),(0,13,14)), ((0,5,13),(0,13,15)), ((0,5,13),(0,13,16)), ((0,5,13),(1,17,14)), ((0,5,13),(1,17,15)), ((0,5,13),(1,17,16)), ((0,5,13),(1,18,8)), ((0,5,13),(1,18,9)), ((0,5,13),(1,18,11)), ((0,5,13),(1,18,12)), ((0,5,13),(1,18,13)), ((0,5,13),(1,20,5)), ((0,5,13),(1,20,6)), ((0,5,13),(1,20,11)), ((0,5,13),(1,20,12)), ((0,5,13),(1,20,13)), ((0,5,13),(1,22,5)), ((0,5,13),(1,22,6)), ((0,5,13),(1,22,8)), ((0,5,13),(1,22,9)), ((0,5,14),(0,5,15)), ((0,5,14),(0,5,16)), ((0,5,14),(0,6,9)), ((0,5,14),(0,6,11)), ((0,5,14),(0,6,12)), ((0,5,14),(0,6,13)), ((0,5,14),(0,6,15)), ((0,5,14),(0,6,16)), ((0,5,14),(0,8,14)), ((0,5,14),(0,8,15)), ((0,5,14),(0,8,16)), ((0,5,14),(0,9,11)), ((0,5,14),(0,9,12)), ((0,5,14),(0,9,13)), ((0,5,14),(0,9,14)), ((0,5,14),(0,9,16)), ((0,5,14),(0,11,14)), ((0,5,14),(0,11,15)), ((0,5,14),(0,11,16)), ((0,5,14),(0,12,14)), ((0,5,14),(0,12,15)), ((0,5,14),(0,13,14)), ((0,5,14),(0,13,15)), ((0,5,14),(0,13,16)), ((0,5,14),(1,17,15)), ((0,5,14),(1,17,16)), ((0,5,14),(1,18,8)), ((0,5,14),(1,18,9)), ((0,5,14),(1,18,11)), ((0,5,14),(1,18,12)), ((0,5,14),(1,18,13)), ((0,5,14),(1,20,5)), ((0,5,14),(1,20,6)), ((0,5,14),(1,20,11)), ((0,5,14),(1,20,12)), ((0,5,14),(1,20,13)), ((0,5,14),(1,22,5)), ((0,5,14),(1,22,6)), ((0,5,14),(1,22,8)), ((0,5,14),(1,22,9)), ((0,5,15),(0,5,16)), ((0,5,15),(0,6,9)), ((0,5,15),(0,6,11)), ((0,5,15),(0,6,12)), ((0,5,15),(0,6,13)), ((0,5,15),(0,6,15)), ((0,5,15),(0,6,16)), ((0,5,15),(0,8,14)), ((0,5,15),(0,8,16)), ((0,5,15),(0,9,11)), ((0,5,15),(0,9,12)), ((0,5,15),(0,9,13)), ((0,5,15),(0,9,14))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (a, b) = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (a0 b0 : ℕ × ℕ × ℕ) (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (a0.1 == 0 || !(cyc.contains 24)) &&
    (b0.1 == 0 || !(cyc.contains 26)) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 27 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let disjEdge (a0 b0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v ||
    (if a0.1 == 0 then (u == a0.2.1 && v == 23) || (u == 23 && v == 24) || (u == a0.2.2 && v == 24)
     else (u == a0.2.1 && v == 23) || (u == a0.2.2 && v == 23)) ||
    (if b0.1 == 0 then (u == b0.2.1 && v == 25) || (u == 25 && v == 26) || (u == b0.2.2 && v == 26)
     else (u == b0.2.1 && v == 25) || (u == b0.2.2 && v == 25))
  let cs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × List ℕ) := [
    ((0,5,12),(1,20,13),[23,5,1,0,4,15,21,10,2,9,20,25,13,3,12,24]), ((0,5,12),(1,22,5),[23,5,25,22,16,4,15,21,10,2,8,17,11,3,12,24]),
    ((0,5,12),(1,22,6),[23,5,1,6,25,22,12,24]), ((0,5,12),(1,22,8),[23,5,17,8,25,22,12,24]),
    ((0,5,12),(1,22,9),[23,5,1,0,4,16,22,25,9,2,8,17,11,3,12,24]), ((0,5,13),(0,5,14),[23,5,25,26,14,18,6,1,0,2,8,17,11,3,13,24]),
    ((0,5,13),(0,5,15),[23,5,25,26,15,21,10,2,0,4,16,22,12,3,13,24]), ((0,5,13),(0,5,16),[23,5,25,26,16,4,15,21,10,2,8,17,11,3,13,24]),
    ((0,5,13),(0,6,9),[23,5,1,6,25,26,9,2,0,4,16,22,12,3,13,24]), ((0,5,13),(0,6,11),[23,5,17,8,2,0,4,14,18,6,25,26,11,3,13,24]),
    ((0,5,13),(0,6,12),[23,5,17,8,2,0,4,14,18,6,25,26,12,3,13,24]), ((0,5,13),(0,6,13),[23,5,1,6,25,26,13,24]),
    ((0,5,13),(0,6,15),[23,5,1,6,25,26,15,21,10,2,8,17,11,3,13,24]), ((0,5,13),(0,6,16),[23,5,1,0,4,14,18,6,25,26,16,22,12,3,13,24]),
    ((0,5,13),(0,8,13),[23,5,17,8,25,26,13,24]), ((0,5,13),(0,8,14),[23,5,1,0,2,8,25,26,14,4,16,22,12,3,13,24]),
    ((0,5,13),(0,8,15),[23,5,1,0,2,8,25,26,15,4,16,22,12,3,13,24]), ((0,5,13),(0,8,16),[23,5,1,6,18,14,4,16,26,25,8,17,11,3,13,24]),
    ((0,5,13),(0,9,11),[23,5,1,0,2,10,21,15,20,9,25,26,11,3,13,24]), ((0,5,13),(0,9,12),[23,5,1,0,2,10,21,15,20,9,25,26,12,3,13,24]),
    ((0,5,13),(0,9,13),[23,5,1,0,3,12,22,16,4,15,20,9,25,26,13,24]), ((0,5,13),(0,9,14),[23,5,1,0,2,9,25,26,14,4,16,22,12,3,13,24]),
    ((0,5,13),(0,9,16),[23,5,1,0,4,16,26,25,9,2,8,17,11,3,13,24]), ((0,5,13),(0,11,14),[23,5,1,0,2,10,21,15,4,14,26,25,11,3,13,24]),
    ((0,5,13),(0,11,15),[23,5,17,11,25,26,15,4,14,18,6,1,0,3,13,24]), ((0,5,13),(0,11,16),[23,5,1,0,2,8,17,11,25,26,16,22,12,3,13,24]),
    ((0,5,13),(0,12,14),[23,5,1,0,2,10,21,15,4,14,26,25,12,3,13,24]), ((0,5,13),(0,13,14),[23,5,17,8,2,0,3,12,22,16,4,14,26,25,13,24]),
    ((0,5,13),(0,13,15),[23,5,1,0,3,11,17,8,2,10,21,15,26,25,13,24]), ((0,5,13),(0,13,16),[23,5,1,0,2,8,17,11,3,12,22,16,26,25,13,24]),
    ((0,5,13),(1,17,14),[23,5,1,0,2,8,17,25,14,4,16,22,12,3,13,24]), ((0,5,13),(1,17,15),[23,5,1,0,2,8,17,25,15,4,16,22,12,3,13,24]),
    ((0,5,13),(1,17,16),[23,5,1,0,2,10,21,15,4,16,25,17,11,3,13,24]), ((0,5,13),(1,18,8),[23,5,1,0,2,8,25,18,14,4,16,22,12,3,13,24]),
    ((0,5,13),(1,18,9),[23,5,1,0,2,9,25,18,14,4,16,22,12,3,13,24]), ((0,5,13),(1,18,11),[23,5,1,0,2,10,21,15,4,14,18,25,11,3,13,24]),
    ((0,5,13),(1,18,12),[23,5,1,0,2,10,21,15,4,14,18,25,12,3,13,24]), ((0,5,13),(1,18,13),[23,5,1,6,18,25,13,24]),
    ((0,5,13),(1,20,5),[23,5,25,20,9,2,10,21,15,4,16,22,12,3,13,24]), ((0,5,13),(1,20,6),[23,5,1,6,25,20,9,2,0,4,16,22,12,3,13,24]),
    ((0,5,13),(1,20,11),[23,5,1,0,4,15,21,10,2,9,20,25,11,3,13,24]), ((0,5,13),(1,20,12),[23,5,1,0,4,15,21,10,2,9,20,25,12,3,13,24]),
    ((0,5,13),(1,20,13),[23,5,1,0,3,11,17,8,2,10,21,15,20,25,13,24]), ((0,5,13),(1,22,5),[23,5,25,22,12,3,13,24]),
    ((0,5,13),(1,22,6),[23,5,1,6,25,22,16,4,0,2,8,17,11,3,13,24]), ((0,5,13),(1,22,8),[23,5,1,0,4,15,21,10,2,8,25,22,12,3,13,24]),
    ((0,5,13),(1,22,9),[23,5,1,0,2,10,21,15,20,9,25,22,12,3,13,24]), ((0,5,14),(0,5,15),[23,5,25,26,15,4,14,24]),
    ((0,5,14),(0,5,16),[23,5,25,26,16,4,14,24]), ((0,5,14),(0,6,9),[23,5,1,0,2,10,21,15,20,9,26,25,6,18,14,24]),
    ((0,5,14),(0,6,11),[23,5,1,0,4,16,22,12,3,11,26,25,6,18,14,24]), ((0,5,14),(0,6,12),[23,5,1,0,2,8,17,11,3,12,26,25,6,18,14,24]),
    ((0,5,14),(0,6,13),[23,5,1,0,2,8,17,11,3,13,26,25,6,18,14,24]), ((0,5,14),(0,6,15),[23,5,1,0,3,12,22,16,4,15,26,25,6,18,14,24]),
    ((0,5,14),(0,6,16),[23,5,1,0,2,10,21,15,4,16,26,25,6,18,14,24]), ((0,5,14),(0,8,14),[23,5,17,8,25,26,14,24]),
    ((0,5,14),(0,8,15),[23,5,17,8,25,26,15,21,10,2,0,1,6,18,14,24]), ((0,5,14),(0,8,16),[23,5,17,8,25,26,16,22,12,3,0,1,6,18,14,24]),
    ((0,5,14),(0,9,11),[23,5,1,0,2,8,17,11,26,25,9,20,15,4,14,24]), ((0,5,14),(0,9,12),[23,5,1,0,3,12,26,25,9,2,10,21,15,4,14,24]),
    ((0,5,14),(0,9,13),[23,5,1,0,2,9,25,26,13,3,12,22,16,4,14,24]), ((0,5,14),(0,9,14),[23,5,1,0,3,12,22,16,4,15,20,9,25,26,14,24]),
    ((0,5,14),(0,9,16),[23,5,1,0,2,10,21,15,20,9,25,26,16,4,14,24]), ((0,5,14),(0,11,14),[23,5,17,11,25,26,14,24]),
    ((0,5,14),(0,11,15),[23,5,17,8,2,10,21,15,26,25,11,3,0,4,14,24]), ((0,5,14),(0,11,16),[23,5,17,11,25,26,16,22,12,3,0,1,6,18,14,24]),
    ((0,5,14),(0,12,14),[23,5,1,0,2,10,21,15,4,16,22,12,25,26,14,24]), ((0,5,14),(0,12,15),[23,5,1,0,2,8,17,11,3,12,25,26,15,4,14,24]),
    ((0,5,14),(0,13,14),[23,5,17,8,2,0,4,16,22,12,3,13,25,26,14,24]), ((0,5,14),(0,13,15),[23,5,1,0,2,8,17,11,3,13,25,26,15,4,14,24]),
    ((0,5,14),(0,13,16),[23,5,1,0,2,8,17,11,3,13,25,26,16,4,14,24]), ((0,5,14),(1,17,15),[23,5,17,25,15,4,14,24]),
    ((0,5,14),(1,17,16),[23,5,17,25,16,4,14,24]), ((0,5,14),(1,18,8),[23,5,17,8,25,18,14,24]),
    ((0,5,14),(1,18,9),[23,5,1,0,3,12,22,16,4,15,20,9,25,18,14,24]), ((0,5,14),(1,18,11),[23,5,17,11,25,18,14,24]),
    ((0,5,14),(1,18,12),[23,5,1,0,2,10,21,15,4,16,22,12,25,18,14,24]), ((0,5,14),(1,18,13),[23,5,1,6,18,25,13,3,0,2,10,21,15,4,14,24]),
    ((0,5,14),(1,20,5),[23,5,25,20,15,4,14,24]), ((0,5,14),(1,20,6),[23,5,1,0,3,11,17,8,2,9,20,25,6,18,14,24]),
    ((0,5,14),(1,20,11),[23,5,1,0,2,9,20,25,11,3,12,22,16,4,14,24]), ((0,5,14),(1,20,12),[23,5,1,0,2,8,17,11,3,12,25,20,15,4,14,24]),
    ((0,5,14),(1,20,13),[23,5,1,0,2,8,17,11,3,13,25,20,15,4,14,24]), ((0,5,14),(1,22,5),[23,5,25,22,16,4,14,24]),
    ((0,5,14),(1,22,6),[23,5,1,0,2,8,17,11,3,12,22,25,6,18,14,24]), ((0,5,14),(1,22,8),[23,5,1,0,3,12,22,25,8,2,10,21,15,4,14,24]),
    ((0,5,14),(1,22,9),[23,5,1,0,2,10,21,15,20,9,25,22,16,4,14,24]), ((0,5,15),(0,5,16),[23,5,25,26,16,4,15,24]),
    ((0,5,15),(0,6,9),[23,5,1,0,4,14,18,6,25,26,9,2,10,21,15,24]), ((0,5,15),(0,6,11),[23,5,1,0,2,8,17,11,26,25,6,18,14,4,15,24]),
    ((0,5,15),(0,6,12),[23,5,1,6,25,26,12,3,11,17,8,2,0,4,15,24]), ((0,5,15),(0,6,13),[23,5,1,6,25,26,13,3,11,17,8,2,0,4,15,24]),
    ((0,5,15),(0,6,15),[23,5,1,6,25,26,15,24]), ((0,5,15),(0,6,16),[23,5,1,0,3,12,22,16,26,25,6,18,14,4,15,24]),
    ((0,5,15),(0,8,14),[23,5,1,6,18,14,26,25,8,17,11,3,0,4,15,24]), ((0,5,15),(0,8,16),[23,5,1,0,3,12,22,16,26,25,8,2,10,21,15,24]),
    ((0,5,15),(0,9,11),[23,5,1,0,2,9,25,26,11,3,12,22,16,4,15,24]), ((0,5,15),(0,9,12),[23,5,1,0,2,8,17,11,3,12,26,25,9,20,15,24]),
    ((0,5,15),(0,9,13),[23,5,1,0,2,8,17,11,3,13,26,25,9,20,15,24]), ((0,5,15),(0,9,14),[23,5,1,0,3,11,17,8,2,9,25,26,14,4,15,24])
  ]
  have hall : cs.all (fun t => checkCyc t.1 t.2.1 (disjEdge t.1 t.2.1) t.2.2) = true := by rfl
  have hkeys_eq : cs.map (fun t => (t.1, t.2.1)) = [((0,5,12),(1,20,13)), ((0,5,12),(1,22,5)), ((0,5,12),(1,22,6)), ((0,5,12),(1,22,8)), ((0,5,12),(1,22,9)), ((0,5,13),(0,5,14)), ((0,5,13),(0,5,15)), ((0,5,13),(0,5,16)), ((0,5,13),(0,6,9)), ((0,5,13),(0,6,11)), ((0,5,13),(0,6,12)), ((0,5,13),(0,6,13)), ((0,5,13),(0,6,15)), ((0,5,13),(0,6,16)), ((0,5,13),(0,8,13)), ((0,5,13),(0,8,14)), ((0,5,13),(0,8,15)), ((0,5,13),(0,8,16)), ((0,5,13),(0,9,11)), ((0,5,13),(0,9,12)), ((0,5,13),(0,9,13)), ((0,5,13),(0,9,14)), ((0,5,13),(0,9,16)), ((0,5,13),(0,11,14)), ((0,5,13),(0,11,15)), ((0,5,13),(0,11,16)), ((0,5,13),(0,12,14)), ((0,5,13),(0,13,14)), ((0,5,13),(0,13,15)), ((0,5,13),(0,13,16)), ((0,5,13),(1,17,14)), ((0,5,13),(1,17,15)), ((0,5,13),(1,17,16)), ((0,5,13),(1,18,8)), ((0,5,13),(1,18,9)), ((0,5,13),(1,18,11)), ((0,5,13),(1,18,12)), ((0,5,13),(1,18,13)), ((0,5,13),(1,20,5)), ((0,5,13),(1,20,6)), ((0,5,13),(1,20,11)), ((0,5,13),(1,20,12)), ((0,5,13),(1,20,13)), ((0,5,13),(1,22,5)), ((0,5,13),(1,22,6)), ((0,5,13),(1,22,8)), ((0,5,13),(1,22,9)), ((0,5,14),(0,5,15)), ((0,5,14),(0,5,16)), ((0,5,14),(0,6,9)), ((0,5,14),(0,6,11)), ((0,5,14),(0,6,12)), ((0,5,14),(0,6,13)), ((0,5,14),(0,6,15)), ((0,5,14),(0,6,16)), ((0,5,14),(0,8,14)), ((0,5,14),(0,8,15)), ((0,5,14),(0,8,16)), ((0,5,14),(0,9,11)), ((0,5,14),(0,9,12)), ((0,5,14),(0,9,13)), ((0,5,14),(0,9,14)), ((0,5,14),(0,9,16)), ((0,5,14),(0,11,14)), ((0,5,14),(0,11,15)), ((0,5,14),(0,11,16)), ((0,5,14),(0,12,14)), ((0,5,14),(0,12,15)), ((0,5,14),(0,13,14)), ((0,5,14),(0,13,15)), ((0,5,14),(0,13,16)), ((0,5,14),(1,17,15)), ((0,5,14),(1,17,16)), ((0,5,14),(1,18,8)), ((0,5,14),(1,18,9)), ((0,5,14),(1,18,11)), ((0,5,14),(1,18,12)), ((0,5,14),(1,18,13)), ((0,5,14),(1,20,5)), ((0,5,14),(1,20,6)), ((0,5,14),(1,20,11)), ((0,5,14),(1,20,12)), ((0,5,14),(1,20,13)), ((0,5,14),(1,22,5)), ((0,5,14),(1,22,6)), ((0,5,14),(1,22,8)), ((0,5,14),(1,22,9)), ((0,5,15),(0,5,16)), ((0,5,15),(0,6,9)), ((0,5,15),(0,6,11)), ((0,5,15),(0,6,12)), ((0,5,15),(0,6,13)), ((0,5,15),(0,6,15)), ((0,5,15),(0,6,16)), ((0,5,15),(0,8,14)), ((0,5,15),(0,8,16)), ((0,5,15),(0,9,11)), ((0,5,15),(0,9,12)), ((0,5,15),(0,9,13)), ((0,5,15),(0,9,14))] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨a', b', cyc⟩, hmem, heq⟩ := hkey
  have haeq : a' = a := (Prod.mk.inj heq).1; have hbeq : b' = b := (Prod.mk.inj heq).2
  subst haeq; subst hbeq
  have hchk := List.all_eq_true.mp hall (a', b', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  have hinj_cyc : ∀ i j : Fin 27, i.val ∈ cyc → j.val ∈ cyc → emb i = emb j → i = j := by
    intro i j hi hj he
    have ha24 : a'.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24) := by
      have h := hchk.1.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h24
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h24 (h ▸ hi), fun h => h24 (h ▸ hj)⟩
    have hb26 : b'.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26) := by
      have h := hchk.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h26
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h26 (h ▸ hi), fun h => h26 (h ▸ hj)⟩
    exact hinj i j ha24 hb26 he
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (disjEdge a' b') ?_ cyc hchk.1.1.1.1 hchk.1.2 hchk.2 hinj_cyc
  intro x y hxy
  have hsymm : ∀ u v : Fin 27, u.val ≤ v.val → disjEdge a' b' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [disjEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with (hs | hae) | hbe
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · split_ifs at hae ha with h0
      · obtain ⟨ha1, ha2, h1, h2, h3⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨ha1, ha2, h1, h2⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
    · split_ifs at hbe hb with h0
      · obtain ⟨hb1, hb2, h1, h2, h3⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨hb1, hb2, h1, h2⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : disjEdge a' b' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [disjEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_disj_chunk_200
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 27 → V)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (a b : ℕ × ℕ × ℕ)
    (hinj : ∀ i j : Fin 27, (a.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24)) →
      (b.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26)) → emb i = emb j → i = j)
    (ha : if a.1 == 0 then
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨23, by omega⟩) (emb ⟨24, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨24, by omega⟩))
          else
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨23, by omega⟩)))
    (hb : if b.1 == 0 then
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨25, by omega⟩) (emb ⟨26, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨26, by omega⟩))
          else
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨25, by omega⟩)))
    (hkey : ([((0,5,15),(0,9,16)), ((0,5,15),(0,11,14)), ((0,5,15),(0,11,15)), ((0,5,15),(0,11,16)), ((0,5,15),(0,12,14)), ((0,5,15),(0,13,14)), ((0,5,15),(0,13,15)), ((0,5,15),(0,13,16)), ((0,5,15),(1,17,14)), ((0,5,15),(1,17,15)), ((0,5,15),(1,17,16)), ((0,5,15),(1,18,8)), ((0,5,15),(1,18,9)), ((0,5,15),(1,18,11)), ((0,5,15),(1,18,12)), ((0,5,15),(1,18,13)), ((0,5,15),(1,20,5)), ((0,5,15),(1,20,6)), ((0,5,15),(1,20,11)), ((0,5,15),(1,20,12)), ((0,5,15),(1,20,13)), ((0,5,15),(1,22,5)), ((0,5,15),(1,22,6)), ((0,5,15),(1,22,8)), ((0,5,15),(1,22,9)), ((0,5,16),(0,6,9)), ((0,5,16),(0,6,11)), ((0,5,16),(0,6,12)), ((0,5,16),(0,6,13)), ((0,5,16),(0,6,15)), ((0,5,16),(0,6,16)), ((0,5,16),(0,8,16)), ((0,5,16),(0,9,11)), ((0,5,16),(0,9,12)), ((0,5,16),(0,9,13)), ((0,5,16),(0,9,14)), ((0,5,16),(0,9,16)), ((0,5,16),(0,11,14)), ((0,5,16),(0,11,15)), ((0,5,16),(0,11,16)), ((0,5,16),(0,12,14)), ((0,5,16),(0,12,15)), ((0,5,16),(0,13,14)), ((0,5,16),(0,13,15)), ((0,5,16),(0,13,16)), ((0,5,16),(1,17,14)), ((0,5,16),(1,17,15)), ((0,5,16),(1,17,16)), ((0,5,16),(1,18,8)), ((0,5,16),(1,18,9)), ((0,5,16),(1,18,11)), ((0,5,16),(1,18,12)), ((0,5,16),(1,18,13)), ((0,5,16),(1,20,5)), ((0,5,16),(1,20,6)), ((0,5,16),(1,20,11)), ((0,5,16),(1,20,12)), ((0,5,16),(1,20,13)), ((0,5,16),(1,22,5)), ((0,5,16),(1,22,6)), ((0,5,16),(1,22,8)), ((0,5,16),(1,22,9)), ((0,6,9),(0,6,10)), ((0,6,9),(0,6,11)), ((0,6,9),(0,6,12)), ((0,6,9),(0,6,13)), ((0,6,9),(0,6,15)), ((0,6,9),(0,6,16)), ((0,6,9),(0,7,10)), ((0,6,9),(0,7,11)), ((0,6,9),(0,7,12)), ((0,6,9),(0,7,13)), ((0,6,9),(0,7,15)), ((0,6,9),(0,7,16)), ((0,6,9),(0,11,14)), ((0,6,9),(0,11,16)), ((0,6,9),(0,12,14)), ((0,6,9),(0,13,14)), ((0,6,9),(0,13,16)), ((0,6,9),(1,17,14)), ((0,6,9),(1,17,16)), ((0,6,9),(1,18,8)), ((0,6,9),(1,18,9)), ((0,6,9),(1,18,10)), ((0,6,9),(1,18,11)), ((0,6,9),(1,18,12)), ((0,6,9),(1,18,13)), ((0,6,9),(1,19,8)), ((0,6,9),(1,19,9)), ((0,6,9),(1,19,10)), ((0,6,9),(1,19,11)), ((0,6,9),(1,19,12)), ((0,6,9),(1,19,13)), ((0,6,9),(1,22,5)), ((0,6,9),(1,22,6)), ((0,6,9),(1,22,7)), ((0,6,11),(0,6,12)), ((0,6,11),(0,6,13)), ((0,6,11),(0,6,15)), ((0,6,11),(0,6,16))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (a, b) = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (a0 b0 : ℕ × ℕ × ℕ) (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (a0.1 == 0 || !(cyc.contains 24)) &&
    (b0.1 == 0 || !(cyc.contains 26)) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 27 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let disjEdge (a0 b0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v ||
    (if a0.1 == 0 then (u == a0.2.1 && v == 23) || (u == 23 && v == 24) || (u == a0.2.2 && v == 24)
     else (u == a0.2.1 && v == 23) || (u == a0.2.2 && v == 23)) ||
    (if b0.1 == 0 then (u == b0.2.1 && v == 25) || (u == 25 && v == 26) || (u == b0.2.2 && v == 26)
     else (u == b0.2.1 && v == 25) || (u == b0.2.2 && v == 25))
  let cs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × List ℕ) := [
    ((0,5,15),(0,9,16),[23,5,1,0,3,11,17,8,2,9,25,26,16,4,15,24]), ((0,5,15),(0,11,14),[23,5,1,0,4,14,26,25,11,17,8,2,10,21,15,24]),
    ((0,5,15),(0,11,15),[23,5,17,11,25,26,15,24]), ((0,5,15),(0,11,16),[23,5,1,0,4,16,26,25,11,17,8,2,10,21,15,24]),
    ((0,5,15),(0,12,14),[23,5,1,0,2,8,17,11,3,12,25,26,14,4,15,24]), ((0,5,15),(0,13,14),[23,5,1,0,2,8,17,11,3,13,25,26,14,4,15,24]),
    ((0,5,15),(0,13,15),[23,5,1,6,18,14,4,16,22,12,3,13,25,26,15,24]), ((0,5,15),(0,13,16),[23,5,1,0,2,8,17,11,3,13,25,26,16,4,15,24]),
    ((0,5,15),(1,17,14),[23,5,17,25,14,4,15,24]), ((0,5,15),(1,17,15),[23,5,1,6,18,14,4,16,22,12,3,11,17,25,15,24]),
    ((0,5,15),(1,17,16),[23,5,17,25,16,4,15,24]), ((0,5,15),(1,18,8),[23,5,1,6,18,25,8,17,11,3,0,2,10,21,15,24]),
    ((0,5,15),(1,18,9),[23,5,1,0,3,11,17,8,2,9,25,18,14,4,15,24]), ((0,5,15),(1,18,11),[23,5,1,0,4,14,18,25,11,17,8,2,10,21,15,24]),
    ((0,5,15),(1,18,12),[23,5,1,0,2,8,17,11,3,12,25,18,14,4,15,24]), ((0,5,15),(1,18,13),[23,5,1,0,2,8,17,11,3,13,25,18,14,4,15,24]),
    ((0,5,15),(1,20,5),[23,5,25,20,9,2,8,17,11,3,12,22,16,4,15,24]), ((0,5,15),(1,20,6),[23,5,1,6,25,20,15,24]),
    ((0,5,15),(1,20,11),[23,5,17,11,25,20,15,24]), ((0,5,15),(1,20,12),[23,5,1,0,4,16,22,12,25,20,9,2,10,21,15,24]),
    ((0,5,15),(1,20,13),[23,5,1,0,2,9,20,25,13,3,12,22,16,4,15,24]), ((0,5,15),(1,22,5),[23,5,25,22,16,4,15,24]),
    ((0,5,15),(1,22,6),[23,5,1,6,25,22,12,3,11,17,8,2,0,4,15,24]), ((0,5,15),(1,22,8),[23,5,1,6,18,14,4,16,22,25,8,2,10,21,15,24]),
    ((0,5,15),(1,22,9),[23,5,1,0,2,8,17,11,3,12,22,25,9,20,15,24]), ((0,5,16),(0,6,9),[23,5,1,6,25,26,9,2,8,17,11,3,0,4,16,24]),
    ((0,5,16),(0,6,11),[23,5,1,0,2,8,17,11,26,25,6,18,14,4,16,24]), ((0,5,16),(0,6,12),[23,5,1,6,25,26,12,3,0,2,10,21,15,4,16,24]),
    ((0,5,16),(0,6,13),[23,5,1,0,4,14,18,6,25,26,13,3,12,22,16,24]), ((0,5,16),(0,6,15),[23,5,1,0,2,10,21,15,26,25,6,18,14,4,16,24]),
    ((0,5,16),(0,6,16),[23,5,1,6,25,26,16,24]), ((0,5,16),(0,8,16),[23,5,17,8,25,26,16,24]),
    ((0,5,16),(0,9,11),[23,5,1,0,2,8,17,11,26,25,9,20,15,4,16,24]), ((0,5,16),(0,9,12),[23,5,1,0,2,10,21,15,20,9,25,26,12,22,16,24]),
    ((0,5,16),(0,9,13),[23,5,1,0,3,13,26,25,9,2,10,21,15,4,16,24]), ((0,5,16),(0,9,14),[23,5,1,0,2,10,21,15,20,9,25,26,14,4,16,24]),
    ((0,5,16),(0,9,16),[23,5,1,6,18,14,4,15,21,10,2,9,25,26,16,24]), ((0,5,16),(0,11,14),[23,5,1,6,18,14,26,25,11,17,8,2,0,4,16,24]),
    ((0,5,16),(0,11,15),[23,5,1,0,2,10,21,15,26,25,11,3,12,22,16,24]), ((0,5,16),(0,11,16),[23,5,17,11,25,26,16,24]),
    ((0,5,16),(0,12,14),[23,5,1,0,2,8,17,11,3,12,25,26,14,4,16,24]), ((0,5,16),(0,12,15),[23,5,1,0,2,8,17,11,3,12,25,26,15,4,16,24]),
    ((0,5,16),(0,13,14),[23,5,1,0,2,8,17,11,3,13,25,26,14,4,16,24]), ((0,5,16),(0,13,15),[23,5,1,0,2,8,17,11,3,13,25,26,15,4,16,24]),
    ((0,5,16),(0,13,16),[23,5,17,8,2,10,21,15,4,0,3,13,25,26,16,24]), ((0,5,16),(1,17,14),[23,5,17,25,14,4,16,24]),
    ((0,5,16),(1,17,15),[23,5,17,25,15,4,16,24]), ((0,5,16),(1,17,16),[23,5,1,6,18,14,4,15,21,10,2,8,17,25,16,24]),
    ((0,5,16),(1,18,8),[23,5,1,0,4,14,18,25,8,17,11,3,12,22,16,24]), ((0,5,16),(1,18,9),[23,5,1,0,2,10,21,15,20,9,25,18,14,4,16,24]),
    ((0,5,16),(1,18,11),[23,5,1,6,18,25,11,17,8,2,0,3,12,22,16,24]), ((0,5,16),(1,18,12),[23,5,1,0,2,8,17,11,3,12,25,18,14,4,16,24]),
    ((0,5,16),(1,18,13),[23,5,1,0,2,8,17,11,3,13,25,18,14,4,16,24]), ((0,5,16),(1,20,5),[23,5,25,20,15,4,16,24]),
    ((0,5,16),(1,20,6),[23,5,1,0,2,10,21,15,20,25,6,18,14,4,16,24]), ((0,5,16),(1,20,11),[23,5,1,0,2,10,21,15,20,25,11,3,12,22,16,24]),
    ((0,5,16),(1,20,12),[23,5,1,0,2,8,17,11,3,12,25,20,15,4,16,24]), ((0,5,16),(1,20,13),[23,5,1,0,2,8,17,11,3,13,25,20,15,4,16,24]),
    ((0,5,16),(1,22,5),[23,5,25,22,12,3,11,17,8,2,10,21,15,4,16,24]), ((0,5,16),(1,22,6),[23,5,1,6,25,22,16,24]),
    ((0,5,16),(1,22,8),[23,5,17,8,25,22,16,24]), ((0,5,16),(1,22,9),[23,5,1,0,3,12,22,25,9,2,10,21,15,4,16,24]),
    ((0,6,9),(0,6,10),[23,6,25,26,10,2,9,24]), ((0,6,9),(0,6,11),[23,6,25,26,11,17,5,1,0,2,10,21,15,20,9,24]),
    ((0,6,9),(0,6,12),[23,6,25,26,12,3,0,1,7,19,14,4,15,20,9,24]), ((0,6,9),(0,6,13),[23,6,25,26,13,3,0,1,7,19,14,4,15,20,9,24]),
    ((0,6,9),(0,6,15),[23,6,25,26,15,20,9,24]), ((0,6,9),(0,6,16),[23,6,25,26,16,4,14,19,7,1,5,17,8,2,9,24]),
    ((0,6,9),(0,7,10),[23,6,1,0,2,10,26,25,7,19,14,4,15,20,9,24]), ((0,6,9),(0,7,11),[23,6,1,0,3,11,26,25,7,19,14,4,15,20,9,24]),
    ((0,6,9),(0,7,12),[23,6,1,0,3,12,26,25,7,19,14,4,15,20,9,24]), ((0,6,9),(0,7,13),[23,6,1,0,3,13,26,25,7,19,14,4,15,20,9,24]),
    ((0,6,9),(0,7,15),[23,6,1,0,4,14,19,7,25,26,15,21,10,2,9,24]), ((0,6,9),(0,7,16),[23,6,1,7,25,26,16,4,0,2,10,21,15,20,9,24]),
    ((0,6,9),(0,11,14),[23,6,1,0,2,8,17,11,25,26,14,4,15,20,9,24]), ((0,6,9),(0,11,16),[23,6,1,0,2,8,17,11,25,26,16,4,15,20,9,24]),
    ((0,6,9),(0,12,14),[23,6,1,0,3,12,25,26,14,4,15,21,10,2,9,24]), ((0,6,9),(0,13,14),[23,6,1,0,3,13,25,26,14,4,15,21,10,2,9,24]),
    ((0,6,9),(0,13,16),[23,6,1,0,3,13,25,26,16,4,15,21,10,2,9,24]), ((0,6,9),(1,17,14),[23,6,1,0,3,11,17,25,14,4,15,21,10,2,9,24]),
    ((0,6,9),(1,17,16),[23,6,1,0,3,11,17,25,16,4,15,21,10,2,9,24]), ((0,6,9),(1,18,8),[23,6,18,25,8,2,9,24]),
    ((0,6,9),(1,18,9),[23,6,1,5,17,8,2,10,21,15,4,14,18,25,9,24]), ((0,6,9),(1,18,10),[23,6,18,25,10,2,9,24]),
    ((0,6,9),(1,18,11),[23,6,1,0,2,8,17,11,25,18,14,4,15,20,9,24]), ((0,6,9),(1,18,12),[23,6,1,0,3,12,25,18,14,4,15,21,10,2,9,24]),
    ((0,6,9),(1,18,13),[23,6,1,0,3,13,25,18,14,4,15,21,10,2,9,24]), ((0,6,9),(1,19,8),[23,6,1,0,3,11,17,8,25,19,14,4,15,20,9,24]),
    ((0,6,9),(1,19,9),[23,6,1,7,19,25,9,24]), ((0,6,9),(1,19,10),[23,6,1,0,3,12,22,16,4,14,19,25,10,2,9,24]),
    ((0,6,9),(1,19,11),[23,6,1,0,2,8,17,11,25,19,14,4,15,20,9,24]), ((0,6,9),(1,19,12),[23,6,1,0,3,12,25,19,14,4,15,21,10,2,9,24]),
    ((0,6,9),(1,19,13),[23,6,1,0,3,13,25,19,14,4,15,21,10,2,9,24]), ((0,6,9),(1,22,5),[23,6,1,0,2,8,17,5,25,22,16,4,15,20,9,24]),
    ((0,6,9),(1,22,6),[23,6,25,22,16,4,14,19,7,1,5,17,8,2,9,24]), ((0,6,9),(1,22,7),[23,6,1,0,3,12,22,25,7,19,14,4,15,20,9,24]),
    ((0,6,11),(0,6,12),[23,6,25,26,12,3,11,24]), ((0,6,11),(0,6,13),[23,6,25,26,13,3,11,24]),
    ((0,6,11),(0,6,15),[23,6,25,26,15,21,10,2,0,4,16,22,12,3,11,24]), ((0,6,11),(0,6,16),[23,6,25,26,16,4,14,19,7,1,0,2,8,17,11,24])
  ]
  have hall : cs.all (fun t => checkCyc t.1 t.2.1 (disjEdge t.1 t.2.1) t.2.2) = true := by rfl
  have hkeys_eq : cs.map (fun t => (t.1, t.2.1)) = [((0,5,15),(0,9,16)), ((0,5,15),(0,11,14)), ((0,5,15),(0,11,15)), ((0,5,15),(0,11,16)), ((0,5,15),(0,12,14)), ((0,5,15),(0,13,14)), ((0,5,15),(0,13,15)), ((0,5,15),(0,13,16)), ((0,5,15),(1,17,14)), ((0,5,15),(1,17,15)), ((0,5,15),(1,17,16)), ((0,5,15),(1,18,8)), ((0,5,15),(1,18,9)), ((0,5,15),(1,18,11)), ((0,5,15),(1,18,12)), ((0,5,15),(1,18,13)), ((0,5,15),(1,20,5)), ((0,5,15),(1,20,6)), ((0,5,15),(1,20,11)), ((0,5,15),(1,20,12)), ((0,5,15),(1,20,13)), ((0,5,15),(1,22,5)), ((0,5,15),(1,22,6)), ((0,5,15),(1,22,8)), ((0,5,15),(1,22,9)), ((0,5,16),(0,6,9)), ((0,5,16),(0,6,11)), ((0,5,16),(0,6,12)), ((0,5,16),(0,6,13)), ((0,5,16),(0,6,15)), ((0,5,16),(0,6,16)), ((0,5,16),(0,8,16)), ((0,5,16),(0,9,11)), ((0,5,16),(0,9,12)), ((0,5,16),(0,9,13)), ((0,5,16),(0,9,14)), ((0,5,16),(0,9,16)), ((0,5,16),(0,11,14)), ((0,5,16),(0,11,15)), ((0,5,16),(0,11,16)), ((0,5,16),(0,12,14)), ((0,5,16),(0,12,15)), ((0,5,16),(0,13,14)), ((0,5,16),(0,13,15)), ((0,5,16),(0,13,16)), ((0,5,16),(1,17,14)), ((0,5,16),(1,17,15)), ((0,5,16),(1,17,16)), ((0,5,16),(1,18,8)), ((0,5,16),(1,18,9)), ((0,5,16),(1,18,11)), ((0,5,16),(1,18,12)), ((0,5,16),(1,18,13)), ((0,5,16),(1,20,5)), ((0,5,16),(1,20,6)), ((0,5,16),(1,20,11)), ((0,5,16),(1,20,12)), ((0,5,16),(1,20,13)), ((0,5,16),(1,22,5)), ((0,5,16),(1,22,6)), ((0,5,16),(1,22,8)), ((0,5,16),(1,22,9)), ((0,6,9),(0,6,10)), ((0,6,9),(0,6,11)), ((0,6,9),(0,6,12)), ((0,6,9),(0,6,13)), ((0,6,9),(0,6,15)), ((0,6,9),(0,6,16)), ((0,6,9),(0,7,10)), ((0,6,9),(0,7,11)), ((0,6,9),(0,7,12)), ((0,6,9),(0,7,13)), ((0,6,9),(0,7,15)), ((0,6,9),(0,7,16)), ((0,6,9),(0,11,14)), ((0,6,9),(0,11,16)), ((0,6,9),(0,12,14)), ((0,6,9),(0,13,14)), ((0,6,9),(0,13,16)), ((0,6,9),(1,17,14)), ((0,6,9),(1,17,16)), ((0,6,9),(1,18,8)), ((0,6,9),(1,18,9)), ((0,6,9),(1,18,10)), ((0,6,9),(1,18,11)), ((0,6,9),(1,18,12)), ((0,6,9),(1,18,13)), ((0,6,9),(1,19,8)), ((0,6,9),(1,19,9)), ((0,6,9),(1,19,10)), ((0,6,9),(1,19,11)), ((0,6,9),(1,19,12)), ((0,6,9),(1,19,13)), ((0,6,9),(1,22,5)), ((0,6,9),(1,22,6)), ((0,6,9),(1,22,7)), ((0,6,11),(0,6,12)), ((0,6,11),(0,6,13)), ((0,6,11),(0,6,15)), ((0,6,11),(0,6,16))] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨a', b', cyc⟩, hmem, heq⟩ := hkey
  have haeq : a' = a := (Prod.mk.inj heq).1; have hbeq : b' = b := (Prod.mk.inj heq).2
  subst haeq; subst hbeq
  have hchk := List.all_eq_true.mp hall (a', b', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  have hinj_cyc : ∀ i j : Fin 27, i.val ∈ cyc → j.val ∈ cyc → emb i = emb j → i = j := by
    intro i j hi hj he
    have ha24 : a'.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24) := by
      have h := hchk.1.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h24
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h24 (h ▸ hi), fun h => h24 (h ▸ hj)⟩
    have hb26 : b'.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26) := by
      have h := hchk.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h26
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h26 (h ▸ hi), fun h => h26 (h ▸ hj)⟩
    exact hinj i j ha24 hb26 he
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (disjEdge a' b') ?_ cyc hchk.1.1.1.1 hchk.1.2 hchk.2 hinj_cyc
  intro x y hxy
  have hsymm : ∀ u v : Fin 27, u.val ≤ v.val → disjEdge a' b' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [disjEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with (hs | hae) | hbe
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · split_ifs at hae ha with h0
      · obtain ⟨ha1, ha2, h1, h2, h3⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨ha1, ha2, h1, h2⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
    · split_ifs at hbe hb with h0
      · obtain ⟨hb1, hb2, h1, h2, h3⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨hb1, hb2, h1, h2⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : disjEdge a' b' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [disjEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_disj_chunk_300
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 27 → V)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (a b : ℕ × ℕ × ℕ)
    (hinj : ∀ i j : Fin 27, (a.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24)) →
      (b.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26)) → emb i = emb j → i = j)
    (ha : if a.1 == 0 then
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨23, by omega⟩) (emb ⟨24, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨24, by omega⟩))
          else
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨23, by omega⟩)))
    (hb : if b.1 == 0 then
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨25, by omega⟩) (emb ⟨26, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨26, by omega⟩))
          else
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨25, by omega⟩)))
    (hkey : ([((0,6,11),(0,7,11)), ((0,6,11),(0,7,12)), ((0,6,11),(0,7,13)), ((0,6,11),(0,7,15)), ((0,6,11),(0,7,16)), ((0,6,11),(0,9,11)), ((0,6,11),(0,9,12)), ((0,6,11),(0,9,13)), ((0,6,11),(0,9,14)), ((0,6,11),(0,9,16)), ((0,6,11),(0,11,14)), ((0,6,11),(0,11,15)), ((0,6,11),(0,11,16)), ((0,6,11),(0,12,14)), ((0,6,11),(0,12,15)), ((0,6,11),(0,13,14)), ((0,6,11),(0,13,15)), ((0,6,11),(0,13,16)), ((0,6,11),(1,17,14)), ((0,6,11),(1,17,15)), ((0,6,11),(1,17,16)), ((0,6,11),(1,18,8)), ((0,6,11),(1,18,9)), ((0,6,11),(1,18,11)), ((0,6,11),(1,18,12)), ((0,6,11),(1,18,13)), ((0,6,11),(1,19,8)), ((0,6,11),(1,19,9)), ((0,6,11),(1,19,11)), ((0,6,11),(1,19,12)), ((0,6,11),(1,19,13)), ((0,6,11),(1,20,5)), ((0,6,11),(1,20,6)), ((0,6,11),(1,20,7)), ((0,6,11),(1,20,11)), ((0,6,11),(1,20,12)), ((0,6,11),(1,20,13)), ((0,6,11),(1,22,5)), ((0,6,11),(1,22,6)), ((0,6,11),(1,22,7)), ((0,6,11),(1,22,8)), ((0,6,11),(1,22,9)), ((0,6,12),(0,6,13)), ((0,6,12),(0,6,15)), ((0,6,12),(0,6,16)), ((0,6,12),(0,7,12)), ((0,6,12),(0,7,13)), ((0,6,12),(0,7,15)), ((0,6,12),(0,7,16)), ((0,6,12),(0,9,12)), ((0,6,12),(0,9,13)), ((0,6,12),(0,9,14)), ((0,6,12),(0,9,16)), ((0,6,12),(0,11,14)), ((0,6,12),(0,11,15)), ((0,6,12),(0,11,16)), ((0,6,12),(0,12,14)), ((0,6,12),(0,12,15)), ((0,6,12),(0,13,14)), ((0,6,12),(0,13,15)), ((0,6,12),(0,13,16)), ((0,6,12),(1,17,14)), ((0,6,12),(1,17,15)), ((0,6,12),(1,17,16)), ((0,6,12),(1,18,8)), ((0,6,12),(1,18,9)), ((0,6,12),(1,18,11)), ((0,6,12),(1,18,12)), ((0,6,12),(1,18,13)), ((0,6,12),(1,19,8)), ((0,6,12),(1,19,9)), ((0,6,12),(1,19,11)), ((0,6,12),(1,19,12)), ((0,6,12),(1,19,13)), ((0,6,12),(1,20,5)), ((0,6,12),(1,20,6)), ((0,6,12),(1,20,7)), ((0,6,12),(1,20,11)), ((0,6,12),(1,20,12)), ((0,6,12),(1,20,13)), ((0,6,12),(1,22,5)), ((0,6,12),(1,22,6)), ((0,6,12),(1,22,7)), ((0,6,12),(1,22,8)), ((0,6,12),(1,22,9)), ((0,6,13),(0,6,15)), ((0,6,13),(0,6,16)), ((0,6,13),(0,7,13)), ((0,6,13),(0,7,15)), ((0,6,13),(0,7,16)), ((0,6,13),(0,9,13)), ((0,6,13),(0,9,14)), ((0,6,13),(0,9,16)), ((0,6,13),(0,11,14)), ((0,6,13),(0,11,15)), ((0,6,13),(0,11,16)), ((0,6,13),(0,12,14)), ((0,6,13),(0,12,15)), ((0,6,13),(0,13,14)), ((0,6,13),(0,13,15))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (a, b) = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (a0 b0 : ℕ × ℕ × ℕ) (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (a0.1 == 0 || !(cyc.contains 24)) &&
    (b0.1 == 0 || !(cyc.contains 26)) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 27 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let disjEdge (a0 b0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v ||
    (if a0.1 == 0 then (u == a0.2.1 && v == 23) || (u == 23 && v == 24) || (u == a0.2.2 && v == 24)
     else (u == a0.2.1 && v == 23) || (u == a0.2.2 && v == 23)) ||
    (if b0.1 == 0 then (u == b0.2.1 && v == 25) || (u == 25 && v == 26) || (u == b0.2.2 && v == 26)
     else (u == b0.2.1 && v == 25) || (u == b0.2.2 && v == 25))
  let cs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × List ℕ) := [
    ((0,6,11),(0,7,11),[23,6,1,7,25,26,11,24]), ((0,6,11),(0,7,12),[23,6,1,7,25,26,12,22,16,4,0,2,8,17,11,24]),
    ((0,6,11),(0,7,13),[23,6,18,14,19,7,25,26,13,3,0,1,5,17,11,24]), ((0,6,11),(0,7,15),[23,6,18,14,19,7,25,26,15,21,10,2,0,3,11,24]),
    ((0,6,11),(0,7,16),[23,6,1,0,4,14,19,7,25,26,16,22,12,3,11,24]), ((0,6,11),(0,9,11),[23,6,1,0,3,12,22,16,4,15,20,9,25,26,11,24]),
    ((0,6,11),(0,9,12),[23,6,1,0,2,10,21,15,20,9,25,26,12,3,11,24]), ((0,6,11),(0,9,13),[23,6,1,0,2,10,21,15,20,9,25,26,13,3,11,24]),
    ((0,6,11),(0,9,14),[23,6,1,0,2,9,25,26,14,4,16,22,12,3,11,24]), ((0,6,11),(0,9,16),[23,6,1,0,3,12,22,16,26,25,9,2,8,17,11,24]),
    ((0,6,11),(0,11,14),[23,6,18,14,26,25,11,24]), ((0,6,11),(0,11,15),[23,6,1,7,19,14,4,0,2,10,21,15,26,25,11,24]),
    ((0,6,11),(0,11,16),[23,6,1,5,17,8,2,0,3,12,22,16,26,25,11,24]), ((0,6,11),(0,12,14),[23,6,1,0,2,10,21,15,4,14,26,25,12,3,11,24]),
    ((0,6,11),(0,12,15),[23,6,1,0,3,12,25,26,15,21,10,2,8,17,11,24]), ((0,6,11),(0,13,14),[23,6,1,0,2,10,21,15,4,14,26,25,13,3,11,24]),
    ((0,6,11),(0,13,15),[23,6,1,0,3,13,25,26,15,21,10,2,8,17,11,24]), ((0,6,11),(0,13,16),[23,6,1,0,2,10,21,15,4,16,26,25,13,3,11,24]),
    ((0,6,11),(1,17,14),[23,6,18,14,25,17,11,24]), ((0,6,11),(1,17,15),[23,6,1,0,2,8,17,25,15,4,16,22,12,3,11,24]),
    ((0,6,11),(1,17,16),[23,6,1,5,17,25,16,4,15,21,10,2,0,3,11,24]), ((0,6,11),(1,18,8),[23,6,18,25,8,17,11,24]),
    ((0,6,11),(1,18,9),[23,6,1,0,2,9,25,18,14,4,16,22,12,3,11,24]), ((0,6,11),(1,18,11),[23,6,1,5,17,8,2,10,21,15,4,14,18,25,11,24]),
    ((0,6,11),(1,18,12),[23,6,18,25,12,3,11,24]), ((0,6,11),(1,18,13),[23,6,18,25,13,3,11,24]),
    ((0,6,11),(1,19,8),[23,6,1,0,2,8,25,19,14,4,16,22,12,3,11,24]), ((0,6,11),(1,19,9),[23,6,1,0,2,9,25,19,14,4,16,22,12,3,11,24]),
    ((0,6,11),(1,19,11),[23,6,1,7,19,25,11,24]), ((0,6,11),(1,19,12),[23,6,1,0,2,10,21,15,4,14,19,25,12,3,11,24]),
    ((0,6,11),(1,19,13),[23,6,1,0,2,10,21,15,4,14,19,25,13,3,11,24]), ((0,6,11),(1,20,5),[23,6,1,0,3,12,22,16,4,15,20,25,5,17,11,24]),
    ((0,6,11),(1,20,6),[23,6,25,20,9,2,0,4,14,19,7,1,5,17,11,24]), ((0,6,11),(1,20,7),[23,6,1,0,4,14,19,7,25,20,9,2,8,17,11,24]),
    ((0,6,11),(1,20,11),[23,6,1,7,19,14,4,0,2,10,21,15,20,25,11,24]), ((0,6,11),(1,20,12),[23,6,1,0,3,12,25,20,15,21,10,2,8,17,11,24]),
    ((0,6,11),(1,20,13),[23,6,1,0,3,13,25,20,15,21,10,2,8,17,11,24]), ((0,6,11),(1,22,5),[23,6,1,0,2,10,21,15,4,16,22,25,5,17,11,24]),
    ((0,6,11),(1,22,6),[23,6,25,22,12,3,11,24]), ((0,6,11),(1,22,7),[23,6,1,7,25,22,16,4,15,21,10,2,0,3,11,24]),
    ((0,6,11),(1,22,8),[23,6,1,0,2,10,21,15,4,16,22,25,8,17,11,24]), ((0,6,11),(1,22,9),[23,6,1,0,2,10,21,15,20,9,25,22,12,3,11,24]),
    ((0,6,12),(0,6,13),[23,6,25,26,13,3,12,24]), ((0,6,12),(0,6,15),[23,6,25,26,15,21,10,2,0,1,5,17,11,3,12,24]),
    ((0,6,12),(0,6,16),[23,6,25,26,16,22,12,24]), ((0,6,12),(0,7,12),[23,6,1,7,25,26,12,24]),
    ((0,6,12),(0,7,13),[23,6,1,0,3,13,26,25,7,19,14,4,16,22,12,24]), ((0,6,12),(0,7,15),[23,6,1,7,25,26,15,21,10,2,0,4,16,22,12,24]),
    ((0,6,12),(0,7,16),[23,6,1,7,25,26,16,4,0,2,8,17,11,3,12,24]), ((0,6,12),(0,9,12),[23,6,1,5,17,8,2,0,4,15,20,9,25,26,12,24]),
    ((0,6,12),(0,9,13),[23,6,1,0,2,10,21,15,20,9,25,26,13,3,12,24]), ((0,6,12),(0,9,14),[23,6,1,0,4,14,26,25,9,2,8,17,11,3,12,24]),
    ((0,6,12),(0,9,16),[23,6,1,0,2,10,21,15,20,9,25,26,16,22,12,24]), ((0,6,12),(0,11,14),[23,6,1,0,2,8,17,11,25,26,14,4,16,22,12,24]),
    ((0,6,12),(0,11,15),[23,6,1,0,2,8,17,11,25,26,15,4,16,22,12,24]), ((0,6,12),(0,11,16),[23,6,1,0,2,10,21,15,4,16,26,25,11,3,12,24]),
    ((0,6,12),(0,12,14),[23,6,18,14,26,25,12,24]), ((0,6,12),(0,12,15),[23,6,1,0,3,11,17,8,2,10,21,15,26,25,12,24]),
    ((0,6,12),(0,13,14),[23,6,1,0,2,10,21,15,4,14,26,25,13,3,12,24]), ((0,6,12),(0,13,15),[23,6,1,5,17,8,2,0,4,15,26,25,13,3,12,24]),
    ((0,6,12),(0,13,16),[23,6,1,0,2,8,17,11,3,13,25,26,16,22,12,24]), ((0,6,12),(1,17,14),[23,6,1,0,2,10,21,15,4,14,25,17,11,3,12,24]),
    ((0,6,12),(1,17,15),[23,6,1,5,17,25,15,21,10,2,0,4,16,22,12,24]), ((0,6,12),(1,17,16),[23,6,1,0,2,10,21,15,4,16,25,17,11,3,12,24]),
    ((0,6,12),(1,18,8),[23,6,1,0,3,11,17,8,25,18,14,4,16,22,12,24]), ((0,6,12),(1,18,9),[23,6,1,0,4,14,18,25,9,2,8,17,11,3,12,24]),
    ((0,6,12),(1,18,11),[23,6,18,25,11,3,12,24]), ((0,6,12),(1,18,12),[23,6,1,5,17,8,2,10,21,15,4,14,18,25,12,24]),
    ((0,6,12),(1,18,13),[23,6,18,25,13,3,12,24]), ((0,6,12),(1,19,8),[23,6,1,0,3,11,17,8,25,19,14,4,16,22,12,24]),
    ((0,6,12),(1,19,9),[23,6,1,0,4,14,19,25,9,2,8,17,11,3,12,24]), ((0,6,12),(1,19,11),[23,6,1,0,2,8,17,11,25,19,14,4,16,22,12,24]),
    ((0,6,12),(1,19,12),[23,6,1,7,19,25,12,24]), ((0,6,12),(1,19,13),[23,6,1,0,2,10,21,15,4,14,19,25,13,3,12,24]),
    ((0,6,12),(1,20,5),[23,6,1,0,2,8,17,5,25,20,15,4,16,22,12,24]), ((0,6,12),(1,20,6),[23,6,25,20,9,2,0,1,7,19,14,4,16,22,12,24]),
    ((0,6,12),(1,20,7),[23,6,1,0,2,9,20,25,7,19,14,4,16,22,12,24]), ((0,6,12),(1,20,11),[23,6,1,0,2,8,17,11,25,20,15,4,16,22,12,24]),
    ((0,6,12),(1,20,12),[23,6,1,0,3,11,17,8,2,10,21,15,20,25,12,24]), ((0,6,12),(1,20,13),[23,6,1,0,4,15,21,10,2,9,20,25,13,3,12,24]),
    ((0,6,12),(1,22,5),[23,6,1,5,25,22,12,24]), ((0,6,12),(1,22,6),[23,6,25,22,16,4,14,19,7,1,5,17,11,3,12,24]),
    ((0,6,12),(1,22,7),[23,6,1,7,25,22,12,24]), ((0,6,12),(1,22,8),[23,6,1,7,19,14,4,0,3,11,17,8,25,22,12,24]),
    ((0,6,12),(1,22,9),[23,6,1,0,4,16,22,25,9,2,8,17,11,3,12,24]), ((0,6,13),(0,6,15),[23,6,25,26,15,21,10,2,0,1,5,17,11,3,13,24]),
    ((0,6,13),(0,6,16),[23,6,25,26,16,4,14,19,7,1,5,17,11,3,13,24]), ((0,6,13),(0,7,13),[23,6,1,7,25,26,13,24]),
    ((0,6,13),(0,7,15),[23,6,1,7,25,26,15,21,10,2,8,17,11,3,13,24]), ((0,6,13),(0,7,16),[23,6,1,0,4,14,19,7,25,26,16,22,12,3,13,24]),
    ((0,6,13),(0,9,13),[23,6,1,0,3,12,22,16,4,15,20,9,25,26,13,24]), ((0,6,13),(0,9,14),[23,6,1,0,2,9,25,26,14,4,16,22,12,3,13,24]),
    ((0,6,13),(0,9,16),[23,6,1,0,4,16,26,25,9,2,8,17,11,3,13,24]), ((0,6,13),(0,11,14),[23,6,1,0,2,10,21,15,4,14,26,25,11,3,13,24]),
    ((0,6,13),(0,11,15),[23,6,1,5,17,8,2,0,4,15,26,25,11,3,13,24]), ((0,6,13),(0,11,16),[23,6,1,0,2,8,17,11,25,26,16,22,12,3,13,24]),
    ((0,6,13),(0,12,14),[23,6,1,0,2,10,21,15,4,14,26,25,12,3,13,24]), ((0,6,13),(0,12,15),[23,6,1,5,17,8,2,0,4,15,26,25,12,3,13,24]),
    ((0,6,13),(0,13,14),[23,6,18,14,26,25,13,24]), ((0,6,13),(0,13,15),[23,6,1,0,3,11,17,8,2,10,21,15,26,25,13,24])
  ]
  have hall : cs.all (fun t => checkCyc t.1 t.2.1 (disjEdge t.1 t.2.1) t.2.2) = true := by rfl
  have hkeys_eq : cs.map (fun t => (t.1, t.2.1)) = [((0,6,11),(0,7,11)), ((0,6,11),(0,7,12)), ((0,6,11),(0,7,13)), ((0,6,11),(0,7,15)), ((0,6,11),(0,7,16)), ((0,6,11),(0,9,11)), ((0,6,11),(0,9,12)), ((0,6,11),(0,9,13)), ((0,6,11),(0,9,14)), ((0,6,11),(0,9,16)), ((0,6,11),(0,11,14)), ((0,6,11),(0,11,15)), ((0,6,11),(0,11,16)), ((0,6,11),(0,12,14)), ((0,6,11),(0,12,15)), ((0,6,11),(0,13,14)), ((0,6,11),(0,13,15)), ((0,6,11),(0,13,16)), ((0,6,11),(1,17,14)), ((0,6,11),(1,17,15)), ((0,6,11),(1,17,16)), ((0,6,11),(1,18,8)), ((0,6,11),(1,18,9)), ((0,6,11),(1,18,11)), ((0,6,11),(1,18,12)), ((0,6,11),(1,18,13)), ((0,6,11),(1,19,8)), ((0,6,11),(1,19,9)), ((0,6,11),(1,19,11)), ((0,6,11),(1,19,12)), ((0,6,11),(1,19,13)), ((0,6,11),(1,20,5)), ((0,6,11),(1,20,6)), ((0,6,11),(1,20,7)), ((0,6,11),(1,20,11)), ((0,6,11),(1,20,12)), ((0,6,11),(1,20,13)), ((0,6,11),(1,22,5)), ((0,6,11),(1,22,6)), ((0,6,11),(1,22,7)), ((0,6,11),(1,22,8)), ((0,6,11),(1,22,9)), ((0,6,12),(0,6,13)), ((0,6,12),(0,6,15)), ((0,6,12),(0,6,16)), ((0,6,12),(0,7,12)), ((0,6,12),(0,7,13)), ((0,6,12),(0,7,15)), ((0,6,12),(0,7,16)), ((0,6,12),(0,9,12)), ((0,6,12),(0,9,13)), ((0,6,12),(0,9,14)), ((0,6,12),(0,9,16)), ((0,6,12),(0,11,14)), ((0,6,12),(0,11,15)), ((0,6,12),(0,11,16)), ((0,6,12),(0,12,14)), ((0,6,12),(0,12,15)), ((0,6,12),(0,13,14)), ((0,6,12),(0,13,15)), ((0,6,12),(0,13,16)), ((0,6,12),(1,17,14)), ((0,6,12),(1,17,15)), ((0,6,12),(1,17,16)), ((0,6,12),(1,18,8)), ((0,6,12),(1,18,9)), ((0,6,12),(1,18,11)), ((0,6,12),(1,18,12)), ((0,6,12),(1,18,13)), ((0,6,12),(1,19,8)), ((0,6,12),(1,19,9)), ((0,6,12),(1,19,11)), ((0,6,12),(1,19,12)), ((0,6,12),(1,19,13)), ((0,6,12),(1,20,5)), ((0,6,12),(1,20,6)), ((0,6,12),(1,20,7)), ((0,6,12),(1,20,11)), ((0,6,12),(1,20,12)), ((0,6,12),(1,20,13)), ((0,6,12),(1,22,5)), ((0,6,12),(1,22,6)), ((0,6,12),(1,22,7)), ((0,6,12),(1,22,8)), ((0,6,12),(1,22,9)), ((0,6,13),(0,6,15)), ((0,6,13),(0,6,16)), ((0,6,13),(0,7,13)), ((0,6,13),(0,7,15)), ((0,6,13),(0,7,16)), ((0,6,13),(0,9,13)), ((0,6,13),(0,9,14)), ((0,6,13),(0,9,16)), ((0,6,13),(0,11,14)), ((0,6,13),(0,11,15)), ((0,6,13),(0,11,16)), ((0,6,13),(0,12,14)), ((0,6,13),(0,12,15)), ((0,6,13),(0,13,14)), ((0,6,13),(0,13,15))] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨a', b', cyc⟩, hmem, heq⟩ := hkey
  have haeq : a' = a := (Prod.mk.inj heq).1; have hbeq : b' = b := (Prod.mk.inj heq).2
  subst haeq; subst hbeq
  have hchk := List.all_eq_true.mp hall (a', b', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  have hinj_cyc : ∀ i j : Fin 27, i.val ∈ cyc → j.val ∈ cyc → emb i = emb j → i = j := by
    intro i j hi hj he
    have ha24 : a'.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24) := by
      have h := hchk.1.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h24
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h24 (h ▸ hi), fun h => h24 (h ▸ hj)⟩
    have hb26 : b'.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26) := by
      have h := hchk.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h26
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h26 (h ▸ hi), fun h => h26 (h ▸ hj)⟩
    exact hinj i j ha24 hb26 he
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (disjEdge a' b') ?_ cyc hchk.1.1.1.1 hchk.1.2 hchk.2 hinj_cyc
  intro x y hxy
  have hsymm : ∀ u v : Fin 27, u.val ≤ v.val → disjEdge a' b' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [disjEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with (hs | hae) | hbe
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · split_ifs at hae ha with h0
      · obtain ⟨ha1, ha2, h1, h2, h3⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨ha1, ha2, h1, h2⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
    · split_ifs at hbe hb with h0
      · obtain ⟨hb1, hb2, h1, h2, h3⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨hb1, hb2, h1, h2⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : disjEdge a' b' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [disjEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_disj_chunk_400
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 27 → V)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (a b : ℕ × ℕ × ℕ)
    (hinj : ∀ i j : Fin 27, (a.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24)) →
      (b.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26)) → emb i = emb j → i = j)
    (ha : if a.1 == 0 then
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨23, by omega⟩) (emb ⟨24, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨24, by omega⟩))
          else
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨23, by omega⟩)))
    (hb : if b.1 == 0 then
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨25, by omega⟩) (emb ⟨26, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨26, by omega⟩))
          else
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨25, by omega⟩)))
    (hkey : ([((0,6,13),(0,13,16)), ((0,6,13),(1,17,14)), ((0,6,13),(1,17,15)), ((0,6,13),(1,17,16)), ((0,6,13),(1,18,8)), ((0,6,13),(1,18,9)), ((0,6,13),(1,18,11)), ((0,6,13),(1,18,12)), ((0,6,13),(1,18,13)), ((0,6,13),(1,19,8)), ((0,6,13),(1,19,9)), ((0,6,13),(1,19,11)), ((0,6,13),(1,19,12)), ((0,6,13),(1,19,13)), ((0,6,13),(1,20,5)), ((0,6,13),(1,20,6)), ((0,6,13),(1,20,7)), ((0,6,13),(1,20,11)), ((0,6,13),(1,20,12)), ((0,6,13),(1,20,13)), ((0,6,13),(1,22,5)), ((0,6,13),(1,22,6)), ((0,6,13),(1,22,7)), ((0,6,13),(1,22,8)), ((0,6,13),(1,22,9)), ((0,6,15),(0,6,16)), ((0,6,15),(0,7,15)), ((0,6,15),(0,7,16)), ((0,6,15),(0,9,14)), ((0,6,15),(0,9,16)), ((0,6,15),(0,11,14)), ((0,6,15),(0,11,15)), ((0,6,15),(0,11,16)), ((0,6,15),(0,12,14)), ((0,6,15),(0,12,15)), ((0,6,15),(0,13,14)), ((0,6,15),(0,13,15)), ((0,6,15),(0,13,16)), ((0,6,15),(1,17,14)), ((0,6,15),(1,17,15)), ((0,6,15),(1,17,16)), ((0,6,15),(1,18,8)), ((0,6,15),(1,18,9)), ((0,6,15),(1,18,11)), ((0,6,15),(1,18,12)), ((0,6,15),(1,18,13)), ((0,6,15),(1,19,8)), ((0,6,15),(1,19,9)), ((0,6,15),(1,19,11)), ((0,6,15),(1,19,12)), ((0,6,15),(1,19,13)), ((0,6,15),(1,20,5)), ((0,6,15),(1,20,6)), ((0,6,15),(1,20,7)), ((0,6,15),(1,20,11)), ((0,6,15),(1,20,12)), ((0,6,15),(1,20,13)), ((0,6,15),(1,22,5)), ((0,6,15),(1,22,6)), ((0,6,15),(1,22,7)), ((0,6,15),(1,22,8)), ((0,6,15),(1,22,9)), ((0,6,16),(0,7,16)), ((0,6,16),(0,9,16)), ((0,6,16),(0,11,14)), ((0,6,16),(0,11,15)), ((0,6,16),(0,11,16)), ((0,6,16),(0,12,14)), ((0,6,16),(0,12,15)), ((0,6,16),(0,13,14)), ((0,6,16),(0,13,15)), ((0,6,16),(0,13,16)), ((0,6,16),(1,17,14)), ((0,6,16),(1,17,15)), ((0,6,16),(1,17,16)), ((0,6,16),(1,18,8)), ((0,6,16),(1,18,9)), ((0,6,16),(1,18,11)), ((0,6,16),(1,18,12)), ((0,6,16),(1,18,13)), ((0,6,16),(1,19,8)), ((0,6,16),(1,19,9)), ((0,6,16),(1,19,11)), ((0,6,16),(1,19,12)), ((0,6,16),(1,19,13)), ((0,6,16),(1,20,5)), ((0,6,16),(1,20,6)), ((0,6,16),(1,20,7)), ((0,6,16),(1,20,11)), ((0,6,16),(1,20,12)), ((0,6,16),(1,20,13)), ((0,6,16),(1,22,5)), ((0,6,16),(1,22,6)), ((0,6,16),(1,22,7)), ((0,6,16),(1,22,8)), ((0,6,16),(1,22,9)), ((0,11,14),(0,11,15)), ((0,11,14),(0,11,16)), ((0,11,14),(0,12,14)), ((0,11,14),(0,12,15))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (a, b) = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (a0 b0 : ℕ × ℕ × ℕ) (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (a0.1 == 0 || !(cyc.contains 24)) &&
    (b0.1 == 0 || !(cyc.contains 26)) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 27 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let disjEdge (a0 b0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v ||
    (if a0.1 == 0 then (u == a0.2.1 && v == 23) || (u == 23 && v == 24) || (u == a0.2.2 && v == 24)
     else (u == a0.2.1 && v == 23) || (u == a0.2.2 && v == 23)) ||
    (if b0.1 == 0 then (u == b0.2.1 && v == 25) || (u == 25 && v == 26) || (u == b0.2.2 && v == 26)
     else (u == b0.2.1 && v == 25) || (u == b0.2.2 && v == 25))
  let cs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × List ℕ) := [
    ((0,6,13),(0,13,16),[23,6,1,0,2,8,17,11,3,12,22,16,26,25,13,24]), ((0,6,13),(1,17,14),[23,6,1,0,2,8,17,25,14,4,16,22,12,3,13,24]),
    ((0,6,13),(1,17,15),[23,6,1,0,2,8,17,25,15,4,16,22,12,3,13,24]), ((0,6,13),(1,17,16),[23,6,1,0,2,10,21,15,4,16,25,17,11,3,13,24]),
    ((0,6,13),(1,18,8),[23,6,1,0,2,8,25,18,14,4,16,22,12,3,13,24]), ((0,6,13),(1,18,9),[23,6,1,0,2,9,25,18,14,4,16,22,12,3,13,24]),
    ((0,6,13),(1,18,11),[23,6,18,25,11,3,13,24]), ((0,6,13),(1,18,12),[23,6,18,25,12,3,13,24]),
    ((0,6,13),(1,18,13),[23,6,1,5,17,8,2,10,21,15,4,14,18,25,13,24]), ((0,6,13),(1,19,8),[23,6,1,0,2,8,25,19,14,4,16,22,12,3,13,24]),
    ((0,6,13),(1,19,9),[23,6,1,0,2,9,25,19,14,4,16,22,12,3,13,24]), ((0,6,13),(1,19,11),[23,6,1,0,2,10,21,15,4,14,19,25,11,3,13,24]),
    ((0,6,13),(1,19,12),[23,6,1,0,2,10,21,15,4,14,19,25,12,3,13,24]), ((0,6,13),(1,19,13),[23,6,1,7,19,25,13,24]),
    ((0,6,13),(1,20,5),[23,6,1,0,2,10,21,15,20,25,5,17,11,3,13,24]), ((0,6,13),(1,20,6),[23,6,25,20,9,2,10,21,15,4,16,22,12,3,13,24]),
    ((0,6,13),(1,20,7),[23,6,1,7,25,20,9,2,0,4,16,22,12,3,13,24]), ((0,6,13),(1,20,11),[23,6,1,0,4,15,21,10,2,9,20,25,11,3,13,24]),
    ((0,6,13),(1,20,12),[23,6,1,0,4,15,21,10,2,9,20,25,12,3,13,24]), ((0,6,13),(1,20,13),[23,6,1,0,3,11,17,8,2,10,21,15,20,25,13,24]),
    ((0,6,13),(1,22,5),[23,6,1,5,25,22,16,4,0,2,8,17,11,3,13,24]), ((0,6,13),(1,22,6),[23,6,25,22,12,3,13,24]),
    ((0,6,13),(1,22,7),[23,6,1,7,25,22,16,4,0,2,8,17,11,3,13,24]), ((0,6,13),(1,22,8),[23,6,1,0,4,15,21,10,2,8,25,22,12,3,13,24]),
    ((0,6,13),(1,22,9),[23,6,1,0,2,10,21,15,20,9,25,22,12,3,13,24]), ((0,6,15),(0,6,16),[23,6,25,26,16,4,15,24]),
    ((0,6,15),(0,7,15),[23,6,1,7,25,26,15,24]), ((0,6,15),(0,7,16),[23,6,1,0,3,12,22,16,26,25,7,19,14,4,15,24]),
    ((0,6,15),(0,9,14),[23,6,1,0,3,11,17,8,2,9,25,26,14,4,15,24]), ((0,6,15),(0,9,16),[23,6,1,0,3,11,17,8,2,9,25,26,16,4,15,24]),
    ((0,6,15),(0,11,14),[23,6,1,0,4,14,26,25,11,17,8,2,10,21,15,24]), ((0,6,15),(0,11,15),[23,6,1,7,19,14,4,0,2,8,17,11,25,26,15,24]),
    ((0,6,15),(0,11,16),[23,6,1,0,4,16,26,25,11,17,8,2,10,21,15,24]), ((0,6,15),(0,12,14),[23,6,1,0,2,8,17,11,3,12,25,26,14,4,15,24]),
    ((0,6,15),(0,12,15),[23,6,1,5,17,8,2,0,4,16,22,12,25,26,15,24]), ((0,6,15),(0,13,14),[23,6,1,0,2,8,17,11,3,13,25,26,14,4,15,24]),
    ((0,6,15),(0,13,15),[23,6,1,7,19,14,4,16,22,12,3,13,25,26,15,24]), ((0,6,15),(0,13,16),[23,6,1,0,2,8,17,11,3,13,25,26,16,4,15,24]),
    ((0,6,15),(1,17,14),[23,6,1,7,19,14,25,17,11,3,0,2,10,21,15,24]), ((0,6,15),(1,17,15),[23,6,1,5,17,25,15,24]),
    ((0,6,15),(1,17,16),[23,6,1,0,3,12,22,16,25,17,8,2,10,21,15,24]), ((0,6,15),(1,18,8),[23,6,1,5,17,8,25,18,14,4,0,2,10,21,15,24]),
    ((0,6,15),(1,18,9),[23,6,18,25,9,20,15,24]), ((0,6,15),(1,18,11),[23,6,1,0,4,14,18,25,11,17,8,2,10,21,15,24]),
    ((0,6,15),(1,18,12),[23,6,1,0,2,8,17,11,3,12,25,18,14,4,15,24]), ((0,6,15),(1,18,13),[23,6,1,0,2,8,17,11,3,13,25,18,14,4,15,24]),
    ((0,6,15),(1,19,8),[23,6,1,5,17,8,25,19,14,4,0,2,10,21,15,24]), ((0,6,15),(1,19,9),[23,6,1,0,3,11,17,8,2,9,25,19,14,4,15,24]),
    ((0,6,15),(1,19,11),[23,6,1,0,4,14,19,25,11,17,8,2,10,21,15,24]), ((0,6,15),(1,19,12),[23,6,1,0,2,8,17,11,3,12,25,19,14,4,15,24]),
    ((0,6,15),(1,19,13),[23,6,1,0,2,8,17,11,3,13,25,19,14,4,15,24]), ((0,6,15),(1,20,5),[23,6,1,5,25,20,15,24]),
    ((0,6,15),(1,20,6),[23,6,25,20,9,2,8,17,11,3,12,22,16,4,15,24]), ((0,6,15),(1,20,7),[23,6,1,7,25,20,15,24]),
    ((0,6,15),(1,20,11),[23,6,1,0,2,9,20,25,11,3,12,22,16,4,15,24]), ((0,6,15),(1,20,12),[23,6,1,0,4,16,22,12,25,20,9,2,10,21,15,24]),
    ((0,6,15),(1,20,13),[23,6,1,0,2,9,20,25,13,3,12,22,16,4,15,24]), ((0,6,15),(1,22,5),[23,6,1,0,3,12,22,25,5,17,8,2,10,21,15,24]),
    ((0,6,15),(1,22,6),[23,6,25,22,16,4,15,24]), ((0,6,15),(1,22,7),[23,6,1,5,17,11,3,12,22,25,7,19,14,4,15,24]),
    ((0,6,15),(1,22,8),[23,6,1,5,17,8,25,22,16,4,0,2,10,21,15,24]), ((0,6,15),(1,22,9),[23,6,1,0,2,8,17,11,3,12,22,25,9,20,15,24]),
    ((0,6,16),(0,7,16),[23,6,1,7,25,26,16,24]), ((0,6,16),(0,9,16),[23,6,1,5,17,8,2,0,4,15,20,9,25,26,16,24]),
    ((0,6,16),(0,11,14),[23,6,1,5,17,8,2,0,3,11,25,26,14,4,16,24]), ((0,6,16),(0,11,15),[23,6,1,0,2,10,21,15,26,25,11,3,12,22,16,24]),
    ((0,6,16),(0,11,16),[23,6,1,0,4,15,21,10,2,8,17,11,25,26,16,24]), ((0,6,16),(0,12,14),[23,6,1,0,2,8,17,11,3,12,25,26,14,4,16,24]),
    ((0,6,16),(0,12,15),[23,6,1,0,2,8,17,11,3,12,25,26,15,4,16,24]), ((0,6,16),(0,13,14),[23,6,1,0,2,8,17,11,3,13,25,26,14,4,16,24]),
    ((0,6,16),(0,13,15),[23,6,1,0,2,8,17,11,3,13,25,26,15,4,16,24]), ((0,6,16),(0,13,16),[23,6,18,14,19,7,1,5,17,11,3,13,25,26,16,24]),
    ((0,6,16),(1,17,14),[23,6,1,7,19,14,25,17,8,2,0,3,12,22,16,24]), ((0,6,16),(1,17,15),[23,6,1,0,2,10,21,15,25,17,11,3,12,22,16,24]),
    ((0,6,16),(1,17,16),[23,6,1,5,17,25,16,24]), ((0,6,16),(1,18,8),[23,6,1,0,4,14,18,25,8,17,11,3,12,22,16,24]),
    ((0,6,16),(1,18,9),[23,6,1,0,2,10,21,15,20,9,25,18,14,4,16,24]), ((0,6,16),(1,18,11),[23,6,1,5,17,8,2,0,3,11,25,18,14,4,16,24]),
    ((0,6,16),(1,18,12),[23,6,18,25,12,22,16,24]), ((0,6,16),(1,18,13),[23,6,1,0,2,8,17,11,3,13,25,18,14,4,16,24]),
    ((0,6,16),(1,19,8),[23,6,1,0,4,14,19,25,8,17,11,3,12,22,16,24]), ((0,6,16),(1,19,9),[23,6,1,0,2,10,21,15,20,9,25,19,14,4,16,24]),
    ((0,6,16),(1,19,11),[23,6,1,5,17,8,2,0,3,11,25,19,14,4,16,24]), ((0,6,16),(1,19,12),[23,6,1,0,2,8,17,11,3,12,25,19,14,4,16,24]),
    ((0,6,16),(1,19,13),[23,6,1,0,2,8,17,11,3,13,25,19,14,4,16,24]), ((0,6,16),(1,20,5),[23,6,1,0,2,9,20,25,5,17,11,3,12,22,16,24]),
    ((0,6,16),(1,20,6),[23,6,25,20,15,4,16,24]), ((0,6,16),(1,20,7),[23,6,1,0,2,10,21,15,20,25,7,19,14,4,16,24]),
    ((0,6,16),(1,20,11),[23,6,1,0,2,10,21,15,20,25,11,3,12,22,16,24]), ((0,6,16),(1,20,12),[23,6,1,0,2,8,17,11,3,12,25,20,15,4,16,24]),
    ((0,6,16),(1,20,13),[23,6,1,0,2,8,17,11,3,13,25,20,15,4,16,24]), ((0,6,16),(1,22,5),[23,6,1,5,25,22,16,24]),
    ((0,6,16),(1,22,6),[23,6,25,22,12,3,11,17,8,2,10,21,15,4,16,24]), ((0,6,16),(1,22,7),[23,6,1,7,25,22,16,24]),
    ((0,6,16),(1,22,8),[23,6,1,0,3,12,22,25,8,2,10,21,15,4,16,24]), ((0,6,16),(1,22,9),[23,6,1,0,3,12,22,25,9,2,10,21,15,4,16,24]),
    ((0,11,14),(0,11,15),[23,11,25,26,15,4,14,24]), ((0,11,14),(0,11,16),[23,11,25,26,16,4,14,24]),
    ((0,11,14),(0,12,14),[23,11,3,12,25,26,14,24]), ((0,11,14),(0,12,15),[23,11,17,8,2,10,21,15,26,25,12,3,0,4,14,24])
  ]
  have hall : cs.all (fun t => checkCyc t.1 t.2.1 (disjEdge t.1 t.2.1) t.2.2) = true := by rfl
  have hkeys_eq : cs.map (fun t => (t.1, t.2.1)) = [((0,6,13),(0,13,16)), ((0,6,13),(1,17,14)), ((0,6,13),(1,17,15)), ((0,6,13),(1,17,16)), ((0,6,13),(1,18,8)), ((0,6,13),(1,18,9)), ((0,6,13),(1,18,11)), ((0,6,13),(1,18,12)), ((0,6,13),(1,18,13)), ((0,6,13),(1,19,8)), ((0,6,13),(1,19,9)), ((0,6,13),(1,19,11)), ((0,6,13),(1,19,12)), ((0,6,13),(1,19,13)), ((0,6,13),(1,20,5)), ((0,6,13),(1,20,6)), ((0,6,13),(1,20,7)), ((0,6,13),(1,20,11)), ((0,6,13),(1,20,12)), ((0,6,13),(1,20,13)), ((0,6,13),(1,22,5)), ((0,6,13),(1,22,6)), ((0,6,13),(1,22,7)), ((0,6,13),(1,22,8)), ((0,6,13),(1,22,9)), ((0,6,15),(0,6,16)), ((0,6,15),(0,7,15)), ((0,6,15),(0,7,16)), ((0,6,15),(0,9,14)), ((0,6,15),(0,9,16)), ((0,6,15),(0,11,14)), ((0,6,15),(0,11,15)), ((0,6,15),(0,11,16)), ((0,6,15),(0,12,14)), ((0,6,15),(0,12,15)), ((0,6,15),(0,13,14)), ((0,6,15),(0,13,15)), ((0,6,15),(0,13,16)), ((0,6,15),(1,17,14)), ((0,6,15),(1,17,15)), ((0,6,15),(1,17,16)), ((0,6,15),(1,18,8)), ((0,6,15),(1,18,9)), ((0,6,15),(1,18,11)), ((0,6,15),(1,18,12)), ((0,6,15),(1,18,13)), ((0,6,15),(1,19,8)), ((0,6,15),(1,19,9)), ((0,6,15),(1,19,11)), ((0,6,15),(1,19,12)), ((0,6,15),(1,19,13)), ((0,6,15),(1,20,5)), ((0,6,15),(1,20,6)), ((0,6,15),(1,20,7)), ((0,6,15),(1,20,11)), ((0,6,15),(1,20,12)), ((0,6,15),(1,20,13)), ((0,6,15),(1,22,5)), ((0,6,15),(1,22,6)), ((0,6,15),(1,22,7)), ((0,6,15),(1,22,8)), ((0,6,15),(1,22,9)), ((0,6,16),(0,7,16)), ((0,6,16),(0,9,16)), ((0,6,16),(0,11,14)), ((0,6,16),(0,11,15)), ((0,6,16),(0,11,16)), ((0,6,16),(0,12,14)), ((0,6,16),(0,12,15)), ((0,6,16),(0,13,14)), ((0,6,16),(0,13,15)), ((0,6,16),(0,13,16)), ((0,6,16),(1,17,14)), ((0,6,16),(1,17,15)), ((0,6,16),(1,17,16)), ((0,6,16),(1,18,8)), ((0,6,16),(1,18,9)), ((0,6,16),(1,18,11)), ((0,6,16),(1,18,12)), ((0,6,16),(1,18,13)), ((0,6,16),(1,19,8)), ((0,6,16),(1,19,9)), ((0,6,16),(1,19,11)), ((0,6,16),(1,19,12)), ((0,6,16),(1,19,13)), ((0,6,16),(1,20,5)), ((0,6,16),(1,20,6)), ((0,6,16),(1,20,7)), ((0,6,16),(1,20,11)), ((0,6,16),(1,20,12)), ((0,6,16),(1,20,13)), ((0,6,16),(1,22,5)), ((0,6,16),(1,22,6)), ((0,6,16),(1,22,7)), ((0,6,16),(1,22,8)), ((0,6,16),(1,22,9)), ((0,11,14),(0,11,15)), ((0,11,14),(0,11,16)), ((0,11,14),(0,12,14)), ((0,11,14),(0,12,15))] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨a', b', cyc⟩, hmem, heq⟩ := hkey
  have haeq : a' = a := (Prod.mk.inj heq).1; have hbeq : b' = b := (Prod.mk.inj heq).2
  subst haeq; subst hbeq
  have hchk := List.all_eq_true.mp hall (a', b', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  have hinj_cyc : ∀ i j : Fin 27, i.val ∈ cyc → j.val ∈ cyc → emb i = emb j → i = j := by
    intro i j hi hj he
    have ha24 : a'.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24) := by
      have h := hchk.1.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h24
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h24 (h ▸ hi), fun h => h24 (h ▸ hj)⟩
    have hb26 : b'.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26) := by
      have h := hchk.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h26
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h26 (h ▸ hi), fun h => h26 (h ▸ hj)⟩
    exact hinj i j ha24 hb26 he
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (disjEdge a' b') ?_ cyc hchk.1.1.1.1 hchk.1.2 hchk.2 hinj_cyc
  intro x y hxy
  have hsymm : ∀ u v : Fin 27, u.val ≤ v.val → disjEdge a' b' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [disjEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with (hs | hae) | hbe
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · split_ifs at hae ha with h0
      · obtain ⟨ha1, ha2, h1, h2, h3⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨ha1, ha2, h1, h2⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
    · split_ifs at hbe hb with h0
      · obtain ⟨hb1, hb2, h1, h2, h3⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨hb1, hb2, h1, h2⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : disjEdge a' b' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [disjEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_disj_chunk_500
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 27 → V)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (a b : ℕ × ℕ × ℕ)
    (hinj : ∀ i j : Fin 27, (a.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24)) →
      (b.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26)) → emb i = emb j → i = j)
    (ha : if a.1 == 0 then
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨23, by omega⟩) (emb ⟨24, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨24, by omega⟩))
          else
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨23, by omega⟩)))
    (hb : if b.1 == 0 then
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨25, by omega⟩) (emb ⟨26, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨26, by omega⟩))
          else
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨25, by omega⟩)))
    (hkey : ([((0,11,14),(0,13,14)), ((0,11,14),(0,13,15)), ((0,11,14),(1,17,14)), ((0,11,14),(1,17,15)), ((0,11,14),(1,17,16)), ((0,11,14),(1,18,8)), ((0,11,14),(1,18,9)), ((0,11,14),(1,18,11)), ((0,11,14),(1,18,12)), ((0,11,14),(1,18,13)), ((0,11,14),(1,20,5)), ((0,11,14),(1,20,6)), ((0,11,14),(1,20,11)), ((0,11,14),(1,20,12)), ((0,11,14),(1,20,13)), ((0,11,14),(1,22,5)), ((0,11,14),(1,22,6)), ((0,11,14),(1,22,8)), ((0,11,14),(1,22,9)), ((0,11,16),(0,12,14)), ((0,11,16),(0,13,14)), ((0,11,16),(0,13,16)), ((0,11,16),(1,17,14)), ((0,11,16),(1,18,8)), ((0,11,16),(1,18,9)), ((0,11,16),(1,18,11)), ((0,11,16),(1,18,12)), ((0,11,16),(1,18,13)), ((0,11,16),(1,22,5)), ((0,11,16),(1,22,6)), ((0,12,14),(0,12,15)), ((0,12,14),(0,13,14)), ((0,12,14),(0,13,15)), ((0,12,14),(0,13,16)), ((0,12,14),(1,17,14)), ((0,12,14),(1,17,15)), ((0,12,14),(1,17,16)), ((0,12,14),(1,18,8)), ((0,12,14),(1,18,9)), ((0,12,14),(1,18,11)), ((0,12,14),(1,18,12)), ((0,12,14),(1,18,13)), ((0,12,14),(1,20,5)), ((0,12,14),(1,20,6)), ((0,12,14),(1,20,11)), ((0,12,14),(1,20,12)), ((0,12,14),(1,20,13)), ((0,12,14),(1,22,5)), ((0,12,14),(1,22,6)), ((0,12,14),(1,22,8)), ((0,12,14),(1,22,9)), ((0,13,14),(0,13,15)), ((0,13,14),(0,13,16)), ((0,13,14),(1,17,14)), ((0,13,14),(1,17,15)), ((0,13,14),(1,17,16)), ((0,13,14),(1,18,8)), ((0,13,14),(1,18,9)), ((0,13,14),(1,18,11)), ((0,13,14),(1,18,12)), ((0,13,14),(1,18,13)), ((0,13,14),(1,20,5)), ((0,13,14),(1,20,6)), ((0,13,14),(1,20,11)), ((0,13,14),(1,20,12)), ((0,13,14),(1,20,13)), ((0,13,14),(1,22,5)), ((0,13,14),(1,22,6)), ((0,13,14),(1,22,8)), ((0,13,14),(1,22,9)), ((0,13,16),(1,17,16)), ((0,13,16),(1,18,8)), ((0,13,16),(1,18,9)), ((0,13,16),(1,18,11)), ((0,13,16),(1,18,12)), ((0,13,16),(1,18,13)), ((0,13,16),(1,22,5)), ((0,13,16),(1,22,6)), ((1,17,14),(1,18,8)), ((1,17,14),(1,18,9)), ((1,17,14),(1,18,11)), ((1,17,14),(1,18,12)), ((1,17,14),(1,18,13)), ((1,17,14),(1,20,5)), ((1,17,14),(1,20,6)), ((1,17,14),(1,20,11)), ((1,17,14),(1,20,12)), ((1,17,14),(1,20,13)), ((1,17,14),(1,22,5)), ((1,17,14),(1,22,6)), ((1,17,14),(1,22,8)), ((1,17,14),(1,22,9)), ((1,17,16),(1,18,8)), ((1,17,16),(1,18,9)), ((1,17,16),(1,18,11)), ((1,17,16),(1,18,12)), ((1,17,16),(1,18,13)), ((1,17,16),(1,22,5)), ((1,17,16),(1,22,6)), ((1,18,8),(1,18,9))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (a, b) = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (a0 b0 : ℕ × ℕ × ℕ) (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (a0.1 == 0 || !(cyc.contains 24)) &&
    (b0.1 == 0 || !(cyc.contains 26)) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 27 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let disjEdge (a0 b0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v ||
    (if a0.1 == 0 then (u == a0.2.1 && v == 23) || (u == 23 && v == 24) || (u == a0.2.2 && v == 24)
     else (u == a0.2.1 && v == 23) || (u == a0.2.2 && v == 23)) ||
    (if b0.1 == 0 then (u == b0.2.1 && v == 25) || (u == 25 && v == 26) || (u == b0.2.2 && v == 26)
     else (u == b0.2.1 && v == 25) || (u == b0.2.2 && v == 25))
  let cs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × List ℕ) := [
    ((0,11,14),(0,13,14),[23,11,3,13,25,26,14,24]), ((0,11,14),(0,13,15),[23,11,17,8,2,10,21,15,26,25,13,3,0,4,14,24]),
    ((0,11,14),(1,17,14),[23,11,3,12,22,16,4,15,21,10,2,8,17,25,14,24]), ((0,11,14),(1,17,15),[23,11,17,25,15,4,14,24]),
    ((0,11,14),(1,17,16),[23,11,17,25,16,4,14,24]), ((0,11,14),(1,18,8),[23,11,17,8,25,18,14,24]),
    ((0,11,14),(1,18,9),[23,11,17,8,2,0,1,6,18,25,9,20,15,4,14,24]), ((0,11,14),(1,18,11),[23,11,25,18,6,1,5,17,8,2,10,21,15,4,14,24]),
    ((0,11,14),(1,18,12),[23,11,3,12,25,18,14,24]), ((0,11,14),(1,18,13),[23,11,3,13,25,18,14,24]),
    ((0,11,14),(1,20,5),[23,11,17,8,2,0,4,15,20,25,5,1,6,18,14,24]), ((0,11,14),(1,20,6),[23,11,17,8,2,0,4,15,20,25,6,1,7,19,14,24]),
    ((0,11,14),(1,20,11),[23,11,25,20,15,4,14,24]), ((0,11,14),(1,20,12),[23,11,17,8,2,10,21,15,20,25,12,3,0,4,14,24]),
    ((0,11,14),(1,20,13),[23,11,17,8,2,10,21,15,20,25,13,3,0,4,14,24]), ((0,11,14),(1,22,5),[23,11,17,8,2,0,3,12,22,25,5,1,6,18,14,24]),
    ((0,11,14),(1,22,6),[23,11,17,8,2,0,3,12,22,25,6,1,7,19,14,24]), ((0,11,14),(1,22,8),[23,11,17,8,25,22,12,3,0,2,10,21,15,4,14,24]),
    ((0,11,14),(1,22,9),[23,11,17,8,2,0,3,12,22,25,9,20,15,4,14,24]), ((0,11,16),(0,12,14),[23,11,17,8,2,0,1,6,18,14,26,25,12,22,16,24]),
    ((0,11,16),(0,13,14),[23,11,17,8,2,0,4,14,26,25,13,3,12,22,16,24]), ((0,11,16),(0,13,16),[23,11,3,13,25,26,16,24]),
    ((0,11,16),(1,17,14),[23,11,17,25,14,4,16,24]), ((0,11,16),(1,18,8),[23,11,17,8,25,18,6,1,0,2,10,21,15,4,16,24]),
    ((0,11,16),(1,18,9),[23,11,17,8,2,0,1,6,18,25,9,20,15,4,16,24]), ((0,11,16),(1,18,11),[23,11,25,18,14,4,16,24]),
    ((0,11,16),(1,18,12),[23,11,17,8,2,0,1,7,19,14,18,25,12,22,16,24]), ((0,11,16),(1,18,13),[23,11,17,8,2,0,1,6,18,25,13,3,12,22,16,24]),
    ((0,11,16),(1,22,5),[23,11,17,5,25,22,16,24]), ((0,11,16),(1,22,6),[23,11,17,8,2,0,1,7,19,14,18,6,25,22,16,24]),
    ((0,12,14),(0,12,15),[23,12,25,26,15,4,14,24]), ((0,12,14),(0,13,14),[23,12,3,13,25,26,14,24]),
    ((0,12,14),(0,13,15),[23,12,3,13,25,26,15,21,10,2,0,1,6,18,14,24]), ((0,12,14),(0,13,16),[23,12,22,16,26,25,13,3,0,2,10,21,15,4,14,24]),
    ((0,12,14),(1,17,14),[23,12,3,11,17,25,14,24]), ((0,12,14),(1,17,15),[23,12,3,0,2,10,21,15,25,17,5,1,6,18,14,24]),
    ((0,12,14),(1,17,16),[23,12,22,16,25,17,11,3,0,2,10,21,15,4,14,24]), ((0,12,14),(1,18,8),[23,12,3,0,1,6,18,25,8,2,10,21,15,4,14,24]),
    ((0,12,14),(1,18,9),[23,12,3,0,1,6,18,25,9,2,10,21,15,4,14,24]), ((0,12,14),(1,18,11),[23,12,3,11,25,18,14,24]),
    ((0,12,14),(1,18,12),[23,12,25,18,6,1,5,17,8,2,10,21,15,4,14,24]), ((0,12,14),(1,18,13),[23,12,3,13,25,18,14,24]),
    ((0,12,14),(1,20,5),[23,12,3,0,1,5,25,20,9,2,10,21,15,4,14,24]), ((0,12,14),(1,20,6),[23,12,3,0,1,5,17,8,2,9,20,25,6,18,14,24]),
    ((0,12,14),(1,20,11),[23,12,3,0,2,9,20,25,11,17,5,1,6,18,14,24]), ((0,12,14),(1,20,12),[23,12,25,20,15,4,14,24]),
    ((0,12,14),(1,20,13),[23,12,3,13,25,20,9,2,8,17,5,1,0,4,14,24]), ((0,12,14),(1,22,5),[23,12,3,11,17,8,2,0,1,5,25,22,16,4,14,24]),
    ((0,12,14),(1,22,6),[23,12,22,25,6,18,14,24]), ((0,12,14),(1,22,8),[23,12,3,0,4,16,22,25,8,17,5,1,6,18,14,24]),
    ((0,12,14),(1,22,9),[23,12,3,0,1,5,17,8,2,9,25,22,16,4,14,24]), ((0,13,14),(0,13,15),[23,13,25,26,15,4,14,24]),
    ((0,13,14),(0,13,16),[23,13,25,26,16,4,14,24]), ((0,13,14),(1,17,14),[23,13,3,11,17,25,14,24]),
    ((0,13,14),(1,17,15),[23,13,3,0,2,10,21,15,25,17,5,1,6,18,14,24]), ((0,13,14),(1,17,16),[23,13,3,12,22,16,25,17,8,2,0,1,6,18,14,24]),
    ((0,13,14),(1,18,8),[23,13,3,0,1,6,18,25,8,2,10,21,15,4,14,24]), ((0,13,14),(1,18,9),[23,13,3,0,1,6,18,25,9,2,10,21,15,4,14,24]),
    ((0,13,14),(1,18,11),[23,13,3,11,25,18,14,24]), ((0,13,14),(1,18,12),[23,13,3,12,25,18,14,24]),
    ((0,13,14),(1,18,13),[23,13,25,18,6,1,5,17,8,2,10,21,15,4,14,24]), ((0,13,14),(1,20,5),[23,13,3,0,1,5,25,20,9,2,10,21,15,4,14,24]),
    ((0,13,14),(1,20,6),[23,13,3,0,1,5,17,8,2,9,20,25,6,18,14,24]), ((0,13,14),(1,20,11),[23,13,3,0,2,9,20,25,11,17,5,1,6,18,14,24]),
    ((0,13,14),(1,20,12),[23,13,3,0,2,10,21,15,20,25,12,22,16,4,14,24]), ((0,13,14),(1,20,13),[23,13,25,20,15,4,14,24]),
    ((0,13,14),(1,22,5),[23,13,3,11,17,8,2,0,1,5,25,22,16,4,14,24]), ((0,13,14),(1,22,6),[23,13,3,0,2,8,17,5,1,6,25,22,16,4,14,24]),
    ((0,13,14),(1,22,8),[23,13,3,0,4,16,22,25,8,17,5,1,6,18,14,24]), ((0,13,14),(1,22,9),[23,13,3,0,1,5,17,8,2,9,25,22,16,4,14,24]),
    ((0,13,16),(1,17,16),[23,13,3,11,17,25,16,24]), ((0,13,16),(1,18,8),[23,13,3,0,1,6,18,25,8,2,10,21,15,4,16,24]),
    ((0,13,16),(1,18,9),[23,13,3,0,1,5,17,8,2,9,25,18,14,4,16,24]), ((0,13,16),(1,18,11),[23,13,3,11,25,18,6,1,0,2,10,21,15,4,16,24]),
    ((0,13,16),(1,18,12),[23,13,3,0,2,8,17,5,1,6,18,25,12,22,16,24]), ((0,13,16),(1,18,13),[23,13,25,18,14,4,16,24]),
    ((0,13,16),(1,22,5),[23,13,3,0,4,15,21,10,2,8,17,5,25,22,16,24]), ((0,13,16),(1,22,6),[23,13,3,0,2,10,21,15,4,14,18,6,25,22,16,24]),
    ((1,17,14),(1,18,8),[17,11,3,0,1,6,18,25,8,2,10,21,15,4,14,23]), ((1,17,14),(1,18,9),[17,8,2,9,25,18,14,23]),
    ((1,17,14),(1,18,11),[17,8,2,0,1,6,18,25,11,3,12,22,16,4,14,23]), ((1,17,14),(1,18,12),[17,11,3,12,25,18,14,23]),
    ((1,17,14),(1,18,13),[17,11,3,13,25,18,14,23]), ((1,17,14),(1,20,5),[17,5,25,20,15,4,14,23]),
    ((1,17,14),(1,20,6),[17,8,2,0,3,12,22,16,4,15,20,25,6,18,14,23]), ((1,17,14),(1,20,11),[17,11,25,20,15,4,14,23]),
    ((1,17,14),(1,20,12),[17,8,2,10,21,15,20,25,12,3,0,1,6,18,14,23]), ((1,17,14),(1,20,13),[17,8,2,10,21,15,20,25,13,3,0,1,6,18,14,23]),
    ((1,17,14),(1,22,5),[17,5,25,22,16,4,14,23]), ((1,17,14),(1,22,6),[17,8,2,10,21,15,4,0,3,12,22,25,6,18,14,23]),
    ((1,17,14),(1,22,8),[17,8,25,22,16,4,14,23]), ((1,17,14),(1,22,9),[17,8,2,10,21,15,20,9,25,22,12,3,0,4,14,23]),
    ((1,17,16),(1,18,8),[17,8,25,18,14,4,16,23]), ((1,17,16),(1,18,9),[17,8,2,0,1,7,19,14,18,25,9,20,15,4,16,23]),
    ((1,17,16),(1,18,11),[17,11,25,18,14,4,16,23]), ((1,17,16),(1,18,12),[17,8,2,0,3,12,25,18,6,1,7,19,14,4,16,23]),
    ((1,17,16),(1,18,13),[17,8,2,0,1,7,19,14,18,25,13,3,12,22,16,23]), ((1,17,16),(1,22,5),[17,8,2,0,3,12,22,25,5,1,6,18,14,4,16,23]),
    ((1,17,16),(1,22,6),[17,5,1,6,25,22,16,23]), ((1,18,8),(1,18,9),[18,25,9,2,10,21,15,4,16,22,12,3,11,17,8,23])
  ]
  have hall : cs.all (fun t => checkCyc t.1 t.2.1 (disjEdge t.1 t.2.1) t.2.2) = true := by rfl
  have hkeys_eq : cs.map (fun t => (t.1, t.2.1)) = [((0,11,14),(0,13,14)), ((0,11,14),(0,13,15)), ((0,11,14),(1,17,14)), ((0,11,14),(1,17,15)), ((0,11,14),(1,17,16)), ((0,11,14),(1,18,8)), ((0,11,14),(1,18,9)), ((0,11,14),(1,18,11)), ((0,11,14),(1,18,12)), ((0,11,14),(1,18,13)), ((0,11,14),(1,20,5)), ((0,11,14),(1,20,6)), ((0,11,14),(1,20,11)), ((0,11,14),(1,20,12)), ((0,11,14),(1,20,13)), ((0,11,14),(1,22,5)), ((0,11,14),(1,22,6)), ((0,11,14),(1,22,8)), ((0,11,14),(1,22,9)), ((0,11,16),(0,12,14)), ((0,11,16),(0,13,14)), ((0,11,16),(0,13,16)), ((0,11,16),(1,17,14)), ((0,11,16),(1,18,8)), ((0,11,16),(1,18,9)), ((0,11,16),(1,18,11)), ((0,11,16),(1,18,12)), ((0,11,16),(1,18,13)), ((0,11,16),(1,22,5)), ((0,11,16),(1,22,6)), ((0,12,14),(0,12,15)), ((0,12,14),(0,13,14)), ((0,12,14),(0,13,15)), ((0,12,14),(0,13,16)), ((0,12,14),(1,17,14)), ((0,12,14),(1,17,15)), ((0,12,14),(1,17,16)), ((0,12,14),(1,18,8)), ((0,12,14),(1,18,9)), ((0,12,14),(1,18,11)), ((0,12,14),(1,18,12)), ((0,12,14),(1,18,13)), ((0,12,14),(1,20,5)), ((0,12,14),(1,20,6)), ((0,12,14),(1,20,11)), ((0,12,14),(1,20,12)), ((0,12,14),(1,20,13)), ((0,12,14),(1,22,5)), ((0,12,14),(1,22,6)), ((0,12,14),(1,22,8)), ((0,12,14),(1,22,9)), ((0,13,14),(0,13,15)), ((0,13,14),(0,13,16)), ((0,13,14),(1,17,14)), ((0,13,14),(1,17,15)), ((0,13,14),(1,17,16)), ((0,13,14),(1,18,8)), ((0,13,14),(1,18,9)), ((0,13,14),(1,18,11)), ((0,13,14),(1,18,12)), ((0,13,14),(1,18,13)), ((0,13,14),(1,20,5)), ((0,13,14),(1,20,6)), ((0,13,14),(1,20,11)), ((0,13,14),(1,20,12)), ((0,13,14),(1,20,13)), ((0,13,14),(1,22,5)), ((0,13,14),(1,22,6)), ((0,13,14),(1,22,8)), ((0,13,14),(1,22,9)), ((0,13,16),(1,17,16)), ((0,13,16),(1,18,8)), ((0,13,16),(1,18,9)), ((0,13,16),(1,18,11)), ((0,13,16),(1,18,12)), ((0,13,16),(1,18,13)), ((0,13,16),(1,22,5)), ((0,13,16),(1,22,6)), ((1,17,14),(1,18,8)), ((1,17,14),(1,18,9)), ((1,17,14),(1,18,11)), ((1,17,14),(1,18,12)), ((1,17,14),(1,18,13)), ((1,17,14),(1,20,5)), ((1,17,14),(1,20,6)), ((1,17,14),(1,20,11)), ((1,17,14),(1,20,12)), ((1,17,14),(1,20,13)), ((1,17,14),(1,22,5)), ((1,17,14),(1,22,6)), ((1,17,14),(1,22,8)), ((1,17,14),(1,22,9)), ((1,17,16),(1,18,8)), ((1,17,16),(1,18,9)), ((1,17,16),(1,18,11)), ((1,17,16),(1,18,12)), ((1,17,16),(1,18,13)), ((1,17,16),(1,22,5)), ((1,17,16),(1,22,6)), ((1,18,8),(1,18,9))] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨a', b', cyc⟩, hmem, heq⟩ := hkey
  have haeq : a' = a := (Prod.mk.inj heq).1; have hbeq : b' = b := (Prod.mk.inj heq).2
  subst haeq; subst hbeq
  have hchk := List.all_eq_true.mp hall (a', b', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  have hinj_cyc : ∀ i j : Fin 27, i.val ∈ cyc → j.val ∈ cyc → emb i = emb j → i = j := by
    intro i j hi hj he
    have ha24 : a'.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24) := by
      have h := hchk.1.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h24
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h24 (h ▸ hi), fun h => h24 (h ▸ hj)⟩
    have hb26 : b'.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26) := by
      have h := hchk.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h26
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h26 (h ▸ hi), fun h => h26 (h ▸ hj)⟩
    exact hinj i j ha24 hb26 he
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (disjEdge a' b') ?_ cyc hchk.1.1.1.1 hchk.1.2 hchk.2 hinj_cyc
  intro x y hxy
  have hsymm : ∀ u v : Fin 27, u.val ≤ v.val → disjEdge a' b' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [disjEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with (hs | hae) | hbe
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · split_ifs at hae ha with h0
      · obtain ⟨ha1, ha2, h1, h2, h3⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨ha1, ha2, h1, h2⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
    · split_ifs at hbe hb with h0
      · obtain ⟨hb1, hb2, h1, h2, h3⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨hb1, hb2, h1, h2⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : disjEdge a' b' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [disjEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_disj_chunk_600
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 27 → V)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (a b : ℕ × ℕ × ℕ)
    (hinj : ∀ i j : Fin 27, (a.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24)) →
      (b.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26)) → emb i = emb j → i = j)
    (ha : if a.1 == 0 then
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨23, by omega⟩) (emb ⟨24, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨24, by omega⟩))
          else
            (∃ ha1 : a.2.1 < 23, ∃ ha2 : a.2.2 < 23,
              M.Adj (emb ⟨a.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
              M.Adj (emb ⟨a.2.2, by omega⟩) (emb ⟨23, by omega⟩)))
    (hb : if b.1 == 0 then
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨25, by omega⟩) (emb ⟨26, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨26, by omega⟩))
          else
            (∃ hb1 : b.2.1 < 23, ∃ hb2 : b.2.2 < 23,
              M.Adj (emb ⟨b.2.1, by omega⟩) (emb ⟨25, by omega⟩) ∧
              M.Adj (emb ⟨b.2.2, by omega⟩) (emb ⟨25, by omega⟩)))
    (hkey : ([((1,18,8),(1,18,11)), ((1,18,8),(1,18,12)), ((1,18,8),(1,18,13)), ((1,18,8),(1,19,8)), ((1,18,8),(1,19,9)), ((1,18,8),(1,19,11)), ((1,18,8),(1,19,12)), ((1,18,8),(1,19,13)), ((1,18,8),(1,20,5)), ((1,18,8),(1,20,6)), ((1,18,8),(1,20,7)), ((1,18,8),(1,20,11)), ((1,18,8),(1,20,12)), ((1,18,8),(1,20,13)), ((1,18,8),(1,22,5)), ((1,18,8),(1,22,6)), ((1,18,8),(1,22,7)), ((1,18,8),(1,22,8)), ((1,18,8),(1,22,9)), ((1,18,9),(1,18,10)), ((1,18,9),(1,18,11)), ((1,18,9),(1,18,12)), ((1,18,9),(1,18,13)), ((1,18,9),(1,19,9)), ((1,18,9),(1,19,10)), ((1,18,9),(1,19,11)), ((1,18,9),(1,19,12)), ((1,18,9),(1,19,13)), ((1,18,9),(1,20,6)), ((1,18,9),(1,20,7)), ((1,18,9),(1,20,11)), ((1,18,9),(1,20,12)), ((1,18,9),(1,20,13)), ((1,18,9),(1,21,7)), ((1,18,9),(1,21,11)), ((1,18,9),(1,21,12)), ((1,18,9),(1,21,13)), ((1,18,9),(1,22,5)), ((1,18,9),(1,22,6)), ((1,18,9),(1,22,7)), ((1,18,9),(1,22,8)), ((1,18,9),(1,22,9)), ((1,18,9),(1,22,10)), ((1,18,11),(1,18,12)), ((1,18,11),(1,18,13)), ((1,18,11),(1,19,11)), ((1,18,11),(1,19,12)), ((1,18,11),(1,19,13)), ((1,18,11),(1,20,11)), ((1,18,11),(1,20,12)), ((1,18,11),(1,20,13)), ((1,18,11),(1,22,5)), ((1,18,11),(1,22,6)), ((1,18,11),(1,22,7)), ((1,18,11),(1,22,8)), ((1,18,11),(1,22,9)), ((1,18,12),(1,18,13)), ((1,18,12),(1,19,12)), ((1,18,12),(1,19,13)), ((1,18,12),(1,20,12)), ((1,18,12),(1,20,13)), ((1,18,12),(1,22,5)), ((1,18,12),(1,22,6)), ((1,18,12),(1,22,7)), ((1,18,12),(1,22,8)), ((1,18,12),(1,22,9)), ((1,18,13),(1,19,13)), ((1,18,13),(1,20,13)), ((1,18,13),(1,22,5)), ((1,18,13),(1,22,6)), ((1,18,13),(1,22,7)), ((1,18,13),(1,22,8)), ((1,18,13),(1,22,9)), ((1,22,5),(1,22,6)), ((1,22,5),(1,22,8)), ((1,22,5),(1,22,9)), ((1,22,6),(1,22,7)), ((1,22,6),(1,22,9))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (a, b) = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (a0 b0 : ℕ × ℕ × ℕ) (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (a0.1 == 0 || !(cyc.contains 24)) &&
    (b0.1 == 0 || !(cyc.contains 26)) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 27 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let disjEdge (a0 b0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v ||
    (if a0.1 == 0 then (u == a0.2.1 && v == 23) || (u == 23 && v == 24) || (u == a0.2.2 && v == 24)
     else (u == a0.2.1 && v == 23) || (u == a0.2.2 && v == 23)) ||
    (if b0.1 == 0 then (u == b0.2.1 && v == 25) || (u == 25 && v == 26) || (u == b0.2.2 && v == 26)
     else (u == b0.2.1 && v == 25) || (u == b0.2.2 && v == 25))
  let cs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × List ℕ) := [
    ((1,18,8),(1,18,11),[18,25,11,3,0,2,8,23]), ((1,18,8),(1,18,12),[18,25,12,3,0,2,8,23]),
    ((1,18,8),(1,18,13),[18,25,13,3,0,2,8,23]), ((1,18,8),(1,19,8),[18,6,1,7,19,25,8,23]),
    ((1,18,8),(1,19,9),[18,14,19,25,9,2,8,23]), ((1,18,8),(1,19,11),[18,14,19,25,11,17,8,23]),
    ((1,18,8),(1,19,12),[18,6,1,0,3,12,25,19,14,4,15,21,10,2,8,23]), ((1,18,8),(1,19,13),[18,6,1,0,3,13,25,19,14,4,15,21,10,2,8,23]),
    ((1,18,8),(1,20,5),[18,6,1,0,3,11,17,5,25,20,15,21,10,2,8,23]), ((1,18,8),(1,20,6),[18,6,25,20,9,2,8,23]),
    ((1,18,8),(1,20,7),[18,6,1,0,4,14,19,7,25,20,15,21,10,2,8,23]), ((1,18,8),(1,20,11),[18,6,1,0,3,12,22,16,4,15,20,25,11,17,8,23]),
    ((1,18,8),(1,20,12),[18,6,1,0,2,10,21,15,20,25,12,3,11,17,8,23]), ((1,18,8),(1,20,13),[18,6,1,0,2,10,21,15,20,25,13,3,11,17,8,23]),
    ((1,18,8),(1,22,5),[18,6,1,0,2,10,21,15,4,16,22,25,5,17,8,23]), ((1,18,8),(1,22,6),[18,6,25,22,16,4,14,19,7,1,0,3,11,17,8,23]),
    ((1,18,8),(1,22,7),[18,6,1,0,4,14,19,7,25,22,12,3,11,17,8,23]), ((1,18,8),(1,22,8),[18,14,4,16,22,25,8,23]),
    ((1,18,8),(1,22,9),[18,6,1,0,3,12,22,25,9,20,15,21,10,2,8,23]), ((1,18,9),(1,18,10),[18,25,10,21,15,20,9,23]),
    ((1,18,9),(1,18,11),[18,25,11,17,8,2,9,23]), ((1,18,9),(1,18,12),[18,25,12,3,0,2,9,23]),
    ((1,18,9),(1,18,13),[18,25,13,3,0,2,9,23]), ((1,18,9),(1,19,9),[18,6,1,7,19,25,9,23]),
    ((1,18,9),(1,19,10),[18,14,19,25,10,2,9,23]), ((1,18,9),(1,19,11),[18,6,1,0,2,8,17,11,25,19,14,4,15,20,9,23]),
    ((1,18,9),(1,19,12),[18,6,1,0,3,12,25,19,14,4,15,21,10,2,9,23]), ((1,18,9),(1,19,13),[18,6,1,0,3,13,25,19,14,4,15,21,10,2,9,23]),
    ((1,18,9),(1,20,6),[18,6,25,20,15,4,16,22,12,3,11,17,8,2,9,23]), ((1,18,9),(1,20,7),[18,6,1,7,25,20,9,23]),
    ((1,18,9),(1,20,11),[18,6,1,0,4,15,21,10,2,8,17,11,25,20,9,23]), ((1,18,9),(1,20,12),[18,6,1,0,2,10,21,15,4,16,22,12,25,20,9,23]),
    ((1,18,9),(1,20,13),[18,6,1,0,4,15,20,25,13,3,11,17,8,2,9,23]), ((1,18,9),(1,21,7),[18,6,1,0,2,10,21,25,7,19,14,4,15,20,9,23]),
    ((1,18,9),(1,21,11),[18,6,1,0,4,16,22,12,3,11,25,21,10,2,9,23]), ((1,18,9),(1,21,12),[18,6,1,0,2,8,17,11,3,12,25,21,15,20,9,23]),
    ((1,18,9),(1,21,13),[18,6,1,0,2,8,17,11,3,13,25,21,15,20,9,23]), ((1,18,9),(1,22,5),[18,6,1,0,2,8,17,5,25,22,16,4,15,20,9,23]),
    ((1,18,9),(1,22,6),[18,6,25,22,16,4,14,19,7,1,5,17,8,2,9,23]), ((1,18,9),(1,22,7),[18,6,1,0,3,12,22,25,7,19,14,4,15,20,9,23]),
    ((1,18,9),(1,22,8),[18,6,1,0,3,11,17,8,25,22,16,4,15,20,9,23]), ((1,18,9),(1,22,9),[18,14,4,16,22,25,9,23]),
    ((1,18,9),(1,22,10),[18,6,1,5,17,8,2,10,25,22,16,4,15,20,9,23]), ((1,18,11),(1,18,12),[18,25,12,22,16,4,14,19,7,1,0,2,8,17,11,23]),
    ((1,18,11),(1,18,13),[18,25,13,3,12,22,16,4,14,19,7,1,5,17,11,23]), ((1,18,11),(1,19,11),[18,6,1,7,19,25,11,23]),
    ((1,18,11),(1,19,12),[18,14,19,25,12,3,11,23]), ((1,18,11),(1,19,13),[18,14,19,25,13,3,11,23]),
    ((1,18,11),(1,20,11),[18,14,4,15,20,25,11,23]), ((1,18,11),(1,20,12),[18,6,1,0,3,12,25,20,15,21,10,2,8,17,11,23]),
    ((1,18,11),(1,20,13),[18,6,1,0,3,13,25,20,15,21,10,2,8,17,11,23]), ((1,18,11),(1,22,5),[18,6,1,0,2,10,21,15,4,16,22,25,5,17,11,23]),
    ((1,18,11),(1,22,6),[18,6,25,22,12,3,11,23]), ((1,18,11),(1,22,7),[18,6,1,7,25,22,16,4,15,21,10,2,0,3,11,23]),
    ((1,18,11),(1,22,8),[18,6,1,0,2,10,21,15,4,16,22,25,8,17,11,23]), ((1,18,11),(1,22,9),[18,6,1,0,2,10,21,15,20,9,25,22,12,3,11,23]),
    ((1,18,12),(1,18,13),[18,25,13,3,11,17,8,2,10,21,15,4,16,22,12,23]), ((1,18,12),(1,19,12),[18,6,1,7,19,25,12,23]),
    ((1,18,12),(1,19,13),[18,14,19,25,13,3,12,23]), ((1,18,12),(1,20,12),[18,14,4,15,20,25,12,23]),
    ((1,18,12),(1,20,13),[18,6,1,0,4,15,21,10,2,9,20,25,13,3,12,23]), ((1,18,12),(1,22,5),[18,6,1,5,25,22,12,23]),
    ((1,18,12),(1,22,6),[18,6,25,22,16,4,14,19,7,1,5,17,11,3,12,23]), ((1,18,12),(1,22,7),[18,6,1,7,25,22,12,23]),
    ((1,18,12),(1,22,8),[18,6,1,7,19,14,4,0,3,11,17,8,25,22,12,23]), ((1,18,12),(1,22,9),[18,6,1,0,4,16,22,25,9,2,8,17,11,3,12,23]),
    ((1,18,13),(1,19,13),[18,6,1,7,19,25,13,23]), ((1,18,13),(1,20,13),[18,14,4,15,20,25,13,23]),
    ((1,18,13),(1,22,5),[18,6,1,5,25,22,16,4,0,2,8,17,11,3,13,23]), ((1,18,13),(1,22,6),[18,6,25,22,12,3,13,23]),
    ((1,18,13),(1,22,7),[18,6,1,7,25,22,16,4,0,2,8,17,11,3,13,23]), ((1,18,13),(1,22,8),[18,6,1,0,4,15,21,10,2,8,25,22,12,3,13,23]),
    ((1,18,13),(1,22,9),[18,6,1,0,2,10,21,15,20,9,25,22,12,3,13,23]), ((1,22,5),(1,22,6),[22,25,6,1,7,19,14,4,15,21,10,2,8,17,5,23]),
    ((1,22,5),(1,22,8),[22,25,8,2,0,1,5,23]), ((1,22,5),(1,22,9),[22,25,9,2,0,1,5,23]),
    ((1,22,6),(1,22,7),[22,25,7,19,14,18,6,23]), ((1,22,6),(1,22,9),[22,25,9,2,0,1,6,23])
  ]
  have hall : cs.all (fun t => checkCyc t.1 t.2.1 (disjEdge t.1 t.2.1) t.2.2) = true := by rfl
  have hkeys_eq : cs.map (fun t => (t.1, t.2.1)) = [((1,18,8),(1,18,11)), ((1,18,8),(1,18,12)), ((1,18,8),(1,18,13)), ((1,18,8),(1,19,8)), ((1,18,8),(1,19,9)), ((1,18,8),(1,19,11)), ((1,18,8),(1,19,12)), ((1,18,8),(1,19,13)), ((1,18,8),(1,20,5)), ((1,18,8),(1,20,6)), ((1,18,8),(1,20,7)), ((1,18,8),(1,20,11)), ((1,18,8),(1,20,12)), ((1,18,8),(1,20,13)), ((1,18,8),(1,22,5)), ((1,18,8),(1,22,6)), ((1,18,8),(1,22,7)), ((1,18,8),(1,22,8)), ((1,18,8),(1,22,9)), ((1,18,9),(1,18,10)), ((1,18,9),(1,18,11)), ((1,18,9),(1,18,12)), ((1,18,9),(1,18,13)), ((1,18,9),(1,19,9)), ((1,18,9),(1,19,10)), ((1,18,9),(1,19,11)), ((1,18,9),(1,19,12)), ((1,18,9),(1,19,13)), ((1,18,9),(1,20,6)), ((1,18,9),(1,20,7)), ((1,18,9),(1,20,11)), ((1,18,9),(1,20,12)), ((1,18,9),(1,20,13)), ((1,18,9),(1,21,7)), ((1,18,9),(1,21,11)), ((1,18,9),(1,21,12)), ((1,18,9),(1,21,13)), ((1,18,9),(1,22,5)), ((1,18,9),(1,22,6)), ((1,18,9),(1,22,7)), ((1,18,9),(1,22,8)), ((1,18,9),(1,22,9)), ((1,18,9),(1,22,10)), ((1,18,11),(1,18,12)), ((1,18,11),(1,18,13)), ((1,18,11),(1,19,11)), ((1,18,11),(1,19,12)), ((1,18,11),(1,19,13)), ((1,18,11),(1,20,11)), ((1,18,11),(1,20,12)), ((1,18,11),(1,20,13)), ((1,18,11),(1,22,5)), ((1,18,11),(1,22,6)), ((1,18,11),(1,22,7)), ((1,18,11),(1,22,8)), ((1,18,11),(1,22,9)), ((1,18,12),(1,18,13)), ((1,18,12),(1,19,12)), ((1,18,12),(1,19,13)), ((1,18,12),(1,20,12)), ((1,18,12),(1,20,13)), ((1,18,12),(1,22,5)), ((1,18,12),(1,22,6)), ((1,18,12),(1,22,7)), ((1,18,12),(1,22,8)), ((1,18,12),(1,22,9)), ((1,18,13),(1,19,13)), ((1,18,13),(1,20,13)), ((1,18,13),(1,22,5)), ((1,18,13),(1,22,6)), ((1,18,13),(1,22,7)), ((1,18,13),(1,22,8)), ((1,18,13),(1,22,9)), ((1,22,5),(1,22,6)), ((1,22,5),(1,22,8)), ((1,22,5),(1,22,9)), ((1,22,6),(1,22,7)), ((1,22,6),(1,22,9))] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨a', b', cyc⟩, hmem, heq⟩ := hkey
  have haeq : a' = a := (Prod.mk.inj heq).1; have hbeq : b' = b := (Prod.mk.inj heq).2
  subst haeq; subst hbeq
  have hchk := List.all_eq_true.mp hall (a', b', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  have hinj_cyc : ∀ i j : Fin 27, i.val ∈ cyc → j.val ∈ cyc → emb i = emb j → i = j := by
    intro i j hi hj he
    have ha24 : a'.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24) := by
      have h := hchk.1.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h24
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h24 (h ▸ hi), fun h => h24 (h ▸ hj)⟩
    have hb26 : b'.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26) := by
      have h := hchk.1.1.2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      rcases h with h0 | h26
      · exact Or.inl h0
      · exact Or.inr ⟨fun h => h26 (h ▸ hi), fun h => h26 (h ▸ hj)⟩
    exact hinj i j ha24 hb26 he
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (disjEdge a' b') ?_ cyc hchk.1.1.1.1 hchk.1.2 hchk.2 hinj_cyc
  intro x y hxy
  have hsymm : ∀ u v : Fin 27, u.val ≤ v.val → disjEdge a' b' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [disjEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with (hs | hae) | hbe
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · split_ifs at hae ha with h0
      · obtain ⟨ha1, ha2, h1, h2, h3⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨ha1, ha2, h1, h2⟩ := ha
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hae
        rcases hae with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
    · split_ifs at hbe hb with h0
      · obtain ⟨hb1, hb2, h1, h2, h3⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · obtain ⟨hb1, hb2, h1, h2⟩ := hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbe
        rcases hbe with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
        · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : disjEdge a' b' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [disjEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_sh_spsp_forb
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 24 → V) (hinj : Function.Injective emb)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (k : ℕ × ℕ × ℕ)
    (hk : ∃ h1 : k.1 < 23, ∃ h2 : k.2.1 < 23, ∃ h3 : k.2.2 < 23,
      M.Adj (emb ⟨k.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
      M.Adj (emb ⟨k.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
      M.Adj (emb ⟨k.2.2, by omega⟩) (emb ⟨23, by omega⟩))
    (hkey : ([(18,19,8), (18,19,9), (18,19,11), (18,19,12), (18,19,13), (18,20,11), (18,20,12), (18,20,13), (18,22,8), (18,22,9)] : List (ℕ × ℕ × ℕ)).contains k = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 24 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let shEdge (k0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v || ((u == k0.1 && v == 23) || (u == k0.2.1 && v == 23) || (u == k0.2.2 && v == 23))
  let cs : List ((ℕ × ℕ × ℕ) × List ℕ) := [
    ((18,19,8),[18,14,19,23]), ((18,19,9),[18,14,19,23]),
    ((18,19,11),[18,14,19,23]), ((18,19,12),[18,14,19,23]),
    ((18,19,13),[18,14,19,23]), ((18,20,11),[18,6,1,0,2,9,20,23]),
    ((18,20,12),[18,6,1,0,2,9,20,23]), ((18,20,13),[18,6,1,0,2,9,20,23]),
    ((18,22,8),[18,6,1,0,3,12,22,23]), ((18,22,9),[18,6,1,0,3,12,22,23])
  ]
  have hall : cs.all (fun t => checkCyc (shEdge t.1) t.2) = true := by rfl
  have hkeys_eq : cs.map Prod.fst = [(18,19,8), (18,19,9), (18,19,11), (18,19,12), (18,19,13), (18,20,11), (18,20,12), (18,20,13), (18,22,8), (18,22,9)] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨k', cyc⟩, hmem, rfl⟩ := hkey
  have hchk := List.all_eq_true.mp hall (k', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (shEdge k') ?_ cyc hchk.1.1 hchk.1.2 hchk.2 (fun i j _ _ h => hinj h)
  intro x y hxy
  have hsymm : ∀ u v : Fin 24, u.val ≤ v.val → shEdge k' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [shEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with hs | he
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · obtain ⟨_, _, _, h1, h2, h3⟩ := hk
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with (⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
      · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : shEdge k' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [shEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_sh_sppp_forb
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 25 → V) (hinj : Function.Injective emb)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (k : ℕ × ℕ × ℕ)
    (hk : ∃ h1 : k.1 < 23, ∃ h2 : k.2.1 < 23, ∃ h3 : k.2.2 < 23,
      M.Adj (emb ⟨k.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
      M.Adj (emb ⟨k.2.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
      M.Adj (emb ⟨23, by omega⟩) (emb ⟨24, by omega⟩) ∧
      M.Adj (emb ⟨k.2.2, by omega⟩) (emb ⟨24, by omega⟩))
    (hkey : ([(17,14,5), (17,14,6), (17,14,8), (17,14,9), (17,14,11), (17,14,12), (17,14,13), (17,16,5), (17,16,6), (17,16,11), (17,16,12), (17,16,13), (18,8,5), (18,8,6), (18,8,7), (18,8,11), (18,8,12), (18,8,13), (18,8,14), (18,8,15), (18,8,16), (18,9,5), (18,9,6), (18,9,7), (18,9,11), (18,9,12), (18,9,13), (18,9,14), (18,9,15), (18,9,16), (18,11,5), (18,11,6), (18,11,7), (18,11,8), (18,11,9), (18,11,14), (18,11,15), (18,11,16), (18,12,5), (18,12,6), (18,12,7), (18,12,8), (18,12,9), (18,12,14), (18,12,15), (18,12,16), (18,13,5), (18,13,6), (18,13,7), (18,13,8), (18,13,9), (18,13,14), (18,13,15), (18,13,16), (22,5,8), (22,5,9), (22,5,11), (22,5,12), (22,5,13), (22,5,14), (22,5,15), (22,5,16), (22,6,8), (22,6,9), (22,6,11), (22,6,12), (22,6,13), (22,6,14), (22,6,15), (22,6,16)] : List (ℕ × ℕ × ℕ)).contains k = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 25 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let shEdge (k0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v || ((u == k0.1 && v == 23) || (u == k0.2.1 && v == 23) || (u == 23 && v == 24) || (u == k0.2.2 && v == 24))
  let cs : List ((ℕ × ℕ × ℕ) × List ℕ) := [
    ((17,14,5),[17,5,24,23]), ((17,14,6),[17,8,2,0,1,6,24,23]),
    ((17,14,8),[17,8,24,23]), ((17,14,9),[17,11,3,0,2,9,24,23]),
    ((17,14,11),[17,11,24,23]), ((17,14,12),[17,8,2,0,3,12,24,23]),
    ((17,14,13),[17,8,2,0,3,13,24,23]), ((17,16,5),[17,5,24,23]),
    ((17,16,6),[17,8,2,0,1,6,24,23]), ((17,16,11),[17,11,24,23]),
    ((17,16,12),[17,8,2,0,3,12,24,23]), ((17,16,13),[17,8,2,0,3,13,24,23]),
    ((18,8,5),[18,14,19,7,1,5,24,23]), ((18,8,6),[18,6,24,23]),
    ((18,8,7),[18,14,4,0,1,7,24,23]), ((18,8,11),[18,6,1,0,3,11,24,23]),
    ((18,8,12),[18,6,1,0,3,12,24,23]), ((18,8,13),[18,6,1,0,3,13,24,23]),
    ((18,8,14),[18,14,24,23]), ((18,8,15),[18,6,1,0,4,15,24,23]),
    ((18,8,16),[18,6,1,0,4,16,24,23]), ((18,9,5),[18,14,19,7,1,5,24,23]),
    ((18,9,6),[18,6,24,23]), ((18,9,7),[18,14,4,0,1,7,24,23]),
    ((18,9,11),[18,6,1,0,3,11,24,23]), ((18,9,12),[18,6,1,0,3,12,24,23]),
    ((18,9,13),[18,6,1,0,3,13,24,23]), ((18,9,14),[18,14,24,23]),
    ((18,9,15),[18,6,1,0,4,15,24,23]), ((18,9,16),[18,6,1,0,4,16,24,23]),
    ((18,11,5),[18,14,19,7,1,5,24,23]), ((18,11,6),[18,6,24,23]),
    ((18,11,7),[18,14,4,0,1,7,24,23]), ((18,11,8),[18,6,1,0,2,8,24,23]),
    ((18,11,9),[18,6,1,0,2,9,24,23]), ((18,11,14),[18,14,24,23]),
    ((18,11,15),[18,6,1,0,4,15,24,23]), ((18,11,16),[18,6,1,0,4,16,24,23]),
    ((18,12,5),[18,14,19,7,1,5,24,23]), ((18,12,6),[18,6,24,23]),
    ((18,12,7),[18,14,4,0,1,7,24,23]), ((18,12,8),[18,6,1,0,2,8,24,23]),
    ((18,12,9),[18,6,1,0,2,9,24,23]), ((18,12,14),[18,14,24,23]),
    ((18,12,15),[18,6,1,0,4,15,24,23]), ((18,12,16),[18,6,1,0,4,16,24,23]),
    ((18,13,5),[18,14,19,7,1,5,24,23]), ((18,13,6),[18,6,24,23]),
    ((18,13,7),[18,14,4,0,1,7,24,23]), ((18,13,8),[18,6,1,0,2,8,24,23]),
    ((18,13,9),[18,6,1,0,2,9,24,23]), ((18,13,14),[18,14,24,23]),
    ((18,13,15),[18,6,1,0,4,15,24,23]), ((18,13,16),[18,6,1,0,4,16,24,23]),
    ((22,5,8),[22,16,4,0,2,8,24,23]), ((22,5,9),[22,16,4,0,2,9,24,23]),
    ((22,5,11),[22,16,4,0,3,11,24,23]), ((22,5,12),[22,12,24,23]),
    ((22,5,13),[22,16,4,0,3,13,24,23]), ((22,5,14),[22,12,3,0,4,14,24,23]),
    ((22,5,15),[22,12,3,0,4,15,24,23]), ((22,5,16),[22,16,24,23]),
    ((22,6,8),[22,16,4,0,2,8,24,23]), ((22,6,9),[22,16,4,0,2,9,24,23]),
    ((22,6,11),[22,16,4,0,3,11,24,23]), ((22,6,12),[22,12,24,23]),
    ((22,6,13),[22,16,4,0,3,13,24,23]), ((22,6,14),[22,12,3,0,4,14,24,23]),
    ((22,6,15),[22,12,3,0,4,15,24,23]), ((22,6,16),[22,16,24,23])
  ]
  have hall : cs.all (fun t => checkCyc (shEdge t.1) t.2) = true := by rfl
  have hkeys_eq : cs.map Prod.fst = [(17,14,5), (17,14,6), (17,14,8), (17,14,9), (17,14,11), (17,14,12), (17,14,13), (17,16,5), (17,16,6), (17,16,11), (17,16,12), (17,16,13), (18,8,5), (18,8,6), (18,8,7), (18,8,11), (18,8,12), (18,8,13), (18,8,14), (18,8,15), (18,8,16), (18,9,5), (18,9,6), (18,9,7), (18,9,11), (18,9,12), (18,9,13), (18,9,14), (18,9,15), (18,9,16), (18,11,5), (18,11,6), (18,11,7), (18,11,8), (18,11,9), (18,11,14), (18,11,15), (18,11,16), (18,12,5), (18,12,6), (18,12,7), (18,12,8), (18,12,9), (18,12,14), (18,12,15), (18,12,16), (18,13,5), (18,13,6), (18,13,7), (18,13,8), (18,13,9), (18,13,14), (18,13,15), (18,13,16), (22,5,8), (22,5,9), (22,5,11), (22,5,12), (22,5,13), (22,5,14), (22,5,15), (22,5,16), (22,6,8), (22,6,9), (22,6,11), (22,6,12), (22,6,13), (22,6,14), (22,6,15), (22,6,16)] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨k', cyc⟩, hmem, rfl⟩ := hkey
  have hchk := List.all_eq_true.mp hall (k', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (shEdge k') ?_ cyc hchk.1.1 hchk.1.2 hchk.2 (fun i j _ _ h => hinj h)
  intro x y hxy
  have hsymm : ∀ u v : Fin 25, u.val ≤ v.val → shEdge k' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [shEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with hs | he
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · obtain ⟨_, _, _, h1, h2, h3, h4⟩ := hk
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with ((⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
      · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · convert h4 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : shEdge k' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [shEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_sh_pppp_forb
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 26 → V) (hinj : Function.Injective emb)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb ⟨a.val, by omega⟩) (emb ⟨b.val, by omega⟩))
    (k : ℕ × ℕ × ℕ)
    (hk : ∃ h1 : k.1 < 23, ∃ h2 : k.2.1 < 23, ∃ h3 : k.2.2 < 23,
      M.Adj (emb ⟨k.1, by omega⟩) (emb ⟨23, by omega⟩) ∧
      M.Adj (emb ⟨23, by omega⟩) (emb ⟨24, by omega⟩) ∧
      M.Adj (emb ⟨k.2.1, by omega⟩) (emb ⟨24, by omega⟩) ∧
      M.Adj (emb ⟨23, by omega⟩) (emb ⟨25, by omega⟩) ∧
      M.Adj (emb ⟨k.2.2, by omega⟩) (emb ⟨25, by omega⟩))
    (hkey : ([(5,8,9), (5,9,10), (5,11,12), (5,11,13), (5,12,13), (5,14,15), (5,14,16), (5,15,16), (6,8,9), (6,9,10), (6,11,12), (6,11,13), (6,12,13), (6,14,15), (6,14,16), (6,15,16), (11,5,6), (11,6,7), (11,14,15), (11,14,16), (12,5,6), (12,6,7), (12,14,15), (12,14,16), (13,5,6), (13,6,7), (13,14,15), (13,14,16), (14,5,6), (14,6,7), (14,8,9), (14,9,10), (14,11,12), (14,11,13), (14,12,13), (16,5,6), (16,6,7), (16,11,12), (16,11,13), (16,12,13)] : List (ℕ × ℕ × ℕ)).contains k = true) :
    False := by
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  let checkCyc (edgeOk : ℕ → ℕ → Bool) (cyc : List ℕ) : Bool :=
    let L := cyc.length
    (L == 4 || L == 5 || L == 8 || L == 16) &&
    (cyc.foldl (fun (acc : Bool × List ℕ) x => (acc.1 && Nat.blt x 26 && !(acc.2.contains x), x :: acc.2)) (true, [])).1 &&
    (cyc.zip (cyc.tail ++ cyc.take 1)).all (fun p => edgeOk p.1 p.2)
  let shEdge (k0 : ℕ × ℕ × ℕ) (x y : ℕ) : Bool :=
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    skelAdj u v || ((u == k0.1 && v == 23) || (u == 23 && v == 24) || (u == k0.2.1 && v == 24) || (u == 23 && v == 25) || (u == k0.2.2 && v == 25))
  let cs : List ((ℕ × ℕ × ℕ) × List ℕ) := [
    ((5,8,9),[23,5,17,8,24]), ((5,9,10),[23,25,10,21,15,20,9,24]),
    ((5,11,12),[23,5,17,11,24]), ((5,11,13),[23,5,17,11,24]),
    ((5,12,13),[23,25,13,3,11,17,8,2,10,21,15,4,16,22,12,24]), ((5,14,15),[23,25,15,21,10,2,0,3,11,17,5,1,6,18,14,24]),
    ((5,14,16),[23,25,16,4,15,21,10,2,8,17,5,1,6,18,14,24]), ((5,15,16),[23,25,16,4,14,18,6,1,5,17,8,2,10,21,15,24]),
    ((6,8,9),[23,25,9,2,10,21,15,4,16,22,12,3,11,17,8,24]), ((6,9,10),[23,25,10,21,15,20,9,24]),
    ((6,11,12),[23,25,12,22,16,4,14,18,6,1,0,2,8,17,11,24]), ((6,11,13),[23,25,13,3,12,22,16,4,14,18,6,1,5,17,11,24]),
    ((6,12,13),[23,25,13,3,11,17,8,2,10,21,15,4,16,22,12,24]), ((6,14,15),[23,6,18,14,24]),
    ((6,14,16),[23,6,18,14,24]), ((6,15,16),[23,25,16,4,14,18,6,1,5,17,8,2,10,21,15,24]),
    ((11,5,6),[23,11,17,5,24]), ((11,6,7),[23,25,7,19,14,18,6,24]),
    ((11,14,15),[23,25,15,21,10,2,0,3,11,17,5,1,6,18,14,24]), ((11,14,16),[23,25,16,4,15,21,10,2,8,17,5,1,6,18,14,24]),
    ((12,5,6),[23,25,6,1,7,19,14,4,16,22,12,3,11,17,5,24]), ((12,6,7),[23,25,7,19,14,18,6,24]),
    ((12,14,15),[23,25,15,21,10,2,0,3,11,17,5,1,6,18,14,24]), ((12,14,16),[23,25,16,4,15,21,10,2,8,17,5,1,6,18,14,24]),
    ((13,5,6),[23,25,6,1,7,19,14,4,16,22,12,3,11,17,5,24]), ((13,6,7),[23,25,7,19,14,18,6,24]),
    ((13,14,15),[23,25,15,21,10,2,0,3,11,17,5,1,6,18,14,24]), ((13,14,16),[23,25,16,4,15,21,10,2,8,17,5,1,6,18,14,24]),
    ((14,5,6),[23,25,6,1,7,19,14,4,16,22,12,3,11,17,5,24]), ((14,6,7),[23,14,18,6,24]),
    ((14,8,9),[23,25,9,2,10,21,15,4,16,22,12,3,11,17,8,24]), ((14,9,10),[23,25,10,21,15,20,9,24]),
    ((14,11,12),[23,25,12,22,16,4,14,18,6,1,0,2,8,17,11,24]), ((14,11,13),[23,25,13,3,12,22,16,4,14,18,6,1,5,17,11,24]),
    ((14,12,13),[23,25,13,3,11,17,8,2,10,21,15,4,16,22,12,24]), ((16,5,6),[23,25,6,1,7,19,14,4,16,22,12,3,11,17,5,24]),
    ((16,6,7),[23,25,7,19,14,18,6,24]), ((16,11,12),[23,25,12,22,16,4,14,18,6,1,0,2,8,17,11,24]),
    ((16,11,13),[23,25,13,3,12,22,16,4,14,18,6,1,5,17,11,24]), ((16,12,13),[23,16,22,12,24])
  ]
  have hall : cs.all (fun t => checkCyc (shEdge t.1) t.2) = true := by rfl
  have hkeys_eq : cs.map Prod.fst = [(5,8,9), (5,9,10), (5,11,12), (5,11,13), (5,12,13), (5,14,15), (5,14,16), (5,15,16), (6,8,9), (6,9,10), (6,11,12), (6,11,13), (6,12,13), (6,14,15), (6,14,16), (6,15,16), (11,5,6), (11,6,7), (11,14,15), (11,14,16), (12,5,6), (12,6,7), (12,14,15), (12,14,16), (13,5,6), (13,6,7), (13,14,15), (13,14,16), (14,5,6), (14,6,7), (14,8,9), (14,9,10), (14,11,12), (14,11,13), (14,12,13), (16,5,6), (16,6,7), (16,11,12), (16,11,13), (16,12,13)] := rfl
  rw [List.contains_eq_mem, decide_eq_true_iff, ← hkeys_eq, List.mem_map] at hkey
  obtain ⟨⟨k', cyc⟩, hmem, rfl⟩ := hkey
  have hchk := List.all_eq_true.mp hall (k', cyc) hmem
  simp only [checkCyc, Bool.and_eq_true] at hchk
  refine b2_no_cycle_of_check no4 no5 no8 no16 emb (shEdge k') ?_ cyc hchk.1.1 hchk.1.2 hchk.2 (fun i j _ _ h => hinj h)
  intro x y hxy
  have hsymm : ∀ u v : Fin 26, u.val ≤ v.val → shEdge k' u.val v.val = true → M.Adj (emb u) (emb v) := by
    intro u v huv h
    simp only [shEdge, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true] at h
    rcases h with hs | he
    · have hv23 : v.val < 23 := by
        simp only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
        omega
      have hu23 : u.val < 23 := by omega
      exact hskel ⟨u.val, hu23⟩ ⟨v.val, hv23⟩ (by
        dsimp only; rw [Nat.ble_eq.mpr huv]; simpa only [skelAdj, Nat.ble_eq.mpr huv, ↓reduceIte] using hs)
    · obtain ⟨_, _, _, h1, h2, h3, h4, h5⟩ := hk
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
      rcases he with (((⟨hu1, hv1⟩ | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩) | ⟨hu1, hv1⟩
      · convert h1 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · convert h2 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · convert h3 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · convert h4 using 1 <;> exact congrArg emb (Fin.ext (by omega))
      · convert h5 using 1 <;> exact congrArg emb (Fin.ext (by omega))
  rcases le_total x.val y.val with hle | hle
  · exact hsymm x y hle hxy
  · have hxy' : shEdge k' y.val x.val = true := by
      by_cases heq : x.val = y.val
      · simpa [heq] using hxy
      · have h1 : Nat.ble x.val y.val = false := by
          cases h : Nat.ble x.val y.val with
          | false => rfl
          | true => exfalso; have := Nat.ble_eq.mp h; omega
        have h2 : Nat.ble y.val x.val = true := Nat.ble_eq.mpr hle
        simpa only [shEdge, h1, h2, Bool.false_eq_true, ↓reduceIte] using hxy
    exact (hsymm y x hle hxy').symm

private lemma b2_symm_emb
    (emb : Fin 23 → V) (hinj : Function.Injective emb)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb a) (emb b))
    (gi : ℕ) (hgi : gi < 8) :
    ∃ emb' : Fin 23 → V, Function.Injective emb' ∧
      (∀ x : Fin 23, ∃ hx :
        (let swap1 (x : ℕ) : ℕ := if Nat.beq x 6 then 7 else if Nat.beq x 7 then 6 else if Nat.beq x 18 then 19 else if Nat.beq x 19 then 18 else x
         let swap2 (x : ℕ) : ℕ := if Nat.beq x 9 then 10 else if Nat.beq x 10 then 9 else if Nat.beq x 20 then 21 else if Nat.beq x 21 then 20 else x
         let swapB (x : ℕ) : ℕ :=
           if Nat.beq x 1 then 2 else if Nat.beq x 2 then 1 else if Nat.beq x 5 then 8 else if Nat.beq x 8 then 5
           else if Nat.beq x 6 then 9 else if Nat.beq x 9 then 6 else if Nat.beq x 7 then 10 else if Nat.beq x 10 then 7
           else if Nat.beq x 14 then 15 else if Nat.beq x 15 then 14 else if Nat.beq x 18 then 20 else if Nat.beq x 20 then 18
           else if Nat.beq x 19 then 21 else if Nat.beq x 21 then 19 else x
         if Nat.beq gi 0 then x.val else if Nat.beq gi 1 then swap1 x.val else if Nat.beq gi 2 then swap2 x.val
         else if Nat.beq gi 3 then swap2 (swap1 x.val) else if Nat.beq gi 4 then swapB x.val
         else if Nat.beq gi 5 then swapB (swap1 x.val) else if Nat.beq gi 6 then swapB (swap2 x.val)
         else swapB (swap2 (swap1 x.val))) < 23,
        emb' ⟨_, hx⟩ = emb x) ∧
      (∀ a b : Fin 23,
        (let u := if Nat.ble a.val b.val then a.val else b.val
         let v := if Nat.ble a.val b.val then b.val else a.val
         (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb' a) (emb' b)) ∧
      (∀ v : V, (∃ i : Fin 23, v = emb' i) ↔ (∃ i : Fin 23, v = emb i)) := by
  let swap1 (x : ℕ) : ℕ := if Nat.beq x 6 then 7 else if Nat.beq x 7 then 6 else if Nat.beq x 18 then 19 else if Nat.beq x 19 then 18 else x
  let swap2 (x : ℕ) : ℕ := if Nat.beq x 9 then 10 else if Nat.beq x 10 then 9 else if Nat.beq x 20 then 21 else if Nat.beq x 21 then 20 else x
  let swapB (x : ℕ) : ℕ :=
    if Nat.beq x 1 then 2 else if Nat.beq x 2 then 1 else if Nat.beq x 5 then 8 else if Nat.beq x 8 then 5
    else if Nat.beq x 6 then 9 else if Nat.beq x 9 then 6 else if Nat.beq x 7 then 10 else if Nat.beq x 10 then 7
    else if Nat.beq x 14 then 15 else if Nat.beq x 15 then 14 else if Nat.beq x 18 then 20 else if Nat.beq x 20 then 18
    else if Nat.beq x 19 then 21 else if Nat.beq x 21 then 19 else x
  let actV (gi x : ℕ) : ℕ :=
    if Nat.beq gi 0 then x else if Nat.beq gi 1 then swap1 x else if Nat.beq gi 2 then swap2 x
    else if Nat.beq gi 3 then swap2 (swap1 x) else if Nat.beq gi 4 then swapB x
    else if Nat.beq gi 5 then swapB (swap1 x) else if Nat.beq gi 6 then swapB (swap2 x)
    else swapB (swap2 (swap1 x))
  let invGi (k : ℕ) : ℕ := if Nat.beq k 5 then 6 else if Nat.beq k 6 then 5 else k
  let skelAdj : ℕ → ℕ → Bool := fun x y =>
    let u := if Nat.ble x y then x else y; let v := if Nat.ble x y then y else x
    (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)
  have hall_ok : (List.range 8).all (fun k =>
      (List.range 23).all (fun i =>
        Nat.blt (actV k i) 23 && Nat.blt (actV (invGi k) i) 23 &&
        Nat.beq (actV (invGi k) (actV k i)) i && Nat.beq (actV k (actV (invGi k) i)) i &&
        (List.range 23).all (fun j => !(skelAdj i j) || skelAdj (actV (invGi k) i) (actV (invGi k) j)))) = true := by decide
  have hk_ok := List.all_eq_true.mp hall_ok gi (List.mem_range.mpr hgi)
  have hi_ok : ∀ i : Fin 23,
      (actV gi i.val < 23 ∧ actV (invGi gi) i.val < 23 ∧
       actV (invGi gi) (actV gi i.val) = i.val ∧ actV gi (actV (invGi gi) i.val) = i.val) ∧
      (∀ j : Fin 23, skelAdj i.val j.val = true →
        skelAdj (actV (invGi gi) i.val) (actV (invGi gi) j.val) = true) := by
    intro i
    have h := List.all_eq_true.mp hk_ok i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    refine ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩, fun j hij => ?_⟩
    have hj := List.all_eq_true.mp h.2 j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', hij, Bool.true_eq_false, false_or] at hj
    exact hj
  refine ⟨fun i => emb ⟨actV (invGi gi) i.val, (hi_ok i).1.2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := Fin.mk.inj (hinj hij)
    have h2 := congrArg (actV gi) h1
    rw [(hi_ok i).1.2.2.2, (hi_ok j).1.2.2.2] at h2
    exact Fin.ext h2
  · intro x
    refine ⟨(hi_ok x).1.1, congrArg emb (Fin.ext (hi_ok x).1.2.2.1)⟩
  · intro a b hab
    exact hskel ⟨actV (invGi gi) a.val, (hi_ok a).1.2.1⟩
      ⟨actV (invGi gi) b.val, (hi_ok b).1.2.1⟩ ((hi_ok a).2 b hab)
  · intro v; constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨actV (invGi gi) i.val, (hi_ok i).1.2.1⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨⟨actV gi i.val, (hi_ok i).1.1⟩, congrArg emb (Fin.ext (hi_ok i).1.2.2.1).symm⟩

private lemma b2_disj_cov_0 :
    (([(0,5,9), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,9), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,11,14), (0,11,16), (0,12,14), (0,13,14), (0,13,16), (1,17,14), (1,17,16), (1,18,8), (1,18,9), (1,18,11), (1,18,12), (1,18,13), (1,22,5), (1,22,6)] : List (ℕ × ℕ × ℕ)).take 13).all (fun a => ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)] : List (ℕ × ℕ × ℕ)).all fun b =>
      let enc (c : ℕ × ℕ × ℕ) : ℕ := c.1 * 1000 + c.2.1 * 30 + c.2.2
      let keysByFirst (a : ℕ) : List ℕ := (if Nat.blt a 346 then (if Nat.blt a 189 then (if Nat.blt a 164 then (if Nat.blt a 162 then (if Nat.beq a 159 then [160,162,163,164,165,166,188,189,190,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,311,312,313,314,316,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1550,1551,1552,1553,1605,1606,1611,1612,1613,1635,1636,1641,1642,1643,1665,1666,1668,1669,1670] else []) else (if Nat.blt a 163 then (if Nat.beq a 162 then [163,164,166,189,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 163 then [164,165,166,189,191,192,193,195,196,253,254,255,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))) else (if Nat.blt a 165 then (if Nat.beq a 164 then [165,166,189,191,192,193,195,196,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.blt a 166 then (if Nat.beq a 165 then [166,189,191,192,193,195,196,254,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 166 then [189,191,192,193,195,196,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else [])))) else (if Nat.blt a 193 then (if Nat.blt a 191 then (if Nat.beq a 189 then [190,191,192,193,195,196,220,221,222,223,225,226,344,346,374,404,406,1524,1526,1548,1549,1550,1551,1552,1553,1578,1579,1580,1581,1582,1583,1665,1666,1667] else []) else (if Nat.blt a 192 then (if Nat.beq a 191 then [192,193,195,196,221,222,223,225,226,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 192 then [193,195,196,222,223,225,226,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []))) else (if Nat.blt a 196 then (if Nat.blt a 195 then (if Nat.beq a 193 then [195,196,223,225,226,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 195 then [196,225,226,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else [])) else (if Nat.blt a 344 then (if Nat.beq a 196 then [226,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 344 then [345,346,374,375,404,405,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))))) else (if Nat.blt a 1548 then (if Nat.blt a 406 then (if Nat.blt a 374 then (if Nat.beq a 346 then [374,404,406,1524,1548,1549,1551,1552,1553,1665,1666] else []) else (if Nat.blt a 404 then (if Nat.beq a 374 then [375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 404 then [405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))) else (if Nat.blt a 1524 then (if Nat.beq a 406 then [1526,1548,1549,1551,1552,1553,1665,1666] else []) else (if Nat.blt a 1526 then (if Nat.beq a 1524 then [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 1526 then [1548,1549,1551,1552,1553,1665,1666] else [])))) else (if Nat.blt a 1552 then (if Nat.blt a 1549 then (if Nat.beq a 1548 then [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.blt a 1551 then (if Nat.beq a 1549 then [1550,1551,1552,1553,1579,1580,1581,1582,1583,1606,1607,1611,1612,1613,1637,1641,1642,1643,1665,1666,1667,1668,1669,1670] else []) else (if Nat.beq a 1551 then [1552,1553,1581,1582,1583,1611,1612,1613,1665,1666,1667,1668,1669] else []))) else (if Nat.blt a 1665 then (if Nat.blt a 1553 then (if Nat.beq a 1552 then [1553,1582,1583,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 1553 then [1583,1613,1665,1666,1667,1668,1669] else [])) else (if Nat.blt a 1666 then (if Nat.beq a 1665 then [1666,1668,1669] else []) else (if Nat.beq a 1666 then [1667,1669] else []))))))
      let swap1 (x : ℕ) : ℕ := if Nat.beq x 6 then 7 else if Nat.beq x 7 then 6 else if Nat.beq x 18 then 19 else if Nat.beq x 19 then 18 else x
      let swap2 (x : ℕ) : ℕ := if Nat.beq x 9 then 10 else if Nat.beq x 10 then 9 else if Nat.beq x 20 then 21 else if Nat.beq x 21 then 20 else x
      let swapB (x : ℕ) : ℕ :=
        if Nat.beq x 1 then 2 else if Nat.beq x 2 then 1 else if Nat.beq x 5 then 8 else if Nat.beq x 8 then 5
        else if Nat.beq x 6 then 9 else if Nat.beq x 9 then 6 else if Nat.beq x 7 then 10 else if Nat.beq x 10 then 7
        else if Nat.beq x 14 then 15 else if Nat.beq x 15 then 14 else if Nat.beq x 18 then 20 else if Nat.beq x 20 then 18
        else if Nat.beq x 19 then 21 else if Nat.beq x 21 then 19 else x
      let actV (gi x : ℕ) : ℕ :=
        if Nat.beq gi 0 then x else if Nat.beq gi 1 then swap1 x else if Nat.beq gi 2 then swap2 x
        else if Nat.beq gi 3 then swap2 (swap1 x) else if Nat.beq gi 4 then swapB x
        else if Nat.beq gi 5 then swapB (swap1 x) else if Nat.beq gi 6 then swapB (swap2 x)
        else swapB (swap2 (swap1 x))
      let actE (gi : ℕ) (c : ℕ × ℕ × ℕ) : ℕ :=
        let u := actV gi c.2.1; let v := actV gi c.2.2
        if Nat.beq c.1 0 then (if Nat.ble u v then u * 30 + v else v * 30 + u) else 1000 + u * 30 + v
      let e1 := enc a; let e2 := enc b
      Nat.beq e1 e2 || b2_memNat (e1 * 2000 + e2) ([324165,326375,329524,330375,504254,506374,508374,511525,688406,690406,693526,813524,813525,3049525,3049526,3051526] : List ℕ) || b2_memNat (e2 * 2000 + e1) ([324165,326375,329524,330375,504254,506374,508374,511525,688406,690406,693526,813524,813525,3049525,3049526,3051526] : List ℕ) ||
      [0,1,2,3,4,5,6,7].any (fun gi =>
        let x := actE gi a; let y := actE gi b
        b2_memNat y (keysByFirst x) || b2_memNat x (keysByFirst y))) = true := by decide

private lemma b2_disj_cov_1 :
    (([(0,5,9), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,9), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,11,14), (0,11,16), (0,12,14), (0,13,14), (0,13,16), (1,17,14), (1,17,16), (1,18,8), (1,18,9), (1,18,11), (1,18,12), (1,18,13), (1,22,5), (1,22,6)] : List (ℕ × ℕ × ℕ)).drop 13).all (fun a => ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)] : List (ℕ × ℕ × ℕ)).all fun b =>
      let enc (c : ℕ × ℕ × ℕ) : ℕ := c.1 * 1000 + c.2.1 * 30 + c.2.2
      let keysByFirst (a : ℕ) : List ℕ := (if Nat.blt a 346 then (if Nat.blt a 189 then (if Nat.blt a 164 then (if Nat.blt a 162 then (if Nat.beq a 159 then [160,162,163,164,165,166,188,189,190,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,311,312,313,314,316,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1550,1551,1552,1553,1605,1606,1611,1612,1613,1635,1636,1641,1642,1643,1665,1666,1668,1669,1670] else []) else (if Nat.blt a 163 then (if Nat.beq a 162 then [163,164,166,189,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 163 then [164,165,166,189,191,192,193,195,196,253,254,255,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))) else (if Nat.blt a 165 then (if Nat.beq a 164 then [165,166,189,191,192,193,195,196,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.blt a 166 then (if Nat.beq a 165 then [166,189,191,192,193,195,196,254,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 166 then [189,191,192,193,195,196,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else [])))) else (if Nat.blt a 193 then (if Nat.blt a 191 then (if Nat.beq a 189 then [190,191,192,193,195,196,220,221,222,223,225,226,344,346,374,404,406,1524,1526,1548,1549,1550,1551,1552,1553,1578,1579,1580,1581,1582,1583,1665,1666,1667] else []) else (if Nat.blt a 192 then (if Nat.beq a 191 then [192,193,195,196,221,222,223,225,226,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 192 then [193,195,196,222,223,225,226,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []))) else (if Nat.blt a 196 then (if Nat.blt a 195 then (if Nat.beq a 193 then [195,196,223,225,226,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 195 then [196,225,226,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else [])) else (if Nat.blt a 344 then (if Nat.beq a 196 then [226,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 344 then [345,346,374,375,404,405,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))))) else (if Nat.blt a 1548 then (if Nat.blt a 406 then (if Nat.blt a 374 then (if Nat.beq a 346 then [374,404,406,1524,1548,1549,1551,1552,1553,1665,1666] else []) else (if Nat.blt a 404 then (if Nat.beq a 374 then [375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 404 then [405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))) else (if Nat.blt a 1524 then (if Nat.beq a 406 then [1526,1548,1549,1551,1552,1553,1665,1666] else []) else (if Nat.blt a 1526 then (if Nat.beq a 1524 then [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 1526 then [1548,1549,1551,1552,1553,1665,1666] else [])))) else (if Nat.blt a 1552 then (if Nat.blt a 1549 then (if Nat.beq a 1548 then [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.blt a 1551 then (if Nat.beq a 1549 then [1550,1551,1552,1553,1579,1580,1581,1582,1583,1606,1607,1611,1612,1613,1637,1641,1642,1643,1665,1666,1667,1668,1669,1670] else []) else (if Nat.beq a 1551 then [1552,1553,1581,1582,1583,1611,1612,1613,1665,1666,1667,1668,1669] else []))) else (if Nat.blt a 1665 then (if Nat.blt a 1553 then (if Nat.beq a 1552 then [1553,1582,1583,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 1553 then [1583,1613,1665,1666,1667,1668,1669] else [])) else (if Nat.blt a 1666 then (if Nat.beq a 1665 then [1666,1668,1669] else []) else (if Nat.beq a 1666 then [1667,1669] else []))))))
      let swap1 (x : ℕ) : ℕ := if Nat.beq x 6 then 7 else if Nat.beq x 7 then 6 else if Nat.beq x 18 then 19 else if Nat.beq x 19 then 18 else x
      let swap2 (x : ℕ) : ℕ := if Nat.beq x 9 then 10 else if Nat.beq x 10 then 9 else if Nat.beq x 20 then 21 else if Nat.beq x 21 then 20 else x
      let swapB (x : ℕ) : ℕ :=
        if Nat.beq x 1 then 2 else if Nat.beq x 2 then 1 else if Nat.beq x 5 then 8 else if Nat.beq x 8 then 5
        else if Nat.beq x 6 then 9 else if Nat.beq x 9 then 6 else if Nat.beq x 7 then 10 else if Nat.beq x 10 then 7
        else if Nat.beq x 14 then 15 else if Nat.beq x 15 then 14 else if Nat.beq x 18 then 20 else if Nat.beq x 20 then 18
        else if Nat.beq x 19 then 21 else if Nat.beq x 21 then 19 else x
      let actV (gi x : ℕ) : ℕ :=
        if Nat.beq gi 0 then x else if Nat.beq gi 1 then swap1 x else if Nat.beq gi 2 then swap2 x
        else if Nat.beq gi 3 then swap2 (swap1 x) else if Nat.beq gi 4 then swapB x
        else if Nat.beq gi 5 then swapB (swap1 x) else if Nat.beq gi 6 then swapB (swap2 x)
        else swapB (swap2 (swap1 x))
      let actE (gi : ℕ) (c : ℕ × ℕ × ℕ) : ℕ :=
        let u := actV gi c.2.1; let v := actV gi c.2.2
        if Nat.beq c.1 0 then (if Nat.ble u v then u * 30 + v else v * 30 + u) else 1000 + u * 30 + v
      let e1 := enc a; let e2 := enc b
      Nat.beq e1 e2 || b2_memNat (e1 * 2000 + e2) ([324165,326375,329524,330375,504254,506374,508374,511525,688406,690406,693526,813524,813525,3049525,3049526,3051526] : List ℕ) || b2_memNat (e2 * 2000 + e1) ([324165,326375,329524,330375,504254,506374,508374,511525,688406,690406,693526,813524,813525,3049525,3049526,3051526] : List ℕ) ||
      [0,1,2,3,4,5,6,7].any (fun gi =>
        let x := actE gi a; let y := actE gi b
        b2_memNat y (keysByFirst x) || b2_memNat x (keysByFirst y))) = true := by decide

private lemma b2_div2000 (x1 y1 x2 y2 : ℕ) (hy1 : y1 < 2000) (hy2 : y2 < 2000)
    (h : x1 * 2000 + y1 = x2 * 2000 + y2) : x1 = x2 ∧ y1 = y2 := ⟨by omega, by omega⟩


private lemma b2_chkgrp_0 :
    ([160,162].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([163,164].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([165,166].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([188,189].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_1 :
    ([190,191].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([192,193].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([195,196].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([252,253].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_2 :
    ([254,255].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([256,281].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([282,283].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([284,286].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_3 :
    ([311,312].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([313,314].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([316,344].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([345,346].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_4 :
    ([374,375].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([404,405].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([406,1524].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([1525,1526].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_5 :
    ([1548,1549].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([1550,1551].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([1552,1553].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([1605,1606].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_6 :
    ([1611,1612].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([1613,1635].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([1636,1641].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([1642,1643].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_7 :
    ([1665,1666].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([1668,1669].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([1670].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true) ∧ ([163,164].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_8 :
    ([166,189].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([191,192].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([193,195].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([196,252].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_9 :
    ([253,254].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([255,256].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([281,282].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([283,284].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_10 :
    ([286,344].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([345,346].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([374,375].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([404,405].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_11 :
    ([406,1524].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([1525,1526].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([1548,1549].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([1551,1552].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_12 :
    ([1553,1605].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([1606,1611].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([1612,1613].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([1665,1666].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_13 :
    ([1668,1669].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true) ∧ ([164,165].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([166,189].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([191,192].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_14 :
    ([193,195].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([196,253].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([254,255].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([256,281].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_15 :
    ([282,283].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([284,286].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([344,345].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([346,374].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_16 :
    ([404,405].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([406,1524].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([1525,1526].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([1548,1549].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_17 :
    ([1551,1552].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([1553,1605].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([1606,1611].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([1612,1613].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_18 :
    ([1665,1666].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([1668,1669].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true) ∧ ([165,166].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([189,191].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_19 :
    ([192,193].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([195,196].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([254,255].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([256,281].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_20 :
    ([282,283].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([284,286].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([344,345].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([346,374].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_21 :
    ([375,404].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([405,406].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([1525,1526].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([1548,1549].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_22 :
    ([1551,1552].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([1553,1605].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([1606,1611].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([1612,1613].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_23 :
    ([1665,1666].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([1668,1669].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true) ∧ ([166,189].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([191,192].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_24 :
    ([193,195].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([196,254].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([256,281].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([282,283].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_25 :
    ([284,286].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([344,345].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([346,374].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([404,405].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_26 :
    ([406,1524].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([1525,1526].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([1548,1549].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([1551,1552].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_27 :
    ([1553,1605].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([1606,1611].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([1612,1613].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([1665,1666].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_28 :
    ([1668,1669].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true) ∧ ([189,191].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([192,193].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([195,196].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_29 :
    ([256,281].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([282,283].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([284,286].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([344,345].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_30 :
    ([346,374].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([375,404].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([405,406].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([1524,1525].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_31 :
    ([1526,1548].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([1549,1551].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([1552,1553].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([1605,1606].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_32 :
    ([1611,1612].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([1613,1665].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([1666,1668].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) ∧ ([1669].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_33 :
    ([190,191].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([192,193].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([195,196].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([220,221].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_34 :
    ([222,223].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([225,226].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([344,346].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([374,404].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_35 :
    ([406,1524].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([1526,1548].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([1549,1550].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([1551,1552].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_36 :
    ([1553,1578].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([1579,1580].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([1581,1582].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([1583,1665].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_37 :
    ([1666,1667].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true) ∧ ([192,193].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([195,196].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([221,222].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_38 :
    ([223,225].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([226,281].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([282,283].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([284,286].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_39 :
    ([344,345].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([346,374].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([375,404].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([405,406].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_40 :
    ([1524,1525].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([1526,1548].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([1549,1551].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([1552,1553].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_41 :
    ([1578,1579].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([1581,1582].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([1583,1605].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([1606,1607].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_42 :
    ([1611,1612].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([1613,1665].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([1666,1667].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) ∧ ([1668,1669].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_43 :
    ([193,195].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([196,222].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([223,225].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([226,282].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_44 :
    ([283,284].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([286,344].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([345,346].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([374,375].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_45 :
    ([404,405].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([406,1524].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([1525,1526].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([1548,1549].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_46 :
    ([1551,1552].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([1553,1578].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([1579,1581].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([1582,1583].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_47 :
    ([1605,1606].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([1607,1611].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([1612,1613].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([1665,1666].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_48 :
    ([1667,1668].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([1669].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true) ∧ ([195,196].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([223,225].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_49 :
    ([226,283].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([284,286].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([344,345].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([346,374].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_50 :
    ([375,404].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([405,406].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([1524,1525].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([1526,1548].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_51 :
    ([1549,1551].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([1552,1553].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([1578,1579].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([1581,1582].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_52 :
    ([1583,1605].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([1606,1607].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([1611,1612].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([1613,1665].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_53 :
    ([1666,1667].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([1668,1669].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true) ∧ ([196,225].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([226,284].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_54 :
    ([286,344].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([345,346].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([374,375].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([404,405].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_55 :
    ([406,1524].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([1525,1526].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([1548,1549].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([1551,1552].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_56 :
    ([1553,1578].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([1579,1581].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([1582,1583].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([1605,1606].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_57 :
    ([1607,1611].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([1612,1613].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([1665,1666].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([1667,1668].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_58 :
    ([1669].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true) ∧ ([226,286].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([344,345].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([346,374].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_59 :
    ([375,404].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([405,406].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([1524,1525].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([1526,1548].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_60 :
    ([1549,1551].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([1552,1553].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([1578,1579].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([1581,1582].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_61 :
    ([1583,1605].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([1606,1607].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([1611,1612].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([1613,1665].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_62 :
    ([1666,1667].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([1668,1669].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true) ∧ ([345,346].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) ∧ ([374,375].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_63 :
    ([404,405].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) ∧ ([1524,1525].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) ∧ ([1526,1548].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) ∧ ([1549,1551].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_64 :
    ([1552,1553].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) ∧ ([1605,1606].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) ∧ ([1611,1612].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) ∧ ([1613,1665].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_65 :
    ([1666,1668].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) ∧ ([1669].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true) ∧ ([374,404].all (fun b => b2_memNat (346 * 2000 + b) b2_kE_0 || b2_memNat (346 * 2000 + b) b2_kE_100 || b2_memNat (346 * 2000 + b) b2_kE_200 || b2_memNat (346 * 2000 + b) b2_kE_300 || b2_memNat (346 * 2000 + b) b2_kE_400 || b2_memNat (346 * 2000 + b) b2_kE_500 || b2_memNat (346 * 2000 + b) b2_kE_600) = true) ∧ ([406,1524].all (fun b => b2_memNat (346 * 2000 + b) b2_kE_0 || b2_memNat (346 * 2000 + b) b2_kE_100 || b2_memNat (346 * 2000 + b) b2_kE_200 || b2_memNat (346 * 2000 + b) b2_kE_300 || b2_memNat (346 * 2000 + b) b2_kE_400 || b2_memNat (346 * 2000 + b) b2_kE_500 || b2_memNat (346 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_66 :
    ([1548,1549].all (fun b => b2_memNat (346 * 2000 + b) b2_kE_0 || b2_memNat (346 * 2000 + b) b2_kE_100 || b2_memNat (346 * 2000 + b) b2_kE_200 || b2_memNat (346 * 2000 + b) b2_kE_300 || b2_memNat (346 * 2000 + b) b2_kE_400 || b2_memNat (346 * 2000 + b) b2_kE_500 || b2_memNat (346 * 2000 + b) b2_kE_600) = true) ∧ ([1551,1552].all (fun b => b2_memNat (346 * 2000 + b) b2_kE_0 || b2_memNat (346 * 2000 + b) b2_kE_100 || b2_memNat (346 * 2000 + b) b2_kE_200 || b2_memNat (346 * 2000 + b) b2_kE_300 || b2_memNat (346 * 2000 + b) b2_kE_400 || b2_memNat (346 * 2000 + b) b2_kE_500 || b2_memNat (346 * 2000 + b) b2_kE_600) = true) ∧ ([1553,1665].all (fun b => b2_memNat (346 * 2000 + b) b2_kE_0 || b2_memNat (346 * 2000 + b) b2_kE_100 || b2_memNat (346 * 2000 + b) b2_kE_200 || b2_memNat (346 * 2000 + b) b2_kE_300 || b2_memNat (346 * 2000 + b) b2_kE_400 || b2_memNat (346 * 2000 + b) b2_kE_500 || b2_memNat (346 * 2000 + b) b2_kE_600) = true) ∧ ([1666].all (fun b => b2_memNat (346 * 2000 + b) b2_kE_0 || b2_memNat (346 * 2000 + b) b2_kE_100 || b2_memNat (346 * 2000 + b) b2_kE_200 || b2_memNat (346 * 2000 + b) b2_kE_300 || b2_memNat (346 * 2000 + b) b2_kE_400 || b2_memNat (346 * 2000 + b) b2_kE_500 || b2_memNat (346 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_67 :
    ([375,404].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) ∧ ([405,406].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) ∧ ([1524,1525].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) ∧ ([1526,1548].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_68 :
    ([1549,1551].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) ∧ ([1552,1553].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) ∧ ([1605,1606].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) ∧ ([1611,1612].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_69 :
    ([1613,1665].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) ∧ ([1666,1668].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) ∧ ([1669].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true) ∧ ([405,406].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_70 :
    ([1524,1525].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) ∧ ([1526,1548].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) ∧ ([1549,1551].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) ∧ ([1552,1553].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_71 :
    ([1605,1606].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) ∧ ([1611,1612].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) ∧ ([1613,1665].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) ∧ ([1666,1668].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_72 :
    ([1669].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true) ∧ ([1526,1548,1549,1551,1552,1553,1665,1666].all (fun b => b2_memNat (406 * 2000 + b) b2_kE_0 || b2_memNat (406 * 2000 + b) b2_kE_100 || b2_memNat (406 * 2000 + b) b2_kE_200 || b2_memNat (406 * 2000 + b) b2_kE_300 || b2_memNat (406 * 2000 + b) b2_kE_400 || b2_memNat (406 * 2000 + b) b2_kE_500 || b2_memNat (406 * 2000 + b) b2_kE_600) = true) ∧ ([1548,1549].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true) ∧ ([1551,1552].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_73 :
    ([1553,1605].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true) ∧ ([1606,1611].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true) ∧ ([1612,1613].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true) ∧ ([1665,1666].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_74 :
    ([1668,1669].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true) ∧ ([1548,1549,1551,1552,1553,1665,1666].all (fun b => b2_memNat (1526 * 2000 + b) b2_kE_0 || b2_memNat (1526 * 2000 + b) b2_kE_100 || b2_memNat (1526 * 2000 + b) b2_kE_200 || b2_memNat (1526 * 2000 + b) b2_kE_300 || b2_memNat (1526 * 2000 + b) b2_kE_400 || b2_memNat (1526 * 2000 + b) b2_kE_500 || b2_memNat (1526 * 2000 + b) b2_kE_600) = true) ∧ ([1549,1551].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) ∧ ([1552,1553].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_75 :
    ([1578,1579].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) ∧ ([1581,1582].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) ∧ ([1583,1605].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) ∧ ([1606,1607].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_76 :
    ([1611,1612].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) ∧ ([1613,1665].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) ∧ ([1666,1667].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) ∧ ([1668,1669].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_77 :
    ([1550,1551].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) ∧ ([1552,1553].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) ∧ ([1579,1580].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) ∧ ([1581,1582].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_78 :
    ([1583,1606].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) ∧ ([1607,1611].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) ∧ ([1612,1613].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) ∧ ([1637,1641].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_79 :
    ([1642,1643].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) ∧ ([1665,1666].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) ∧ ([1667,1668].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) ∧ ([1669,1670].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_80 :
    ([1552,1553].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true) ∧ ([1581,1582].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true) ∧ ([1583,1611].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true) ∧ ([1612,1613].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_81 :
    ([1665,1666].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true) ∧ ([1667,1668].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true) ∧ ([1669].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true) ∧ ([1553,1582,1583,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (1552 * 2000 + b) b2_kE_0 || b2_memNat (1552 * 2000 + b) b2_kE_100 || b2_memNat (1552 * 2000 + b) b2_kE_200 || b2_memNat (1552 * 2000 + b) b2_kE_300 || b2_memNat (1552 * 2000 + b) b2_kE_400 || b2_memNat (1552 * 2000 + b) b2_kE_500 || b2_memNat (1552 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals decide

private lemma b2_chkgrp_82 :
    ([1583,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (1553 * 2000 + b) b2_kE_0 || b2_memNat (1553 * 2000 + b) b2_kE_100 || b2_memNat (1553 * 2000 + b) b2_kE_200 || b2_memNat (1553 * 2000 + b) b2_kE_300 || b2_memNat (1553 * 2000 + b) b2_kE_400 || b2_memNat (1553 * 2000 + b) b2_kE_500 || b2_memNat (1553 * 2000 + b) b2_kE_600) = true) ∧ ([1666,1668,1669].all (fun b => b2_memNat (1665 * 2000 + b) b2_kE_0 || b2_memNat (1665 * 2000 + b) b2_kE_100 || b2_memNat (1665 * 2000 + b) b2_kE_200 || b2_memNat (1665 * 2000 + b) b2_kE_300 || b2_memNat (1665 * 2000 + b) b2_kE_400 || b2_memNat (1665 * 2000 + b) b2_kE_500 || b2_memNat (1665 * 2000 + b) b2_kE_600) = true) ∧ ([1667,1669].all (fun b => b2_memNat (1666 * 2000 + b) b2_kE_0 || b2_memNat (1666 * 2000 + b) b2_kE_100 || b2_memNat (1666 * 2000 + b) b2_kE_200 || b2_memNat (1666 * 2000 + b) b2_kE_300 || b2_memNat (1666 * 2000 + b) b2_kE_400 || b2_memNat (1666 * 2000 + b) b2_kE_500 || b2_memNat (1666 * 2000 + b) b2_kE_600) = true) := by
    refine ⟨?_, ?_, ?_⟩
    all_goals decide

private lemma b2_split_0 : [160,162,163,164,165,166,188,189,190,191] = [160,162] ++ [163,164] ++ [165,166] ++ [188,189] ++ [190,191] := rfl
private lemma b2_split_1 : [192,193,195,196,252,253,254,255,256,281] = [192,193] ++ [195,196] ++ [252,253] ++ [254,255] ++ [256,281] := rfl
private lemma b2_split_2 : [282,283,284,286,311,312,313,314,316,344] = [282,283] ++ [284,286] ++ [311,312] ++ [313,314] ++ [316,344] := rfl
private lemma b2_split_3 : [345,346,374,375,404,405,406,1524,1525,1526] = [345,346] ++ [374,375] ++ [404,405] ++ [406,1524] ++ [1525,1526] := rfl
private lemma b2_split_4 : [1548,1549,1550,1551,1552,1553,1605,1606,1611,1612] = [1548,1549] ++ [1550,1551] ++ [1552,1553] ++ [1605,1606] ++ [1611,1612] := rfl
private lemma b2_split_5 : [1613,1635,1636,1641,1642,1643,1665,1666,1668,1669] = [1613,1635] ++ [1636,1641] ++ [1642,1643] ++ [1665,1666] ++ [1668,1669] := rfl
private lemma b2_split_6 : [160,162,163,164,165,166,188,189,190,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,311,312,313,314,316,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1550,1551,1552,1553,1605,1606,1611,1612,1613,1635,1636,1641,1642,1643,1665,1666,1668,1669,1670] = [160,162,163,164,165,166,188,189,190,191] ++ [192,193,195,196,252,253,254,255,256,281] ++ [282,283,284,286,311,312,313,314,316,344] ++ [345,346,374,375,404,405,406,1524,1525,1526] ++ [1548,1549,1550,1551,1552,1553,1605,1606,1611,1612] ++ [1613,1635,1636,1641,1642,1643,1665,1666,1668,1669] ++ [1670] := rfl
private lemma b2_split_7 : [163,164,166,189,191,192,193,195,196,252] = [163,164] ++ [166,189] ++ [191,192] ++ [193,195] ++ [196,252] := rfl
private lemma b2_split_8 : [253,254,255,256,281,282,283,284,286,344] = [253,254] ++ [255,256] ++ [281,282] ++ [283,284] ++ [286,344] := rfl
private lemma b2_split_9 : [345,346,374,375,404,405,406,1524,1525,1526] = [345,346] ++ [374,375] ++ [404,405] ++ [406,1524] ++ [1525,1526] := rfl
private lemma b2_split_10 : [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613] = [1548,1549] ++ [1551,1552] ++ [1553,1605] ++ [1606,1611] ++ [1612,1613] := rfl
private lemma b2_split_11 : [1665,1666,1668,1669] = [1665,1666] ++ [1668,1669] := rfl
private lemma b2_split_12 : [163,164,166,189,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [163,164,166,189,191,192,193,195,196,252] ++ [253,254,255,256,281,282,283,284,286,344] ++ [345,346,374,375,404,405,406,1524,1525,1526] ++ [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613] ++ [1665,1666,1668,1669] := rfl
private lemma b2_split_13 : [164,165,166,189,191,192,193,195,196,253] = [164,165] ++ [166,189] ++ [191,192] ++ [193,195] ++ [196,253] := rfl
private lemma b2_split_14 : [254,255,256,281,282,283,284,286,344,345] = [254,255] ++ [256,281] ++ [282,283] ++ [284,286] ++ [344,345] := rfl
private lemma b2_split_15 : [346,374,404,405,406,1524,1525,1526,1548,1549] = [346,374] ++ [404,405] ++ [406,1524] ++ [1525,1526] ++ [1548,1549] := rfl
private lemma b2_split_16 : [1551,1552,1553,1605,1606,1611,1612,1613,1665,1666] = [1551,1552] ++ [1553,1605] ++ [1606,1611] ++ [1612,1613] ++ [1665,1666] := rfl
private lemma b2_split_17 : [164,165,166,189,191,192,193,195,196,253,254,255,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [164,165,166,189,191,192,193,195,196,253] ++ [254,255,256,281,282,283,284,286,344,345] ++ [346,374,404,405,406,1524,1525,1526,1548,1549] ++ [1551,1552,1553,1605,1606,1611,1612,1613,1665,1666] ++ [1668,1669] := rfl
private lemma b2_split_18 : [165,166,189,191,192,193,195,196,254,255] = [165,166] ++ [189,191] ++ [192,193] ++ [195,196] ++ [254,255] := rfl
private lemma b2_split_19 : [256,281,282,283,284,286,344,345,346,374] = [256,281] ++ [282,283] ++ [284,286] ++ [344,345] ++ [346,374] := rfl
private lemma b2_split_20 : [375,404,405,406,1525,1526,1548,1549,1551,1552] = [375,404] ++ [405,406] ++ [1525,1526] ++ [1548,1549] ++ [1551,1552] := rfl
private lemma b2_split_21 : [1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [1553,1605] ++ [1606,1611] ++ [1612,1613] ++ [1665,1666] ++ [1668,1669] := rfl
private lemma b2_split_22 : [165,166,189,191,192,193,195,196,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [165,166,189,191,192,193,195,196,254,255] ++ [256,281,282,283,284,286,344,345,346,374] ++ [375,404,405,406,1525,1526,1548,1549,1551,1552] ++ [1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] := rfl
private lemma b2_split_23 : [166,189,191,192,193,195,196,254,256,281] = [166,189] ++ [191,192] ++ [193,195] ++ [196,254] ++ [256,281] := rfl
private lemma b2_split_24 : [282,283,284,286,344,345,346,374,404,405] = [282,283] ++ [284,286] ++ [344,345] ++ [346,374] ++ [404,405] := rfl
private lemma b2_split_25 : [406,1524,1525,1526,1548,1549,1551,1552,1553,1605] = [406,1524] ++ [1525,1526] ++ [1548,1549] ++ [1551,1552] ++ [1553,1605] := rfl
private lemma b2_split_26 : [1606,1611,1612,1613,1665,1666,1668,1669] = [1606,1611] ++ [1612,1613] ++ [1665,1666] ++ [1668,1669] := rfl
private lemma b2_split_27 : [166,189,191,192,193,195,196,254,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [166,189,191,192,193,195,196,254,256,281] ++ [282,283,284,286,344,345,346,374,404,405] ++ [406,1524,1525,1526,1548,1549,1551,1552,1553,1605] ++ [1606,1611,1612,1613,1665,1666,1668,1669] := rfl
private lemma b2_split_28 : [189,191,192,193,195,196,256,281,282,283] = [189,191] ++ [192,193] ++ [195,196] ++ [256,281] ++ [282,283] := rfl
private lemma b2_split_29 : [284,286,344,345,346,374,375,404,405,406] = [284,286] ++ [344,345] ++ [346,374] ++ [375,404] ++ [405,406] := rfl
private lemma b2_split_30 : [1524,1525,1526,1548,1549,1551,1552,1553,1605,1606] = [1524,1525] ++ [1526,1548] ++ [1549,1551] ++ [1552,1553] ++ [1605,1606] := rfl
private lemma b2_split_31 : [1611,1612,1613,1665,1666,1668,1669] = [1611,1612] ++ [1613,1665] ++ [1666,1668] ++ [1669] := rfl
private lemma b2_split_32 : [189,191,192,193,195,196,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [189,191,192,193,195,196,256,281,282,283] ++ [284,286,344,345,346,374,375,404,405,406] ++ [1524,1525,1526,1548,1549,1551,1552,1553,1605,1606] ++ [1611,1612,1613,1665,1666,1668,1669] := rfl
private lemma b2_split_33 : [190,191,192,193,195,196,220,221,222,223] = [190,191] ++ [192,193] ++ [195,196] ++ [220,221] ++ [222,223] := rfl
private lemma b2_split_34 : [225,226,344,346,374,404,406,1524,1526,1548] = [225,226] ++ [344,346] ++ [374,404] ++ [406,1524] ++ [1526,1548] := rfl
private lemma b2_split_35 : [1549,1550,1551,1552,1553,1578,1579,1580,1581,1582] = [1549,1550] ++ [1551,1552] ++ [1553,1578] ++ [1579,1580] ++ [1581,1582] := rfl
private lemma b2_split_36 : [1583,1665,1666,1667] = [1583,1665] ++ [1666,1667] := rfl
private lemma b2_split_37 : [190,191,192,193,195,196,220,221,222,223,225,226,344,346,374,404,406,1524,1526,1548,1549,1550,1551,1552,1553,1578,1579,1580,1581,1582,1583,1665,1666,1667] = [190,191,192,193,195,196,220,221,222,223] ++ [225,226,344,346,374,404,406,1524,1526,1548] ++ [1549,1550,1551,1552,1553,1578,1579,1580,1581,1582] ++ [1583,1665,1666,1667] := rfl
private lemma b2_split_38 : [192,193,195,196,221,222,223,225,226,281] = [192,193] ++ [195,196] ++ [221,222] ++ [223,225] ++ [226,281] := rfl
private lemma b2_split_39 : [282,283,284,286,344,345,346,374,375,404] = [282,283] ++ [284,286] ++ [344,345] ++ [346,374] ++ [375,404] := rfl
private lemma b2_split_40 : [405,406,1524,1525,1526,1548,1549,1551,1552,1553] = [405,406] ++ [1524,1525] ++ [1526,1548] ++ [1549,1551] ++ [1552,1553] := rfl
private lemma b2_split_41 : [1578,1579,1581,1582,1583,1605,1606,1607,1611,1612] = [1578,1579] ++ [1581,1582] ++ [1583,1605] ++ [1606,1607] ++ [1611,1612] := rfl
private lemma b2_split_42 : [1613,1665,1666,1667,1668,1669] = [1613,1665] ++ [1666,1667] ++ [1668,1669] := rfl
private lemma b2_split_43 : [192,193,195,196,221,222,223,225,226,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] = [192,193,195,196,221,222,223,225,226,281] ++ [282,283,284,286,344,345,346,374,375,404] ++ [405,406,1524,1525,1526,1548,1549,1551,1552,1553] ++ [1578,1579,1581,1582,1583,1605,1606,1607,1611,1612] ++ [1613,1665,1666,1667,1668,1669] := rfl
private lemma b2_split_44 : [193,195,196,222,223,225,226,282,283,284] = [193,195] ++ [196,222] ++ [223,225] ++ [226,282] ++ [283,284] := rfl
private lemma b2_split_45 : [286,344,345,346,374,375,404,405,406,1524] = [286,344] ++ [345,346] ++ [374,375] ++ [404,405] ++ [406,1524] := rfl
private lemma b2_split_46 : [1525,1526,1548,1549,1551,1552,1553,1578,1579,1581] = [1525,1526] ++ [1548,1549] ++ [1551,1552] ++ [1553,1578] ++ [1579,1581] := rfl
private lemma b2_split_47 : [1582,1583,1605,1606,1607,1611,1612,1613,1665,1666] = [1582,1583] ++ [1605,1606] ++ [1607,1611] ++ [1612,1613] ++ [1665,1666] := rfl
private lemma b2_split_48 : [1667,1668,1669] = [1667,1668] ++ [1669] := rfl
private lemma b2_split_49 : [193,195,196,222,223,225,226,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] = [193,195,196,222,223,225,226,282,283,284] ++ [286,344,345,346,374,375,404,405,406,1524] ++ [1525,1526,1548,1549,1551,1552,1553,1578,1579,1581] ++ [1582,1583,1605,1606,1607,1611,1612,1613,1665,1666] ++ [1667,1668,1669] := rfl
private lemma b2_split_50 : [195,196,223,225,226,283,284,286,344,345] = [195,196] ++ [223,225] ++ [226,283] ++ [284,286] ++ [344,345] := rfl
private lemma b2_split_51 : [346,374,375,404,405,406,1524,1525,1526,1548] = [346,374] ++ [375,404] ++ [405,406] ++ [1524,1525] ++ [1526,1548] := rfl
private lemma b2_split_52 : [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605] = [1549,1551] ++ [1552,1553] ++ [1578,1579] ++ [1581,1582] ++ [1583,1605] := rfl
private lemma b2_split_53 : [1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] = [1606,1607] ++ [1611,1612] ++ [1613,1665] ++ [1666,1667] ++ [1668,1669] := rfl
private lemma b2_split_54 : [195,196,223,225,226,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] = [195,196,223,225,226,283,284,286,344,345] ++ [346,374,375,404,405,406,1524,1525,1526,1548] ++ [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605] ++ [1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] := rfl
private lemma b2_split_55 : [196,225,226,284,286,344,345,346,374,375] = [196,225] ++ [226,284] ++ [286,344] ++ [345,346] ++ [374,375] := rfl
private lemma b2_split_56 : [404,405,406,1524,1525,1526,1548,1549,1551,1552] = [404,405] ++ [406,1524] ++ [1525,1526] ++ [1548,1549] ++ [1551,1552] := rfl
private lemma b2_split_57 : [1553,1578,1579,1581,1582,1583,1605,1606,1607,1611] = [1553,1578] ++ [1579,1581] ++ [1582,1583] ++ [1605,1606] ++ [1607,1611] := rfl
private lemma b2_split_58 : [1612,1613,1665,1666,1667,1668,1669] = [1612,1613] ++ [1665,1666] ++ [1667,1668] ++ [1669] := rfl
private lemma b2_split_59 : [196,225,226,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] = [196,225,226,284,286,344,345,346,374,375] ++ [404,405,406,1524,1525,1526,1548,1549,1551,1552] ++ [1553,1578,1579,1581,1582,1583,1605,1606,1607,1611] ++ [1612,1613,1665,1666,1667,1668,1669] := rfl
private lemma b2_split_60 : [226,286,344,345,346,374,375,404,405,406] = [226,286] ++ [344,345] ++ [346,374] ++ [375,404] ++ [405,406] := rfl
private lemma b2_split_61 : [1524,1525,1526,1548,1549,1551,1552,1553,1578,1579] = [1524,1525] ++ [1526,1548] ++ [1549,1551] ++ [1552,1553] ++ [1578,1579] := rfl
private lemma b2_split_62 : [1581,1582,1583,1605,1606,1607,1611,1612,1613,1665] = [1581,1582] ++ [1583,1605] ++ [1606,1607] ++ [1611,1612] ++ [1613,1665] := rfl
private lemma b2_split_63 : [1666,1667,1668,1669] = [1666,1667] ++ [1668,1669] := rfl
private lemma b2_split_64 : [226,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] = [226,286,344,345,346,374,375,404,405,406] ++ [1524,1525,1526,1548,1549,1551,1552,1553,1578,1579] ++ [1581,1582,1583,1605,1606,1607,1611,1612,1613,1665] ++ [1666,1667,1668,1669] := rfl
private lemma b2_split_65 : [345,346,374,375,404,405,1524,1525,1526,1548] = [345,346] ++ [374,375] ++ [404,405] ++ [1524,1525] ++ [1526,1548] := rfl
private lemma b2_split_66 : [1549,1551,1552,1553,1605,1606,1611,1612,1613,1665] = [1549,1551] ++ [1552,1553] ++ [1605,1606] ++ [1611,1612] ++ [1613,1665] := rfl
private lemma b2_split_67 : [1666,1668,1669] = [1666,1668] ++ [1669] := rfl
private lemma b2_split_68 : [345,346,374,375,404,405,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [345,346,374,375,404,405,1524,1525,1526,1548] ++ [1549,1551,1552,1553,1605,1606,1611,1612,1613,1665] ++ [1666,1668,1669] := rfl
private lemma b2_split_69 : [374,404,406,1524,1548,1549,1551,1552,1553,1665] = [374,404] ++ [406,1524] ++ [1548,1549] ++ [1551,1552] ++ [1553,1665] := rfl
private lemma b2_split_70 : [374,404,406,1524,1548,1549,1551,1552,1553,1665,1666] = [374,404,406,1524,1548,1549,1551,1552,1553,1665] ++ [1666] := rfl
private lemma b2_split_71 : [375,404,405,406,1524,1525,1526,1548,1549,1551] = [375,404] ++ [405,406] ++ [1524,1525] ++ [1526,1548] ++ [1549,1551] := rfl
private lemma b2_split_72 : [1552,1553,1605,1606,1611,1612,1613,1665,1666,1668] = [1552,1553] ++ [1605,1606] ++ [1611,1612] ++ [1613,1665] ++ [1666,1668] := rfl
private lemma b2_split_73 : [375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [375,404,405,406,1524,1525,1526,1548,1549,1551] ++ [1552,1553,1605,1606,1611,1612,1613,1665,1666,1668] ++ [1669] := rfl
private lemma b2_split_74 : [405,406,1524,1525,1526,1548,1549,1551,1552,1553] = [405,406] ++ [1524,1525] ++ [1526,1548] ++ [1549,1551] ++ [1552,1553] := rfl
private lemma b2_split_75 : [1605,1606,1611,1612,1613,1665,1666,1668,1669] = [1605,1606] ++ [1611,1612] ++ [1613,1665] ++ [1666,1668] ++ [1669] := rfl
private lemma b2_split_76 : [405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [405,406,1524,1525,1526,1548,1549,1551,1552,1553] ++ [1605,1606,1611,1612,1613,1665,1666,1668,1669] := rfl
private lemma b2_split_77 : [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613] = [1548,1549] ++ [1551,1552] ++ [1553,1605] ++ [1606,1611] ++ [1612,1613] := rfl
private lemma b2_split_78 : [1665,1666,1668,1669] = [1665,1666] ++ [1668,1669] := rfl
private lemma b2_split_79 : [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] = [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613] ++ [1665,1666,1668,1669] := rfl
private lemma b2_split_80 : [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605] = [1549,1551] ++ [1552,1553] ++ [1578,1579] ++ [1581,1582] ++ [1583,1605] := rfl
private lemma b2_split_81 : [1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] = [1606,1607] ++ [1611,1612] ++ [1613,1665] ++ [1666,1667] ++ [1668,1669] := rfl
private lemma b2_split_82 : [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] = [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605] ++ [1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] := rfl
private lemma b2_split_83 : [1550,1551,1552,1553,1579,1580,1581,1582,1583,1606] = [1550,1551] ++ [1552,1553] ++ [1579,1580] ++ [1581,1582] ++ [1583,1606] := rfl
private lemma b2_split_84 : [1607,1611,1612,1613,1637,1641,1642,1643,1665,1666] = [1607,1611] ++ [1612,1613] ++ [1637,1641] ++ [1642,1643] ++ [1665,1666] := rfl
private lemma b2_split_85 : [1667,1668,1669,1670] = [1667,1668] ++ [1669,1670] := rfl
private lemma b2_split_86 : [1550,1551,1552,1553,1579,1580,1581,1582,1583,1606,1607,1611,1612,1613,1637,1641,1642,1643,1665,1666,1667,1668,1669,1670] = [1550,1551,1552,1553,1579,1580,1581,1582,1583,1606] ++ [1607,1611,1612,1613,1637,1641,1642,1643,1665,1666] ++ [1667,1668,1669,1670] := rfl
private lemma b2_split_87 : [1552,1553,1581,1582,1583,1611,1612,1613,1665,1666] = [1552,1553] ++ [1581,1582] ++ [1583,1611] ++ [1612,1613] ++ [1665,1666] := rfl
private lemma b2_split_88 : [1667,1668,1669] = [1667,1668] ++ [1669] := rfl
private lemma b2_split_89 : [1552,1553,1581,1582,1583,1611,1612,1613,1665,1666,1667,1668,1669] = [1552,1553,1581,1582,1583,1611,1612,1613,1665,1666] ++ [1667,1668,1669] := rfl

private lemma b2_comb_hlinkE_159_c0 :
    [160,162,163,164,165,166,188,189,190,191].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_0
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_0.1, b2_chkgrp_0.2.1⟩, b2_chkgrp_0.2.2.1⟩, b2_chkgrp_0.2.2.2⟩, b2_chkgrp_1.1⟩

private lemma b2_comb_hlinkE_159_c1 :
    [192,193,195,196,252,253,254,255,256,281].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_1
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_1.2.1, b2_chkgrp_1.2.2.1⟩, b2_chkgrp_1.2.2.2⟩, b2_chkgrp_2.1⟩, b2_chkgrp_2.2.1⟩

private lemma b2_comb_hlinkE_159_c2 :
    [282,283,284,286,311,312,313,314,316,344].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_2
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_2.2.2.1, b2_chkgrp_2.2.2.2⟩, b2_chkgrp_3.1⟩, b2_chkgrp_3.2.1⟩, b2_chkgrp_3.2.2.1⟩

private lemma b2_comb_hlinkE_159_c3 :
    [345,346,374,375,404,405,406,1524,1525,1526].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_3
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_3.2.2.2, b2_chkgrp_4.1⟩, b2_chkgrp_4.2.1⟩, b2_chkgrp_4.2.2.1⟩, b2_chkgrp_4.2.2.2⟩

private lemma b2_comb_hlinkE_159_c4 :
    [1548,1549,1550,1551,1552,1553,1605,1606,1611,1612].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_4
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_5.1, b2_chkgrp_5.2.1⟩, b2_chkgrp_5.2.2.1⟩, b2_chkgrp_5.2.2.2⟩, b2_chkgrp_6.1⟩

private lemma b2_comb_hlinkE_159_c5 :
    [1613,1635,1636,1641,1642,1643,1665,1666,1668,1669].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_5
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_6.2.1, b2_chkgrp_6.2.2.1⟩, b2_chkgrp_6.2.2.2⟩, b2_chkgrp_7.1⟩, b2_chkgrp_7.2.1⟩

private lemma b2_comb_hlinkE_159 :
    [160,162,163,164,165,166,188,189,190,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,311,312,313,314,316,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1550,1551,1552,1553,1605,1606,1611,1612,1613,1635,1636,1641,1642,1643,1665,1666,1668,1669,1670].all (fun b => b2_memNat (159 * 2000 + b) b2_kE_0 || b2_memNat (159 * 2000 + b) b2_kE_100 || b2_memNat (159 * 2000 + b) b2_kE_200 || b2_memNat (159 * 2000 + b) b2_kE_300 || b2_memNat (159 * 2000 + b) b2_kE_400 || b2_memNat (159 * 2000 + b) b2_kE_500 || b2_memNat (159 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_6
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨b2_comb_hlinkE_159_c0, b2_comb_hlinkE_159_c1⟩, b2_comb_hlinkE_159_c2⟩, b2_comb_hlinkE_159_c3⟩, b2_comb_hlinkE_159_c4⟩, b2_comb_hlinkE_159_c5⟩, b2_chkgrp_7.2.2.1⟩

private lemma b2_comb_hlinkE_162_c0 :
    [163,164,166,189,191,192,193,195,196,252].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_7
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_7.2.2.2, b2_chkgrp_8.1⟩, b2_chkgrp_8.2.1⟩, b2_chkgrp_8.2.2.1⟩, b2_chkgrp_8.2.2.2⟩

private lemma b2_comb_hlinkE_162_c1 :
    [253,254,255,256,281,282,283,284,286,344].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_8
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_9.1, b2_chkgrp_9.2.1⟩, b2_chkgrp_9.2.2.1⟩, b2_chkgrp_9.2.2.2⟩, b2_chkgrp_10.1⟩

private lemma b2_comb_hlinkE_162_c2 :
    [345,346,374,375,404,405,406,1524,1525,1526].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_9
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_10.2.1, b2_chkgrp_10.2.2.1⟩, b2_chkgrp_10.2.2.2⟩, b2_chkgrp_11.1⟩, b2_chkgrp_11.2.1⟩

private lemma b2_comb_hlinkE_162_c3 :
    [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_10
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_11.2.2.1, b2_chkgrp_11.2.2.2⟩, b2_chkgrp_12.1⟩, b2_chkgrp_12.2.1⟩, b2_chkgrp_12.2.2.1⟩

private lemma b2_comb_hlinkE_162_c4 :
    [1665,1666,1668,1669].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_11
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_chkgrp_12.2.2.2, b2_chkgrp_13.1⟩

private lemma b2_comb_hlinkE_162 :
    [163,164,166,189,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (162 * 2000 + b) b2_kE_0 || b2_memNat (162 * 2000 + b) b2_kE_100 || b2_memNat (162 * 2000 + b) b2_kE_200 || b2_memNat (162 * 2000 + b) b2_kE_300 || b2_memNat (162 * 2000 + b) b2_kE_400 || b2_memNat (162 * 2000 + b) b2_kE_500 || b2_memNat (162 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_12
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_comb_hlinkE_162_c0, b2_comb_hlinkE_162_c1⟩, b2_comb_hlinkE_162_c2⟩, b2_comb_hlinkE_162_c3⟩, b2_comb_hlinkE_162_c4⟩

private lemma b2_comb_hlinkE_163_c0 :
    [164,165,166,189,191,192,193,195,196,253].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_13
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_13.2.1, b2_chkgrp_13.2.2.1⟩, b2_chkgrp_13.2.2.2⟩, b2_chkgrp_14.1⟩, b2_chkgrp_14.2.1⟩

private lemma b2_comb_hlinkE_163_c1 :
    [254,255,256,281,282,283,284,286,344,345].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_14
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_14.2.2.1, b2_chkgrp_14.2.2.2⟩, b2_chkgrp_15.1⟩, b2_chkgrp_15.2.1⟩, b2_chkgrp_15.2.2.1⟩

private lemma b2_comb_hlinkE_163_c2 :
    [346,374,404,405,406,1524,1525,1526,1548,1549].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_15
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_15.2.2.2, b2_chkgrp_16.1⟩, b2_chkgrp_16.2.1⟩, b2_chkgrp_16.2.2.1⟩, b2_chkgrp_16.2.2.2⟩

private lemma b2_comb_hlinkE_163_c3 :
    [1551,1552,1553,1605,1606,1611,1612,1613,1665,1666].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_16
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_17.1, b2_chkgrp_17.2.1⟩, b2_chkgrp_17.2.2.1⟩, b2_chkgrp_17.2.2.2⟩, b2_chkgrp_18.1⟩

private lemma b2_comb_hlinkE_163 :
    [164,165,166,189,191,192,193,195,196,253,254,255,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (163 * 2000 + b) b2_kE_0 || b2_memNat (163 * 2000 + b) b2_kE_100 || b2_memNat (163 * 2000 + b) b2_kE_200 || b2_memNat (163 * 2000 + b) b2_kE_300 || b2_memNat (163 * 2000 + b) b2_kE_400 || b2_memNat (163 * 2000 + b) b2_kE_500 || b2_memNat (163 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_17
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_comb_hlinkE_163_c0, b2_comb_hlinkE_163_c1⟩, b2_comb_hlinkE_163_c2⟩, b2_comb_hlinkE_163_c3⟩, b2_chkgrp_18.2.1⟩

private lemma b2_comb_hlinkE_164_c0 :
    [165,166,189,191,192,193,195,196,254,255].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_18
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_18.2.2.1, b2_chkgrp_18.2.2.2⟩, b2_chkgrp_19.1⟩, b2_chkgrp_19.2.1⟩, b2_chkgrp_19.2.2.1⟩

private lemma b2_comb_hlinkE_164_c1 :
    [256,281,282,283,284,286,344,345,346,374].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_19
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_19.2.2.2, b2_chkgrp_20.1⟩, b2_chkgrp_20.2.1⟩, b2_chkgrp_20.2.2.1⟩, b2_chkgrp_20.2.2.2⟩

private lemma b2_comb_hlinkE_164_c2 :
    [375,404,405,406,1525,1526,1548,1549,1551,1552].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_20
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_21.1, b2_chkgrp_21.2.1⟩, b2_chkgrp_21.2.2.1⟩, b2_chkgrp_21.2.2.2⟩, b2_chkgrp_22.1⟩

private lemma b2_comb_hlinkE_164_c3 :
    [1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_21
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_22.2.1, b2_chkgrp_22.2.2.1⟩, b2_chkgrp_22.2.2.2⟩, b2_chkgrp_23.1⟩, b2_chkgrp_23.2.1⟩

private lemma b2_comb_hlinkE_164 :
    [165,166,189,191,192,193,195,196,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (164 * 2000 + b) b2_kE_0 || b2_memNat (164 * 2000 + b) b2_kE_100 || b2_memNat (164 * 2000 + b) b2_kE_200 || b2_memNat (164 * 2000 + b) b2_kE_300 || b2_memNat (164 * 2000 + b) b2_kE_400 || b2_memNat (164 * 2000 + b) b2_kE_500 || b2_memNat (164 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_22
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_comb_hlinkE_164_c0, b2_comb_hlinkE_164_c1⟩, b2_comb_hlinkE_164_c2⟩, b2_comb_hlinkE_164_c3⟩

private lemma b2_comb_hlinkE_165_c0 :
    [166,189,191,192,193,195,196,254,256,281].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_23
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_23.2.2.1, b2_chkgrp_23.2.2.2⟩, b2_chkgrp_24.1⟩, b2_chkgrp_24.2.1⟩, b2_chkgrp_24.2.2.1⟩

private lemma b2_comb_hlinkE_165_c1 :
    [282,283,284,286,344,345,346,374,404,405].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_24
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_24.2.2.2, b2_chkgrp_25.1⟩, b2_chkgrp_25.2.1⟩, b2_chkgrp_25.2.2.1⟩, b2_chkgrp_25.2.2.2⟩

private lemma b2_comb_hlinkE_165_c2 :
    [406,1524,1525,1526,1548,1549,1551,1552,1553,1605].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_25
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_26.1, b2_chkgrp_26.2.1⟩, b2_chkgrp_26.2.2.1⟩, b2_chkgrp_26.2.2.2⟩, b2_chkgrp_27.1⟩

private lemma b2_comb_hlinkE_165_c3 :
    [1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_26
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_chkgrp_27.2.1, b2_chkgrp_27.2.2.1⟩, b2_chkgrp_27.2.2.2⟩, b2_chkgrp_28.1⟩

private lemma b2_comb_hlinkE_165 :
    [166,189,191,192,193,195,196,254,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (165 * 2000 + b) b2_kE_0 || b2_memNat (165 * 2000 + b) b2_kE_100 || b2_memNat (165 * 2000 + b) b2_kE_200 || b2_memNat (165 * 2000 + b) b2_kE_300 || b2_memNat (165 * 2000 + b) b2_kE_400 || b2_memNat (165 * 2000 + b) b2_kE_500 || b2_memNat (165 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_27
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_comb_hlinkE_165_c0, b2_comb_hlinkE_165_c1⟩, b2_comb_hlinkE_165_c2⟩, b2_comb_hlinkE_165_c3⟩

private lemma b2_comb_hlinkE_166_c0 :
    [189,191,192,193,195,196,256,281,282,283].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_28
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_28.2.1, b2_chkgrp_28.2.2.1⟩, b2_chkgrp_28.2.2.2⟩, b2_chkgrp_29.1⟩, b2_chkgrp_29.2.1⟩

private lemma b2_comb_hlinkE_166_c1 :
    [284,286,344,345,346,374,375,404,405,406].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_29
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_29.2.2.1, b2_chkgrp_29.2.2.2⟩, b2_chkgrp_30.1⟩, b2_chkgrp_30.2.1⟩, b2_chkgrp_30.2.2.1⟩

private lemma b2_comb_hlinkE_166_c2 :
    [1524,1525,1526,1548,1549,1551,1552,1553,1605,1606].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_30
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_30.2.2.2, b2_chkgrp_31.1⟩, b2_chkgrp_31.2.1⟩, b2_chkgrp_31.2.2.1⟩, b2_chkgrp_31.2.2.2⟩

private lemma b2_comb_hlinkE_166_c3 :
    [1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_31
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_chkgrp_32.1, b2_chkgrp_32.2.1⟩, b2_chkgrp_32.2.2.1⟩, b2_chkgrp_32.2.2.2⟩

private lemma b2_comb_hlinkE_166 :
    [189,191,192,193,195,196,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (166 * 2000 + b) b2_kE_0 || b2_memNat (166 * 2000 + b) b2_kE_100 || b2_memNat (166 * 2000 + b) b2_kE_200 || b2_memNat (166 * 2000 + b) b2_kE_300 || b2_memNat (166 * 2000 + b) b2_kE_400 || b2_memNat (166 * 2000 + b) b2_kE_500 || b2_memNat (166 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_32
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_comb_hlinkE_166_c0, b2_comb_hlinkE_166_c1⟩, b2_comb_hlinkE_166_c2⟩, b2_comb_hlinkE_166_c3⟩

private lemma b2_comb_hlinkE_189_c0 :
    [190,191,192,193,195,196,220,221,222,223].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_33
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_33.1, b2_chkgrp_33.2.1⟩, b2_chkgrp_33.2.2.1⟩, b2_chkgrp_33.2.2.2⟩, b2_chkgrp_34.1⟩

private lemma b2_comb_hlinkE_189_c1 :
    [225,226,344,346,374,404,406,1524,1526,1548].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_34
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_34.2.1, b2_chkgrp_34.2.2.1⟩, b2_chkgrp_34.2.2.2⟩, b2_chkgrp_35.1⟩, b2_chkgrp_35.2.1⟩

private lemma b2_comb_hlinkE_189_c2 :
    [1549,1550,1551,1552,1553,1578,1579,1580,1581,1582].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_35
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_35.2.2.1, b2_chkgrp_35.2.2.2⟩, b2_chkgrp_36.1⟩, b2_chkgrp_36.2.1⟩, b2_chkgrp_36.2.2.1⟩

private lemma b2_comb_hlinkE_189_c3 :
    [1583,1665,1666,1667].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_36
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_chkgrp_36.2.2.2, b2_chkgrp_37.1⟩

private lemma b2_comb_hlinkE_189 :
    [190,191,192,193,195,196,220,221,222,223,225,226,344,346,374,404,406,1524,1526,1548,1549,1550,1551,1552,1553,1578,1579,1580,1581,1582,1583,1665,1666,1667].all (fun b => b2_memNat (189 * 2000 + b) b2_kE_0 || b2_memNat (189 * 2000 + b) b2_kE_100 || b2_memNat (189 * 2000 + b) b2_kE_200 || b2_memNat (189 * 2000 + b) b2_kE_300 || b2_memNat (189 * 2000 + b) b2_kE_400 || b2_memNat (189 * 2000 + b) b2_kE_500 || b2_memNat (189 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_37
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_comb_hlinkE_189_c0, b2_comb_hlinkE_189_c1⟩, b2_comb_hlinkE_189_c2⟩, b2_comb_hlinkE_189_c3⟩

private lemma b2_comb_hlinkE_191_c0 :
    [192,193,195,196,221,222,223,225,226,281].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_38
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_37.2.1, b2_chkgrp_37.2.2.1⟩, b2_chkgrp_37.2.2.2⟩, b2_chkgrp_38.1⟩, b2_chkgrp_38.2.1⟩

private lemma b2_comb_hlinkE_191_c1 :
    [282,283,284,286,344,345,346,374,375,404].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_39
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_38.2.2.1, b2_chkgrp_38.2.2.2⟩, b2_chkgrp_39.1⟩, b2_chkgrp_39.2.1⟩, b2_chkgrp_39.2.2.1⟩

private lemma b2_comb_hlinkE_191_c2 :
    [405,406,1524,1525,1526,1548,1549,1551,1552,1553].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_40
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_39.2.2.2, b2_chkgrp_40.1⟩, b2_chkgrp_40.2.1⟩, b2_chkgrp_40.2.2.1⟩, b2_chkgrp_40.2.2.2⟩

private lemma b2_comb_hlinkE_191_c3 :
    [1578,1579,1581,1582,1583,1605,1606,1607,1611,1612].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_41
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_41.1, b2_chkgrp_41.2.1⟩, b2_chkgrp_41.2.2.1⟩, b2_chkgrp_41.2.2.2⟩, b2_chkgrp_42.1⟩

private lemma b2_comb_hlinkE_191_c4 :
    [1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_42
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨b2_chkgrp_42.2.1, b2_chkgrp_42.2.2.1⟩, b2_chkgrp_42.2.2.2⟩

private lemma b2_comb_hlinkE_191 :
    [192,193,195,196,221,222,223,225,226,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (191 * 2000 + b) b2_kE_0 || b2_memNat (191 * 2000 + b) b2_kE_100 || b2_memNat (191 * 2000 + b) b2_kE_200 || b2_memNat (191 * 2000 + b) b2_kE_300 || b2_memNat (191 * 2000 + b) b2_kE_400 || b2_memNat (191 * 2000 + b) b2_kE_500 || b2_memNat (191 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_43
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_comb_hlinkE_191_c0, b2_comb_hlinkE_191_c1⟩, b2_comb_hlinkE_191_c2⟩, b2_comb_hlinkE_191_c3⟩, b2_comb_hlinkE_191_c4⟩

private lemma b2_comb_hlinkE_192_c0 :
    [193,195,196,222,223,225,226,282,283,284].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_44
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_43.1, b2_chkgrp_43.2.1⟩, b2_chkgrp_43.2.2.1⟩, b2_chkgrp_43.2.2.2⟩, b2_chkgrp_44.1⟩

private lemma b2_comb_hlinkE_192_c1 :
    [286,344,345,346,374,375,404,405,406,1524].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_45
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_44.2.1, b2_chkgrp_44.2.2.1⟩, b2_chkgrp_44.2.2.2⟩, b2_chkgrp_45.1⟩, b2_chkgrp_45.2.1⟩

private lemma b2_comb_hlinkE_192_c2 :
    [1525,1526,1548,1549,1551,1552,1553,1578,1579,1581].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_46
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_45.2.2.1, b2_chkgrp_45.2.2.2⟩, b2_chkgrp_46.1⟩, b2_chkgrp_46.2.1⟩, b2_chkgrp_46.2.2.1⟩

private lemma b2_comb_hlinkE_192_c3 :
    [1582,1583,1605,1606,1607,1611,1612,1613,1665,1666].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_47
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_46.2.2.2, b2_chkgrp_47.1⟩, b2_chkgrp_47.2.1⟩, b2_chkgrp_47.2.2.1⟩, b2_chkgrp_47.2.2.2⟩

private lemma b2_comb_hlinkE_192_c4 :
    [1667,1668,1669].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_48
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_chkgrp_48.1, b2_chkgrp_48.2.1⟩

private lemma b2_comb_hlinkE_192 :
    [193,195,196,222,223,225,226,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (192 * 2000 + b) b2_kE_0 || b2_memNat (192 * 2000 + b) b2_kE_100 || b2_memNat (192 * 2000 + b) b2_kE_200 || b2_memNat (192 * 2000 + b) b2_kE_300 || b2_memNat (192 * 2000 + b) b2_kE_400 || b2_memNat (192 * 2000 + b) b2_kE_500 || b2_memNat (192 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_49
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_comb_hlinkE_192_c0, b2_comb_hlinkE_192_c1⟩, b2_comb_hlinkE_192_c2⟩, b2_comb_hlinkE_192_c3⟩, b2_comb_hlinkE_192_c4⟩

private lemma b2_comb_hlinkE_193_c0 :
    [195,196,223,225,226,283,284,286,344,345].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_50
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_48.2.2.1, b2_chkgrp_48.2.2.2⟩, b2_chkgrp_49.1⟩, b2_chkgrp_49.2.1⟩, b2_chkgrp_49.2.2.1⟩

private lemma b2_comb_hlinkE_193_c1 :
    [346,374,375,404,405,406,1524,1525,1526,1548].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_51
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_49.2.2.2, b2_chkgrp_50.1⟩, b2_chkgrp_50.2.1⟩, b2_chkgrp_50.2.2.1⟩, b2_chkgrp_50.2.2.2⟩

private lemma b2_comb_hlinkE_193_c2 :
    [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_52
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_51.1, b2_chkgrp_51.2.1⟩, b2_chkgrp_51.2.2.1⟩, b2_chkgrp_51.2.2.2⟩, b2_chkgrp_52.1⟩

private lemma b2_comb_hlinkE_193_c3 :
    [1606,1607,1611,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_53
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_52.2.1, b2_chkgrp_52.2.2.1⟩, b2_chkgrp_52.2.2.2⟩, b2_chkgrp_53.1⟩, b2_chkgrp_53.2.1⟩

private lemma b2_comb_hlinkE_193 :
    [195,196,223,225,226,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (193 * 2000 + b) b2_kE_0 || b2_memNat (193 * 2000 + b) b2_kE_100 || b2_memNat (193 * 2000 + b) b2_kE_200 || b2_memNat (193 * 2000 + b) b2_kE_300 || b2_memNat (193 * 2000 + b) b2_kE_400 || b2_memNat (193 * 2000 + b) b2_kE_500 || b2_memNat (193 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_54
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_comb_hlinkE_193_c0, b2_comb_hlinkE_193_c1⟩, b2_comb_hlinkE_193_c2⟩, b2_comb_hlinkE_193_c3⟩

private lemma b2_comb_hlinkE_195_c0 :
    [196,225,226,284,286,344,345,346,374,375].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_55
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_53.2.2.1, b2_chkgrp_53.2.2.2⟩, b2_chkgrp_54.1⟩, b2_chkgrp_54.2.1⟩, b2_chkgrp_54.2.2.1⟩

private lemma b2_comb_hlinkE_195_c1 :
    [404,405,406,1524,1525,1526,1548,1549,1551,1552].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_56
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_54.2.2.2, b2_chkgrp_55.1⟩, b2_chkgrp_55.2.1⟩, b2_chkgrp_55.2.2.1⟩, b2_chkgrp_55.2.2.2⟩

private lemma b2_comb_hlinkE_195_c2 :
    [1553,1578,1579,1581,1582,1583,1605,1606,1607,1611].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_57
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_56.1, b2_chkgrp_56.2.1⟩, b2_chkgrp_56.2.2.1⟩, b2_chkgrp_56.2.2.2⟩, b2_chkgrp_57.1⟩

private lemma b2_comb_hlinkE_195_c3 :
    [1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_58
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_chkgrp_57.2.1, b2_chkgrp_57.2.2.1⟩, b2_chkgrp_57.2.2.2⟩, b2_chkgrp_58.1⟩

private lemma b2_comb_hlinkE_195 :
    [196,225,226,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (195 * 2000 + b) b2_kE_0 || b2_memNat (195 * 2000 + b) b2_kE_100 || b2_memNat (195 * 2000 + b) b2_kE_200 || b2_memNat (195 * 2000 + b) b2_kE_300 || b2_memNat (195 * 2000 + b) b2_kE_400 || b2_memNat (195 * 2000 + b) b2_kE_500 || b2_memNat (195 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_59
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_comb_hlinkE_195_c0, b2_comb_hlinkE_195_c1⟩, b2_comb_hlinkE_195_c2⟩, b2_comb_hlinkE_195_c3⟩

private lemma b2_comb_hlinkE_196_c0 :
    [226,286,344,345,346,374,375,404,405,406].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_60
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_58.2.1, b2_chkgrp_58.2.2.1⟩, b2_chkgrp_58.2.2.2⟩, b2_chkgrp_59.1⟩, b2_chkgrp_59.2.1⟩

private lemma b2_comb_hlinkE_196_c1 :
    [1524,1525,1526,1548,1549,1551,1552,1553,1578,1579].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_61
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_59.2.2.1, b2_chkgrp_59.2.2.2⟩, b2_chkgrp_60.1⟩, b2_chkgrp_60.2.1⟩, b2_chkgrp_60.2.2.1⟩

private lemma b2_comb_hlinkE_196_c2 :
    [1581,1582,1583,1605,1606,1607,1611,1612,1613,1665].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_62
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_60.2.2.2, b2_chkgrp_61.1⟩, b2_chkgrp_61.2.1⟩, b2_chkgrp_61.2.2.1⟩, b2_chkgrp_61.2.2.2⟩

private lemma b2_comb_hlinkE_196_c3 :
    [1666,1667,1668,1669].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_63
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_chkgrp_62.1, b2_chkgrp_62.2.1⟩

private lemma b2_comb_hlinkE_196 :
    [226,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (196 * 2000 + b) b2_kE_0 || b2_memNat (196 * 2000 + b) b2_kE_100 || b2_memNat (196 * 2000 + b) b2_kE_200 || b2_memNat (196 * 2000 + b) b2_kE_300 || b2_memNat (196 * 2000 + b) b2_kE_400 || b2_memNat (196 * 2000 + b) b2_kE_500 || b2_memNat (196 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_64
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨b2_comb_hlinkE_196_c0, b2_comb_hlinkE_196_c1⟩, b2_comb_hlinkE_196_c2⟩, b2_comb_hlinkE_196_c3⟩

private lemma b2_comb_hlinkE_344_c0 :
    [345,346,374,375,404,405,1524,1525,1526,1548].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_65
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_62.2.2.1, b2_chkgrp_62.2.2.2⟩, b2_chkgrp_63.1⟩, b2_chkgrp_63.2.1⟩, b2_chkgrp_63.2.2.1⟩

private lemma b2_comb_hlinkE_344_c1 :
    [1549,1551,1552,1553,1605,1606,1611,1612,1613,1665].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_66
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_63.2.2.2, b2_chkgrp_64.1⟩, b2_chkgrp_64.2.1⟩, b2_chkgrp_64.2.2.1⟩, b2_chkgrp_64.2.2.2⟩

private lemma b2_comb_hlinkE_344_c2 :
    [1666,1668,1669].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_67
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_chkgrp_65.1, b2_chkgrp_65.2.1⟩

private lemma b2_comb_hlinkE_344 :
    [345,346,374,375,404,405,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (344 * 2000 + b) b2_kE_0 || b2_memNat (344 * 2000 + b) b2_kE_100 || b2_memNat (344 * 2000 + b) b2_kE_200 || b2_memNat (344 * 2000 + b) b2_kE_300 || b2_memNat (344 * 2000 + b) b2_kE_400 || b2_memNat (344 * 2000 + b) b2_kE_500 || b2_memNat (344 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_68
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨b2_comb_hlinkE_344_c0, b2_comb_hlinkE_344_c1⟩, b2_comb_hlinkE_344_c2⟩

private lemma b2_comb_hlinkE_346_c0 :
    [374,404,406,1524,1548,1549,1551,1552,1553,1665].all (fun b => b2_memNat (346 * 2000 + b) b2_kE_0 || b2_memNat (346 * 2000 + b) b2_kE_100 || b2_memNat (346 * 2000 + b) b2_kE_200 || b2_memNat (346 * 2000 + b) b2_kE_300 || b2_memNat (346 * 2000 + b) b2_kE_400 || b2_memNat (346 * 2000 + b) b2_kE_500 || b2_memNat (346 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_69
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_65.2.2.1, b2_chkgrp_65.2.2.2⟩, b2_chkgrp_66.1⟩, b2_chkgrp_66.2.1⟩, b2_chkgrp_66.2.2.1⟩

private lemma b2_comb_hlinkE_346 :
    [374,404,406,1524,1548,1549,1551,1552,1553,1665,1666].all (fun b => b2_memNat (346 * 2000 + b) b2_kE_0 || b2_memNat (346 * 2000 + b) b2_kE_100 || b2_memNat (346 * 2000 + b) b2_kE_200 || b2_memNat (346 * 2000 + b) b2_kE_300 || b2_memNat (346 * 2000 + b) b2_kE_400 || b2_memNat (346 * 2000 + b) b2_kE_500 || b2_memNat (346 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_70
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_comb_hlinkE_346_c0, b2_chkgrp_66.2.2.2⟩

private lemma b2_comb_hlinkE_374_c0 :
    [375,404,405,406,1524,1525,1526,1548,1549,1551].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_71
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_67.1, b2_chkgrp_67.2.1⟩, b2_chkgrp_67.2.2.1⟩, b2_chkgrp_67.2.2.2⟩, b2_chkgrp_68.1⟩

private lemma b2_comb_hlinkE_374_c1 :
    [1552,1553,1605,1606,1611,1612,1613,1665,1666,1668].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_72
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_68.2.1, b2_chkgrp_68.2.2.1⟩, b2_chkgrp_68.2.2.2⟩, b2_chkgrp_69.1⟩, b2_chkgrp_69.2.1⟩

private lemma b2_comb_hlinkE_374 :
    [375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (374 * 2000 + b) b2_kE_0 || b2_memNat (374 * 2000 + b) b2_kE_100 || b2_memNat (374 * 2000 + b) b2_kE_200 || b2_memNat (374 * 2000 + b) b2_kE_300 || b2_memNat (374 * 2000 + b) b2_kE_400 || b2_memNat (374 * 2000 + b) b2_kE_500 || b2_memNat (374 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_73
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨b2_comb_hlinkE_374_c0, b2_comb_hlinkE_374_c1⟩, b2_chkgrp_69.2.2.1⟩

private lemma b2_comb_hlinkE_404_c0 :
    [405,406,1524,1525,1526,1548,1549,1551,1552,1553].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_74
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_69.2.2.2, b2_chkgrp_70.1⟩, b2_chkgrp_70.2.1⟩, b2_chkgrp_70.2.2.1⟩, b2_chkgrp_70.2.2.2⟩

private lemma b2_comb_hlinkE_404_c1 :
    [1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_75
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_71.1, b2_chkgrp_71.2.1⟩, b2_chkgrp_71.2.2.1⟩, b2_chkgrp_71.2.2.2⟩, b2_chkgrp_72.1⟩

private lemma b2_comb_hlinkE_404 :
    [405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (404 * 2000 + b) b2_kE_0 || b2_memNat (404 * 2000 + b) b2_kE_100 || b2_memNat (404 * 2000 + b) b2_kE_200 || b2_memNat (404 * 2000 + b) b2_kE_300 || b2_memNat (404 * 2000 + b) b2_kE_400 || b2_memNat (404 * 2000 + b) b2_kE_500 || b2_memNat (404 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_76
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_comb_hlinkE_404_c0, b2_comb_hlinkE_404_c1⟩

private lemma b2_comb_hlinkE_1524_c0 :
    [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_77
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_72.2.2.1, b2_chkgrp_72.2.2.2⟩, b2_chkgrp_73.1⟩, b2_chkgrp_73.2.1⟩, b2_chkgrp_73.2.2.1⟩

private lemma b2_comb_hlinkE_1524_c1 :
    [1665,1666,1668,1669].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_78
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_chkgrp_73.2.2.2, b2_chkgrp_74.1⟩

private lemma b2_comb_hlinkE_1524 :
    [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669].all (fun b => b2_memNat (1524 * 2000 + b) b2_kE_0 || b2_memNat (1524 * 2000 + b) b2_kE_100 || b2_memNat (1524 * 2000 + b) b2_kE_200 || b2_memNat (1524 * 2000 + b) b2_kE_300 || b2_memNat (1524 * 2000 + b) b2_kE_400 || b2_memNat (1524 * 2000 + b) b2_kE_500 || b2_memNat (1524 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_79
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_comb_hlinkE_1524_c0, b2_comb_hlinkE_1524_c1⟩

private lemma b2_comb_hlinkE_1548_c0 :
    [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_80
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_74.2.2.1, b2_chkgrp_74.2.2.2⟩, b2_chkgrp_75.1⟩, b2_chkgrp_75.2.1⟩, b2_chkgrp_75.2.2.1⟩

private lemma b2_comb_hlinkE_1548_c1 :
    [1606,1607,1611,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_81
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_75.2.2.2, b2_chkgrp_76.1⟩, b2_chkgrp_76.2.1⟩, b2_chkgrp_76.2.2.1⟩, b2_chkgrp_76.2.2.2⟩

private lemma b2_comb_hlinkE_1548 :
    [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (1548 * 2000 + b) b2_kE_0 || b2_memNat (1548 * 2000 + b) b2_kE_100 || b2_memNat (1548 * 2000 + b) b2_kE_200 || b2_memNat (1548 * 2000 + b) b2_kE_300 || b2_memNat (1548 * 2000 + b) b2_kE_400 || b2_memNat (1548 * 2000 + b) b2_kE_500 || b2_memNat (1548 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_82
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_comb_hlinkE_1548_c0, b2_comb_hlinkE_1548_c1⟩

private lemma b2_comb_hlinkE_1549_c0 :
    [1550,1551,1552,1553,1579,1580,1581,1582,1583,1606].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_83
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_77.1, b2_chkgrp_77.2.1⟩, b2_chkgrp_77.2.2.1⟩, b2_chkgrp_77.2.2.2⟩, b2_chkgrp_78.1⟩

private lemma b2_comb_hlinkE_1549_c1 :
    [1607,1611,1612,1613,1637,1641,1642,1643,1665,1666].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_84
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_78.2.1, b2_chkgrp_78.2.2.1⟩, b2_chkgrp_78.2.2.2⟩, b2_chkgrp_79.1⟩, b2_chkgrp_79.2.1⟩

private lemma b2_comb_hlinkE_1549_c2 :
    [1667,1668,1669,1670].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_85
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_chkgrp_79.2.2.1, b2_chkgrp_79.2.2.2⟩

private lemma b2_comb_hlinkE_1549 :
    [1550,1551,1552,1553,1579,1580,1581,1582,1583,1606,1607,1611,1612,1613,1637,1641,1642,1643,1665,1666,1667,1668,1669,1670].all (fun b => b2_memNat (1549 * 2000 + b) b2_kE_0 || b2_memNat (1549 * 2000 + b) b2_kE_100 || b2_memNat (1549 * 2000 + b) b2_kE_200 || b2_memNat (1549 * 2000 + b) b2_kE_300 || b2_memNat (1549 * 2000 + b) b2_kE_400 || b2_memNat (1549 * 2000 + b) b2_kE_500 || b2_memNat (1549 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_86
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨b2_comb_hlinkE_1549_c0, b2_comb_hlinkE_1549_c1⟩, b2_comb_hlinkE_1549_c2⟩

private lemma b2_comb_hlinkE_1551_c0 :
    [1552,1553,1581,1582,1583,1611,1612,1613,1665,1666].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_87
        rw [hsplit]
        rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [List.all_append]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]; rw [Bool.and_eq_true]
        exact ⟨⟨⟨⟨b2_chkgrp_80.1, b2_chkgrp_80.2.1⟩, b2_chkgrp_80.2.2.1⟩, b2_chkgrp_80.2.2.2⟩, b2_chkgrp_81.1⟩

private lemma b2_comb_hlinkE_1551_c1 :
    [1667,1668,1669].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_88
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_chkgrp_81.2.1, b2_chkgrp_81.2.2.1⟩

private lemma b2_comb_hlinkE_1551 :
    [1552,1553,1581,1582,1583,1611,1612,1613,1665,1666,1667,1668,1669].all (fun b => b2_memNat (1551 * 2000 + b) b2_kE_0 || b2_memNat (1551 * 2000 + b) b2_kE_100 || b2_memNat (1551 * 2000 + b) b2_kE_200 || b2_memNat (1551 * 2000 + b) b2_kE_300 || b2_memNat (1551 * 2000 + b) b2_kE_400 || b2_memNat (1551 * 2000 + b) b2_kE_500 || b2_memNat (1551 * 2000 + b) b2_kE_600) = true := by
        have hsplit := b2_split_89
        rw [hsplit]
        rw [List.all_append]; rw [Bool.and_eq_true]
        exact ⟨b2_comb_hlinkE_1551_c0, b2_comb_hlinkE_1551_c1⟩

private def b2_allC : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)]

private def b2_enc (c : ℕ × ℕ × ℕ) : ℕ := c.1 * 1000 + c.2.1 * 30 + c.2.2

private def b2_keysByFirst (a : ℕ) : List ℕ := (if Nat.blt a 346 then (if Nat.blt a 189 then (if Nat.blt a 164 then (if Nat.blt a 162 then (if Nat.beq a 159 then [160,162,163,164,165,166,188,189,190,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,311,312,313,314,316,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1550,1551,1552,1553,1605,1606,1611,1612,1613,1635,1636,1641,1642,1643,1665,1666,1668,1669,1670] else []) else (if Nat.blt a 163 then (if Nat.beq a 162 then [163,164,166,189,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 163 then [164,165,166,189,191,192,193,195,196,253,254,255,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))) else (if Nat.blt a 165 then (if Nat.beq a 164 then [165,166,189,191,192,193,195,196,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.blt a 166 then (if Nat.beq a 165 then [166,189,191,192,193,195,196,254,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 166 then [189,191,192,193,195,196,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else [])))) else (if Nat.blt a 193 then (if Nat.blt a 191 then (if Nat.beq a 189 then [190,191,192,193,195,196,220,221,222,223,225,226,344,346,374,404,406,1524,1526,1548,1549,1550,1551,1552,1553,1578,1579,1580,1581,1582,1583,1665,1666,1667] else []) else (if Nat.blt a 192 then (if Nat.beq a 191 then [192,193,195,196,221,222,223,225,226,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 192 then [193,195,196,222,223,225,226,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []))) else (if Nat.blt a 196 then (if Nat.blt a 195 then (if Nat.beq a 193 then [195,196,223,225,226,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 195 then [196,225,226,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else [])) else (if Nat.blt a 344 then (if Nat.beq a 196 then [226,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 344 then [345,346,374,375,404,405,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))))) else (if Nat.blt a 1548 then (if Nat.blt a 406 then (if Nat.blt a 374 then (if Nat.beq a 346 then [374,404,406,1524,1548,1549,1551,1552,1553,1665,1666] else []) else (if Nat.blt a 404 then (if Nat.beq a 374 then [375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 404 then [405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))) else (if Nat.blt a 1524 then (if Nat.beq a 406 then [1526,1548,1549,1551,1552,1553,1665,1666] else []) else (if Nat.blt a 1526 then (if Nat.beq a 1524 then [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 1526 then [1548,1549,1551,1552,1553,1665,1666] else [])))) else (if Nat.blt a 1552 then (if Nat.blt a 1549 then (if Nat.beq a 1548 then [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.blt a 1551 then (if Nat.beq a 1549 then [1550,1551,1552,1553,1579,1580,1581,1582,1583,1606,1607,1611,1612,1613,1637,1641,1642,1643,1665,1666,1667,1668,1669,1670] else []) else (if Nat.beq a 1551 then [1552,1553,1581,1582,1583,1611,1612,1613,1665,1666,1667,1668,1669] else []))) else (if Nat.blt a 1665 then (if Nat.blt a 1553 then (if Nat.beq a 1552 then [1553,1582,1583,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 1553 then [1583,1613,1665,1666,1667,1668,1669] else [])) else (if Nat.blt a 1666 then (if Nat.beq a 1665 then [1666,1668,1669] else []) else (if Nat.beq a 1666 then [1667,1669] else []))))))

private def b2_k0 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,9),(0,5,10)), ((0,5,9),(0,5,12)), ((0,5,9),(0,5,13)), ((0,5,9),(0,5,14)), ((0,5,9),(0,5,15)), ((0,5,9),(0,5,16)), ((0,5,9),(0,6,8)), ((0,5,9),(0,6,9)), ((0,5,9),(0,6,10)), ((0,5,9),(0,6,11)), ((0,5,9),(0,6,12)), ((0,5,9),(0,6,13)), ((0,5,9),(0,6,15)), ((0,5,9),(0,6,16)), ((0,5,9),(0,8,12)), ((0,5,9),(0,8,13)), ((0,5,9),(0,8,14)), ((0,5,9),(0,8,15)), ((0,5,9),(0,8,16)), ((0,5,9),(0,9,11)), ((0,5,9),(0,9,12)), ((0,5,9),(0,9,13)), ((0,5,9),(0,9,14)), ((0,5,9),(0,9,16)), ((0,5,9),(0,10,11)), ((0,5,9),(0,10,12)), ((0,5,9),(0,10,13)), ((0,5,9),(0,10,14)), ((0,5,9),(0,10,16)), ((0,5,9),(0,11,14)), ((0,5,9),(0,11,15)), ((0,5,9),(0,11,16)), ((0,5,9),(0,12,14)), ((0,5,9),(0,12,15)), ((0,5,9),(0,13,14)), ((0,5,9),(0,13,15)), ((0,5,9),(0,13,16)), ((0,5,9),(1,17,14)), ((0,5,9),(1,17,15)), ((0,5,9),(1,17,16)), ((0,5,9),(1,18,8)), ((0,5,9),(1,18,9)), ((0,5,9),(1,18,10)), ((0,5,9),(1,18,11)), ((0,5,9),(1,18,12)), ((0,5,9),(1,18,13)), ((0,5,9),(1,20,5)), ((0,5,9),(1,20,6)), ((0,5,9),(1,20,11)), ((0,5,9),(1,20,12)), ((0,5,9),(1,20,13)), ((0,5,9),(1,21,5)), ((0,5,9),(1,21,6)), ((0,5,9),(1,21,11)), ((0,5,9),(1,21,12)), ((0,5,9),(1,21,13)), ((0,5,9),(1,22,5)), ((0,5,9),(1,22,6)), ((0,5,9),(1,22,8)), ((0,5,9),(1,22,9)), ((0,5,9),(1,22,10)), ((0,5,12),(0,5,13)), ((0,5,12),(0,5,14)), ((0,5,12),(0,5,16)), ((0,5,12),(0,6,9)), ((0,5,12),(0,6,11)), ((0,5,12),(0,6,12)), ((0,5,12),(0,6,13)), ((0,5,12),(0,6,15)), ((0,5,12),(0,6,16)), ((0,5,12),(0,8,12)), ((0,5,12),(0,8,13)), ((0,5,12),(0,8,14)), ((0,5,12),(0,8,15)), ((0,5,12),(0,8,16)), ((0,5,12),(0,9,11)), ((0,5,12),(0,9,12)), ((0,5,12),(0,9,13)), ((0,5,12),(0,9,14)), ((0,5,12),(0,9,16)), ((0,5,12),(0,11,14)), ((0,5,12),(0,11,15)), ((0,5,12),(0,11,16)), ((0,5,12),(0,12,14)), ((0,5,12),(0,12,15)), ((0,5,12),(0,13,14)), ((0,5,12),(0,13,15)), ((0,5,12),(0,13,16)), ((0,5,12),(1,17,14)), ((0,5,12),(1,17,15)), ((0,5,12),(1,17,16)), ((0,5,12),(1,18,8)), ((0,5,12),(1,18,9)), ((0,5,12),(1,18,11)), ((0,5,12),(1,18,12)), ((0,5,12),(1,18,13)), ((0,5,12),(1,20,5)), ((0,5,12),(1,20,6)), ((0,5,12),(1,20,11)), ((0,5,12),(1,20,12))]

private def b2_k100 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,12),(1,20,13)), ((0,5,12),(1,22,5)), ((0,5,12),(1,22,6)), ((0,5,12),(1,22,8)), ((0,5,12),(1,22,9)), ((0,5,13),(0,5,14)), ((0,5,13),(0,5,15)), ((0,5,13),(0,5,16)), ((0,5,13),(0,6,9)), ((0,5,13),(0,6,11)), ((0,5,13),(0,6,12)), ((0,5,13),(0,6,13)), ((0,5,13),(0,6,15)), ((0,5,13),(0,6,16)), ((0,5,13),(0,8,13)), ((0,5,13),(0,8,14)), ((0,5,13),(0,8,15)), ((0,5,13),(0,8,16)), ((0,5,13),(0,9,11)), ((0,5,13),(0,9,12)), ((0,5,13),(0,9,13)), ((0,5,13),(0,9,14)), ((0,5,13),(0,9,16)), ((0,5,13),(0,11,14)), ((0,5,13),(0,11,15)), ((0,5,13),(0,11,16)), ((0,5,13),(0,12,14)), ((0,5,13),(0,13,14)), ((0,5,13),(0,13,15)), ((0,5,13),(0,13,16)), ((0,5,13),(1,17,14)), ((0,5,13),(1,17,15)), ((0,5,13),(1,17,16)), ((0,5,13),(1,18,8)), ((0,5,13),(1,18,9)), ((0,5,13),(1,18,11)), ((0,5,13),(1,18,12)), ((0,5,13),(1,18,13)), ((0,5,13),(1,20,5)), ((0,5,13),(1,20,6)), ((0,5,13),(1,20,11)), ((0,5,13),(1,20,12)), ((0,5,13),(1,20,13)), ((0,5,13),(1,22,5)), ((0,5,13),(1,22,6)), ((0,5,13),(1,22,8)), ((0,5,13),(1,22,9)), ((0,5,14),(0,5,15)), ((0,5,14),(0,5,16)), ((0,5,14),(0,6,9)), ((0,5,14),(0,6,11)), ((0,5,14),(0,6,12)), ((0,5,14),(0,6,13)), ((0,5,14),(0,6,15)), ((0,5,14),(0,6,16)), ((0,5,14),(0,8,14)), ((0,5,14),(0,8,15)), ((0,5,14),(0,8,16)), ((0,5,14),(0,9,11)), ((0,5,14),(0,9,12)), ((0,5,14),(0,9,13)), ((0,5,14),(0,9,14)), ((0,5,14),(0,9,16)), ((0,5,14),(0,11,14)), ((0,5,14),(0,11,15)), ((0,5,14),(0,11,16)), ((0,5,14),(0,12,14)), ((0,5,14),(0,12,15)), ((0,5,14),(0,13,14)), ((0,5,14),(0,13,15)), ((0,5,14),(0,13,16)), ((0,5,14),(1,17,15)), ((0,5,14),(1,17,16)), ((0,5,14),(1,18,8)), ((0,5,14),(1,18,9)), ((0,5,14),(1,18,11)), ((0,5,14),(1,18,12)), ((0,5,14),(1,18,13)), ((0,5,14),(1,20,5)), ((0,5,14),(1,20,6)), ((0,5,14),(1,20,11)), ((0,5,14),(1,20,12)), ((0,5,14),(1,20,13)), ((0,5,14),(1,22,5)), ((0,5,14),(1,22,6)), ((0,5,14),(1,22,8)), ((0,5,14),(1,22,9)), ((0,5,15),(0,5,16)), ((0,5,15),(0,6,9)), ((0,5,15),(0,6,11)), ((0,5,15),(0,6,12)), ((0,5,15),(0,6,13)), ((0,5,15),(0,6,15)), ((0,5,15),(0,6,16)), ((0,5,15),(0,8,14)), ((0,5,15),(0,8,16)), ((0,5,15),(0,9,11)), ((0,5,15),(0,9,12)), ((0,5,15),(0,9,13)), ((0,5,15),(0,9,14))]

private def b2_k200 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,15),(0,9,16)), ((0,5,15),(0,11,14)), ((0,5,15),(0,11,15)), ((0,5,15),(0,11,16)), ((0,5,15),(0,12,14)), ((0,5,15),(0,13,14)), ((0,5,15),(0,13,15)), ((0,5,15),(0,13,16)), ((0,5,15),(1,17,14)), ((0,5,15),(1,17,15)), ((0,5,15),(1,17,16)), ((0,5,15),(1,18,8)), ((0,5,15),(1,18,9)), ((0,5,15),(1,18,11)), ((0,5,15),(1,18,12)), ((0,5,15),(1,18,13)), ((0,5,15),(1,20,5)), ((0,5,15),(1,20,6)), ((0,5,15),(1,20,11)), ((0,5,15),(1,20,12)), ((0,5,15),(1,20,13)), ((0,5,15),(1,22,5)), ((0,5,15),(1,22,6)), ((0,5,15),(1,22,8)), ((0,5,15),(1,22,9)), ((0,5,16),(0,6,9)), ((0,5,16),(0,6,11)), ((0,5,16),(0,6,12)), ((0,5,16),(0,6,13)), ((0,5,16),(0,6,15)), ((0,5,16),(0,6,16)), ((0,5,16),(0,8,16)), ((0,5,16),(0,9,11)), ((0,5,16),(0,9,12)), ((0,5,16),(0,9,13)), ((0,5,16),(0,9,14)), ((0,5,16),(0,9,16)), ((0,5,16),(0,11,14)), ((0,5,16),(0,11,15)), ((0,5,16),(0,11,16)), ((0,5,16),(0,12,14)), ((0,5,16),(0,12,15)), ((0,5,16),(0,13,14)), ((0,5,16),(0,13,15)), ((0,5,16),(0,13,16)), ((0,5,16),(1,17,14)), ((0,5,16),(1,17,15)), ((0,5,16),(1,17,16)), ((0,5,16),(1,18,8)), ((0,5,16),(1,18,9)), ((0,5,16),(1,18,11)), ((0,5,16),(1,18,12)), ((0,5,16),(1,18,13)), ((0,5,16),(1,20,5)), ((0,5,16),(1,20,6)), ((0,5,16),(1,20,11)), ((0,5,16),(1,20,12)), ((0,5,16),(1,20,13)), ((0,5,16),(1,22,5)), ((0,5,16),(1,22,6)), ((0,5,16),(1,22,8)), ((0,5,16),(1,22,9)), ((0,6,9),(0,6,10)), ((0,6,9),(0,6,11)), ((0,6,9),(0,6,12)), ((0,6,9),(0,6,13)), ((0,6,9),(0,6,15)), ((0,6,9),(0,6,16)), ((0,6,9),(0,7,10)), ((0,6,9),(0,7,11)), ((0,6,9),(0,7,12)), ((0,6,9),(0,7,13)), ((0,6,9),(0,7,15)), ((0,6,9),(0,7,16)), ((0,6,9),(0,11,14)), ((0,6,9),(0,11,16)), ((0,6,9),(0,12,14)), ((0,6,9),(0,13,14)), ((0,6,9),(0,13,16)), ((0,6,9),(1,17,14)), ((0,6,9),(1,17,16)), ((0,6,9),(1,18,8)), ((0,6,9),(1,18,9)), ((0,6,9),(1,18,10)), ((0,6,9),(1,18,11)), ((0,6,9),(1,18,12)), ((0,6,9),(1,18,13)), ((0,6,9),(1,19,8)), ((0,6,9),(1,19,9)), ((0,6,9),(1,19,10)), ((0,6,9),(1,19,11)), ((0,6,9),(1,19,12)), ((0,6,9),(1,19,13)), ((0,6,9),(1,22,5)), ((0,6,9),(1,22,6)), ((0,6,9),(1,22,7)), ((0,6,11),(0,6,12)), ((0,6,11),(0,6,13)), ((0,6,11),(0,6,15)), ((0,6,11),(0,6,16))]

private def b2_k300 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,6,11),(0,7,11)), ((0,6,11),(0,7,12)), ((0,6,11),(0,7,13)), ((0,6,11),(0,7,15)), ((0,6,11),(0,7,16)), ((0,6,11),(0,9,11)), ((0,6,11),(0,9,12)), ((0,6,11),(0,9,13)), ((0,6,11),(0,9,14)), ((0,6,11),(0,9,16)), ((0,6,11),(0,11,14)), ((0,6,11),(0,11,15)), ((0,6,11),(0,11,16)), ((0,6,11),(0,12,14)), ((0,6,11),(0,12,15)), ((0,6,11),(0,13,14)), ((0,6,11),(0,13,15)), ((0,6,11),(0,13,16)), ((0,6,11),(1,17,14)), ((0,6,11),(1,17,15)), ((0,6,11),(1,17,16)), ((0,6,11),(1,18,8)), ((0,6,11),(1,18,9)), ((0,6,11),(1,18,11)), ((0,6,11),(1,18,12)), ((0,6,11),(1,18,13)), ((0,6,11),(1,19,8)), ((0,6,11),(1,19,9)), ((0,6,11),(1,19,11)), ((0,6,11),(1,19,12)), ((0,6,11),(1,19,13)), ((0,6,11),(1,20,5)), ((0,6,11),(1,20,6)), ((0,6,11),(1,20,7)), ((0,6,11),(1,20,11)), ((0,6,11),(1,20,12)), ((0,6,11),(1,20,13)), ((0,6,11),(1,22,5)), ((0,6,11),(1,22,6)), ((0,6,11),(1,22,7)), ((0,6,11),(1,22,8)), ((0,6,11),(1,22,9)), ((0,6,12),(0,6,13)), ((0,6,12),(0,6,15)), ((0,6,12),(0,6,16)), ((0,6,12),(0,7,12)), ((0,6,12),(0,7,13)), ((0,6,12),(0,7,15)), ((0,6,12),(0,7,16)), ((0,6,12),(0,9,12)), ((0,6,12),(0,9,13)), ((0,6,12),(0,9,14)), ((0,6,12),(0,9,16)), ((0,6,12),(0,11,14)), ((0,6,12),(0,11,15)), ((0,6,12),(0,11,16)), ((0,6,12),(0,12,14)), ((0,6,12),(0,12,15)), ((0,6,12),(0,13,14)), ((0,6,12),(0,13,15)), ((0,6,12),(0,13,16)), ((0,6,12),(1,17,14)), ((0,6,12),(1,17,15)), ((0,6,12),(1,17,16)), ((0,6,12),(1,18,8)), ((0,6,12),(1,18,9)), ((0,6,12),(1,18,11)), ((0,6,12),(1,18,12)), ((0,6,12),(1,18,13)), ((0,6,12),(1,19,8)), ((0,6,12),(1,19,9)), ((0,6,12),(1,19,11)), ((0,6,12),(1,19,12)), ((0,6,12),(1,19,13)), ((0,6,12),(1,20,5)), ((0,6,12),(1,20,6)), ((0,6,12),(1,20,7)), ((0,6,12),(1,20,11)), ((0,6,12),(1,20,12)), ((0,6,12),(1,20,13)), ((0,6,12),(1,22,5)), ((0,6,12),(1,22,6)), ((0,6,12),(1,22,7)), ((0,6,12),(1,22,8)), ((0,6,12),(1,22,9)), ((0,6,13),(0,6,15)), ((0,6,13),(0,6,16)), ((0,6,13),(0,7,13)), ((0,6,13),(0,7,15)), ((0,6,13),(0,7,16)), ((0,6,13),(0,9,13)), ((0,6,13),(0,9,14)), ((0,6,13),(0,9,16)), ((0,6,13),(0,11,14)), ((0,6,13),(0,11,15)), ((0,6,13),(0,11,16)), ((0,6,13),(0,12,14)), ((0,6,13),(0,12,15)), ((0,6,13),(0,13,14)), ((0,6,13),(0,13,15))]

private def b2_k400 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,6,13),(0,13,16)), ((0,6,13),(1,17,14)), ((0,6,13),(1,17,15)), ((0,6,13),(1,17,16)), ((0,6,13),(1,18,8)), ((0,6,13),(1,18,9)), ((0,6,13),(1,18,11)), ((0,6,13),(1,18,12)), ((0,6,13),(1,18,13)), ((0,6,13),(1,19,8)), ((0,6,13),(1,19,9)), ((0,6,13),(1,19,11)), ((0,6,13),(1,19,12)), ((0,6,13),(1,19,13)), ((0,6,13),(1,20,5)), ((0,6,13),(1,20,6)), ((0,6,13),(1,20,7)), ((0,6,13),(1,20,11)), ((0,6,13),(1,20,12)), ((0,6,13),(1,20,13)), ((0,6,13),(1,22,5)), ((0,6,13),(1,22,6)), ((0,6,13),(1,22,7)), ((0,6,13),(1,22,8)), ((0,6,13),(1,22,9)), ((0,6,15),(0,6,16)), ((0,6,15),(0,7,15)), ((0,6,15),(0,7,16)), ((0,6,15),(0,9,14)), ((0,6,15),(0,9,16)), ((0,6,15),(0,11,14)), ((0,6,15),(0,11,15)), ((0,6,15),(0,11,16)), ((0,6,15),(0,12,14)), ((0,6,15),(0,12,15)), ((0,6,15),(0,13,14)), ((0,6,15),(0,13,15)), ((0,6,15),(0,13,16)), ((0,6,15),(1,17,14)), ((0,6,15),(1,17,15)), ((0,6,15),(1,17,16)), ((0,6,15),(1,18,8)), ((0,6,15),(1,18,9)), ((0,6,15),(1,18,11)), ((0,6,15),(1,18,12)), ((0,6,15),(1,18,13)), ((0,6,15),(1,19,8)), ((0,6,15),(1,19,9)), ((0,6,15),(1,19,11)), ((0,6,15),(1,19,12)), ((0,6,15),(1,19,13)), ((0,6,15),(1,20,5)), ((0,6,15),(1,20,6)), ((0,6,15),(1,20,7)), ((0,6,15),(1,20,11)), ((0,6,15),(1,20,12)), ((0,6,15),(1,20,13)), ((0,6,15),(1,22,5)), ((0,6,15),(1,22,6)), ((0,6,15),(1,22,7)), ((0,6,15),(1,22,8)), ((0,6,15),(1,22,9)), ((0,6,16),(0,7,16)), ((0,6,16),(0,9,16)), ((0,6,16),(0,11,14)), ((0,6,16),(0,11,15)), ((0,6,16),(0,11,16)), ((0,6,16),(0,12,14)), ((0,6,16),(0,12,15)), ((0,6,16),(0,13,14)), ((0,6,16),(0,13,15)), ((0,6,16),(0,13,16)), ((0,6,16),(1,17,14)), ((0,6,16),(1,17,15)), ((0,6,16),(1,17,16)), ((0,6,16),(1,18,8)), ((0,6,16),(1,18,9)), ((0,6,16),(1,18,11)), ((0,6,16),(1,18,12)), ((0,6,16),(1,18,13)), ((0,6,16),(1,19,8)), ((0,6,16),(1,19,9)), ((0,6,16),(1,19,11)), ((0,6,16),(1,19,12)), ((0,6,16),(1,19,13)), ((0,6,16),(1,20,5)), ((0,6,16),(1,20,6)), ((0,6,16),(1,20,7)), ((0,6,16),(1,20,11)), ((0,6,16),(1,20,12)), ((0,6,16),(1,20,13)), ((0,6,16),(1,22,5)), ((0,6,16),(1,22,6)), ((0,6,16),(1,22,7)), ((0,6,16),(1,22,8)), ((0,6,16),(1,22,9)), ((0,11,14),(0,11,15)), ((0,11,14),(0,11,16)), ((0,11,14),(0,12,14)), ((0,11,14),(0,12,15))]

private def b2_k500 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,11,14),(0,13,14)), ((0,11,14),(0,13,15)), ((0,11,14),(1,17,14)), ((0,11,14),(1,17,15)), ((0,11,14),(1,17,16)), ((0,11,14),(1,18,8)), ((0,11,14),(1,18,9)), ((0,11,14),(1,18,11)), ((0,11,14),(1,18,12)), ((0,11,14),(1,18,13)), ((0,11,14),(1,20,5)), ((0,11,14),(1,20,6)), ((0,11,14),(1,20,11)), ((0,11,14),(1,20,12)), ((0,11,14),(1,20,13)), ((0,11,14),(1,22,5)), ((0,11,14),(1,22,6)), ((0,11,14),(1,22,8)), ((0,11,14),(1,22,9)), ((0,11,16),(0,12,14)), ((0,11,16),(0,13,14)), ((0,11,16),(0,13,16)), ((0,11,16),(1,17,14)), ((0,11,16),(1,18,8)), ((0,11,16),(1,18,9)), ((0,11,16),(1,18,11)), ((0,11,16),(1,18,12)), ((0,11,16),(1,18,13)), ((0,11,16),(1,22,5)), ((0,11,16),(1,22,6)), ((0,12,14),(0,12,15)), ((0,12,14),(0,13,14)), ((0,12,14),(0,13,15)), ((0,12,14),(0,13,16)), ((0,12,14),(1,17,14)), ((0,12,14),(1,17,15)), ((0,12,14),(1,17,16)), ((0,12,14),(1,18,8)), ((0,12,14),(1,18,9)), ((0,12,14),(1,18,11)), ((0,12,14),(1,18,12)), ((0,12,14),(1,18,13)), ((0,12,14),(1,20,5)), ((0,12,14),(1,20,6)), ((0,12,14),(1,20,11)), ((0,12,14),(1,20,12)), ((0,12,14),(1,20,13)), ((0,12,14),(1,22,5)), ((0,12,14),(1,22,6)), ((0,12,14),(1,22,8)), ((0,12,14),(1,22,9)), ((0,13,14),(0,13,15)), ((0,13,14),(0,13,16)), ((0,13,14),(1,17,14)), ((0,13,14),(1,17,15)), ((0,13,14),(1,17,16)), ((0,13,14),(1,18,8)), ((0,13,14),(1,18,9)), ((0,13,14),(1,18,11)), ((0,13,14),(1,18,12)), ((0,13,14),(1,18,13)), ((0,13,14),(1,20,5)), ((0,13,14),(1,20,6)), ((0,13,14),(1,20,11)), ((0,13,14),(1,20,12)), ((0,13,14),(1,20,13)), ((0,13,14),(1,22,5)), ((0,13,14),(1,22,6)), ((0,13,14),(1,22,8)), ((0,13,14),(1,22,9)), ((0,13,16),(1,17,16)), ((0,13,16),(1,18,8)), ((0,13,16),(1,18,9)), ((0,13,16),(1,18,11)), ((0,13,16),(1,18,12)), ((0,13,16),(1,18,13)), ((0,13,16),(1,22,5)), ((0,13,16),(1,22,6)), ((1,17,14),(1,18,8)), ((1,17,14),(1,18,9)), ((1,17,14),(1,18,11)), ((1,17,14),(1,18,12)), ((1,17,14),(1,18,13)), ((1,17,14),(1,20,5)), ((1,17,14),(1,20,6)), ((1,17,14),(1,20,11)), ((1,17,14),(1,20,12)), ((1,17,14),(1,20,13)), ((1,17,14),(1,22,5)), ((1,17,14),(1,22,6)), ((1,17,14),(1,22,8)), ((1,17,14),(1,22,9)), ((1,17,16),(1,18,8)), ((1,17,16),(1,18,9)), ((1,17,16),(1,18,11)), ((1,17,16),(1,18,12)), ((1,17,16),(1,18,13)), ((1,17,16),(1,22,5)), ((1,17,16),(1,22,6)), ((1,18,8),(1,18,9))]

private def b2_k600 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((1,18,8),(1,18,11)), ((1,18,8),(1,18,12)), ((1,18,8),(1,18,13)), ((1,18,8),(1,19,8)), ((1,18,8),(1,19,9)), ((1,18,8),(1,19,11)), ((1,18,8),(1,19,12)), ((1,18,8),(1,19,13)), ((1,18,8),(1,20,5)), ((1,18,8),(1,20,6)), ((1,18,8),(1,20,7)), ((1,18,8),(1,20,11)), ((1,18,8),(1,20,12)), ((1,18,8),(1,20,13)), ((1,18,8),(1,22,5)), ((1,18,8),(1,22,6)), ((1,18,8),(1,22,7)), ((1,18,8),(1,22,8)), ((1,18,8),(1,22,9)), ((1,18,9),(1,18,10)), ((1,18,9),(1,18,11)), ((1,18,9),(1,18,12)), ((1,18,9),(1,18,13)), ((1,18,9),(1,19,9)), ((1,18,9),(1,19,10)), ((1,18,9),(1,19,11)), ((1,18,9),(1,19,12)), ((1,18,9),(1,19,13)), ((1,18,9),(1,20,6)), ((1,18,9),(1,20,7)), ((1,18,9),(1,20,11)), ((1,18,9),(1,20,12)), ((1,18,9),(1,20,13)), ((1,18,9),(1,21,7)), ((1,18,9),(1,21,11)), ((1,18,9),(1,21,12)), ((1,18,9),(1,21,13)), ((1,18,9),(1,22,5)), ((1,18,9),(1,22,6)), ((1,18,9),(1,22,7)), ((1,18,9),(1,22,8)), ((1,18,9),(1,22,9)), ((1,18,9),(1,22,10)), ((1,18,11),(1,18,12)), ((1,18,11),(1,18,13)), ((1,18,11),(1,19,11)), ((1,18,11),(1,19,12)), ((1,18,11),(1,19,13)), ((1,18,11),(1,20,11)), ((1,18,11),(1,20,12)), ((1,18,11),(1,20,13)), ((1,18,11),(1,22,5)), ((1,18,11),(1,22,6)), ((1,18,11),(1,22,7)), ((1,18,11),(1,22,8)), ((1,18,11),(1,22,9)), ((1,18,12),(1,18,13)), ((1,18,12),(1,19,12)), ((1,18,12),(1,19,13)), ((1,18,12),(1,20,12)), ((1,18,12),(1,20,13)), ((1,18,12),(1,22,5)), ((1,18,12),(1,22,6)), ((1,18,12),(1,22,7)), ((1,18,12),(1,22,8)), ((1,18,12),(1,22,9)), ((1,18,13),(1,19,13)), ((1,18,13),(1,20,13)), ((1,18,13),(1,22,5)), ((1,18,13),(1,22,6)), ((1,18,13),(1,22,7)), ((1,18,13),(1,22,8)), ((1,18,13),(1,22,9)), ((1,22,5),(1,22,6)), ((1,22,5),(1,22,8)), ((1,22,5),(1,22,9)), ((1,22,6),(1,22,7)), ((1,22,6),(1,22,9))]

private lemma b2_hlink :
    ∀ a ∈ b2_allC, ∀ b ∈ b2_allC, b2_memNat (b2_enc b) (b2_keysByFirst (b2_enc a)) = true →
          (b2_k0.contains (a, b) || b2_k100.contains (a, b) || b2_k200.contains (a, b) || b2_k300.contains (a, b) || b2_k400.contains (a, b) || b2_k500.contains (a, b) || b2_k600.contains (a, b)) = true := by
  have hallC_bnd : b2_allC.all (fun c => Nat.blt c.1 2 && Nat.blt c.2.1 23 && Nat.blt c.2.2 23) = true := by decide
  have henc_inj_fn : ∀ a ∈ b2_allC, ∀ b ∈ b2_allC, b2_enc a = b2_enc b → a = b := by
    intro a ha b hb heq
    have ha' := List.all_eq_true.mp hallC_bnd a ha
    have hb' := List.all_eq_true.mp hallC_bnd b hb
    simp only [Bool.and_eq_true, Nat.blt_eq] at ha' hb'
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    dsimp only [b2_enc] at heq; dsimp only at ha' hb'
    have h0 : a0 = b0 := by omega
    have h1 : a1 = b1 := by omega
    have h2 : a2 = b2 := by omega
    subst h0; subst h1; subst h2; rfl
  have hlt2000 : ∀ c ∈ b2_allC, b2_enc c < 2000 := fun c hc => by
    have h := List.all_eq_true.mp hallC_bnd c hc
    simp only [Bool.and_eq_true, Nat.blt_eq] at h; dsimp only [b2_enc]; omega
  have henc_inj_bnd : ∀ a b : ℕ × ℕ × ℕ,
      (Nat.blt a.1 2 && Nat.blt a.2.1 23 && Nat.blt a.2.2 23) = true →
      (Nat.blt b.1 2 && Nat.blt b.2.1 23 && Nat.blt b.2.2 23) = true →
      b2_enc a = b2_enc b → a = b := by
    intro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ha hb heq
    simp only [Bool.and_eq_true, Nat.blt_eq] at ha hb
    dsimp only [b2_enc] at heq
    have h0 : a0 = b0 := by omega
    have h1 : a1 = b1 := by omega
    have h2 : a2 = b2 := by omega
    subst h0; subst h1; subst h2; rfl
  have hlt2000_bnd : ∀ c : ℕ × ℕ × ℕ, (Nat.blt c.1 2 && Nat.blt c.2.1 23 && Nat.blt c.2.2 23) = true → b2_enc c < 2000 := by
    intro ⟨c0, c1, c2⟩ hc; simp only [Bool.and_eq_true, Nat.blt_eq] at hc; dsimp only [b2_enc]; omega
  have hzip_mem : ∀ (ks : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (ksE : List ℕ),
      ks.length = ksE.length →
      (ks.zip ksE).all (fun pe => Nat.beq (b2_enc pe.1.1 * 2000 + b2_enc pe.1.2) pe.2) = true →
      ks.all (fun p => Nat.blt p.1.1 2 && Nat.blt p.1.2.1 23 && Nat.blt p.1.2.2 23 &&
                       Nat.blt p.2.1 2 && Nat.blt p.2.2.1 23 && Nat.blt p.2.2.2 23) = true →
      ∀ a ∈ b2_allC, ∀ b ∈ b2_allC, b2_memNat (b2_enc a * 2000 + b2_enc b) ksE = true → ks.contains (a, b) = true := by
    intro ks ksE hlen hzip hall a ha b hb hme
    obtain ⟨e, he_m, he_eq⟩ := List.any_eq_true.mp hme
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem he_m
    have hidx_k : idx < ks.length := hlen ▸ hidx_lt
    have hidx_z : idx < (ks.zip ksE).length := by rw [List.length_zip, hlen, min_self]; exact hidx_lt
    have hz := List.all_eq_true.mp hzip _ (List.getElem_mem hidx_z)
    simp only [List.getElem_zip] at hz
    have hp_m : ks[idx]'hidx_k ∈ ks := List.getElem_mem hidx_k
    have hpm := List.all_eq_true.mp hall _ hp_m
    simp only [Bool.and_eq_true] at hpm
    have hpm1 : (Nat.blt (ks[idx]'hidx_k).1.1 2 && Nat.blt (ks[idx]'hidx_k).1.2.1 23 && Nat.blt (ks[idx]'hidx_k).1.2.2 23) = true := by
      simp only [Bool.and_eq_true]; exact ⟨⟨hpm.1.1.1.1.1, hpm.1.1.1.1.2⟩, hpm.1.1.1.2⟩
    have hpm2 : (Nat.blt (ks[idx]'hidx_k).2.1 2 && Nat.blt (ks[idx]'hidx_k).2.2.1 23 && Nat.blt (ks[idx]'hidx_k).2.2.2 23) = true := by
      simp only [Bool.and_eq_true]; exact ⟨⟨hpm.1.1.2, hpm.1.2⟩, hpm.2⟩
    have ha_b := List.all_eq_true.mp hallC_bnd a ha
    have hb_b := List.all_eq_true.mp hallC_bnd b hb
    have heq : b2_enc a * 2000 + b2_enc b = b2_enc (ks[idx]'hidx_k).1 * 2000 + b2_enc (ks[idx]'hidx_k).2 := by
      rw [Nat.beq_eq.mp he_eq, ← Nat.beq_eq.mp hz]
    have h1 := hlt2000_bnd b hb_b; have h2 := hlt2000_bnd _ hpm2
    have ⟨hqa, hqb⟩ := b2_div2000 _ _ _ _ h1 h2 heq
    have ha_eq := henc_inj_bnd a _ ha_b hpm1 hqa
    have hb_eq := henc_inj_bnd b _ hb_b hpm2 hqb
    rw [List.contains_eq_mem, decide_eq_true_eq]
    have : (a, b) = ks[idx]'hidx_k := Prod.ext ha_eq hb_eq
    rw [this]; exact hp_m
  have hlinkE_159 := b2_comb_hlinkE_159
  have hlinkE_162 := b2_comb_hlinkE_162
  have hlinkE_163 := b2_comb_hlinkE_163
  have hlinkE_164 := b2_comb_hlinkE_164
  have hlinkE_165 := b2_comb_hlinkE_165
  have hlinkE_166 := b2_comb_hlinkE_166
  have hlinkE_189 := b2_comb_hlinkE_189
  have hlinkE_191 := b2_comb_hlinkE_191
  have hlinkE_192 := b2_comb_hlinkE_192
  have hlinkE_193 := b2_comb_hlinkE_193
  have hlinkE_195 := b2_comb_hlinkE_195
  have hlinkE_196 := b2_comb_hlinkE_196
  have hlinkE_344 := b2_comb_hlinkE_344
  have hlinkE_346 := b2_comb_hlinkE_346
  have hlinkE_374 := b2_comb_hlinkE_374
  have hlinkE_404 := b2_comb_hlinkE_404
  have hlinkE_406 := b2_chkgrp_72.2.1
  have hlinkE_1524 := b2_comb_hlinkE_1524
  have hlinkE_1526 := b2_chkgrp_74.2.1
  have hlinkE_1548 := b2_comb_hlinkE_1548
  have hlinkE_1549 := b2_comb_hlinkE_1549
  have hlinkE_1551 := b2_comb_hlinkE_1551
  have hlinkE_1552 := b2_chkgrp_81.2.2.2
  have hlinkE_1553 := b2_chkgrp_82.1
  have hlinkE_1665 := b2_chkgrp_82.2.1
  have hlinkE_1666 := b2_chkgrp_82.2.2
  have hlinkE : ([159,162,163,164,165,166,189,191,192,193,195,196,344,346,374,404,406,1524,1526,1548,1549,1551,1552,1553,1665,1666] : List ℕ).all (fun a =>
      (b2_keysByFirst a).all (fun b => b2_memNat (a * 2000 + b) b2_kE_0 || b2_memNat (a * 2000 + b) b2_kE_100 || b2_memNat (a * 2000 + b) b2_kE_200 || b2_memNat (a * 2000 + b) b2_kE_300 || b2_memNat (a * 2000 + b) b2_kE_400 || b2_memNat (a * 2000 + b) b2_kE_500 || b2_memNat (a * 2000 + b) b2_kE_600)) = true := by
    rw [List.all_eq_true]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hlinkE_159
    · exact hlinkE_162
    · exact hlinkE_163
    · exact hlinkE_164
    · exact hlinkE_165
    · exact hlinkE_166
    · exact hlinkE_189
    · exact hlinkE_191
    · exact hlinkE_192
    · exact hlinkE_193
    · exact hlinkE_195
    · exact hlinkE_196
    · exact hlinkE_344
    · exact hlinkE_346
    · exact hlinkE_374
    · exact hlinkE_404
    · exact hlinkE_406
    · exact hlinkE_1524
    · exact hlinkE_1526
    · exact hlinkE_1548
    · exact hlinkE_1549
    · exact hlinkE_1551
    · exact hlinkE_1552
    · exact hlinkE_1553
    · exact hlinkE_1665
    · exact hlinkE_1666
  have hfirst_mem : b2_allC.all (fun a => (b2_keysByFirst (b2_enc a)).isEmpty || b2_memNat (b2_enc a) ([159,162,163,164,165,166,189,191,192,193,195,196,344,346,374,404,406,1524,1526,1548,1549,1551,1552,1553,1665,1666] : List ℕ)) = true := by decide

  intro a ha b hb hmb
  have hfa : b2_enc a ∈ ([159,162,163,164,165,166,189,191,192,193,195,196,344,346,374,404,406,1524,1526,1548,1549,1551,1552,1553,1665,1666] : List ℕ) := by
    have hf := List.all_eq_true.mp hfirst_mem a ha
    simp only [Bool.or_eq_true] at hf
    rcases hf with hemp | hm
    · rw [List.isEmpty_iff] at hemp; rw [hemp] at hmb; simp [b2_memNat] at hmb
    · obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hm; rwa [Nat.beq_eq.mp heq]
  have hbm : b2_enc b ∈ b2_keysByFirst (b2_enc a) := by
    obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hmb; rwa [Nat.beq_eq.mp heq]
  have he := List.all_eq_true.mp (List.all_eq_true.mp hlinkE (b2_enc a) hfa) (b2_enc b) hbm
  simp only [Bool.or_eq_true] at he ⊢
  rcases he with (((((h0 | h100) | h200) | h300) | h400) | h500) | h600
  · left; left; left; left; left; left; exact hzip_mem b2_k0 b2_kE_0 (by decide) (by decide) (by decide) a ha b hb h0
  · left; left; left; left; left; right; exact hzip_mem b2_k100 b2_kE_100 (by decide) (by decide) (by decide) a ha b hb h100
  · left; left; left; left; right; exact hzip_mem b2_k200 b2_kE_200 (by decide) (by decide) (by decide) a ha b hb h200
  · left; left; left; right; exact hzip_mem b2_k300 b2_kE_300 (by decide) (by decide) (by decide) a ha b hb h300
  · left; left; right; exact hzip_mem b2_k400 b2_kE_400 (by decide) (by decide) (by decide) a ha b hb h400
  · left; right; exact hzip_mem b2_k500 b2_kE_500 (by decide) (by decide) (by decide) a ha b hb h500
  · right; exact hzip_mem b2_k600 b2_kE_600 (by decide) (by decide) (by decide) a ha b hb h600

set_option maxHeartbeats 800000 in
private lemma b2_disj_forb
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 23 → V) (hinj : Function.Injective emb)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb a) (emb b))
    (c1 c2 : ℕ × ℕ × ℕ)
    (hc1 : c1 ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)] : List (ℕ × ℕ × ℕ)))
    (hc2 : c2 ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)] : List (ℕ × ℕ × ℕ)))
    (hne : c1 ≠ c2)
    (hnc1 : ([((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (c1, c2) = false)
    (hnc2 : ([((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (c2, c1) = false)
    (r1a r1b r2a r2b : V)
    (hr1a : ∀ i : Fin 23, r1a ≠ emb i) (hr2a : ∀ i : Fin 23, r2a ≠ emb i) (hr1a2a : r1a ≠ r2a)
    (hr1b : c1.1 = 0 → (∀ i : Fin 23, r1b ≠ emb i) ∧ r1b ≠ r1a ∧ r1b ≠ r2a)
    (hr2b : c2.1 = 0 → (∀ i : Fin 23, r2b ≠ emb i) ∧ r2b ≠ r1a ∧ r2b ≠ r2a ∧ (c1.1 = 0 → r2b ≠ r1b))
    (hw1 : if c1.1 == 0 then
            (∃ h1 : c1.2.1 < 23, ∃ h2 : c1.2.2 < 23,
              M.Adj (emb ⟨c1.2.1, h1⟩) r1a ∧ M.Adj r1a r1b ∧ M.Adj (emb ⟨c1.2.2, h2⟩) r1b)
          else
            (∃ h1 : c1.2.1 < 23, ∃ h2 : c1.2.2 < 23,
              M.Adj (emb ⟨c1.2.1, h1⟩) r1a ∧ M.Adj (emb ⟨c1.2.2, h2⟩) r1a))
    (hw2 : if c2.1 == 0 then
            (∃ h1 : c2.2.1 < 23, ∃ h2 : c2.2.2 < 23,
              M.Adj (emb ⟨c2.2.1, h1⟩) r2a ∧ M.Adj r2a r2b ∧ M.Adj (emb ⟨c2.2.2, h2⟩) r2b)
          else
            (∃ h1 : c2.2.1 < 23, ∃ h2 : c2.2.2 < 23,
              M.Adj (emb ⟨c2.2.1, h1⟩) r2a ∧ M.Adj (emb ⟨c2.2.2, h2⟩) r2a)) :
    False := by
  let swap1 (x : ℕ) : ℕ := if Nat.beq x 6 then 7 else if Nat.beq x 7 then 6 else if Nat.beq x 18 then 19 else if Nat.beq x 19 then 18 else x
  let swap2 (x : ℕ) : ℕ := if Nat.beq x 9 then 10 else if Nat.beq x 10 then 9 else if Nat.beq x 20 then 21 else if Nat.beq x 21 then 20 else x
  let swapB (x : ℕ) : ℕ :=
    if Nat.beq x 1 then 2 else if Nat.beq x 2 then 1 else if Nat.beq x 5 then 8 else if Nat.beq x 8 then 5
    else if Nat.beq x 6 then 9 else if Nat.beq x 9 then 6 else if Nat.beq x 7 then 10 else if Nat.beq x 10 then 7
    else if Nat.beq x 14 then 15 else if Nat.beq x 15 then 14 else if Nat.beq x 18 then 20 else if Nat.beq x 20 then 18
    else if Nat.beq x 19 then 21 else if Nat.beq x 21 then 19 else x
  let actV (gi x : ℕ) : ℕ :=
    if Nat.beq gi 0 then x else if Nat.beq gi 1 then swap1 x else if Nat.beq gi 2 then swap2 x
    else if Nat.beq gi 3 then swap2 (swap1 x) else if Nat.beq gi 4 then swapB x
    else if Nat.beq gi 5 then swapB (swap1 x) else if Nat.beq gi 6 then swapB (swap2 x)
    else swapB (swap2 (swap1 x))
  let allC : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)]
  let reps : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,9), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,11,14), (0,11,16), (0,12,14), (0,13,14), (0,13,16), (1,17,14), (1,17,16), (1,18,8), (1,18,9), (1,18,11), (1,18,12), (1,18,13), (1,22,5), (1,22,6)]
  let cp16 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))]
  let cp16E : List ℕ := [324165,326375,329524,330375,504254,506374,508374,511525,688406,690406,693526,813524,813525,3049525,3049526,3051526]
  let enc (c : ℕ × ℕ × ℕ) : ℕ := c.1 * 1000 + c.2.1 * 30 + c.2.2
  let keysByFirst (a : ℕ) : List ℕ := (if Nat.blt a 346 then (if Nat.blt a 189 then (if Nat.blt a 164 then (if Nat.blt a 162 then (if Nat.beq a 159 then [160,162,163,164,165,166,188,189,190,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,311,312,313,314,316,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1550,1551,1552,1553,1605,1606,1611,1612,1613,1635,1636,1641,1642,1643,1665,1666,1668,1669,1670] else []) else (if Nat.blt a 163 then (if Nat.beq a 162 then [163,164,166,189,191,192,193,195,196,252,253,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 163 then [164,165,166,189,191,192,193,195,196,253,254,255,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))) else (if Nat.blt a 165 then (if Nat.beq a 164 then [165,166,189,191,192,193,195,196,254,255,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.blt a 166 then (if Nat.beq a 165 then [166,189,191,192,193,195,196,254,256,281,282,283,284,286,344,345,346,374,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 166 then [189,191,192,193,195,196,256,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else [])))) else (if Nat.blt a 193 then (if Nat.blt a 191 then (if Nat.beq a 189 then [190,191,192,193,195,196,220,221,222,223,225,226,344,346,374,404,406,1524,1526,1548,1549,1550,1551,1552,1553,1578,1579,1580,1581,1582,1583,1665,1666,1667] else []) else (if Nat.blt a 192 then (if Nat.beq a 191 then [192,193,195,196,221,222,223,225,226,281,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 192 then [193,195,196,222,223,225,226,282,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []))) else (if Nat.blt a 196 then (if Nat.blt a 195 then (if Nat.beq a 193 then [195,196,223,225,226,283,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 195 then [196,225,226,284,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else [])) else (if Nat.blt a 344 then (if Nat.beq a 196 then [226,286,344,345,346,374,375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 344 then [345,346,374,375,404,405,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))))) else (if Nat.blt a 1548 then (if Nat.blt a 406 then (if Nat.blt a 374 then (if Nat.beq a 346 then [374,404,406,1524,1548,1549,1551,1552,1553,1665,1666] else []) else (if Nat.blt a 404 then (if Nat.beq a 374 then [375,404,405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 404 then [405,406,1524,1525,1526,1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []))) else (if Nat.blt a 1524 then (if Nat.beq a 406 then [1526,1548,1549,1551,1552,1553,1665,1666] else []) else (if Nat.blt a 1526 then (if Nat.beq a 1524 then [1548,1549,1551,1552,1553,1605,1606,1611,1612,1613,1665,1666,1668,1669] else []) else (if Nat.beq a 1526 then [1548,1549,1551,1552,1553,1665,1666] else [])))) else (if Nat.blt a 1552 then (if Nat.blt a 1549 then (if Nat.beq a 1548 then [1549,1551,1552,1553,1578,1579,1581,1582,1583,1605,1606,1607,1611,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.blt a 1551 then (if Nat.beq a 1549 then [1550,1551,1552,1553,1579,1580,1581,1582,1583,1606,1607,1611,1612,1613,1637,1641,1642,1643,1665,1666,1667,1668,1669,1670] else []) else (if Nat.beq a 1551 then [1552,1553,1581,1582,1583,1611,1612,1613,1665,1666,1667,1668,1669] else []))) else (if Nat.blt a 1665 then (if Nat.blt a 1553 then (if Nat.beq a 1552 then [1553,1582,1583,1612,1613,1665,1666,1667,1668,1669] else []) else (if Nat.beq a 1553 then [1583,1613,1665,1666,1667,1668,1669] else [])) else (if Nat.blt a 1666 then (if Nat.beq a 1665 then [1666,1668,1669] else []) else (if Nat.beq a 1666 then [1667,1669] else []))))))
  let actC (gi : ℕ) (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
    let u := actV gi c.2.1; let v := actV gi c.2.2
    if Nat.beq c.1 0 then (if Nat.ble u v then (0, u, v) else (0, v, u)) else (1, u, v)
  let actE (gi : ℕ) (c : ℕ × ℕ × ℕ) : ℕ :=
    let u := actV gi c.2.1; let v := actV gi c.2.2
    if Nat.beq c.1 0 then (if Nat.ble u v then u * 30 + v else v * 30 + u) else 1000 + u * 30 + v
  let k0 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,9),(0,5,10)), ((0,5,9),(0,5,12)), ((0,5,9),(0,5,13)), ((0,5,9),(0,5,14)), ((0,5,9),(0,5,15)), ((0,5,9),(0,5,16)), ((0,5,9),(0,6,8)), ((0,5,9),(0,6,9)), ((0,5,9),(0,6,10)), ((0,5,9),(0,6,11)), ((0,5,9),(0,6,12)), ((0,5,9),(0,6,13)), ((0,5,9),(0,6,15)), ((0,5,9),(0,6,16)), ((0,5,9),(0,8,12)), ((0,5,9),(0,8,13)), ((0,5,9),(0,8,14)), ((0,5,9),(0,8,15)), ((0,5,9),(0,8,16)), ((0,5,9),(0,9,11)), ((0,5,9),(0,9,12)), ((0,5,9),(0,9,13)), ((0,5,9),(0,9,14)), ((0,5,9),(0,9,16)), ((0,5,9),(0,10,11)), ((0,5,9),(0,10,12)), ((0,5,9),(0,10,13)), ((0,5,9),(0,10,14)), ((0,5,9),(0,10,16)), ((0,5,9),(0,11,14)), ((0,5,9),(0,11,15)), ((0,5,9),(0,11,16)), ((0,5,9),(0,12,14)), ((0,5,9),(0,12,15)), ((0,5,9),(0,13,14)), ((0,5,9),(0,13,15)), ((0,5,9),(0,13,16)), ((0,5,9),(1,17,14)), ((0,5,9),(1,17,15)), ((0,5,9),(1,17,16)), ((0,5,9),(1,18,8)), ((0,5,9),(1,18,9)), ((0,5,9),(1,18,10)), ((0,5,9),(1,18,11)), ((0,5,9),(1,18,12)), ((0,5,9),(1,18,13)), ((0,5,9),(1,20,5)), ((0,5,9),(1,20,6)), ((0,5,9),(1,20,11)), ((0,5,9),(1,20,12)), ((0,5,9),(1,20,13)), ((0,5,9),(1,21,5)), ((0,5,9),(1,21,6)), ((0,5,9),(1,21,11)), ((0,5,9),(1,21,12)), ((0,5,9),(1,21,13)), ((0,5,9),(1,22,5)), ((0,5,9),(1,22,6)), ((0,5,9),(1,22,8)), ((0,5,9),(1,22,9)), ((0,5,9),(1,22,10)), ((0,5,12),(0,5,13)), ((0,5,12),(0,5,14)), ((0,5,12),(0,5,16)), ((0,5,12),(0,6,9)), ((0,5,12),(0,6,11)), ((0,5,12),(0,6,12)), ((0,5,12),(0,6,13)), ((0,5,12),(0,6,15)), ((0,5,12),(0,6,16)), ((0,5,12),(0,8,12)), ((0,5,12),(0,8,13)), ((0,5,12),(0,8,14)), ((0,5,12),(0,8,15)), ((0,5,12),(0,8,16)), ((0,5,12),(0,9,11)), ((0,5,12),(0,9,12)), ((0,5,12),(0,9,13)), ((0,5,12),(0,9,14)), ((0,5,12),(0,9,16)), ((0,5,12),(0,11,14)), ((0,5,12),(0,11,15)), ((0,5,12),(0,11,16)), ((0,5,12),(0,12,14)), ((0,5,12),(0,12,15)), ((0,5,12),(0,13,14)), ((0,5,12),(0,13,15)), ((0,5,12),(0,13,16)), ((0,5,12),(1,17,14)), ((0,5,12),(1,17,15)), ((0,5,12),(1,17,16)), ((0,5,12),(1,18,8)), ((0,5,12),(1,18,9)), ((0,5,12),(1,18,11)), ((0,5,12),(1,18,12)), ((0,5,12),(1,18,13)), ((0,5,12),(1,20,5)), ((0,5,12),(1,20,6)), ((0,5,12),(1,20,11)), ((0,5,12),(1,20,12))]
  let k100 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,12),(1,20,13)), ((0,5,12),(1,22,5)), ((0,5,12),(1,22,6)), ((0,5,12),(1,22,8)), ((0,5,12),(1,22,9)), ((0,5,13),(0,5,14)), ((0,5,13),(0,5,15)), ((0,5,13),(0,5,16)), ((0,5,13),(0,6,9)), ((0,5,13),(0,6,11)), ((0,5,13),(0,6,12)), ((0,5,13),(0,6,13)), ((0,5,13),(0,6,15)), ((0,5,13),(0,6,16)), ((0,5,13),(0,8,13)), ((0,5,13),(0,8,14)), ((0,5,13),(0,8,15)), ((0,5,13),(0,8,16)), ((0,5,13),(0,9,11)), ((0,5,13),(0,9,12)), ((0,5,13),(0,9,13)), ((0,5,13),(0,9,14)), ((0,5,13),(0,9,16)), ((0,5,13),(0,11,14)), ((0,5,13),(0,11,15)), ((0,5,13),(0,11,16)), ((0,5,13),(0,12,14)), ((0,5,13),(0,13,14)), ((0,5,13),(0,13,15)), ((0,5,13),(0,13,16)), ((0,5,13),(1,17,14)), ((0,5,13),(1,17,15)), ((0,5,13),(1,17,16)), ((0,5,13),(1,18,8)), ((0,5,13),(1,18,9)), ((0,5,13),(1,18,11)), ((0,5,13),(1,18,12)), ((0,5,13),(1,18,13)), ((0,5,13),(1,20,5)), ((0,5,13),(1,20,6)), ((0,5,13),(1,20,11)), ((0,5,13),(1,20,12)), ((0,5,13),(1,20,13)), ((0,5,13),(1,22,5)), ((0,5,13),(1,22,6)), ((0,5,13),(1,22,8)), ((0,5,13),(1,22,9)), ((0,5,14),(0,5,15)), ((0,5,14),(0,5,16)), ((0,5,14),(0,6,9)), ((0,5,14),(0,6,11)), ((0,5,14),(0,6,12)), ((0,5,14),(0,6,13)), ((0,5,14),(0,6,15)), ((0,5,14),(0,6,16)), ((0,5,14),(0,8,14)), ((0,5,14),(0,8,15)), ((0,5,14),(0,8,16)), ((0,5,14),(0,9,11)), ((0,5,14),(0,9,12)), ((0,5,14),(0,9,13)), ((0,5,14),(0,9,14)), ((0,5,14),(0,9,16)), ((0,5,14),(0,11,14)), ((0,5,14),(0,11,15)), ((0,5,14),(0,11,16)), ((0,5,14),(0,12,14)), ((0,5,14),(0,12,15)), ((0,5,14),(0,13,14)), ((0,5,14),(0,13,15)), ((0,5,14),(0,13,16)), ((0,5,14),(1,17,15)), ((0,5,14),(1,17,16)), ((0,5,14),(1,18,8)), ((0,5,14),(1,18,9)), ((0,5,14),(1,18,11)), ((0,5,14),(1,18,12)), ((0,5,14),(1,18,13)), ((0,5,14),(1,20,5)), ((0,5,14),(1,20,6)), ((0,5,14),(1,20,11)), ((0,5,14),(1,20,12)), ((0,5,14),(1,20,13)), ((0,5,14),(1,22,5)), ((0,5,14),(1,22,6)), ((0,5,14),(1,22,8)), ((0,5,14),(1,22,9)), ((0,5,15),(0,5,16)), ((0,5,15),(0,6,9)), ((0,5,15),(0,6,11)), ((0,5,15),(0,6,12)), ((0,5,15),(0,6,13)), ((0,5,15),(0,6,15)), ((0,5,15),(0,6,16)), ((0,5,15),(0,8,14)), ((0,5,15),(0,8,16)), ((0,5,15),(0,9,11)), ((0,5,15),(0,9,12)), ((0,5,15),(0,9,13)), ((0,5,15),(0,9,14))]
  let k200 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,15),(0,9,16)), ((0,5,15),(0,11,14)), ((0,5,15),(0,11,15)), ((0,5,15),(0,11,16)), ((0,5,15),(0,12,14)), ((0,5,15),(0,13,14)), ((0,5,15),(0,13,15)), ((0,5,15),(0,13,16)), ((0,5,15),(1,17,14)), ((0,5,15),(1,17,15)), ((0,5,15),(1,17,16)), ((0,5,15),(1,18,8)), ((0,5,15),(1,18,9)), ((0,5,15),(1,18,11)), ((0,5,15),(1,18,12)), ((0,5,15),(1,18,13)), ((0,5,15),(1,20,5)), ((0,5,15),(1,20,6)), ((0,5,15),(1,20,11)), ((0,5,15),(1,20,12)), ((0,5,15),(1,20,13)), ((0,5,15),(1,22,5)), ((0,5,15),(1,22,6)), ((0,5,15),(1,22,8)), ((0,5,15),(1,22,9)), ((0,5,16),(0,6,9)), ((0,5,16),(0,6,11)), ((0,5,16),(0,6,12)), ((0,5,16),(0,6,13)), ((0,5,16),(0,6,15)), ((0,5,16),(0,6,16)), ((0,5,16),(0,8,16)), ((0,5,16),(0,9,11)), ((0,5,16),(0,9,12)), ((0,5,16),(0,9,13)), ((0,5,16),(0,9,14)), ((0,5,16),(0,9,16)), ((0,5,16),(0,11,14)), ((0,5,16),(0,11,15)), ((0,5,16),(0,11,16)), ((0,5,16),(0,12,14)), ((0,5,16),(0,12,15)), ((0,5,16),(0,13,14)), ((0,5,16),(0,13,15)), ((0,5,16),(0,13,16)), ((0,5,16),(1,17,14)), ((0,5,16),(1,17,15)), ((0,5,16),(1,17,16)), ((0,5,16),(1,18,8)), ((0,5,16),(1,18,9)), ((0,5,16),(1,18,11)), ((0,5,16),(1,18,12)), ((0,5,16),(1,18,13)), ((0,5,16),(1,20,5)), ((0,5,16),(1,20,6)), ((0,5,16),(1,20,11)), ((0,5,16),(1,20,12)), ((0,5,16),(1,20,13)), ((0,5,16),(1,22,5)), ((0,5,16),(1,22,6)), ((0,5,16),(1,22,8)), ((0,5,16),(1,22,9)), ((0,6,9),(0,6,10)), ((0,6,9),(0,6,11)), ((0,6,9),(0,6,12)), ((0,6,9),(0,6,13)), ((0,6,9),(0,6,15)), ((0,6,9),(0,6,16)), ((0,6,9),(0,7,10)), ((0,6,9),(0,7,11)), ((0,6,9),(0,7,12)), ((0,6,9),(0,7,13)), ((0,6,9),(0,7,15)), ((0,6,9),(0,7,16)), ((0,6,9),(0,11,14)), ((0,6,9),(0,11,16)), ((0,6,9),(0,12,14)), ((0,6,9),(0,13,14)), ((0,6,9),(0,13,16)), ((0,6,9),(1,17,14)), ((0,6,9),(1,17,16)), ((0,6,9),(1,18,8)), ((0,6,9),(1,18,9)), ((0,6,9),(1,18,10)), ((0,6,9),(1,18,11)), ((0,6,9),(1,18,12)), ((0,6,9),(1,18,13)), ((0,6,9),(1,19,8)), ((0,6,9),(1,19,9)), ((0,6,9),(1,19,10)), ((0,6,9),(1,19,11)), ((0,6,9),(1,19,12)), ((0,6,9),(1,19,13)), ((0,6,9),(1,22,5)), ((0,6,9),(1,22,6)), ((0,6,9),(1,22,7)), ((0,6,11),(0,6,12)), ((0,6,11),(0,6,13)), ((0,6,11),(0,6,15)), ((0,6,11),(0,6,16))]
  let k300 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,6,11),(0,7,11)), ((0,6,11),(0,7,12)), ((0,6,11),(0,7,13)), ((0,6,11),(0,7,15)), ((0,6,11),(0,7,16)), ((0,6,11),(0,9,11)), ((0,6,11),(0,9,12)), ((0,6,11),(0,9,13)), ((0,6,11),(0,9,14)), ((0,6,11),(0,9,16)), ((0,6,11),(0,11,14)), ((0,6,11),(0,11,15)), ((0,6,11),(0,11,16)), ((0,6,11),(0,12,14)), ((0,6,11),(0,12,15)), ((0,6,11),(0,13,14)), ((0,6,11),(0,13,15)), ((0,6,11),(0,13,16)), ((0,6,11),(1,17,14)), ((0,6,11),(1,17,15)), ((0,6,11),(1,17,16)), ((0,6,11),(1,18,8)), ((0,6,11),(1,18,9)), ((0,6,11),(1,18,11)), ((0,6,11),(1,18,12)), ((0,6,11),(1,18,13)), ((0,6,11),(1,19,8)), ((0,6,11),(1,19,9)), ((0,6,11),(1,19,11)), ((0,6,11),(1,19,12)), ((0,6,11),(1,19,13)), ((0,6,11),(1,20,5)), ((0,6,11),(1,20,6)), ((0,6,11),(1,20,7)), ((0,6,11),(1,20,11)), ((0,6,11),(1,20,12)), ((0,6,11),(1,20,13)), ((0,6,11),(1,22,5)), ((0,6,11),(1,22,6)), ((0,6,11),(1,22,7)), ((0,6,11),(1,22,8)), ((0,6,11),(1,22,9)), ((0,6,12),(0,6,13)), ((0,6,12),(0,6,15)), ((0,6,12),(0,6,16)), ((0,6,12),(0,7,12)), ((0,6,12),(0,7,13)), ((0,6,12),(0,7,15)), ((0,6,12),(0,7,16)), ((0,6,12),(0,9,12)), ((0,6,12),(0,9,13)), ((0,6,12),(0,9,14)), ((0,6,12),(0,9,16)), ((0,6,12),(0,11,14)), ((0,6,12),(0,11,15)), ((0,6,12),(0,11,16)), ((0,6,12),(0,12,14)), ((0,6,12),(0,12,15)), ((0,6,12),(0,13,14)), ((0,6,12),(0,13,15)), ((0,6,12),(0,13,16)), ((0,6,12),(1,17,14)), ((0,6,12),(1,17,15)), ((0,6,12),(1,17,16)), ((0,6,12),(1,18,8)), ((0,6,12),(1,18,9)), ((0,6,12),(1,18,11)), ((0,6,12),(1,18,12)), ((0,6,12),(1,18,13)), ((0,6,12),(1,19,8)), ((0,6,12),(1,19,9)), ((0,6,12),(1,19,11)), ((0,6,12),(1,19,12)), ((0,6,12),(1,19,13)), ((0,6,12),(1,20,5)), ((0,6,12),(1,20,6)), ((0,6,12),(1,20,7)), ((0,6,12),(1,20,11)), ((0,6,12),(1,20,12)), ((0,6,12),(1,20,13)), ((0,6,12),(1,22,5)), ((0,6,12),(1,22,6)), ((0,6,12),(1,22,7)), ((0,6,12),(1,22,8)), ((0,6,12),(1,22,9)), ((0,6,13),(0,6,15)), ((0,6,13),(0,6,16)), ((0,6,13),(0,7,13)), ((0,6,13),(0,7,15)), ((0,6,13),(0,7,16)), ((0,6,13),(0,9,13)), ((0,6,13),(0,9,14)), ((0,6,13),(0,9,16)), ((0,6,13),(0,11,14)), ((0,6,13),(0,11,15)), ((0,6,13),(0,11,16)), ((0,6,13),(0,12,14)), ((0,6,13),(0,12,15)), ((0,6,13),(0,13,14)), ((0,6,13),(0,13,15))]
  let k400 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,6,13),(0,13,16)), ((0,6,13),(1,17,14)), ((0,6,13),(1,17,15)), ((0,6,13),(1,17,16)), ((0,6,13),(1,18,8)), ((0,6,13),(1,18,9)), ((0,6,13),(1,18,11)), ((0,6,13),(1,18,12)), ((0,6,13),(1,18,13)), ((0,6,13),(1,19,8)), ((0,6,13),(1,19,9)), ((0,6,13),(1,19,11)), ((0,6,13),(1,19,12)), ((0,6,13),(1,19,13)), ((0,6,13),(1,20,5)), ((0,6,13),(1,20,6)), ((0,6,13),(1,20,7)), ((0,6,13),(1,20,11)), ((0,6,13),(1,20,12)), ((0,6,13),(1,20,13)), ((0,6,13),(1,22,5)), ((0,6,13),(1,22,6)), ((0,6,13),(1,22,7)), ((0,6,13),(1,22,8)), ((0,6,13),(1,22,9)), ((0,6,15),(0,6,16)), ((0,6,15),(0,7,15)), ((0,6,15),(0,7,16)), ((0,6,15),(0,9,14)), ((0,6,15),(0,9,16)), ((0,6,15),(0,11,14)), ((0,6,15),(0,11,15)), ((0,6,15),(0,11,16)), ((0,6,15),(0,12,14)), ((0,6,15),(0,12,15)), ((0,6,15),(0,13,14)), ((0,6,15),(0,13,15)), ((0,6,15),(0,13,16)), ((0,6,15),(1,17,14)), ((0,6,15),(1,17,15)), ((0,6,15),(1,17,16)), ((0,6,15),(1,18,8)), ((0,6,15),(1,18,9)), ((0,6,15),(1,18,11)), ((0,6,15),(1,18,12)), ((0,6,15),(1,18,13)), ((0,6,15),(1,19,8)), ((0,6,15),(1,19,9)), ((0,6,15),(1,19,11)), ((0,6,15),(1,19,12)), ((0,6,15),(1,19,13)), ((0,6,15),(1,20,5)), ((0,6,15),(1,20,6)), ((0,6,15),(1,20,7)), ((0,6,15),(1,20,11)), ((0,6,15),(1,20,12)), ((0,6,15),(1,20,13)), ((0,6,15),(1,22,5)), ((0,6,15),(1,22,6)), ((0,6,15),(1,22,7)), ((0,6,15),(1,22,8)), ((0,6,15),(1,22,9)), ((0,6,16),(0,7,16)), ((0,6,16),(0,9,16)), ((0,6,16),(0,11,14)), ((0,6,16),(0,11,15)), ((0,6,16),(0,11,16)), ((0,6,16),(0,12,14)), ((0,6,16),(0,12,15)), ((0,6,16),(0,13,14)), ((0,6,16),(0,13,15)), ((0,6,16),(0,13,16)), ((0,6,16),(1,17,14)), ((0,6,16),(1,17,15)), ((0,6,16),(1,17,16)), ((0,6,16),(1,18,8)), ((0,6,16),(1,18,9)), ((0,6,16),(1,18,11)), ((0,6,16),(1,18,12)), ((0,6,16),(1,18,13)), ((0,6,16),(1,19,8)), ((0,6,16),(1,19,9)), ((0,6,16),(1,19,11)), ((0,6,16),(1,19,12)), ((0,6,16),(1,19,13)), ((0,6,16),(1,20,5)), ((0,6,16),(1,20,6)), ((0,6,16),(1,20,7)), ((0,6,16),(1,20,11)), ((0,6,16),(1,20,12)), ((0,6,16),(1,20,13)), ((0,6,16),(1,22,5)), ((0,6,16),(1,22,6)), ((0,6,16),(1,22,7)), ((0,6,16),(1,22,8)), ((0,6,16),(1,22,9)), ((0,11,14),(0,11,15)), ((0,11,14),(0,11,16)), ((0,11,14),(0,12,14)), ((0,11,14),(0,12,15))]
  let k500 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,11,14),(0,13,14)), ((0,11,14),(0,13,15)), ((0,11,14),(1,17,14)), ((0,11,14),(1,17,15)), ((0,11,14),(1,17,16)), ((0,11,14),(1,18,8)), ((0,11,14),(1,18,9)), ((0,11,14),(1,18,11)), ((0,11,14),(1,18,12)), ((0,11,14),(1,18,13)), ((0,11,14),(1,20,5)), ((0,11,14),(1,20,6)), ((0,11,14),(1,20,11)), ((0,11,14),(1,20,12)), ((0,11,14),(1,20,13)), ((0,11,14),(1,22,5)), ((0,11,14),(1,22,6)), ((0,11,14),(1,22,8)), ((0,11,14),(1,22,9)), ((0,11,16),(0,12,14)), ((0,11,16),(0,13,14)), ((0,11,16),(0,13,16)), ((0,11,16),(1,17,14)), ((0,11,16),(1,18,8)), ((0,11,16),(1,18,9)), ((0,11,16),(1,18,11)), ((0,11,16),(1,18,12)), ((0,11,16),(1,18,13)), ((0,11,16),(1,22,5)), ((0,11,16),(1,22,6)), ((0,12,14),(0,12,15)), ((0,12,14),(0,13,14)), ((0,12,14),(0,13,15)), ((0,12,14),(0,13,16)), ((0,12,14),(1,17,14)), ((0,12,14),(1,17,15)), ((0,12,14),(1,17,16)), ((0,12,14),(1,18,8)), ((0,12,14),(1,18,9)), ((0,12,14),(1,18,11)), ((0,12,14),(1,18,12)), ((0,12,14),(1,18,13)), ((0,12,14),(1,20,5)), ((0,12,14),(1,20,6)), ((0,12,14),(1,20,11)), ((0,12,14),(1,20,12)), ((0,12,14),(1,20,13)), ((0,12,14),(1,22,5)), ((0,12,14),(1,22,6)), ((0,12,14),(1,22,8)), ((0,12,14),(1,22,9)), ((0,13,14),(0,13,15)), ((0,13,14),(0,13,16)), ((0,13,14),(1,17,14)), ((0,13,14),(1,17,15)), ((0,13,14),(1,17,16)), ((0,13,14),(1,18,8)), ((0,13,14),(1,18,9)), ((0,13,14),(1,18,11)), ((0,13,14),(1,18,12)), ((0,13,14),(1,18,13)), ((0,13,14),(1,20,5)), ((0,13,14),(1,20,6)), ((0,13,14),(1,20,11)), ((0,13,14),(1,20,12)), ((0,13,14),(1,20,13)), ((0,13,14),(1,22,5)), ((0,13,14),(1,22,6)), ((0,13,14),(1,22,8)), ((0,13,14),(1,22,9)), ((0,13,16),(1,17,16)), ((0,13,16),(1,18,8)), ((0,13,16),(1,18,9)), ((0,13,16),(1,18,11)), ((0,13,16),(1,18,12)), ((0,13,16),(1,18,13)), ((0,13,16),(1,22,5)), ((0,13,16),(1,22,6)), ((1,17,14),(1,18,8)), ((1,17,14),(1,18,9)), ((1,17,14),(1,18,11)), ((1,17,14),(1,18,12)), ((1,17,14),(1,18,13)), ((1,17,14),(1,20,5)), ((1,17,14),(1,20,6)), ((1,17,14),(1,20,11)), ((1,17,14),(1,20,12)), ((1,17,14),(1,20,13)), ((1,17,14),(1,22,5)), ((1,17,14),(1,22,6)), ((1,17,14),(1,22,8)), ((1,17,14),(1,22,9)), ((1,17,16),(1,18,8)), ((1,17,16),(1,18,9)), ((1,17,16),(1,18,11)), ((1,17,16),(1,18,12)), ((1,17,16),(1,18,13)), ((1,17,16),(1,22,5)), ((1,17,16),(1,22,6)), ((1,18,8),(1,18,9))]
  let k600 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((1,18,8),(1,18,11)), ((1,18,8),(1,18,12)), ((1,18,8),(1,18,13)), ((1,18,8),(1,19,8)), ((1,18,8),(1,19,9)), ((1,18,8),(1,19,11)), ((1,18,8),(1,19,12)), ((1,18,8),(1,19,13)), ((1,18,8),(1,20,5)), ((1,18,8),(1,20,6)), ((1,18,8),(1,20,7)), ((1,18,8),(1,20,11)), ((1,18,8),(1,20,12)), ((1,18,8),(1,20,13)), ((1,18,8),(1,22,5)), ((1,18,8),(1,22,6)), ((1,18,8),(1,22,7)), ((1,18,8),(1,22,8)), ((1,18,8),(1,22,9)), ((1,18,9),(1,18,10)), ((1,18,9),(1,18,11)), ((1,18,9),(1,18,12)), ((1,18,9),(1,18,13)), ((1,18,9),(1,19,9)), ((1,18,9),(1,19,10)), ((1,18,9),(1,19,11)), ((1,18,9),(1,19,12)), ((1,18,9),(1,19,13)), ((1,18,9),(1,20,6)), ((1,18,9),(1,20,7)), ((1,18,9),(1,20,11)), ((1,18,9),(1,20,12)), ((1,18,9),(1,20,13)), ((1,18,9),(1,21,7)), ((1,18,9),(1,21,11)), ((1,18,9),(1,21,12)), ((1,18,9),(1,21,13)), ((1,18,9),(1,22,5)), ((1,18,9),(1,22,6)), ((1,18,9),(1,22,7)), ((1,18,9),(1,22,8)), ((1,18,9),(1,22,9)), ((1,18,9),(1,22,10)), ((1,18,11),(1,18,12)), ((1,18,11),(1,18,13)), ((1,18,11),(1,19,11)), ((1,18,11),(1,19,12)), ((1,18,11),(1,19,13)), ((1,18,11),(1,20,11)), ((1,18,11),(1,20,12)), ((1,18,11),(1,20,13)), ((1,18,11),(1,22,5)), ((1,18,11),(1,22,6)), ((1,18,11),(1,22,7)), ((1,18,11),(1,22,8)), ((1,18,11),(1,22,9)), ((1,18,12),(1,18,13)), ((1,18,12),(1,19,12)), ((1,18,12),(1,19,13)), ((1,18,12),(1,20,12)), ((1,18,12),(1,20,13)), ((1,18,12),(1,22,5)), ((1,18,12),(1,22,6)), ((1,18,12),(1,22,7)), ((1,18,12),(1,22,8)), ((1,18,12),(1,22,9)), ((1,18,13),(1,19,13)), ((1,18,13),(1,20,13)), ((1,18,13),(1,22,5)), ((1,18,13),(1,22,6)), ((1,18,13),(1,22,7)), ((1,18,13),(1,22,8)), ((1,18,13),(1,22,9)), ((1,22,5),(1,22,6)), ((1,22,5),(1,22,8)), ((1,22,5),(1,22,9)), ((1,22,6),(1,22,7)), ((1,22,6),(1,22,9))]
  have hrep : allC.all (fun c => [0,1,2,3,4,5,6,7].any (fun gi => reps.contains (actC gi c))) = true := by decide
  have hallC_inv : [0,1,2,3,4,5,6,7].all (fun gi => allC.all (fun c => allC.contains (actC gi c))) = true := by decide
  have hcp_inv : [0,1,2,3,4,5,6,7].all (fun gi => cp16.all (fun p =>
      let a := actC gi p.1; let b := actC gi p.2
      cp16.contains (a, b) || cp16.contains (b, a))) = true := by decide
  have hallC_bnd : allC.all (fun c => Nat.blt c.1 2 && Nat.blt c.2.1 23 && Nat.blt c.2.2 23) = true := by decide
  have henc_inj_fn : ∀ a ∈ allC, ∀ b ∈ allC, enc a = enc b → a = b := by
    intro a ha b hb heq
    have ha' := List.all_eq_true.mp hallC_bnd a ha
    have hb' := List.all_eq_true.mp hallC_bnd b hb
    simp only [Bool.and_eq_true, Nat.blt_eq] at ha' hb'
    rcases a with ⟨a0, a1, a2⟩; rcases b with ⟨b0, b1, b2⟩
    dsimp only [enc] at heq; dsimp only at ha' hb'
    have h0 : a0 = b0 := by omega
    have h1 : a1 = b1 := by omega
    have h2 : a2 = b2 := by omega
    subst h0; subst h1; subst h2; rfl
  have hlt2000 : ∀ c ∈ allC, enc c < 2000 := fun c hc => by
    have h := List.all_eq_true.mp hallC_bnd c hc
    simp only [Bool.and_eq_true, Nat.blt_eq] at h; dsimp only [enc]; omega
  have henc_inj_bnd : ∀ a b : ℕ × ℕ × ℕ,
      (Nat.blt a.1 2 && Nat.blt a.2.1 23 && Nat.blt a.2.2 23) = true →
      (Nat.blt b.1 2 && Nat.blt b.2.1 23 && Nat.blt b.2.2 23) = true →
      enc a = enc b → a = b := by
    intro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ha hb heq
    simp only [Bool.and_eq_true, Nat.blt_eq] at ha hb
    dsimp only [enc] at heq
    have h0 : a0 = b0 := by omega
    have h1 : a1 = b1 := by omega
    have h2 : a2 = b2 := by omega
    subst h0; subst h1; subst h2; rfl
  have hlt2000_bnd : ∀ c : ℕ × ℕ × ℕ, (Nat.blt c.1 2 && Nat.blt c.2.1 23 && Nat.blt c.2.2 23) = true → enc c < 2000 := by
    intro ⟨c0, c1, c2⟩ hc; simp only [Bool.and_eq_true, Nat.blt_eq] at hc; dsimp only [enc]; omega
  have hzip_mem : ∀ (ks : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (ksE : List ℕ),
      ks.length = ksE.length →
      (ks.zip ksE).all (fun pe => Nat.beq (enc pe.1.1 * 2000 + enc pe.1.2) pe.2) = true →
      ks.all (fun p => Nat.blt p.1.1 2 && Nat.blt p.1.2.1 23 && Nat.blt p.1.2.2 23 &&
                       Nat.blt p.2.1 2 && Nat.blt p.2.2.1 23 && Nat.blt p.2.2.2 23) = true →
      ∀ a ∈ allC, ∀ b ∈ allC, b2_memNat (enc a * 2000 + enc b) ksE = true → ks.contains (a, b) = true := by
    intro ks ksE hlen hzip hall a ha b hb hme
    obtain ⟨e, he_m, he_eq⟩ := List.any_eq_true.mp hme
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem he_m
    have hidx_k : idx < ks.length := hlen ▸ hidx_lt
    have hidx_z : idx < (ks.zip ksE).length := by rw [List.length_zip, hlen, min_self]; exact hidx_lt
    have hz := List.all_eq_true.mp hzip _ (List.getElem_mem hidx_z)
    simp only [List.getElem_zip] at hz
    have hp_m : ks[idx]'hidx_k ∈ ks := List.getElem_mem hidx_k
    have hpm := List.all_eq_true.mp hall _ hp_m
    simp only [Bool.and_eq_true] at hpm
    have hpm1 : (Nat.blt (ks[idx]'hidx_k).1.1 2 && Nat.blt (ks[idx]'hidx_k).1.2.1 23 && Nat.blt (ks[idx]'hidx_k).1.2.2 23) = true := by
      simp only [Bool.and_eq_true]; exact ⟨⟨hpm.1.1.1.1.1, hpm.1.1.1.1.2⟩, hpm.1.1.1.2⟩
    have hpm2 : (Nat.blt (ks[idx]'hidx_k).2.1 2 && Nat.blt (ks[idx]'hidx_k).2.2.1 23 && Nat.blt (ks[idx]'hidx_k).2.2.2 23) = true := by
      simp only [Bool.and_eq_true]; exact ⟨⟨hpm.1.1.2, hpm.1.2⟩, hpm.2⟩
    have ha_b := List.all_eq_true.mp hallC_bnd a ha
    have hb_b := List.all_eq_true.mp hallC_bnd b hb
    have heq : enc a * 2000 + enc b = enc (ks[idx]'hidx_k).1 * 2000 + enc (ks[idx]'hidx_k).2 := by
      rw [Nat.beq_eq.mp he_eq, ← Nat.beq_eq.mp hz]
    have h1 := hlt2000_bnd b hb_b; have h2 := hlt2000_bnd _ hpm2
    have ⟨hqa, hqb⟩ := b2_div2000 _ _ _ _ h1 h2 heq
    have ha_eq := henc_inj_bnd a _ ha_b hpm1 hqa
    have hb_eq := henc_inj_bnd b _ hb_b hpm2 hqb
    rw [List.contains_eq_mem, decide_eq_true_eq]
    have : (a, b) = ks[idx]'hidx_k := Prod.ext ha_eq hb_eq
    rw [this]; exact hp_m
  have hcpE_iff : ∀ a ∈ allC, ∀ b ∈ allC,
      b2_memNat (enc a * 2000 + enc b) cp16E = true → cp16.contains (a, b) = true :=
    hzip_mem cp16 cp16E rfl (by decide) (by decide)
  let ac0 : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10)]
  let ac1 : List (ℕ × ℕ × ℕ) := [(0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12)]
  let ac2 : List (ℕ × ℕ × ℕ) := [(0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12)]
  let ac3 : List (ℕ × ℕ × ℕ) := [(0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15)]
  let ac4 : List (ℕ × ℕ × ℕ) := [(0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8)]
  let ac5 : List (ℕ × ℕ × ℕ) := [(1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12)]
  let ac6 : List (ℕ × ℕ × ℕ) := [(1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7)]
  let ac7 : List (ℕ × ℕ × ℕ) := [(1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)]
  have hallC_split : allC = ac0 ++ ac1 ++ ac2 ++ ac3 ++ ac4 ++ ac5 ++ ac6 ++ ac7 := rfl
  have hactE_0 : allC.all (fun c => Nat.beq (enc (actC 0 c)) (actE 0 c)) = true := by
    have hc0 : ac0.all (fun c => Nat.beq (enc (actC 0 c)) (actE 0 c)) = true := by decide
    have hc1 : ac1.all (fun c => Nat.beq (enc (actC 0 c)) (actE 0 c)) = true := by decide
    have hc2 : ac2.all (fun c => Nat.beq (enc (actC 0 c)) (actE 0 c)) = true := by decide
    have hc3 : ac3.all (fun c => Nat.beq (enc (actC 0 c)) (actE 0 c)) = true := by decide
    have hc4 : ac4.all (fun c => Nat.beq (enc (actC 0 c)) (actE 0 c)) = true := by decide
    have hc5 : ac5.all (fun c => Nat.beq (enc (actC 0 c)) (actE 0 c)) = true := by decide
    have hc6 : ac6.all (fun c => Nat.beq (enc (actC 0 c)) (actE 0 c)) = true := by decide
    have hc7 : ac7.all (fun c => Nat.beq (enc (actC 0 c)) (actE 0 c)) = true := by decide
    rw [hallC_split]; simp only [List.all_append, Bool.and_eq_true, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, and_self]
  have hactE_1 : allC.all (fun c => Nat.beq (enc (actC 1 c)) (actE 1 c)) = true := by
    have hc0 : ac0.all (fun c => Nat.beq (enc (actC 1 c)) (actE 1 c)) = true := by decide
    have hc1 : ac1.all (fun c => Nat.beq (enc (actC 1 c)) (actE 1 c)) = true := by decide
    have hc2 : ac2.all (fun c => Nat.beq (enc (actC 1 c)) (actE 1 c)) = true := by decide
    have hc3 : ac3.all (fun c => Nat.beq (enc (actC 1 c)) (actE 1 c)) = true := by decide
    have hc4 : ac4.all (fun c => Nat.beq (enc (actC 1 c)) (actE 1 c)) = true := by decide
    have hc5 : ac5.all (fun c => Nat.beq (enc (actC 1 c)) (actE 1 c)) = true := by decide
    have hc6 : ac6.all (fun c => Nat.beq (enc (actC 1 c)) (actE 1 c)) = true := by decide
    have hc7 : ac7.all (fun c => Nat.beq (enc (actC 1 c)) (actE 1 c)) = true := by decide
    rw [hallC_split]; simp only [List.all_append, Bool.and_eq_true, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, and_self]
  have hactE_2 : allC.all (fun c => Nat.beq (enc (actC 2 c)) (actE 2 c)) = true := by
    have hc0 : ac0.all (fun c => Nat.beq (enc (actC 2 c)) (actE 2 c)) = true := by decide
    have hc1 : ac1.all (fun c => Nat.beq (enc (actC 2 c)) (actE 2 c)) = true := by decide
    have hc2 : ac2.all (fun c => Nat.beq (enc (actC 2 c)) (actE 2 c)) = true := by decide
    have hc3 : ac3.all (fun c => Nat.beq (enc (actC 2 c)) (actE 2 c)) = true := by decide
    have hc4 : ac4.all (fun c => Nat.beq (enc (actC 2 c)) (actE 2 c)) = true := by decide
    have hc5 : ac5.all (fun c => Nat.beq (enc (actC 2 c)) (actE 2 c)) = true := by decide
    have hc6 : ac6.all (fun c => Nat.beq (enc (actC 2 c)) (actE 2 c)) = true := by decide
    have hc7 : ac7.all (fun c => Nat.beq (enc (actC 2 c)) (actE 2 c)) = true := by decide
    rw [hallC_split]; simp only [List.all_append, Bool.and_eq_true, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, and_self]
  have hactE_3 : allC.all (fun c => Nat.beq (enc (actC 3 c)) (actE 3 c)) = true := by
    have hc0 : ac0.all (fun c => Nat.beq (enc (actC 3 c)) (actE 3 c)) = true := by decide
    have hc1 : ac1.all (fun c => Nat.beq (enc (actC 3 c)) (actE 3 c)) = true := by decide
    have hc2 : ac2.all (fun c => Nat.beq (enc (actC 3 c)) (actE 3 c)) = true := by decide
    have hc3 : ac3.all (fun c => Nat.beq (enc (actC 3 c)) (actE 3 c)) = true := by decide
    have hc4 : ac4.all (fun c => Nat.beq (enc (actC 3 c)) (actE 3 c)) = true := by decide
    have hc5 : ac5.all (fun c => Nat.beq (enc (actC 3 c)) (actE 3 c)) = true := by decide
    have hc6 : ac6.all (fun c => Nat.beq (enc (actC 3 c)) (actE 3 c)) = true := by decide
    have hc7 : ac7.all (fun c => Nat.beq (enc (actC 3 c)) (actE 3 c)) = true := by decide
    rw [hallC_split]; simp only [List.all_append, Bool.and_eq_true, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, and_self]
  have hactE_4 : allC.all (fun c => Nat.beq (enc (actC 4 c)) (actE 4 c)) = true := by
    have hc0 : ac0.all (fun c => Nat.beq (enc (actC 4 c)) (actE 4 c)) = true := by decide
    have hc1 : ac1.all (fun c => Nat.beq (enc (actC 4 c)) (actE 4 c)) = true := by decide
    have hc2 : ac2.all (fun c => Nat.beq (enc (actC 4 c)) (actE 4 c)) = true := by decide
    have hc3 : ac3.all (fun c => Nat.beq (enc (actC 4 c)) (actE 4 c)) = true := by decide
    have hc4 : ac4.all (fun c => Nat.beq (enc (actC 4 c)) (actE 4 c)) = true := by decide
    have hc5 : ac5.all (fun c => Nat.beq (enc (actC 4 c)) (actE 4 c)) = true := by decide
    have hc6 : ac6.all (fun c => Nat.beq (enc (actC 4 c)) (actE 4 c)) = true := by decide
    have hc7 : ac7.all (fun c => Nat.beq (enc (actC 4 c)) (actE 4 c)) = true := by decide
    rw [hallC_split]; simp only [List.all_append, Bool.and_eq_true, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, and_self]
  have hactE_5 : allC.all (fun c => Nat.beq (enc (actC 5 c)) (actE 5 c)) = true := by
    have hc0 : ac0.all (fun c => Nat.beq (enc (actC 5 c)) (actE 5 c)) = true := by decide
    have hc1 : ac1.all (fun c => Nat.beq (enc (actC 5 c)) (actE 5 c)) = true := by decide
    have hc2 : ac2.all (fun c => Nat.beq (enc (actC 5 c)) (actE 5 c)) = true := by decide
    have hc3 : ac3.all (fun c => Nat.beq (enc (actC 5 c)) (actE 5 c)) = true := by decide
    have hc4 : ac4.all (fun c => Nat.beq (enc (actC 5 c)) (actE 5 c)) = true := by decide
    have hc5 : ac5.all (fun c => Nat.beq (enc (actC 5 c)) (actE 5 c)) = true := by decide
    have hc6 : ac6.all (fun c => Nat.beq (enc (actC 5 c)) (actE 5 c)) = true := by decide
    have hc7 : ac7.all (fun c => Nat.beq (enc (actC 5 c)) (actE 5 c)) = true := by decide
    rw [hallC_split]; simp only [List.all_append, Bool.and_eq_true, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, and_self]
  have hactE_6 : allC.all (fun c => Nat.beq (enc (actC 6 c)) (actE 6 c)) = true := by
    have hc0 : ac0.all (fun c => Nat.beq (enc (actC 6 c)) (actE 6 c)) = true := by decide
    have hc1 : ac1.all (fun c => Nat.beq (enc (actC 6 c)) (actE 6 c)) = true := by decide
    have hc2 : ac2.all (fun c => Nat.beq (enc (actC 6 c)) (actE 6 c)) = true := by decide
    have hc3 : ac3.all (fun c => Nat.beq (enc (actC 6 c)) (actE 6 c)) = true := by decide
    have hc4 : ac4.all (fun c => Nat.beq (enc (actC 6 c)) (actE 6 c)) = true := by decide
    have hc5 : ac5.all (fun c => Nat.beq (enc (actC 6 c)) (actE 6 c)) = true := by decide
    have hc6 : ac6.all (fun c => Nat.beq (enc (actC 6 c)) (actE 6 c)) = true := by decide
    have hc7 : ac7.all (fun c => Nat.beq (enc (actC 6 c)) (actE 6 c)) = true := by decide
    rw [hallC_split]; simp only [List.all_append, Bool.and_eq_true, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, and_self]
  have hactE_7 : allC.all (fun c => Nat.beq (enc (actC 7 c)) (actE 7 c)) = true := by
    have hc0 : ac0.all (fun c => Nat.beq (enc (actC 7 c)) (actE 7 c)) = true := by decide
    have hc1 : ac1.all (fun c => Nat.beq (enc (actC 7 c)) (actE 7 c)) = true := by decide
    have hc2 : ac2.all (fun c => Nat.beq (enc (actC 7 c)) (actE 7 c)) = true := by decide
    have hc3 : ac3.all (fun c => Nat.beq (enc (actC 7 c)) (actE 7 c)) = true := by decide
    have hc4 : ac4.all (fun c => Nat.beq (enc (actC 7 c)) (actE 7 c)) = true := by decide
    have hc5 : ac5.all (fun c => Nat.beq (enc (actC 7 c)) (actE 7 c)) = true := by decide
    have hc6 : ac6.all (fun c => Nat.beq (enc (actC 7 c)) (actE 7 c)) = true := by decide
    have hc7 : ac7.all (fun c => Nat.beq (enc (actC 7 c)) (actE 7 c)) = true := by decide
    rw [hallC_split]; simp only [List.all_append, Bool.and_eq_true, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, and_self]
  have hactE_eq : [0,1,2,3,4,5,6,7].all (fun gi => allC.all (fun c => Nat.beq (enc (actC gi c)) (actE gi c))) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, hactE_0, hactE_1, hactE_2, hactE_3, hactE_4, hactE_5, hactE_6, hactE_7]
  have hcov : reps.all (fun a => allC.all fun b =>
      let e1 := enc a; let e2 := enc b
      Nat.beq e1 e2 || b2_memNat (e1 * 2000 + e2) cp16E || b2_memNat (e2 * 2000 + e1) cp16E ||
      [0,1,2,3,4,5,6,7].any (fun gi =>
        let x := actE gi a; let y := actE gi b
        b2_memNat y (keysByFirst x) || b2_memNat x (keysByFirst y))) = true := by
    rw [← List.take_append_drop 13 reps, List.all_append, Bool.and_eq_true]
    exact ⟨b2_disj_cov_0, b2_disj_cov_1⟩
  have hlink := b2_hlink

  -- Helper: apply symmetry gi to transform (emb, c1, c2, witnesses)
  have hstep : ∀ (e : Fin 23 → V), Function.Injective e →
      (∀ a b : Fin 23, (let u := if Nat.ble a.val b.val then a.val else b.val; let v := if Nat.ble a.val b.val then b.val else a.val; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (e a) (e b)) →
      ∀ (a b : ℕ × ℕ × ℕ), a ∈ allC → b ∈ allC →
      ∀ (x1a x1b x2a x2b : V),
      (∀ i : Fin 23, x1a ≠ e i) → (∀ i : Fin 23, x2a ≠ e i) → x1a ≠ x2a →
      (a.1 = 0 → (∀ i : Fin 23, x1b ≠ e i) ∧ x1b ≠ x1a ∧ x1b ≠ x2a) →
      (b.1 = 0 → (∀ i : Fin 23, x2b ≠ e i) ∧ x2b ≠ x1a ∧ x2b ≠ x2a ∧ (a.1 = 0 → x2b ≠ x1b)) →
      (if a.1 == 0 then (∃ h1 : a.2.1 < 23, ∃ h2 : a.2.2 < 23, M.Adj (e ⟨a.2.1, h1⟩) x1a ∧ M.Adj x1a x1b ∧ M.Adj (e ⟨a.2.2, h2⟩) x1b)
       else (∃ h1 : a.2.1 < 23, ∃ h2 : a.2.2 < 23, M.Adj (e ⟨a.2.1, h1⟩) x1a ∧ M.Adj (e ⟨a.2.2, h2⟩) x1a)) →
      (if b.1 == 0 then (∃ h1 : b.2.1 < 23, ∃ h2 : b.2.2 < 23, M.Adj (e ⟨b.2.1, h1⟩) x2a ∧ M.Adj x2a x2b ∧ M.Adj (e ⟨b.2.2, h2⟩) x2b)
       else (∃ h1 : b.2.1 < 23, ∃ h2 : b.2.2 < 23, M.Adj (e ⟨b.2.1, h1⟩) x2a ∧ M.Adj (e ⟨b.2.2, h2⟩) x2a)) →
      ∀ gi : ℕ, gi < 8 →
      ∃ e' : Fin 23 → V, ∃ y1a y1b y2a y2b : V,
      Function.Injective e' ∧
      (∀ a b : Fin 23, (let u := if Nat.ble a.val b.val then a.val else b.val; let v := if Nat.ble a.val b.val then b.val else a.val; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (e' a) (e' b)) ∧
      (∀ i : Fin 23, y1a ≠ e' i) ∧ (∀ i : Fin 23, y2a ≠ e' i) ∧ y1a ≠ y2a ∧
      ((actC gi a).1 = 0 → (∀ i : Fin 23, y1b ≠ e' i) ∧ y1b ≠ y1a ∧ y1b ≠ y2a) ∧
      ((actC gi b).1 = 0 → (∀ i : Fin 23, y2b ≠ e' i) ∧ y2b ≠ y1a ∧ y2b ≠ y2a ∧ ((actC gi a).1 = 0 → y2b ≠ y1b)) ∧
      (if (actC gi a).1 == 0 then (∃ h1 : (actC gi a).2.1 < 23, ∃ h2 : (actC gi a).2.2 < 23, M.Adj (e' ⟨(actC gi a).2.1, h1⟩) y1a ∧ M.Adj y1a y1b ∧ M.Adj (e' ⟨(actC gi a).2.2, h2⟩) y1b)
       else (∃ h1 : (actC gi a).2.1 < 23, ∃ h2 : (actC gi a).2.2 < 23, M.Adj (e' ⟨(actC gi a).2.1, h1⟩) y1a ∧ M.Adj (e' ⟨(actC gi a).2.2, h2⟩) y1a)) ∧
      (if (actC gi b).1 == 0 then (∃ h1 : (actC gi b).2.1 < 23, ∃ h2 : (actC gi b).2.2 < 23, M.Adj (e' ⟨(actC gi b).2.1, h1⟩) y2a ∧ M.Adj y2a y2b ∧ M.Adj (e' ⟨(actC gi b).2.2, h2⟩) y2b)
       else (∃ h1 : (actC gi b).2.1 < 23, ∃ h2 : (actC gi b).2.2 < 23, M.Adj (e' ⟨(actC gi b).2.1, h1⟩) y2a ∧ M.Adj (e' ⟨(actC gi b).2.2, h2⟩) y2a)) := by
    intro e he_inj he_sk a b ha_all hb_all x1a x1b x2a x2b hx1a hx2a hx12 hx1b hx2b hwa hwb gi hgi
    obtain ⟨e', he'_inj, he'_act, he'_sk, he'_rng⟩ := b2_symm_emb e he_inj he_sk gi hgi
    have hout : ∀ z : V, (∀ i : Fin 23, z ≠ e i) → (∀ i : Fin 23, z ≠ e' i) := fun z hz i hi => by
      obtain ⟨j, hj⟩ := (he'_rng z).mp ⟨i, hi⟩; exact hz j hj
    let sw1 := Nat.beq a.1 0 && !(Nat.ble (actV gi a.2.1) (actV gi a.2.2))
    let sw2 := Nat.beq b.1 0 && !(Nat.ble (actV gi b.2.1) (actV gi b.2.2))
    let y1a := if sw1 then x1b else x1a; let y1b := if sw1 then x1a else x1b
    let y2a := if sw2 then x2b else x2a; let y2b := if sw2 then x2a else x2b
    have ha1_eq : (actC gi a).1 = a.1 := by
      dsimp only [actC]; cases h : Nat.beq a.1 0 with
      | false =>
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        have hbnd := List.all_eq_true.mp hallC_bnd a ha_all
        simp only [Bool.and_eq_true, Nat.blt_eq] at hbnd
        have hlt : a.1 < 2 := hbnd.1.1
        have hne0 : a.1 ≠ 0 := by
          intro hz
          have : Nat.beq a.1 0 = true := by simp [hz]
          rw [this] at h
          cases h
        have hle : a.1 ≤ 1 := Nat.lt_succ_iff.mp hlt
        have hpos : 1 ≤ a.1 := Nat.pos_of_ne_zero hne0
        exact (Nat.le_antisymm hpos hle)
      | true => simp only [h, ↓reduceIte]; split_ifs <;> exact (Nat.beq_eq.mp h).symm
    have hb1_eq : (actC gi b).1 = b.1 := by
      dsimp only [actC]; cases h : Nat.beq b.1 0 with
      | false =>
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        have hbnd := List.all_eq_true.mp hallC_bnd b hb_all
        simp only [Bool.and_eq_true, Nat.blt_eq] at hbnd
        have hlt : b.1 < 2 := hbnd.1.1
        have hne0 : b.1 ≠ 0 := by
          intro hz
          have : Nat.beq b.1 0 = true := by simp [hz]
          rw [this] at h
          cases h
        have hle : b.1 ≤ 1 := Nat.lt_succ_iff.mp hlt
        have hpos : 1 ≤ b.1 := Nat.pos_of_ne_zero hne0
        exact (Nat.le_antisymm hpos hle)
      | true => simp only [h, ↓reduceIte]; split_ifs <;> exact (Nat.beq_eq.mp h).symm
    refine ⟨e', y1a, y1b, y2a, y2b, he'_inj, he'_sk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [y1a, sw1]; split_ifs with hs
      · exact hout _ (hx1b (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs).1)).1
      · exact hout _ hx1a
    · dsimp only [y2a, sw2]; split_ifs with hs
      · exact hout _ (hx2b (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs).1)).1
      · exact hout _ hx2a
    · dsimp only [y1a, y2a, sw1, sw2]; by_cases hs1 : sw1 = true <;> by_cases hs2 : sw2 = true <;> simp [y1a, y1b, y2a, y2b, sw1, sw2, hs1, hs2]
      · exact ((hx2b (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs2).1)).2.2.2 (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs1).1)).symm
      · exact (hx1b (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs1).1)).2.2
      · exact (hx2b (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs2).1)).2.1.symm
      · exact hx12
    · intro ha0; rw [ha1_eq] at ha0; obtain ⟨h1o, h1a, h12a⟩ := hx1b ha0
      dsimp only [y1a, y1b, y2a, sw1, sw2]; by_cases hs1 : sw1 = true <;> by_cases hs2 : sw2 = true <;> simp [y1a, y1b, y2a, y2b, sw1, sw2, hs1, hs2]
      · exact ⟨hout _ hx1a, h1a.symm, (hx2b (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs2).1)).2.1.symm⟩
      · exact ⟨hout _ hx1a, h1a.symm, hx12⟩
      · exact ⟨hout _ h1o, h1a, ((hx2b (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs2).1)).2.2.2 ha0).symm⟩
      · exact ⟨hout _ h1o, h1a, h12a⟩
    · intro hb0; rw [hb1_eq] at hb0; obtain ⟨h2o, h21a, h22a, h21b⟩ := hx2b hb0
      dsimp only [y1a, y1b, y2a, y2b, sw1, sw2]; by_cases hs1 : sw1 = true <;> by_cases hs2 : sw2 = true <;> simp [y1a, y1b, y2a, y2b, sw1, sw2, hs1, hs2]
      · refine ⟨hout _ hx2a, (hx1b (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs1).1)).2.2.symm, h22a.symm, fun _ => hx12.symm⟩
      · refine ⟨hout _ h2o, h21b (Nat.beq_eq.mp (Bool.and_eq_true _ _ |>.mp hs1).1), h22a, fun _ => h21a⟩
      · refine ⟨hout _ hx2a, hx12.symm, h22a.symm, fun ha0 => (hx1b (ha1_eq ▸ ha0)).2.2.symm⟩
      · refine ⟨hout _ h2o, h21a, h22a, fun ha0 => h21b (ha1_eq ▸ ha0)⟩
    · dsimp only [actC, y1a, y1b, sw1]
      by_cases h0 : Nat.beq a.1 0 = true
      ·
        have ha0 : a.1 = 0 := Nat.beq_eq.mp h0
        simp only [h0, ha0, beq_self_eq_true, ↓reduceIte, Bool.true_and] at hwa ⊢
        obtain ⟨h1, h2, e1, e2, e3⟩ := hwa
        obtain ⟨hu1, hu1e⟩ := he'_act ⟨a.2.1, h1⟩; obtain ⟨hu2, hu2e⟩ := he'_act ⟨a.2.2, h2⟩
        by_cases hle : Nat.ble (actV gi a.2.1) (actV gi a.2.2) = true
        ·
          simp only [hle, Bool.not_true, ↓reduceIte]
          exact ⟨hu1, hu2, hu1e.symm ▸ e1, e2, hu2e.symm ▸ e3⟩
        ·
          have hle : Nat.ble (actV gi a.2.1) (actV gi a.2.2) = false := Bool.eq_false_iff.mpr hle
          simp only [hle, Bool.not_false, ↓reduceIte]
          exact ⟨hu2, hu1, hu2e.symm ▸ e3, e2.symm, hu1e.symm ▸ e1⟩
      ·
        have h0 : Nat.beq a.1 0 = false := Bool.eq_false_iff.mpr h0
        have ha0 : (a.1 == 0) = false := by
          cases hb : (a.1 == 0)
          · rfl
          · have hz : a.1 = 0 := by simpa using hb
            have ht : Nat.beq a.1 0 = true := by simp [hz]
            rw [h0] at ht
            cases ht
        simp only [h0, ha0, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hwa ⊢
        obtain ⟨h1, h2, e1, e2⟩ := hwa
        obtain ⟨hu1, hu1e⟩ := he'_act ⟨a.2.1, h1⟩; obtain ⟨hu2, hu2e⟩ := he'_act ⟨a.2.2, h2⟩
        exact ⟨hu1, hu2, hu1e.symm ▸ e1, hu2e.symm ▸ e2⟩
    · dsimp only [actC, y2a, y2b, sw2]
      by_cases h0 : Nat.beq b.1 0 = true
      ·
        have hb0 : b.1 = 0 := Nat.beq_eq.mp h0
        simp only [h0, hb0, beq_self_eq_true, ↓reduceIte, Bool.true_and] at hwb ⊢
        obtain ⟨h1, h2, e1, e2, e3⟩ := hwb
        obtain ⟨hu1, hu1e⟩ := he'_act ⟨b.2.1, h1⟩; obtain ⟨hu2, hu2e⟩ := he'_act ⟨b.2.2, h2⟩
        by_cases hle : Nat.ble (actV gi b.2.1) (actV gi b.2.2) = true
        ·
          simp only [hle, Bool.not_true, ↓reduceIte]
          exact ⟨hu1, hu2, hu1e.symm ▸ e1, e2, hu2e.symm ▸ e3⟩
        ·
          have hle : Nat.ble (actV gi b.2.1) (actV gi b.2.2) = false := Bool.eq_false_iff.mpr hle
          simp only [hle, Bool.not_false, ↓reduceIte]
          exact ⟨hu2, hu1, hu2e.symm ▸ e3, e2.symm, hu1e.symm ▸ e1⟩
      ·
        have h0 : Nat.beq b.1 0 = false := Bool.eq_false_iff.mpr h0
        have hb0 : (b.1 == 0) = false := by
          cases hb : (b.1 == 0)
          · rfl
          · have hz : b.1 = 0 := by simpa using hb
            have ht : Nat.beq b.1 0 = true := by simp [hz]
            rw [h0] at ht
            cases ht
        simp only [h0, hb0, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hwb ⊢
        obtain ⟨h1, h2, e1, e2⟩ := hwb
        obtain ⟨hu1, hu1e⟩ := he'_act ⟨b.2.1, h1⟩; obtain ⟨hu2, hu2e⟩ := he'_act ⟨b.2.2, h2⟩
        exact ⟨hu1, hu2, hu1e.symm ▸ e1, hu2e.symm ▸ e2⟩
  -- Helper: dispatch an ordered pair (a, b) in one of the 7 chunks!
  have hdisp : ∀ (e : Fin 23 → V), Function.Injective e →
      (∀ a b : Fin 23, (let u := if Nat.ble a.val b.val then a.val else b.val; let v := if Nat.ble a.val b.val then b.val else a.val; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (e a) (e b)) →
      ∀ (a b : ℕ × ℕ × ℕ), (k0.contains (a, b) || k100.contains (a, b) || k200.contains (a, b) || k300.contains (a, b) || k400.contains (a, b) || k500.contains (a, b) || k600.contains (a, b)) = true →
      ∀ (x1a x1b x2a x2b : V),
      (∀ i : Fin 23, x1a ≠ e i) → (∀ i : Fin 23, x2a ≠ e i) → x1a ≠ x2a →
      (a.1 = 0 → (∀ i : Fin 23, x1b ≠ e i) ∧ x1b ≠ x1a ∧ x1b ≠ x2a) →
      (b.1 = 0 → (∀ i : Fin 23, x2b ≠ e i) ∧ x2b ≠ x1a ∧ x2b ≠ x2a ∧ (a.1 = 0 → x2b ≠ x1b)) →
      (if a.1 == 0 then (∃ h1 : a.2.1 < 23, ∃ h2 : a.2.2 < 23, M.Adj (e ⟨a.2.1, h1⟩) x1a ∧ M.Adj x1a x1b ∧ M.Adj (e ⟨a.2.2, h2⟩) x1b)
       else (∃ h1 : a.2.1 < 23, ∃ h2 : a.2.2 < 23, M.Adj (e ⟨a.2.1, h1⟩) x1a ∧ M.Adj (e ⟨a.2.2, h2⟩) x1a)) →
      (if b.1 == 0 then (∃ h1 : b.2.1 < 23, ∃ h2 : b.2.2 < 23, M.Adj (e ⟨b.2.1, h1⟩) x2a ∧ M.Adj x2a x2b ∧ M.Adj (e ⟨b.2.2, h2⟩) x2b)
       else (∃ h1 : b.2.1 < 23, ∃ h2 : b.2.2 < 23, M.Adj (e ⟨b.2.1, h1⟩) x2a ∧ M.Adj (e ⟨b.2.2, h2⟩) x2a)) →
      False := by
    intro e he_inj he_sk a b hink x1a x1b x2a x2b hx1a hx2a hx12 hx1b hx2b hwa hwb
    let e27 : Fin 27 → V := fun i =>
      if h : i.val < 23 then e ⟨i.val, h⟩
      else if i.val = 23 then x1a else if i.val = 24 then x1b
      else if i.val = 25 then x2a else x2b
    have he27_sk : ∀ a b : Fin 23,
        (let u := if Nat.ble a.val b.val then a.val else b.val; let v := if Nat.ble a.val b.val then b.val else a.val; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true →
        M.Adj (e27 ⟨a.val, by omega⟩) (e27 ⟨b.val, by omega⟩) := fun a b huv => by
      simpa only [e27, a.isLt, b.isLt, ↓reduceDIte] using he_sk a b huv
    have he27_inj : ∀ i j : Fin 27, (a.1 = 0 ∨ (i.val ≠ 24 ∧ j.val ≠ 24)) →
        (b.1 = 0 ∨ (i.val ≠ 26 ∧ j.val ≠ 26)) → e27 i = e27 j → i = j := by
      intro i j ha24 hb26 hij
      by_contra hne_ij
      have hne_val : i.val ≠ j.val := fun h => hne_ij (Fin.ext h)
      have hval : ∀ k : Fin 27, k.val < 23 ∨ k.val = 23 ∨ k.val = 24 ∨ k.val = 25 ∨ k.val = 26 := fun k => by omega
      rcases hval i with hi | hi | hi | hi | hi <;> rcases hval j with hj | hj | hj | hj | hj
      · simp only [e27, hi, hj, ↓reduceDIte] at hij; exact hne_val (Fin.mk.inj (he_inj hij))
      · simp only [e27, hi, hj, show ¬ (23 < 23) by omega, ↓reduceDIte, ↓reduceIte] at hij; exact hx1a ⟨i.val, hi⟩ hij.symm
      · simp only [e27, hi, hj, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases ha24 with ha0 | ⟨_, h⟩
        · exact (hx1b ha0).1 ⟨i.val, hi⟩ hij.symm
        · exact h hj
      · simp only [e27, hi, hj, show ¬ (25 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij
        exact hx2a ⟨i.val, hi⟩ hij.symm
      · simp only [e27, hi, hj, show ¬ (26 < 23) by omega, show (26 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 25 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases hb26 with hb0 | ⟨_, h⟩
        · exact (hx2b hb0).1 ⟨i.val, hi⟩ hij.symm
        · exact h hj
      · simp only [e27, hi, hj, show ¬ (23 < 23) by omega, ↓reduceDIte, ↓reduceIte] at hij; exact hx1a ⟨j.val, hj⟩ hij
      · omega
      · simp only [e27, hi, hj, show ¬ (23 < 23) by omega, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases ha24 with ha0 | ⟨_, h⟩
        · exact (hx1b ha0).2.1 hij.symm
        · exact h hj
      · simp only [e27, hi, hj, show ¬ (23 < 23) by omega, show ¬ (25 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij
        exact hx12 hij
      · simp only [e27, hi, hj, show ¬ (23 < 23) by omega, show ¬ (26 < 23) by omega, show (26 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 25 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases hb26 with hb0 | ⟨_, h⟩
        · exact (hx2b hb0).2.1 hij.symm
        · exact h hj
      · simp only [e27, hi, hj, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases ha24 with ha0 | ⟨h, _⟩
        · exact (hx1b ha0).1 ⟨j.val, hj⟩ hij
        · exact h hi
      · simp only [e27, hi, hj, show ¬ (23 < 23) by omega, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases ha24 with ha0 | ⟨h, _⟩
        · exact (hx1b ha0).2.1 hij
        · exact h hi
      · omega
      · simp only [e27, hi, hj, show ¬ (24 < 23) by omega, show ¬ (25 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases ha24 with ha0 | ⟨h, _⟩
        · exact (hx1b ha0).2.2 hij
        · exact h hi
      · simp only [e27, hi, hj, show ¬ (24 < 23) by omega, show ¬ (26 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 25 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases ha24 with ha0 | ⟨h, _⟩
        · rcases hb26 with hb0 | ⟨_, h⟩
          · exact (hx2b hb0).2.2.2 ha0 hij.symm
          · exact h hj
        · exact h hi
      · simp only [e27, hi, hj, show ¬ (25 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij
        exact hx2a ⟨j.val, hj⟩ hij
      · simp only [e27, hi, hj, show ¬ (23 < 23) by omega, show ¬ (25 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij
        exact hx12 hij.symm
      · simp only [e27, hi, hj, show ¬ (24 < 23) by omega, show ¬ (25 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases ha24 with ha0 | ⟨_, h⟩
        · exact (hx1b ha0).2.2 hij.symm
        · exact h hj
      · omega
      · simp only [e27, hi, hj, show ¬ (25 < 23) by omega, show ¬ (26 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 25 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases hb26 with hb0 | ⟨_, h⟩
        · exact (hx2b hb0).2.2.1 hij.symm
        · exact h hj
      · simp only [e27, hi, hj, show ¬ (26 < 23) by omega, show (26 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 25 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases hb26 with hb0 | ⟨h, _⟩
        · exact (hx2b hb0).1 ⟨j.val, hj⟩ hij
        · exact h hi
      · simp only [e27, hi, hj, show ¬ (23 < 23) by omega, show ¬ (26 < 23) by omega, show (26 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 25 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases hb26 with hb0 | ⟨h, _⟩
        · exact (hx2b hb0).2.1 hij
        · exact h hi
      · simp only [e27, hi, hj, show ¬ (24 < 23) by omega, show ¬ (26 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 25 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases hb26 with hb0 | ⟨h, _⟩
        · rcases ha24 with ha0 | ⟨_, h⟩
          · exact (hx2b hb0).2.2.2 ha0 hij
          · exact h hj
        · exact h hi
      · simp only [e27, hi, hj, show ¬ (25 < 23) by omega, show ¬ (26 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 23 by omega, show (26 : ℕ) ≠ 24 by omega, show (26 : ℕ) ≠ 25 by omega, ↓reduceDIte, ↓reduceIte] at hij
        rcases hb26 with hb0 | ⟨h, _⟩
        · exact (hx2b hb0).2.2.1 hij
        · exact h hi
      · omega
    have ha27 : if a.1 == 0 then (∃ h1 : a.2.1 < 23, ∃ h2 : a.2.2 < 23, M.Adj (e27 ⟨a.2.1, by omega⟩) (e27 ⟨23, by omega⟩) ∧ M.Adj (e27 ⟨23, by omega⟩) (e27 ⟨24, by omega⟩) ∧ M.Adj (e27 ⟨a.2.2, by omega⟩) (e27 ⟨24, by omega⟩))
        else (∃ h1 : a.2.1 < 23, ∃ h2 : a.2.2 < 23, M.Adj (e27 ⟨a.2.1, by omega⟩) (e27 ⟨23, by omega⟩) ∧ M.Adj (e27 ⟨a.2.2, by omega⟩) (e27 ⟨23, by omega⟩)) := by
      split_ifs at hwa ⊢
      · obtain ⟨h1, h2, m1, m2, m3⟩ := hwa; exact ⟨h1, h2, by simpa [e27, h1] using m1, by simpa [e27] using m2, by simpa [e27, h2] using m3⟩
      · obtain ⟨h1, h2, m1, m2⟩ := hwa; exact ⟨h1, h2, by simpa [e27, h1] using m1, by simpa [e27, h2] using m2⟩
    have hb27 : if b.1 == 0 then (∃ h1 : b.2.1 < 23, ∃ h2 : b.2.2 < 23, M.Adj (e27 ⟨b.2.1, by omega⟩) (e27 ⟨25, by omega⟩) ∧ M.Adj (e27 ⟨25, by omega⟩) (e27 ⟨26, by omega⟩) ∧ M.Adj (e27 ⟨b.2.2, by omega⟩) (e27 ⟨26, by omega⟩))
        else (∃ h1 : b.2.1 < 23, ∃ h2 : b.2.2 < 23, M.Adj (e27 ⟨b.2.1, by omega⟩) (e27 ⟨25, by omega⟩) ∧ M.Adj (e27 ⟨b.2.2, by omega⟩) (e27 ⟨25, by omega⟩)) := by
      split_ifs at hwb ⊢
      · obtain ⟨h1, h2, m1, m2, m3⟩ := hwb; exact ⟨h1, h2, by simpa [e27, h1] using m1, by simpa [e27] using m2, by simpa [e27, h2] using m3⟩
      · obtain ⟨h1, h2, m1, m2⟩ := hwb; exact ⟨h1, h2, by simpa [e27, h1] using m1, by simpa [e27, h2] using m2⟩
    simp only [Bool.or_eq_true] at hink
    rcases hink with (((((h0 | h100) | h200) | h300) | h400) | h500) | h600
    · exact b2_disj_chunk_0 no4 no5 no8 no16 e27 he27_sk a b he27_inj ha27 hb27 h0
    · exact b2_disj_chunk_100 no4 no5 no8 no16 e27 he27_sk a b he27_inj ha27 hb27 h100
    · exact b2_disj_chunk_200 no4 no5 no8 no16 e27 he27_sk a b he27_inj ha27 hb27 h200
    · exact b2_disj_chunk_300 no4 no5 no8 no16 e27 he27_sk a b he27_inj ha27 hb27 h300
    · exact b2_disj_chunk_400 no4 no5 no8 no16 e27 he27_sk a b he27_inj ha27 hb27 h400
    · exact b2_disj_chunk_500 no4 no5 no8 no16 e27 he27_sk a b he27_inj ha27 hb27 h500
    · exact b2_disj_chunk_600 no4 no5 no8 no16 e27 he27_sk a b he27_inj ha27 hb27 h600
  -- Step 1: normalize c1 to reps via g1
  have hrep1 := List.all_eq_true.mp hrep c1 hc1
  obtain ⟨g1, hg1_mem, hg1_rep⟩ := List.any_eq_true.mp hrep1
  have hg1_lt : g1 < 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1_mem; omega
  have hc1'_rep : actC g1 c1 ∈ reps := by simpa [List.contains_eq_mem] using hg1_rep
  have hc1'_all : actC g1 c1 ∈ allC := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp hallC_inv g1 hg1_mem) c1 hc1
    simpa [List.contains_eq_mem] using h
  have hc2'_all : actC g1 c2 ∈ allC := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp hallC_inv g1 hg1_mem) c2 hc2
    simpa [List.contains_eq_mem] using h
  -- Preserve c1' ≠ c2' and ¬ compat(c1', c2')
  have hinv_g1 : ∃ g1' ∈ [0,1,2,3,4,5,6,7], actC g1' (actC g1 c1) = c1 ∧ actC g1' (actC g1 c2) = c2 := by
    have h : [0,1,2,3,4,5,6,7].all (fun gi =>
        let gi' := if Nat.beq gi 5 then 6 else if Nat.beq gi 6 then 5 else gi
        allC.all (fun c => actC gi' (actC gi c) == c)) = true := by decide
    let g1' := if Nat.beq g1 5 then 6 else if Nat.beq g1 6 then 5 else g1
    have hg1'_mem : g1' ∈ [0,1,2,3,4,5,6,7] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg1_mem ⊢; dsimp only [g1']; rcases hg1_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp h g1 hg1_mem) c1 hc1
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h g1 hg1_mem) c2 hc2
    exact ⟨g1', hg1'_mem, beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
  obtain ⟨g1', hg1'_mem, hg1'_1, hg1'_2⟩ := hinv_g1
  have hne' : actC g1 c1 ≠ actC g1 c2 := fun heq => hne (by rw [← hg1'_1, ← hg1'_2, heq])
  have hnc' : (cp16.contains (actC g1 c1, actC g1 c2) || cp16.contains (actC g1 c2, actC g1 c1)) = false := by
    cases h : cp16.contains (actC g1 c1, actC g1 c2) || cp16.contains (actC g1 c2, actC g1 c1) with
    | false => rfl
    | true =>
      exfalso
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
      rcases h with h | h
      · have hi := List.all_eq_true.mp (List.all_eq_true.mp hcp_inv g1' hg1'_mem) _ h
        dsimp only [cp16] at hi; rw [hg1'_1, hg1'_2, hnc1, hnc2] at hi; simp at hi
      · have hi := List.all_eq_true.mp (List.all_eq_true.mp hcp_inv g1' hg1'_mem) _ h
        dsimp only [cp16] at hi; rw [hg1'_1, hg1'_2, hnc1, hnc2] at hi; simp at hi
  obtain ⟨e1, y1a, y1b, y2a, y2b, he1_inj, he1_sk, hy1a, hy2a, hy12, hy1b, hy2b, hwy1, hwy2⟩ :=
    hstep emb hinj hskel c1 c2 hc1 hc2 r1a r1b r2a r2b hr1a hr2a hr1a2a hr1b hr2b hw1 hw2 g1 hg1_lt
  -- Step 2: apply hcov to (actC g1 c1, actC g1 c2)
  have hcov1 := List.all_eq_true.mp (List.all_eq_true.mp hcov (actC g1 c1) hc1'_rep) (actC g1 c2) hc2'_all
  have hneE : Nat.beq (enc (actC g1 c1)) (enc (actC g1 c2)) = false := by
    cases h : Nat.beq (enc (actC g1 c1)) (enc (actC g1 c2)) with
    | false => rfl
    | true => exact (hne' (henc_inj_fn _ hc1'_all _ hc2'_all (Nat.beq_eq.mp h))).elim
  have hncE : (b2_memNat (enc (actC g1 c1) * 2000 + enc (actC g1 c2)) cp16E ||
               b2_memNat (enc (actC g1 c2) * 2000 + enc (actC g1 c1)) cp16E) = false := by
    cases h : b2_memNat (enc (actC g1 c1) * 2000 + enc (actC g1 c2)) cp16E ||
              b2_memNat (enc (actC g1 c2) * 2000 + enc (actC g1 c1)) cp16E with
    | false => rfl
    | true =>
      exfalso; simp only [Bool.or_eq_true] at h
      rcases h with h1 | h2
      · have hc := hcpE_iff _ hc1'_all _ hc2'_all h1; rw [hc] at hnc'; simp at hnc'
      · have hc := hcpE_iff _ hc2'_all _ hc1'_all h2; rw [hc] at hnc'; simp at hnc'
  simp only [hneE, Bool.false_or] at hcov1
  simp only [Bool.or_assoc, hncE, Bool.false_or] at hcov1
  obtain ⟨g2, hg2_mem, hg2_ok⟩ := List.any_eq_true.mp hcov1
  have hg2_lt : g2 < 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg2_mem; omega
  have ha2_all : actC g2 (actC g1 c1) ∈ allC := by
    simpa [List.contains_eq_mem] using List.all_eq_true.mp (List.all_eq_true.mp hallC_inv g2 hg2_mem) _ hc1'_all
  have hb2_all : actC g2 (actC g1 c2) ∈ allC := by
    simpa [List.contains_eq_mem] using List.all_eq_true.mp (List.all_eq_true.mp hallC_inv g2 hg2_mem) _ hc2'_all
  have hea2 : actE g2 (actC g1 c1) = enc (actC g2 (actC g1 c1)) :=
    (Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hactE_eq g2 hg2_mem) _ hc1'_all)).symm
  have heb2 : actE g2 (actC g1 c2) = enc (actC g2 (actC g1 c2)) :=
    (Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hactE_eq g2 hg2_mem) _ hc2'_all)).symm
  rw [hea2, heb2] at hg2_ok
  obtain ⟨e2, z1a, z1b, z2a, z2b, he2_inj, he2_sk, hz1a, hz2a, hz12, hz1b, hz2b, hwz1, hwz2⟩ :=
    hstep e1 he1_inj he1_sk _ _ hc1'_all hc2'_all y1a y1b y2a y2b hy1a hy2a hy12 hy1b hy2b hwy1 hwy2 g2 hg2_lt
  simp only [Bool.or_eq_true] at hg2_ok
  rcases hg2_ok with hdir | hrev
  · have hl := hlink _ ha2_all _ hb2_all hdir
    exact hdisp e2 he2_inj he2_sk _ _ hl z1a z1b z2a z2b hz1a hz2a hz12 hz1b hz2b hwz1 hwz2
  · have hl := hlink _ hb2_all _ ha2_all hrev
    have hz1b' : (actC g2 (actC g1 c1)).1 = 0 →
        (∀ i : Fin 23, z1b ≠ e2 i) ∧ z1b ≠ z2a ∧ z1b ≠ z1a ∧ ((actC g2 (actC g1 c2)).1 = 0 → z1b ≠ z2b) :=
      fun ha0 => ⟨(hz1b ha0).1, (hz1b ha0).2.2, (hz1b ha0).2.1, fun hb0 => ((hz2b hb0).2.2.2 ha0).symm⟩
    have hz2b' : (actC g2 (actC g1 c2)).1 = 0 →
        (∀ i : Fin 23, z2b ≠ e2 i) ∧ z2b ≠ z2a ∧ z2b ≠ z1a :=
      fun hb0 => ⟨(hz2b hb0).1, (hz2b hb0).2.2.1, (hz2b hb0).2.1⟩
    exact hdisp e2 he2_inj he2_sk _ _ hl z2a z2b z1a z1b hz2a hz1a hz12.symm hz2b' hz1b' hwz2 hwz1

private lemma b2_sh_spsp
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 23 → V) (hinj : Function.Injective emb)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb a) (emb b))
    (y u1 u2 : ℕ) (hmem : (y, u1, u2) ∈ ([(5,20,21), (5,20,22), (5,21,22), (6,20,21), (6,20,22), (6,21,22), (7,20,21), (7,20,22), (7,21,22), (8,18,19), (8,18,22), (8,19,22), (9,18,19), (9,18,22), (9,19,22), (10,18,19), (10,18,22), (10,19,22), (11,18,19), (11,18,20), (11,18,21), (11,19,20), (11,19,21), (11,20,21), (12,18,19), (12,18,20), (12,18,21), (12,19,20), (12,19,21), (12,20,21), (13,18,19), (13,18,20), (13,18,21), (13,19,20), (13,19,21), (13,20,21)] : List (ℕ × ℕ × ℕ)))
    (r : V) (hr : ∀ i : Fin 23, r ≠ emb i)
    (hy : y < 23) (hu1 : u1 < 23) (hu2 : u2 < 23)
    (h1 : M.Adj (emb ⟨y, hy⟩) r) (h2 : M.Adj (emb ⟨u1, hu1⟩) r) (h3 : M.Adj (emb ⟨u2, hu2⟩) r) :
    False := by
  let swap1 (x : ℕ) : ℕ := if Nat.beq x 6 then 7 else if Nat.beq x 7 then 6 else if Nat.beq x 18 then 19 else if Nat.beq x 19 then 18 else x
  let swap2 (x : ℕ) : ℕ := if Nat.beq x 9 then 10 else if Nat.beq x 10 then 9 else if Nat.beq x 20 then 21 else if Nat.beq x 21 then 20 else x
  let swapB (x : ℕ) : ℕ :=
    if Nat.beq x 1 then 2 else if Nat.beq x 2 then 1 else if Nat.beq x 5 then 8 else if Nat.beq x 8 then 5
    else if Nat.beq x 6 then 9 else if Nat.beq x 9 then 6 else if Nat.beq x 7 then 10 else if Nat.beq x 10 then 7
    else if Nat.beq x 14 then 15 else if Nat.beq x 15 then 14 else if Nat.beq x 18 then 20 else if Nat.beq x 20 then 18
    else if Nat.beq x 19 then 21 else if Nat.beq x 21 then 19 else x
  let actV (gi x : ℕ) : ℕ :=
    if Nat.beq gi 0 then x else if Nat.beq gi 1 then swap1 x else if Nat.beq gi 2 then swap2 x
    else if Nat.beq gi 3 then swap2 (swap1 x) else if Nat.beq gi 4 then swapB x
    else if Nat.beq gi 5 then swapB (swap1 x) else if Nat.beq gi 6 then swapB (swap2 x)
    else swapB (swap2 (swap1 x))
  let keys : List (ℕ × ℕ × ℕ) := [(18,19,8), (18,19,9), (18,19,11), (18,19,12), (18,19,13), (18,20,11), (18,20,12), (18,20,13), (18,22,8), (18,22,9)]
  have hcov : ([(5,20,21), (5,20,22), (5,21,22), (6,20,21), (6,20,22), (6,21,22), (7,20,21), (7,20,22), (7,21,22), (8,18,19), (8,18,22), (8,19,22), (9,18,19), (9,18,22), (9,19,22), (10,18,19), (10,18,22), (10,19,22), (11,18,19), (11,18,20), (11,18,21), (11,19,20), (11,19,21), (11,20,21), (12,18,19), (12,18,20), (12,18,21), (12,19,20), (12,19,21), (12,20,21), (13,18,19), (13,18,20), (13,18,21), (13,19,20), (13,19,21), (13,20,21)] : List (ℕ × ℕ × ℕ)).all (fun t =>
      [0,1,2,3,4,5,6,7].any (fun gi =>
        let y' := actV gi t.1; let a' := actV gi t.2.1; let b' := actV gi t.2.2
        keys.contains (a', b', y') || keys.contains (b', a', y'))) = true := by decide
  obtain ⟨gi, hgi_m, hgi_ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov (y, u1, u2) hmem)
  have hgi_lt : gi < 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hgi_m; omega
  obtain ⟨e', he'_inj, he'_act, he'_sk, he'_rng⟩ := b2_symm_emb emb hinj hskel gi hgi_lt
  have hr' : ∀ i : Fin 23, r ≠ e' i := fun i hi => by obtain ⟨j, hj⟩ := (he'_rng r).mp ⟨i, hi⟩; exact hr j hj
  obtain ⟨hy', hy'e⟩ := he'_act ⟨y, hy⟩; obtain ⟨ha', ha'e⟩ := he'_act ⟨u1, hu1⟩; obtain ⟨hb', hb'e⟩ := he'_act ⟨u2, hu2⟩
  let e24 : Fin 24 → V := fun i => if h : i.val < 23 then e' ⟨i.val, h⟩ else r
  have he24_inj : Function.Injective e24 := fun i j hij => by
    by_cases hi : i.val < 23 <;> by_cases hj : j.val < 23
    · simp only [e24, hi, hj, ↓reduceDIte] at hij; exact Fin.ext (Fin.mk.inj (he'_inj hij))
    · simp only [e24, hi, hj, ↓reduceDIte] at hij; exact (hr' ⟨i.val, hi⟩ hij.symm).elim
    · simp only [e24, hi, hj, ↓reduceDIte] at hij; exact (hr' ⟨j.val, hj⟩ hij).elim
    · exact Fin.ext (by omega)
  have he24_sk : ∀ a b : Fin 23, (let u := if Nat.ble a.val b.val then a.val else b.val; let v := if Nat.ble a.val b.val then b.val else a.val; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (e24 ⟨a.val, by omega⟩) (e24 ⟨b.val, by omega⟩) :=
    fun a b hab => by simpa only [e24, a.isLt, b.isLt, ↓reduceDIte] using he'_sk a b hab
  simp only [Bool.or_eq_true] at hgi_ok
  rcases hgi_ok with hk | hk
  · exact b2_sh_spsp_forb no4 no5 no8 no16 e24 he24_inj he24_sk (actV gi u1, actV gi u2, actV gi y)
      ⟨ha', hb', hy', by dsimp only [e24]; rw [dif_pos ha', dif_neg (by omega), ha'e]; exact h2, by dsimp only [e24]; rw [dif_pos hb', dif_neg (by omega), hb'e]; exact h3, by dsimp only [e24]; rw [dif_pos hy', dif_neg (by omega), hy'e]; exact h1⟩ hk
  · exact b2_sh_spsp_forb no4 no5 no8 no16 e24 he24_inj he24_sk (actV gi u2, actV gi u1, actV gi y)
      ⟨hb', ha', hy', by dsimp only [e24]; rw [dif_pos hb', dif_neg (by omega), hb'e]; exact h3, by dsimp only [e24]; rw [dif_pos ha', dif_neg (by omega), ha'e]; exact h2, by dsimp only [e24]; rw [dif_pos hy', dif_neg (by omega), hy'e]; exact h1⟩ hk

private lemma b2_sh_sppp
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 23 → V) (hinj : Function.Injective emb)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb a) (emb b))
    (y1 u y2 : ℕ) (hmem : (y1, u, y2) ∈ ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ)))
    (r s : V) (hr : ∀ i : Fin 23, r ≠ emb i) (hs : ∀ i : Fin 23, s ≠ emb i) (hrs : r ≠ s)
    (hy1 : y1 < 23) (hu : u < 23) (hy2 : y2 < 23)
    (h1 : M.Adj (emb ⟨y1, hy1⟩) r) (h2 : M.Adj (emb ⟨u, hu⟩) r)
    (h3 : M.Adj r s) (h4 : M.Adj (emb ⟨y2, hy2⟩) s) :
    False := by
  let swap1 (x : ℕ) : ℕ := if Nat.beq x 6 then 7 else if Nat.beq x 7 then 6 else if Nat.beq x 18 then 19 else if Nat.beq x 19 then 18 else x
  let swap2 (x : ℕ) : ℕ := if Nat.beq x 9 then 10 else if Nat.beq x 10 then 9 else if Nat.beq x 20 then 21 else if Nat.beq x 21 then 20 else x
  let swapB (x : ℕ) : ℕ :=
    if Nat.beq x 1 then 2 else if Nat.beq x 2 then 1 else if Nat.beq x 5 then 8 else if Nat.beq x 8 then 5
    else if Nat.beq x 6 then 9 else if Nat.beq x 9 then 6 else if Nat.beq x 7 then 10 else if Nat.beq x 10 then 7
    else if Nat.beq x 14 then 15 else if Nat.beq x 15 then 14 else if Nat.beq x 18 then 20 else if Nat.beq x 20 then 18
    else if Nat.beq x 19 then 21 else if Nat.beq x 21 then 19 else x
  let actV (gi x : ℕ) : ℕ :=
    if Nat.beq gi 0 then x else if Nat.beq gi 1 then swap1 x else if Nat.beq gi 2 then swap2 x
    else if Nat.beq gi 3 then swap2 (swap1 x) else if Nat.beq gi 4 then swapB x
    else if Nat.beq gi 5 then swapB (swap1 x) else if Nat.beq gi 6 then swapB (swap2 x)
    else swapB (swap2 (swap1 x))
  let keys : List (ℕ × ℕ × ℕ) := [(17,14,5), (17,14,6), (17,14,8), (17,14,9), (17,14,11), (17,14,12), (17,14,13), (17,16,5), (17,16,6), (17,16,11), (17,16,12), (17,16,13), (18,8,5), (18,8,6), (18,8,7), (18,8,11), (18,8,12), (18,8,13), (18,8,14), (18,8,15), (18,8,16), (18,9,5), (18,9,6), (18,9,7), (18,9,11), (18,9,12), (18,9,13), (18,9,14), (18,9,15), (18,9,16), (18,11,5), (18,11,6), (18,11,7), (18,11,8), (18,11,9), (18,11,14), (18,11,15), (18,11,16), (18,12,5), (18,12,6), (18,12,7), (18,12,8), (18,12,9), (18,12,14), (18,12,15), (18,12,16), (18,13,5), (18,13,6), (18,13,7), (18,13,8), (18,13,9), (18,13,14), (18,13,15), (18,13,16), (22,5,8), (22,5,9), (22,5,11), (22,5,12), (22,5,13), (22,5,14), (22,5,15), (22,5,16), (22,6,8), (22,6,9), (22,6,11), (22,6,12), (22,6,13), (22,6,14), (22,6,15), (22,6,16)]
  let spppIn : List (ℕ × ℕ × ℕ) := [(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)]
  have hcov1 : (spppIn.take 90).all (fun t =>
      [0,1,2,3,4,5,6,7].any (fun gi => keys.contains (actV gi t.2.1, actV gi t.1, actV gi t.2.2))) = true := by decide
  have hcov2 : ((spppIn.drop 90).take 90).all (fun t =>
      [0,1,2,3,4,5,6,7].any (fun gi => keys.contains (actV gi t.2.1, actV gi t.1, actV gi t.2.2))) = true := by decide
  have hcov3 : (spppIn.drop 180).all (fun t =>
      [0,1,2,3,4,5,6,7].any (fun gi => keys.contains (actV gi t.2.1, actV gi t.1, actV gi t.2.2))) = true := by decide
  have hcov_all : spppIn.all (fun t =>
      [0,1,2,3,4,5,6,7].any (fun gi => keys.contains (actV gi t.2.1, actV gi t.1, actV gi t.2.2))) = true := by
    have hsp : spppIn = spppIn.take 90 ++ (spppIn.drop 90).take 90 ++ spppIn.drop 180 := by
      rw [List.append_assoc, show spppIn.drop 180 = (spppIn.drop 90).drop 90 by rw [List.drop_drop],
          List.take_append_drop, List.take_append_drop]
    rw [hsp, List.all_append, List.all_append, hcov1, hcov2, hcov3]; rfl
  have hcov_one := List.all_eq_true.mp hcov_all (y1, u, y2) hmem
  obtain ⟨gi, hgi_m, hgi_ok⟩ := List.any_eq_true.mp hcov_one
  have hgi_lt : gi < 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hgi_m; omega
  obtain ⟨e', he'_inj, he'_act, he'_sk, he'_rng⟩ := b2_symm_emb emb hinj hskel gi hgi_lt
  have hr' : ∀ i : Fin 23, r ≠ e' i := fun i hi => by obtain ⟨j, hj⟩ := (he'_rng r).mp ⟨i, hi⟩; exact hr j hj
  have hs' : ∀ i : Fin 23, s ≠ e' i := fun i hi => by obtain ⟨j, hj⟩ := (he'_rng s).mp ⟨i, hi⟩; exact hs j hj
  obtain ⟨hy1', hy1'e⟩ := he'_act ⟨y1, hy1⟩; obtain ⟨hu', hu'e⟩ := he'_act ⟨u, hu⟩; obtain ⟨hy2', hy2'e⟩ := he'_act ⟨y2, hy2⟩
  let e25 : Fin 25 → V := fun i => if h : i.val < 23 then e' ⟨i.val, h⟩ else if i.val = 23 then r else s
  have he25_inj : Function.Injective e25 := fun i j hij => by
    have hv : ∀ k : Fin 25, k.val < 23 ∨ k.val = 23 ∨ k.val = 24 := fun k => by omega
    rcases hv i with hi | hi | hi <;> rcases hv j with hj | hj | hj
    · simp only [e25, hi, hj, ↓reduceDIte] at hij; exact Fin.ext (Fin.mk.inj (he'_inj hij))
    · simp only [e25, hi, hj, show ¬ (23 < 23) by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hr' ⟨i.val, hi⟩ hij.symm).elim
    · simp only [e25, hi, hj, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hs' ⟨i.val, hi⟩ hij.symm).elim
    · simp only [e25, hi, hj, show ¬ (23 < 23) by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hr' ⟨j.val, hj⟩ hij).elim
    · exact Fin.ext (by omega)
    · simp only [e25, hi, hj, show ¬ (23 < 23) by omega, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hrs hij).elim
    · simp only [e25, hi, hj, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hs' ⟨j.val, hj⟩ hij).elim
    · simp only [e25, hi, hj, show ¬ (23 < 23) by omega, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hrs hij.symm).elim
    · exact Fin.ext (by omega)
  have he25_sk : ∀ a b : Fin 23, (let u := if Nat.ble a.val b.val then a.val else b.val; let v := if Nat.ble a.val b.val then b.val else a.val; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (e25 ⟨a.val, by omega⟩) (e25 ⟨b.val, by omega⟩) :=
    fun a b hab => by simpa only [e25, a.isLt, b.isLt, ↓reduceDIte] using he'_sk a b hab
  exact b2_sh_sppp_forb no4 no5 no8 no16 e25 he25_inj he25_sk (actV gi u, actV gi y1, actV gi y2)
    ⟨hu', hy1', hy2',
     by dsimp only [e25]; rw [dif_pos hu', dif_neg (by omega), if_pos rfl, hu'e]; exact h2,
     by dsimp only [e25]; rw [dif_pos hy1', dif_neg (by omega), if_pos rfl, hy1'e]; exact h1,
     by dsimp only [e25]; rw [dif_neg (by omega), if_pos rfl, dif_neg (by omega), if_neg (by omega)]; exact h3,
     by dsimp only [e25]; rw [dif_pos hy2', dif_neg (by omega), if_neg (by omega), hy2'e]; exact h4⟩ hgi_ok

private lemma b2_sh_pppp
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (emb : Fin 23 → V) (hinj : Function.Injective emb)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb a) (emb b))
    (y0 y1 y2 : ℕ) (hmem : (y0, y1, y2) ∈ ([(5,9,10), (5,12,13), (5,14,15), (5,14,16), (5,15,16), (6,8,9), (6,8,10), (6,9,10), (6,11,12), (6,11,13), (6,12,13), (6,15,16), (7,8,9), (7,8,10), (7,9,10), (7,11,12), (7,11,13), (7,12,13), (7,15,16), (8,6,7), (8,12,13), (8,14,15), (8,14,16), (8,15,16), (9,5,6), (9,5,7), (9,6,7), (9,11,12), (9,11,13), (9,12,13), (9,14,16), (10,5,6), (10,5,7), (10,6,7), (10,11,12), (10,11,13), (10,12,13), (10,14,16), (11,6,7), (11,9,10), (11,14,15), (11,14,16), (11,15,16), (12,5,6), (12,5,7), (12,6,7), (12,8,9), (12,8,10), (12,9,10), (12,14,15), (13,5,6), (13,5,7), (13,6,7), (13,8,9), (13,8,10), (13,9,10), (13,14,15), (13,14,16), (13,15,16), (14,8,9), (14,8,10), (14,9,10), (14,11,12), (14,11,13), (14,12,13), (15,5,6), (15,5,7), (15,6,7), (15,11,12), (15,11,13), (15,12,13), (16,5,6), (16,5,7), (16,6,7), (16,8,9), (16,8,10), (16,9,10), (16,11,13)] : List (ℕ × ℕ × ℕ)))
    (r s1 s2 : V) (hr : ∀ i : Fin 23, r ≠ emb i) (hs1 : ∀ i : Fin 23, s1 ≠ emb i) (hs2 : ∀ i : Fin 23, s2 ≠ emb i)
    (hrs1 : r ≠ s1) (hrs2 : r ≠ s2) (hs12 : s1 ≠ s2)
    (hy0 : y0 < 23) (hy1 : y1 < 23) (hy2 : y2 < 23)
    (h1 : M.Adj (emb ⟨y0, hy0⟩) r) (h2 : M.Adj r s1) (h3 : M.Adj (emb ⟨y1, hy1⟩) s1)
    (h4 : M.Adj r s2) (h5 : M.Adj (emb ⟨y2, hy2⟩) s2) :
    False := by
  let swap1 (x : ℕ) : ℕ := if Nat.beq x 6 then 7 else if Nat.beq x 7 then 6 else if Nat.beq x 18 then 19 else if Nat.beq x 19 then 18 else x
  let swap2 (x : ℕ) : ℕ := if Nat.beq x 9 then 10 else if Nat.beq x 10 then 9 else if Nat.beq x 20 then 21 else if Nat.beq x 21 then 20 else x
  let swapB (x : ℕ) : ℕ :=
    if Nat.beq x 1 then 2 else if Nat.beq x 2 then 1 else if Nat.beq x 5 then 8 else if Nat.beq x 8 then 5
    else if Nat.beq x 6 then 9 else if Nat.beq x 9 then 6 else if Nat.beq x 7 then 10 else if Nat.beq x 10 then 7
    else if Nat.beq x 14 then 15 else if Nat.beq x 15 then 14 else if Nat.beq x 18 then 20 else if Nat.beq x 20 then 18
    else if Nat.beq x 19 then 21 else if Nat.beq x 21 then 19 else x
  let actV (gi x : ℕ) : ℕ :=
    if Nat.beq gi 0 then x else if Nat.beq gi 1 then swap1 x else if Nat.beq gi 2 then swap2 x
    else if Nat.beq gi 3 then swap2 (swap1 x) else if Nat.beq gi 4 then swapB x
    else if Nat.beq gi 5 then swapB (swap1 x) else if Nat.beq gi 6 then swapB (swap2 x)
    else swapB (swap2 (swap1 x))
  let keys : List (ℕ × ℕ × ℕ) := [(5,8,9), (5,9,10), (5,11,12), (5,11,13), (5,12,13), (5,14,15), (5,14,16), (5,15,16), (6,8,9), (6,9,10), (6,11,12), (6,11,13), (6,12,13), (6,14,15), (6,14,16), (6,15,16), (11,5,6), (11,6,7), (11,14,15), (11,14,16), (12,5,6), (12,6,7), (12,14,15), (12,14,16), (13,5,6), (13,6,7), (13,14,15), (13,14,16), (14,5,6), (14,6,7), (14,8,9), (14,9,10), (14,11,12), (14,11,13), (14,12,13), (16,5,6), (16,6,7), (16,11,12), (16,11,13), (16,12,13)]
  have hcov : ([(5,9,10), (5,12,13), (5,14,15), (5,14,16), (5,15,16), (6,8,9), (6,8,10), (6,9,10), (6,11,12), (6,11,13), (6,12,13), (6,15,16), (7,8,9), (7,8,10), (7,9,10), (7,11,12), (7,11,13), (7,12,13), (7,15,16), (8,6,7), (8,12,13), (8,14,15), (8,14,16), (8,15,16), (9,5,6), (9,5,7), (9,6,7), (9,11,12), (9,11,13), (9,12,13), (9,14,16), (10,5,6), (10,5,7), (10,6,7), (10,11,12), (10,11,13), (10,12,13), (10,14,16), (11,6,7), (11,9,10), (11,14,15), (11,14,16), (11,15,16), (12,5,6), (12,5,7), (12,6,7), (12,8,9), (12,8,10), (12,9,10), (12,14,15), (13,5,6), (13,5,7), (13,6,7), (13,8,9), (13,8,10), (13,9,10), (13,14,15), (13,14,16), (13,15,16), (14,8,9), (14,8,10), (14,9,10), (14,11,12), (14,11,13), (14,12,13), (15,5,6), (15,5,7), (15,6,7), (15,11,12), (15,11,13), (15,12,13), (16,5,6), (16,5,7), (16,6,7), (16,8,9), (16,8,10), (16,9,10), (16,11,13)] : List (ℕ × ℕ × ℕ)).all (fun t =>
      [0,1,2,3,4,5,6,7].any (fun gi =>
        let a' := actV gi t.1; let b' := actV gi t.2.1; let c' := actV gi t.2.2
        keys.contains (a', b', c') || keys.contains (a', c', b'))) = true := by decide
  obtain ⟨gi, hgi_m, hgi_ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov (y0, y1, y2) hmem)
  have hgi_lt : gi < 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hgi_m; omega
  obtain ⟨e', he'_inj, he'_act, he'_sk, he'_rng⟩ := b2_symm_emb emb hinj hskel gi hgi_lt
  have hr' : ∀ i : Fin 23, r ≠ e' i := fun i hi => by obtain ⟨j, hj⟩ := (he'_rng r).mp ⟨i, hi⟩; exact hr j hj
  have hs1' : ∀ i : Fin 23, s1 ≠ e' i := fun i hi => by obtain ⟨j, hj⟩ := (he'_rng s1).mp ⟨i, hi⟩; exact hs1 j hj
  have hs2' : ∀ i : Fin 23, s2 ≠ e' i := fun i hi => by obtain ⟨j, hj⟩ := (he'_rng s2).mp ⟨i, hi⟩; exact hs2 j hj
  obtain ⟨hy0', hy0'e⟩ := he'_act ⟨y0, hy0⟩; obtain ⟨hy1', hy1'e⟩ := he'_act ⟨y1, hy1⟩; obtain ⟨hy2', hy2'e⟩ := he'_act ⟨y2, hy2⟩
  let e26 : Fin 26 → V := fun i => if h : i.val < 23 then e' ⟨i.val, h⟩ else if i.val = 23 then r else if i.val = 24 then s1 else s2
  have he26_inj : Function.Injective e26 := fun i j hij => by
    have hv : ∀ k : Fin 26, k.val < 23 ∨ k.val = 23 ∨ k.val = 24 ∨ k.val = 25 := fun k => by omega
    rcases hv i with hi | hi | hi | hi <;> rcases hv j with hj | hj | hj | hj
    · simp only [e26, hi, hj, ↓reduceDIte] at hij; exact Fin.ext (Fin.mk.inj (he'_inj hij))
    · simp only [e26, hi, hj, show ¬ (23 < 23) by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hr' ⟨i.val, hi⟩ hij.symm).elim
    · simp only [e26, hi, hj, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hs1' ⟨i.val, hi⟩ hij.symm).elim
    · simp only [e26, hi, hj, show ¬ (25 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hs2' ⟨i.val, hi⟩ hij.symm).elim
    · simp only [e26, hi, hj, show ¬ (23 < 23) by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hr' ⟨j.val, hj⟩ hij).elim
    · exact Fin.ext (by omega)
    · simp only [e26, hi, hj, show ¬ (23 < 23) by omega, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hrs1 hij).elim
    · simp only [e26, hi, hj, show ¬ (23 < 23) by omega, show ¬ (25 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hrs2 hij).elim
    · simp only [e26, hi, hj, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hs1' ⟨j.val, hj⟩ hij).elim
    · simp only [e26, hi, hj, show ¬ (23 < 23) by omega, show ¬ (24 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hrs1 hij.symm).elim
    · exact Fin.ext (by omega)
    · simp only [e26, hi, hj, show ¬ (24 < 23) by omega, show ¬ (25 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hs12 hij).elim
    · simp only [e26, hi, hj, show ¬ (25 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hs2' ⟨j.val, hj⟩ hij).elim
    · simp only [e26, hi, hj, show ¬ (23 < 23) by omega, show ¬ (25 < 23) by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hrs2 hij.symm).elim
    · simp only [e26, hi, hj, show ¬ (24 < 23) by omega, show ¬ (25 < 23) by omega, show (24 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 23 by omega, show (25 : ℕ) ≠ 24 by omega, ↓reduceDIte, ↓reduceIte] at hij; exact (hs12 hij.symm).elim
    · exact Fin.ext (by omega)
  have he26_sk : ∀ a b : Fin 23, (let u := if Nat.ble a.val b.val then a.val else b.val; let v := if Nat.ble a.val b.val then b.val else a.val; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (e26 ⟨a.val, by omega⟩) (e26 ⟨b.val, by omega⟩) :=
    fun a b hab => by simpa only [e26, a.isLt, b.isLt, ↓reduceDIte] using he'_sk a b hab
  simp only [Bool.or_eq_true] at hgi_ok
  rcases hgi_ok with hk | hk
  · exact b2_sh_pppp_forb no4 no5 no8 no16 e26 he26_inj he26_sk (actV gi y0, actV gi y1, actV gi y2)
      ⟨hy0', hy1', hy2',
       by dsimp only [e26]; rw [dif_pos hy0', dif_neg (by omega), if_pos rfl, hy0'e]; exact h1,
       by dsimp only [e26]; rw [dif_neg (by omega), if_pos rfl, dif_neg (by omega), if_neg (by omega), if_pos rfl]; exact h2,
       by dsimp only [e26]; rw [dif_pos hy1', dif_neg (by omega), if_neg (by omega), if_pos rfl, hy1'e]; exact h3,
       by dsimp only [e26]; rw [dif_neg (by omega), if_pos rfl, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h4,
       by dsimp only [e26]; rw [dif_pos hy2', dif_neg (by omega), if_neg (by omega), if_neg (by omega), hy2'e]; exact h5⟩ hk
  · let e26' : Fin 26 → V := fun i => if i.val = 24 then s2 else if i.val = 25 then s1 else e26 i
    have he26'_inj : Function.Injective e26' := fun i j hij => by
      let sw : Fin 26 → Fin 26 := fun k => if k.val = 24 then ⟨25, by omega⟩ else if k.val = 25 then ⟨24, by omega⟩ else k
      have heq : ∀ k : Fin 26, e26' k = e26 (sw k) := fun k => by
        dsimp only [e26', sw]; split_ifs with h24 h25
        · simp [e26]
        · simp [e26]
        · rfl
      rw [heq i, heq j] at hij
      have hsw := he26_inj hij
      have hinv : ∀ k : Fin 26, sw (sw k) = k := fun k => by
        dsimp only [sw]
        by_cases h24 : k.val = 24
        · simp only [h24, ↓reduceIte, show (25 : ℕ) ≠ 24 by omega]; exact Fin.ext h24.symm
        · by_cases h25 : k.val = 25
          · simp only [h25, ↓reduceIte]; exact Fin.ext h25.symm
          · simp only [h24, h25, ↓reduceIte]
      rw [← hinv i, ← hinv j, hsw]
    have he26'_sk : ∀ a b : Fin 23, (let u := if Nat.ble a.val b.val then a.val else b.val; let v := if Nat.ble a.val b.val then b.val else a.val; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (e26' ⟨a.val, by omega⟩) (e26' ⟨b.val, by omega⟩) :=
      fun a b hab => by simpa only [e26', show a.val ≠ 24 by omega, show a.val ≠ 25 by omega, show b.val ≠ 24 by omega, show b.val ≠ 25 by omega, ↓reduceIte] using he26_sk a b hab
    exact b2_sh_pppp_forb no4 no5 no8 no16 e26' he26'_inj he26'_sk (actV gi y0, actV gi y2, actV gi y1)
      ⟨hy0', hy2', hy1',
       by have hlt : actV gi y0 < 23 := hy0'; dsimp only [e26', e26]; rw [if_neg (by omega), if_neg (by omega), dif_pos hy0', if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos rfl, hy0'e]; exact h1,
       by dsimp only [e26', e26]; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos rfl, if_pos rfl]; exact h4,
       by have hlt : actV gi y2 < 23 := hy2'; dsimp only [e26', e26]; rw [if_neg (by omega), if_neg (by omega), dif_pos hy2', if_pos rfl, hy2'e]; exact h5,
       by dsimp only [e26', e26]; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]; exact h2,
       by have hlt : actV gi y1 < 23 := hy1'; dsimp only [e26', e26]; rw [if_neg (by omega), if_neg (by omega), dif_pos hy1', if_neg (by omega), if_pos rfl, hy1'e]; exact h3⟩ hk

private lemma b2_clique_bound
    (act : List (ℕ × ℕ × ℕ))
    (hnd : act.Nodup)
    (hsub : ∀ c ∈ act, c ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)] : List (ℕ × ℕ × ℕ)))
    (hcompat : ∀ c1 ∈ act, ∀ c2 ∈ act, c1 ≠ c2 →
      ([((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (c1, c2) = true ∨
      ([((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (c2, c1) = true)
    (hw1 : ∀ c1 ∈ act, ∀ c2 ∈ act, c1.1 = 1 → c2.1 = 1 → c1 = c2) :
    (act.map (fun c => if c.1 == 1 then 1 else if c.2.1 == 14 || c.2.1 == 15 || c.2.2 == 14 || c.2.2 == 15 then 1 else 2)).sum ≤ 3 := by
  let c49 : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)]
  let cp16 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))]
  let isComp (a b : ℕ × ℕ × ℕ) : Bool := cp16.contains (a, b) || cp16.contains (b, a)
  let cap (c : ℕ × ℕ × ℕ) : ℕ :=
    if c.1 == 1 then 1 else if c.2.1 == 14 || c.2.1 == 15 || c.2.2 == 14 || c.2.2 == 15 then 1 else 2
  have hcap1 : c49.all (fun c => Nat.ble (cap c) 2) = true := by rfl
  have hcap2 : cp16.all (fun p => (p.1.1 == 1 && p.2.1 == 1) || Nat.ble (cap p.1 + cap p.2) 3) = true := by rfl
  have hnotri : cp16.all (fun p =>
      c49.all (fun c =>
        (p.1.1 == 1 && p.2.1 == 1) ||
        (c == p.1) || (c == p.2) ||
        !(isComp p.1 c && isComp p.2 c) ||
        (c.1 == 1 && (p.1.1 == 1 || p.2.1 == 1)))) = true := by rfl
  cases hact : act with
  | nil => simp
  | cons a tl =>
    cases htl : tl with
    | nil =>
      have ha := List.all_eq_true.mp hcap1 a (hsub a (by rw [hact]; simp))
      have ha' := Nat.ble_eq.mp ha
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact le_trans ha' (by omega)
    | cons b tl2 =>
      cases htl2 : tl2 with
      | nil =>
        have hab : a ≠ b := by
          rw [hact, htl, htl2] at hnd; exact fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
        have hcomp := hcompat a (by rw [hact]; simp) b (by rw [hact, htl]; simp) hab
        have hnot11 : ¬ (a.1 = 1 ∧ b.1 = 1) := fun ⟨h1, h2⟩ => hab (hw1 a (by rw [hact]; simp) b (by rw [hact, htl]; simp) h1 h2)
        have hsum : cap a + cap b ≤ 3 := by
          rcases hcomp with h | h
          · have hm := List.all_eq_true.mp hcap2 (a, b) (by rw [List.contains_eq_mem, decide_eq_true_eq] at h; exact h)
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm
            rcases hm with h11 | hle
            · exact absurd h11 hnot11
            · exact hle
          · have hm := List.all_eq_true.mp hcap2 (b, a) (by rw [List.contains_eq_mem, decide_eq_true_eq] at h; exact h)
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm
            rcases hm with h11 | hle
            · exact absurd h11.symm hnot11
            · rw [Nat.add_comm]; exact hle
        simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hsum
      | cons c tl3 =>
        exfalso
        rw [hact, htl, htl2] at hnd
        have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
        have hac : a ≠ c := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
        have hbc : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
        have hma : a ∈ act := by rw [hact]; simp
        have hmb : b ∈ act := by rw [hact, htl]; simp
        have hmc : c ∈ act := by rw [hact, htl, htl2]; simp
        have hnot11 : ∀ x ∈ act, ∀ y ∈ act, x ≠ y → ¬ (x.1 = 1 ∧ y.1 = 1) :=
          fun x hx y hy hxy ⟨h1, h2⟩ => hxy (hw1 x hx y hy h1 h2)
        have hcomp_ab := hcompat a hma b hmb hab
        have hcomp_ac := hcompat a hma c hmc hac
        have hcomp_bc := hcompat b hmb c hmc hbc
        have hchk_pair : ∀ x y : ℕ × ℕ × ℕ, x ∈ act → y ∈ act → x ≠ y → x ≠ c → y ≠ c →
            cp16.contains (x, y) = true → isComp x c = true → isComp y c = true → False := by
          intro x y hx hy hxy hxc hyc hpxy hxc_c hyc_c
          have hm := List.all_eq_true.mp (List.all_eq_true.mp hnotri (x, y)
            (by rw [List.contains_eq_mem, decide_eq_true_eq] at hpxy; exact hpxy)) c (hsub c hmc)
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, hxc_c, hyc_c] at hm
          rcases hm with ((((h11 | hce1) | hce2) | hbad) | hc1)
          · exact hnot11 x hx y hy hxy h11
          · exact hxc hce1.symm
          · exact hyc hce2.symm
          · simp at hbad
          · rcases hc1.2 with h1 | h2
            · exact hnot11 x hx c hmc hxc ⟨h1, hc1.1⟩
            · exact hnot11 y hy c hmc hyc ⟨h2, hc1.1⟩
        have his_ac : isComp a c = true := by simp only [isComp, Bool.or_eq_true]; exact hcomp_ac
        have his_bc : isComp b c = true := by simp only [isComp, Bool.or_eq_true]; exact hcomp_bc
        rcases hcomp_ab with h | h
        · exact hchk_pair a b hma hmb hab hac hbc h his_ac his_bc
        · exact hchk_pair b a hmb hma hab.symm hbc hac h his_bc his_ac

-- ============================================================
-- Part E: Skeleton Extraction & Main Theorem theta3_B2_e3_bound
-- ============================================================

private lemma b2_C3_card_le_1_of_two_coll
    (reg : M.IsRegularOfDegree 4)
    {x p u w1 w2 : V}
    (hp : p ∈ L1 M x) (hu : u ∈ B2 M x p)
    (hw1 : w1 ∈ L3 M x) (hd1 : 2 ≤ d2 M x w1) (h1u : M.Adj w1 u)
    (hw2 : w2 ∈ L3 M x) (hd2 : 2 ≤ d2 M x w2) (h2u : M.Adj w2 u) (h12 : w1 ≠ w2) :
    (C3 M x u).card ≤ 1 := by
  have hpu : M.Adj p u := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu).2
  have hw1p : w1 ≠ p := fun h => by subst h; exact (mem_L3_iff.mp hw1).2.1 hp
  have hw2p : w2 ≠ p := fun h => by subst h; exact (mem_L3_iff.mp hw2).2.1 hp
  have hsub : C3 M x u ⊆ (((M.neighborFinset u).erase p).erase w1).erase w2 := fun r hr => by
    have hr' := mem_filter.mp hr
    refine mem_erase.mpr ⟨fun h => by subst h; omega, mem_erase.mpr ⟨fun h => by subst h; omega,
      mem_erase.mpr ⟨fun h => by subst h; exact (mem_L3_iff.mp hr'.1).2.1 hp,
      (M.mem_neighborFinset _ _).mpr hr'.2.1⟩⟩⟩
  have h1m : w1 ∈ (M.neighborFinset u).erase p := mem_erase.mpr ⟨hw1p, (M.mem_neighborFinset _ _).mpr h1u.symm⟩
  have h2m : w2 ∈ ((M.neighborFinset u).erase p).erase w1 :=
    mem_erase.mpr ⟨h12.symm, mem_erase.mpr ⟨hw2p, (M.mem_neighborFinset _ _).mpr h2u.symm⟩⟩
  calc (C3 M x u).card ≤ ((((M.neighborFinset u).erase p).erase w1).erase w2).card := card_le_card hsub
    _ = 1 := by
      rw [card_erase_of_mem h2m, card_erase_of_mem h1m,
          card_erase_of_mem ((M.mem_neighborFinset _ _).mpr hpu.symm),
          M.card_neighborFinset_eq_degree, reg u]

private lemma b2_E_pair_le_min
    (no4 : ¬ cycleGraph 4 ⊑ M)
    {x y1 y2 : V} (hy1 : y1 ∈ L2 M x) (hy2 : y2 ∈ L2 M x) :
    ∑ r ∈ C3 M x y1, (M.neighborFinset r ∩ C3 M x y2).card ≤
      min (C3 M x y1).card (C3 M x y2).card := by
  have hle_left : ∀ a b : V, b ∈ L2 M x →
      ∑ r ∈ C3 M x a, (M.neighborFinset r ∩ C3 M x b).card ≤ (C3 M x a).card := by
    intro a b hb
    calc ∑ r ∈ C3 M x a, (M.neighborFinset r ∩ C3 M x b).card
        ≤ ∑ _r ∈ C3 M x a, 1 := Finset.sum_le_sum fun r hr => by
          by_contra hgt
          have h2 : 1 < (M.neighborFinset r ∩ C3 M x b).card := by omega
          obtain ⟨s1, hs1, s2, hs2, h12⟩ := Finset.one_lt_card.mp h2
          have hrb : r ≠ b := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr).1).2.2 hb
          exact L3_no_two_in_same_L2_parent no4 h12 hrb
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs2).1)
            (mem_filter.mp (mem_inter.mp hs1).2).2.1
            (mem_filter.mp (mem_inter.mp hs2).2).2.1
      _ = (C3 M x a).card := by simp
  refine le_min (hle_left y1 y2 hy2) ?_
  rw [sum_bipartite_edges (C3 M x y1) (C3 M x y2)]
  exact hle_left y2 y1 hy1


private lemma b2_list_sppp_w :
    ∀ y1 y2 : ℕ, (0, min y1 y2, max y1 y2) ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)] : List (ℕ × ℕ × ℕ)) → 14 ≤ y1 → y1 ≤ 16 →
    (y1, 17, y2) ∈ ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ)) := by
  let c49 : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)]
  let spppL : List (ℕ × ℕ × ℕ) := [(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)]
  have h : c49.all (fun c => !(c.1 == 0) ||
      ((!(Nat.ble 14 c.2.1 && Nat.ble c.2.1 16) || spppL.contains (c.2.1, 17, c.2.2)) &&
       (!(Nat.ble 14 c.2.2 && Nat.ble c.2.2 16) || spppL.contains (c.2.2, 17, c.2.1)))) = true := rfl
  intro y1 y2 hm h14 h16
  have hc := List.all_eq_true.mp h (0, min y1 y2, max y1 y2) hm
  have h14b : Nat.ble 14 y1 = true := Nat.ble_eq.mpr h14
  have h16b : Nat.ble y1 16 = true := Nat.ble_eq.mpr h16
  have hok : spppL.contains (y1, 17, y2) = true := by
    by_cases hle : y1 ≤ y2
    · rw [min_eq_left hle, max_eq_right hle] at hc
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, h14b, h16b, Bool.and_self] at hc
      exact hc.1
    · rw [min_eq_right (by omega), max_eq_left (by omega)] at hc
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, h14b, h16b, Bool.and_self] at hc
      exact hc.2
  rwa [List.contains_eq_mem, decide_eq_true_eq] at hok

private lemma b2_list_pppp :
    ∀ y0 y1 y2 : ℕ, (0, min y0 y1, max y0 y1) ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)] : List (ℕ × ℕ × ℕ)) →
    (0, min y0 y2, max y0 y2) ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)] : List (ℕ × ℕ × ℕ)) →
    y1 < y2 → (y1 ≤ 7 ∧ y2 ≤ 7 ∨ 8 ≤ y1 ∧ y2 ≤ 10 ∨ 11 ≤ y1 ∧ y2 ≤ 13 ∨ 14 ≤ y1 ∧ y2 ≤ 16) →
    (y0, y1, y2) ∈ ([(5,9,10), (5,12,13), (5,14,15), (5,14,16), (5,15,16), (6,8,9), (6,8,10), (6,9,10), (6,11,12), (6,11,13), (6,12,13), (6,15,16), (7,8,9), (7,8,10), (7,9,10), (7,11,12), (7,11,13), (7,12,13), (7,15,16), (8,6,7), (8,12,13), (8,14,15), (8,14,16), (8,15,16), (9,5,6), (9,5,7), (9,6,7), (9,11,12), (9,11,13), (9,12,13), (9,14,16), (10,5,6), (10,5,7), (10,6,7), (10,11,12), (10,11,13), (10,12,13), (10,14,16), (11,6,7), (11,9,10), (11,14,15), (11,14,16), (11,15,16), (12,5,6), (12,5,7), (12,6,7), (12,8,9), (12,8,10), (12,9,10), (12,14,15), (13,5,6), (13,5,7), (13,6,7), (13,8,9), (13,8,10), (13,9,10), (13,14,15), (13,14,16), (13,15,16), (14,8,9), (14,8,10), (14,9,10), (14,11,12), (14,11,13), (14,12,13), (15,5,6), (15,5,7), (15,6,7), (15,11,12), (15,11,13), (15,12,13), (16,5,6), (16,5,7), (16,6,7), (16,8,9), (16,8,10), (16,9,10), (16,11,13)] : List (ℕ × ℕ × ℕ)) := by
  let c49 : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)]
  let ppppL : List (ℕ × ℕ × ℕ) := [(5,9,10), (5,12,13), (5,14,15), (5,14,16), (5,15,16), (6,8,9), (6,8,10), (6,9,10), (6,11,12), (6,11,13), (6,12,13), (6,15,16), (7,8,9), (7,8,10), (7,9,10), (7,11,12), (7,11,13), (7,12,13), (7,15,16), (8,6,7), (8,12,13), (8,14,15), (8,14,16), (8,15,16), (9,5,6), (9,5,7), (9,6,7), (9,11,12), (9,11,13), (9,12,13), (9,14,16), (10,5,6), (10,5,7), (10,6,7), (10,11,12), (10,11,13), (10,12,13), (10,14,16), (11,6,7), (11,9,10), (11,14,15), (11,14,16), (11,15,16), (12,5,6), (12,5,7), (12,6,7), (12,8,9), (12,8,10), (12,9,10), (12,14,15), (13,5,6), (13,5,7), (13,6,7), (13,8,9), (13,8,10), (13,9,10), (13,14,15), (13,14,16), (13,15,16), (14,8,9), (14,8,10), (14,9,10), (14,11,12), (14,11,13), (14,12,13), (15,5,6), (15,5,7), (15,6,7), (15,11,12), (15,11,13), (15,12,13), (16,5,6), (16,5,7), (16,6,7), (16,8,9), (16,8,10), (16,9,10), (16,11,13)]
  have h : c49.all (fun a => c49.all (fun b =>
      !(a.1 == 0 && b.1 == 0) ||
      (let chk (x0 x1 x2 : ℕ) : Bool :=
         !(Nat.blt x1 x2 && ((Nat.ble x1 7 && Nat.ble x2 7) || (Nat.ble 8 x1 && Nat.ble x2 10) ||
           (Nat.ble 11 x1 && Nat.ble x2 13) || (Nat.ble 14 x1 && Nat.ble x2 16))) ||
         ppppL.contains (x0, x1, x2)
       (!(a.2.1 == b.2.1) || chk a.2.1 a.2.2 b.2.2) &&
       (!(a.2.1 == b.2.2) || chk a.2.1 a.2.2 b.2.1) &&
       (!(a.2.2 == b.2.1) || chk a.2.2 a.2.1 b.2.2) &&
       (!(a.2.2 == b.2.2) || chk a.2.2 a.2.1 b.2.1)))) = true := rfl
  intro y0 y1 y2 hm1 hm2 hlt hsame
  have hab := List.all_eq_true.mp (List.all_eq_true.mp h _ hm1) _ hm2
  have hgood : (Nat.blt y1 y2 && ((Nat.ble y1 7 && Nat.ble y2 7) || (Nat.ble 8 y1 && Nat.ble y2 10) ||
      (Nat.ble 11 y1 && Nat.ble y2 13) || (Nat.ble 14 y1 && Nat.ble y2 16))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq]
    refine ⟨hlt, ?_⟩
    rcases hsame with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hok : ppppL.contains (y0, y1, y2) = true := by
    by_cases h01 : y0 ≤ y1 <;> by_cases h02 : y0 ≤ y2
    · rw [min_eq_left h01, max_eq_right h01, min_eq_left h02, max_eq_right h02] at hab
      simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, hgood] at hab
      exact hab.1.1.1
    · omega
    · rw [min_eq_right (by omega), max_eq_left (by omega), min_eq_left h02, max_eq_right h02] at hab
      simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, hgood] at hab
      exact hab.1.2
    · rw [min_eq_right (by omega), max_eq_left (by omega), min_eq_right (by omega), max_eq_left (by omega)] at hab
      simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, hgood] at hab
      exact hab.2
  rwa [List.contains_eq_mem, decide_eq_true_eq] at hok

set_option maxHeartbeats 800000 in
private lemma b2_list_uP_sppp :
    ∀ ui y a b : ℕ, (1, ui, y) ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)] : List (ℕ × ℕ × ℕ)) → 18 ≤ ui →
    (0, a, b) ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)] : List (ℕ × ℕ × ℕ)) →
    (y = a → (a, ui, b) ∈ ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ))) ∧
    (y = b → (b, ui, a) ∈ ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ))) := by
  let allC : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)]
  let uPL : List (ℕ × ℕ × ℕ) := [(1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)]
  let c49 : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)]
  let s0 : List (ℕ × ℕ × ℕ) := [(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14)]
  let s1 : List (ℕ × ℕ × ℕ) := [(8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5)]
  let s2 : List (ℕ × ℕ × ℕ) := [(12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8)]
  let s3 : List (ℕ × ℕ × ℕ) := [(16,17,9), (16,17,10), (16,17,11), (16,17,13)]
  have hsub0 : s0.all (fun x => ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ)).contains x) = true := by decide
  have hsub1 : s1.all (fun x => ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ)).contains x) = true := by decide
  have hsub2 : s2.all (fun x => ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ)).contains x) = true := by decide
  have hsub3 : s3.all (fun x => ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ)).contains x) = true := by decide
  let inS (x : ℕ × ℕ × ℕ) : Bool := s0.contains x || s1.contains x || s2.contains x || s3.contains x
  have hinS : ∀ x, inS x = true → x ∈ ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ)) := by
    intro x hx
    have key : ∀ l : List (ℕ × ℕ × ℕ), l.all (fun x => ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ)).contains x) = true → l.contains x = true →
        x ∈ ([(5,20,9), (5,21,9), (5,22,9), (5,20,10), (5,21,10), (5,22,10), (5,20,12), (5,21,12), (5,22,12), (5,20,13), (5,21,13), (5,22,13), (5,20,14), (5,21,14), (5,22,14), (5,20,15), (5,21,15), (5,22,15), (5,20,16), (5,21,16), (5,22,16), (6,20,8), (6,21,8), (6,22,8), (6,20,9), (6,21,9), (6,22,9), (6,20,10), (6,21,10), (6,22,10), (6,20,11), (6,21,11), (6,22,11), (6,20,12), (6,21,12), (6,22,12), (6,20,13), (6,21,13), (6,22,13), (6,20,15), (6,21,15), (6,22,15), (6,20,16), (6,21,16), (6,22,16), (7,20,8), (7,21,8), (7,22,8), (7,20,9), (7,21,9), (7,22,9), (7,20,10), (7,21,10), (7,22,10), (7,20,11), (7,21,11), (7,22,11), (7,20,12), (7,21,12), (7,22,12), (7,20,13), (7,21,13), (7,22,13), (7,20,15), (7,21,15), (7,22,15), (7,20,16), (7,21,16), (7,22,16), (8,18,6), (8,19,6), (8,22,6), (8,18,7), (8,19,7), (8,22,7), (8,18,12), (8,19,12), (8,22,12), (8,18,13), (8,19,13), (8,22,13), (8,18,14), (8,19,14), (8,22,14), (8,18,15), (8,19,15), (8,22,15), (8,18,16), (8,19,16), (8,22,16), (9,18,5), (9,19,5), (9,22,5), (9,18,6), (9,19,6), (9,22,6), (9,18,7), (9,19,7), (9,22,7), (9,18,11), (9,19,11), (9,22,11), (9,18,12), (9,19,12), (9,22,12), (9,18,13), (9,19,13), (9,22,13), (9,18,14), (9,19,14), (9,22,14), (9,18,16), (9,19,16), (9,22,16), (10,18,5), (10,19,5), (10,22,5), (10,18,6), (10,19,6), (10,22,6), (10,18,7), (10,19,7), (10,22,7), (10,18,11), (10,19,11), (10,22,11), (10,18,12), (10,19,12), (10,22,12), (10,18,13), (10,19,13), (10,22,13), (10,18,14), (10,19,14), (10,22,14), (10,18,16), (10,19,16), (10,22,16), (11,18,6), (11,19,6), (11,20,6), (11,21,6), (11,18,7), (11,19,7), (11,20,7), (11,21,7), (11,18,9), (11,19,9), (11,20,9), (11,21,9), (11,18,10), (11,19,10), (11,20,10), (11,21,10), (11,18,14), (11,19,14), (11,20,14), (11,21,14), (11,18,15), (11,19,15), (11,20,15), (11,21,15), (11,18,16), (11,19,16), (11,20,16), (11,21,16), (12,18,5), (12,19,5), (12,20,5), (12,21,5), (12,18,6), (12,19,6), (12,20,6), (12,21,6), (12,18,7), (12,19,7), (12,20,7), (12,21,7), (12,18,8), (12,19,8), (12,20,8), (12,21,8), (12,18,9), (12,19,9), (12,20,9), (12,21,9), (12,18,10), (12,19,10), (12,20,10), (12,21,10), (12,18,14), (12,19,14), (12,20,14), (12,21,14), (12,18,15), (12,19,15), (12,20,15), (12,21,15), (13,18,5), (13,19,5), (13,20,5), (13,21,5), (13,18,6), (13,19,6), (13,20,6), (13,21,6), (13,18,7), (13,19,7), (13,20,7), (13,21,7), (13,18,8), (13,19,8), (13,20,8), (13,21,8), (13,18,9), (13,19,9), (13,20,9), (13,21,9), (13,18,10), (13,19,10), (13,20,10), (13,21,10), (13,18,14), (13,19,14), (13,20,14), (13,21,14), (13,18,15), (13,19,15), (13,20,15), (13,21,15), (13,18,16), (13,19,16), (13,20,16), (13,21,16), (14,17,5), (14,17,8), (14,17,9), (14,17,10), (14,17,11), (14,17,12), (14,17,13), (15,17,5), (15,17,6), (15,17,7), (15,17,8), (15,17,11), (15,17,12), (15,17,13), (16,17,5), (16,17,6), (16,17,7), (16,17,8), (16,17,9), (16,17,10), (16,17,11), (16,17,13)] : List (ℕ × ℕ × ℕ)) := by
      intro l hl hc
      have := List.all_eq_true.mp hl x (by rwa [List.contains_eq_mem, decide_eq_true_eq] at hc)
      rwa [List.contains_eq_mem, decide_eq_true_eq] at this
    simp only [inS, Bool.or_eq_true] at hx
    rcases hx with ((h | h) | h) | h
    · exact key s0 hsub0 h
    · exact key s1 hsub1 h
    · exact key s2 hsub2 h
    · exact key s3 hsub3 h
  have hall_to_uP : allC.all (fun u => !(Nat.ble 18 u.2.1) || uPL.contains u) = true := rfl
  let u0 : List (ℕ × ℕ × ℕ) := [(1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13)]
  let u1 : List (ℕ × ℕ × ℕ) := [(1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13)]
  let u2 : List (ℕ × ℕ × ℕ) := [(1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13)]
  let u3 : List (ℕ × ℕ × ℕ) := [(1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13)]
  let u4 : List (ℕ × ℕ × ℕ) := [(1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)]
  let ca : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13)]
  let cb : List (ℕ × ℕ × ℕ) := [(0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)]
  have hu_eq : uPL = u0 ++ u1 ++ u2 ++ u3 ++ u4 := rfl
  have hc_eq : c49 = ca ++ cb := rfl
  let chk (u p : ℕ × ℕ × ℕ) : Bool := !(p.1 == 0) ||
    ((!(u.2.2 == p.2.1) || inS (p.2.1, u.2.1, p.2.2)) &&
     (!(u.2.2 == p.2.2) || inS (p.2.2, u.2.1, p.2.1)))
  have h0a : u0.all (fun u => ca.all (chk u)) = true := rfl
  have h0b : u0.all (fun u => cb.all (chk u)) = true := rfl
  have h1a : u1.all (fun u => ca.all (chk u)) = true := rfl
  have h1b : u1.all (fun u => cb.all (chk u)) = true := rfl
  have h2a : u2.all (fun u => ca.all (chk u)) = true := rfl
  have h2b : u2.all (fun u => cb.all (chk u)) = true := rfl
  have h3a : u3.all (fun u => ca.all (chk u)) = true := rfl
  have h3b : u3.all (fun u => cb.all (chk u)) = true := rfl
  have h4a : u4.all (fun u => ca.all (chk u)) = true := rfl
  have h4b : u4.all (fun u => cb.all (chk u)) = true := rfl
  have hcomb : ∀ l : List (ℕ × ℕ × ℕ), l.all (fun u => ca.all (chk u)) = true →
      l.all (fun u => cb.all (chk u)) = true → l.all (fun u => c49.all (chk u)) = true := by
    intro l ha hb
    rw [List.all_eq_true] at ha hb ⊢
    intro u hu; rw [hc_eq, List.all_append, Bool.and_eq_true]; exact ⟨ha u hu, hb u hu⟩
  have h : uPL.all (fun u => c49.all (chk u)) = true := by
    rw [hu_eq]
    simp only [List.all_append, Bool.and_eq_true, hcomb u0 h0a h0b, hcomb u1 h1a h1b,
      hcomb u2 h2a h2b, hcomb u3 h3a h3b, hcomb u4 h4a h4b, and_self]
  intro ui y a b hmu hui hmp
  have hmuP : (1, ui, y) ∈ uPL := by
    have h0 := List.all_eq_true.mp hall_to_uP (1, ui, y) hmu
    have h18 : Nat.ble 18 ui = true := Nat.ble_eq.mpr hui
    simp only [h18, Bool.not_true, Bool.false_or] at h0
    rwa [List.contains_eq_mem, decide_eq_true_eq] at h0
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp h (1, ui, y) hmuP) (0, a, b) hmp
  simp only [chk, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h2
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · have h2a := h2.1; subst heq; simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at h2a
    exact hinS _ h2a
  · have h2b := h2.2; subst heq; simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at h2b
    exact hinS _ h2b

private lemma b2_list_uP_spsp :
    ∀ u1 u2 y : ℕ, (1, u1, y) ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)] : List (ℕ × ℕ × ℕ)) →
    (1, u2, y) ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)] : List (ℕ × ℕ × ℕ)) →
    18 ≤ u1 → 18 ≤ u2 → u1 < u2 → (y, u1, u2) ∈ ([(5,20,21), (5,20,22), (5,21,22), (6,20,21), (6,20,22), (6,21,22), (7,20,21), (7,20,22), (7,21,22), (8,18,19), (8,18,22), (8,19,22), (9,18,19), (9,18,22), (9,19,22), (10,18,19), (10,18,22), (10,19,22), (11,18,19), (11,18,20), (11,18,21), (11,19,20), (11,19,21), (11,20,21), (12,18,19), (12,18,20), (12,18,21), (12,19,20), (12,19,21), (12,20,21), (13,18,19), (13,18,20), (13,18,21), (13,19,20), (13,19,21), (13,20,21)] : List (ℕ × ℕ × ℕ)) := by
  let allC : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)]
  let spspL : List (ℕ × ℕ × ℕ) := [(5,20,21), (5,20,22), (5,21,22), (6,20,21), (6,20,22), (6,21,22), (7,20,21), (7,20,22), (7,21,22), (8,18,19), (8,18,22), (8,19,22), (9,18,19), (9,18,22), (9,19,22), (10,18,19), (10,18,22), (10,19,22), (11,18,19), (11,18,20), (11,18,21), (11,19,20), (11,19,21), (11,20,21), (12,18,19), (12,18,20), (12,18,21), (12,19,20), (12,19,21), (12,20,21), (13,18,19), (13,18,20), (13,18,21), (13,19,20), (13,19,21), (13,20,21)]
  have h : allC.all (fun a => !(Nat.ble 18 a.2.1) ||
      allC.all (fun b => !(Nat.ble 18 b.2.1) || !(a.2.2 == b.2.2) || !(Nat.blt a.2.1 b.2.1) ||
        spspL.contains (a.2.2, a.2.1, b.2.1))) = true := rfl
  intro u1 u2 y hma hmb hu1 hu2 hlt
  have h1 := List.all_eq_true.mp h (1, u1, y) hma
  have h18a : Nat.ble 18 u1 = true := Nat.ble_eq.mpr hu1
  have h18b : Nat.ble 18 u2 = true := Nat.ble_eq.mpr hu2
  have hlt' : Nat.blt u1 u2 = true := Nat.blt_eq.mpr hlt
  simp only [h18a, Bool.not_true, Bool.false_or] at h1
  have h2 := List.all_eq_true.mp h1 (1, u2, y) hmb
  simp only [h18b, hlt', beq_self_eq_true, Bool.not_true, Bool.false_or] at h2
  rwa [List.contains_eq_mem, decide_eq_true_eq] at h2

set_option maxHeartbeats 800000 in
private lemma b2_list_uP_no_cp16 :
    ∀ ui y : ℕ, (1, ui, y) ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)] : List (ℕ × ℕ × ℕ)) → 18 ≤ ui →
    ∀ c ∈ ([(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)] : List (ℕ × ℕ × ℕ)),
    ([((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains ((1, ui, y), c) = false ∧
    ([((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))).contains (c, (1, ui, y)) = false := by
  let cp16 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))]
  have hcp16_le17 : cp16.all (fun p => Nat.ble p.1.2.1 17 && Nat.ble p.2.2.1 17) = true := rfl
  intro ui y _ hui c _
  refine ⟨Bool.eq_false_iff.mpr fun hm => ?_, Bool.eq_false_iff.mpr fun hm => ?_⟩
  · rw [List.contains_eq_mem, decide_eq_true_eq] at hm
    have h := List.all_eq_true.mp hcp16_le17 _ hm
    simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega
  · rw [List.contains_eq_mem, decide_eq_true_eq] at hm
    have h := List.all_eq_true.mp hcp16_le17 _ hm
    simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega

set_option maxHeartbeats 800000 in
/-- Given a 23-vertex B2 skeleton emb : Fin 23 → V, proves both:
    (1) E_PP + e3_w ≤ 3 unconditionally;
    (2) if any u ∈ {emb 18..22} has an L3-neighbor, then E_PP + e3_w + ∑_{u ∈ 18..22} |N(u) ∩ L3| ≤ 1. -/
private lemma b2_bound_of_skel
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (emb : Fin 23 → V) (hinj : Function.Injective emb)
    (he0 : emb ⟨0, by omega⟩ = x)
    (he1 : emb ⟨1, by omega⟩ = p1) (he2 : emb ⟨2, by omega⟩ = p2)
    (he3 : emb ⟨3, by omega⟩ = p3) (he4 : emb ⟨4, by omega⟩ = p4)
    (he5 : emb ⟨5, by omega⟩ = z1) (he8 : emb ⟨8, by omega⟩ = z2) (he11 : emb ⟨11, by omega⟩ = z3)
    (he17 : emb ⟨17, by omega⟩ = w)
    (hB2_1 : B2 M x p1 = {emb ⟨5, by omega⟩, emb ⟨6, by omega⟩, emb ⟨7, by omega⟩})
    (hB2_2 : B2 M x p2 = {emb ⟨8, by omega⟩, emb ⟨9, by omega⟩, emb ⟨10, by omega⟩})
    (hB2_3 : B2 M x p3 = {emb ⟨11, by omega⟩, emb ⟨12, by omega⟩, emb ⟨13, by omega⟩})
    (hB2_4 : B2 M x p4 = {emb ⟨14, by omega⟩, emb ⟨15, by omega⟩, emb ⟨16, by omega⟩})
    (hu18 : emb ⟨18, by omega⟩ ∈ E_br_coll M x w p1)
    (hu19 : emb ⟨19, by omega⟩ ∈ E_br_coll M x w p1)
    (hu20 : emb ⟨20, by omega⟩ ∈ E_br_coll M x w p2)
    (hu21 : emb ⟨21, by omega⟩ ∈ E_br_coll M x w p2)
    (hu22 : emb ⟨22, by omega⟩ ∈ E_br_coll M x w p3)
    (hskel : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj (emb a) (emb b)) :
    (E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
     E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 ≤ 3) ∧
    ((∃ i ∈ ([18, 19, 20, 21, 22] : List ℕ), ∃ hi : i < 23,
        0 < (M.neighborFinset (emb ⟨i, hi⟩) ∩ L3 M x).card) →
     E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
     E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 +
     ∑ u ∈ ({emb ⟨18, by omega⟩, emb ⟨19, by omega⟩, emb ⟨20, by omega⟩, emb ⟨21, by omega⟩, emb ⟨22, by omega⟩} : Finset V),
       (M.neighborFinset u ∩ L3 M x).card ≤ 1) := by
  have ⟨hw_not_u, hu_not_u, hw_not_theta, he3w_le, hu_not_own⟩ :=
    theta3_coll_adj_rules reg tri no4 no5 no8 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  -- Membership helpers for B2 and L2
  have hmem_B2 : ∀ y : ℕ, (hy5 : 5 ≤ y) → (hy16 : y ≤ 16) →
      (y ≤ 7 → emb ⟨y, by omega⟩ ∈ B2 M x p1) ∧
      (8 ≤ y ∧ y ≤ 10 → emb ⟨y, by omega⟩ ∈ B2 M x p2) ∧
      (11 ≤ y ∧ y ≤ 13 → emb ⟨y, by omega⟩ ∈ B2 M x p3) ∧
      (14 ≤ y → emb ⟨y, by omega⟩ ∈ B2 M x p4) := by
    intro y hy5 hy16
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
    · rw [hB2_1]; interval_cases y <;> simp
    · rw [hB2_2]; interval_cases y <;> simp
    · rw [hB2_3]; interval_cases y <;> simp
    · rw [hB2_4]; interval_cases y <;> simp
  have hmem_L2 : ∀ y : ℕ, (hy5 : 5 ≤ y) → (hy16 : y ≤ 16) → emb ⟨y, by omega⟩ ∈ L2 M x := by
    intro y hy5 hy16
    have hm := hmem_B2 y hy5 hy16
    by_cases h1 : y ≤ 7
    · exact mem_biUnion.mpr ⟨p1, hp1, hm.1 h1⟩
    · by_cases h2 : y ≤ 10
      · exact mem_biUnion.mpr ⟨p2, hp2, hm.2.1 ⟨by omega, h2⟩⟩
      · by_cases h3 : y ≤ 13
        · exact mem_biUnion.mpr ⟨p3, hp3, hm.2.2.1 ⟨by omega, h3⟩⟩
        · exact mem_biUnion.mpr ⟨p4, hp4, hm.2.2.2 (by omega)⟩
  -- Every r ∈ C3(emb y) is outside the 23-vertex skeleton!
  have hC3_out : ∀ y : ℕ, (hy5 : 5 ≤ y) → (hy16 : y ≤ 16) → ∀ r ∈ C3 M x (emb ⟨y, by omega⟩),
      ∀ i : Fin 23, r ≠ emb i := by
    intro y hy5 hy16 r hr i hri
    subst hri
    have hr3 : emb i ∈ L3 M x := (mem_filter.mp hr).1
    have hd1 : d2 M x (emb i) = 1 := (mem_filter.mp hr).2.2
    have hi_cases : i.val = 0 ∨ (1 ≤ i.val ∧ i.val ≤ 4) ∨ (5 ≤ i.val ∧ i.val ≤ 16) ∨ i.val = 17 ∨ (18 ≤ i.val ∧ i.val ≤ 22) := by omega
    rcases hi_cases with h0 | ⟨h1, h4⟩ | ⟨h5, h16⟩ | h17 | ⟨h18, h22⟩
    · have : emb i = x := he0 ▸ congrArg emb (Fin.ext h0)
      rw [this] at hr3; exact x_not_mem_L3 tri hr3
    · have hL : emb i ∈ L1 M x := by
        rcases i with ⟨iv, hiv⟩; dsimp only at h1 h4
        interval_cases iv
        · exact he1 ▸ hp1
        · exact he2 ▸ hp2
        · exact he3 ▸ hp3
        · exact he4 ▸ hp4
      exact (mem_L3_iff.mp hr3).2.1 hL
    · exact (mem_L3_iff.mp hr3).2.2 (hmem_L2 i.val h5 h16)
    · have : emb i = w := he17 ▸ congrArg emb (Fin.ext h17)
      rw [this] at hd1; omega
    · have hEc : emb i ∈ E_coll M x w := by
        rcases i with ⟨iv, hiv⟩; dsimp only at h18 h22
        interval_cases iv
        · exact (mem_filter.mp hu18).1
        · exact (mem_filter.mp hu19).1
        · exact (mem_filter.mp hu20).1
        · exact (mem_filter.mp hu21).1
        · exact (mem_filter.mp hu22).1
      have hge2 := (mem_filter.mp hEc).2; omega
  -- Helper: u_i ∈ E_coll (i ∈ 18..22) has d2 ≥ 2 and is in L3
  have hu_L3_d2 : ∀ i : ℕ, (h18 : 18 ≤ i) → (h22 : i ≤ 22) →
      emb ⟨i, by omega⟩ ∈ E_coll M x w ∧ emb ⟨i, by omega⟩ ∈ L3 M x ∧ 2 ≤ d2 M x (emb ⟨i, by omega⟩) := by
    intro i h18 h22
    have hEc : emb ⟨i, by omega⟩ ∈ E_coll M x w := by
      interval_cases i
      · exact (mem_filter.mp hu18).1
      · exact (mem_filter.mp hu19).1
      · exact (mem_filter.mp hu20).1
      · exact (mem_filter.mp hu21).1
      · exact (mem_filter.mp hu22).1
    exact ⟨hEc, (mem_erase.mp (mem_filter.mp hEc).1).2, (mem_filter.mp hEc).2⟩
  -- 1-edge forbidden PP pairs have E_pair = 0 (by no_z_z_L3_adj!)
  have hforb1_zero : ∀ y1 y2 : ℕ,
      (y1, y2) ∈ ([(5,8),(5,11),(8,11),(6,14),(7,14),(9,15),(10,15),(12,16)] : List (ℕ × ℕ)) →
      ∀ hy1 : y1 < 23, ∀ hy2 : y2 < 23,
      ∀ r1 ∈ C3 M x (emb ⟨y1, hy1⟩), ∀ r2 ∈ C3 M x (emb ⟨y2, hy2⟩), ¬ M.Adj r1 r2 := by
    intro y1 y2 hmem hy1 hy2 r1 hr1 r2 hr2
    have hsk : ∀ a b : ℕ, (ha : a < 23) → (hb : b < 23) →
        (let u := if Nat.ble a b then a else b; let v := if Nat.ble a b then b else a; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true →
        M.Adj (emb ⟨a, ha⟩) (emb ⟨b, hb⟩) := fun a b ha hb h => hskel ⟨a, ha⟩ ⟨b, hb⟩ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact no_z_z_L3_adj tri no4 no5 (he17 ▸ hw) (hmem_L2 5 (by omega) (by omega)) (hmem_L2 8 (by omega) (by omega)) (fun h => by have := hinj h; simp at this) (hsk 17 5 (by omega) (by omega) (by decide)) (hsk 17 8 (by omega) (by omega) (by decide)) hr1 hr2 (by rw [he17]; omega)
    · exact no_z_z_L3_adj tri no4 no5 (he17 ▸ hw) (hmem_L2 5 (by omega) (by omega)) (hmem_L2 11 (by omega) (by omega)) (fun h => by have := hinj h; simp at this) (hsk 17 5 (by omega) (by omega) (by decide)) (hsk 17 11 (by omega) (by omega) (by decide)) hr1 hr2 (by rw [he17]; omega)
    · exact no_z_z_L3_adj tri no4 no5 (he17 ▸ hw) (hmem_L2 8 (by omega) (by omega)) (hmem_L2 11 (by omega) (by omega)) (fun h => by have := hinj h; simp at this) (hsk 17 8 (by omega) (by omega) (by decide)) (hsk 17 11 (by omega) (by omega) (by decide)) hr1 hr2 (by rw [he17]; omega)
    · exact no_z_z_L3_adj tri no4 no5 (hu_L3_d2 18 (by omega) (by omega)).2.1 (hmem_L2 6 (by omega) (by omega)) (hmem_L2 14 (by omega) (by omega)) (fun h => by have := hinj h; simp at this) (hsk 18 6 (by omega) (by omega) (by decide)) (hsk 18 14 (by omega) (by omega) (by decide)) hr1 hr2 (hu_L3_d2 18 (by omega) (by omega)).2.2
    · exact no_z_z_L3_adj tri no4 no5 (hu_L3_d2 19 (by omega) (by omega)).2.1 (hmem_L2 7 (by omega) (by omega)) (hmem_L2 14 (by omega) (by omega)) (fun h => by have := hinj h; simp at this) (hsk 19 7 (by omega) (by omega) (by decide)) (hsk 19 14 (by omega) (by omega) (by decide)) hr1 hr2 (hu_L3_d2 19 (by omega) (by omega)).2.2
    · exact no_z_z_L3_adj tri no4 no5 (hu_L3_d2 20 (by omega) (by omega)).2.1 (hmem_L2 9 (by omega) (by omega)) (hmem_L2 15 (by omega) (by omega)) (fun h => by have := hinj h; simp at this) (hsk 20 9 (by omega) (by omega) (by decide)) (hsk 20 15 (by omega) (by omega) (by decide)) hr1 hr2 (hu_L3_d2 20 (by omega) (by omega)).2.2
    · exact no_z_z_L3_adj tri no4 no5 (hu_L3_d2 21 (by omega) (by omega)).2.1 (hmem_L2 10 (by omega) (by omega)) (hmem_L2 15 (by omega) (by omega)) (fun h => by have := hinj h; simp at this) (hsk 21 10 (by omega) (by omega) (by decide)) (hsk 21 15 (by omega) (by omega) (by decide)) hr1 hr2 (hu_L3_d2 21 (by omega) (by omega)).2.2
    · exact no_z_z_L3_adj tri no4 no5 (hu_L3_d2 22 (by omega) (by omega)).2.1 (hmem_L2 12 (by omega) (by omega)) (hmem_L2 16 (by omega) (by omega)) (fun h => by have := hinj h; simp at this) (hsk 22 12 (by omega) (by omega) (by decide)) (hsk 22 16 (by omega) (by omega) (by decide)) hr1 hr2 (hu_L3_d2 22 (by omega) (by omega)).2.2
  -- Capacity bounds for all 12 L2 vertices (emb 5..16)
  have hcap_y : ∀ y : ℕ, (hy5 : 5 ≤ y) → (hy16 : y ≤ 16) →
      (C3 M x (emb ⟨y, by omega⟩)).card ≤ if y = 14 ∨ y = 15 then 1 else if y = 13 then 3 else 2 := by
    intro y hy5 hy16
    have hsk : ∀ a b : ℕ, (ha : a < 23) → (hb : b < 23) →
        (let u := if Nat.ble a b then a else b; let v := if Nat.ble a b then b else a; (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true →
        M.Adj (emb ⟨a, ha⟩) (emb ⟨b, hb⟩) := fun a b ha hb h => hskel ⟨a, ha⟩ ⟨b, hb⟩ h
    interval_cases y
    · exact C3_card_le_2_of_theta reg hp1 ((hmem_B2 5 (by omega) (by omega)).1 (by omega)) (he17 ▸ hw) (by rw [he17]; omega) (hsk 17 5 (by omega) (by omega) (by decide))
    · exact C3_card_le_2_of_theta reg hp1 ((hmem_B2 6 (by omega) (by omega)).1 (by omega)) (hu_L3_d2 18 (by omega) (by omega)).2.1 (hu_L3_d2 18 (by omega) (by omega)).2.2 (hsk 18 6 (by omega) (by omega) (by decide))
    · exact C3_card_le_2_of_theta reg hp1 ((hmem_B2 7 (by omega) (by omega)).1 (by omega)) (hu_L3_d2 19 (by omega) (by omega)).2.1 (hu_L3_d2 19 (by omega) (by omega)).2.2 (hsk 19 7 (by omega) (by omega) (by decide))
    · exact C3_card_le_2_of_theta reg hp2 ((hmem_B2 8 (by omega) (by omega)).2.1 ⟨by omega, by omega⟩) (he17 ▸ hw) (by rw [he17]; omega) (hsk 17 8 (by omega) (by omega) (by decide))
    · exact C3_card_le_2_of_theta reg hp2 ((hmem_B2 9 (by omega) (by omega)).2.1 ⟨by omega, by omega⟩) (hu_L3_d2 20 (by omega) (by omega)).2.1 (hu_L3_d2 20 (by omega) (by omega)).2.2 (hsk 20 9 (by omega) (by omega) (by decide))
    · exact C3_card_le_2_of_theta reg hp2 ((hmem_B2 10 (by omega) (by omega)).2.1 ⟨by omega, by omega⟩) (hu_L3_d2 21 (by omega) (by omega)).2.1 (hu_L3_d2 21 (by omega) (by omega)).2.2 (hsk 21 10 (by omega) (by omega) (by decide))
    · exact C3_card_le_2_of_theta reg hp3 ((hmem_B2 11 (by omega) (by omega)).2.2.1 ⟨by omega, by omega⟩) (he17 ▸ hw) (by rw [he17]; omega) (hsk 17 11 (by omega) (by omega) (by decide))
    · exact C3_card_le_2_of_theta reg hp3 ((hmem_B2 12 (by omega) (by omega)).2.2.1 ⟨by omega, by omega⟩) (hu_L3_d2 22 (by omega) (by omega)).2.1 (hu_L3_d2 22 (by omega) (by omega)).2.2 (hsk 22 12 (by omega) (by omega) (by decide))
    · exact C3_card_le_3 reg hp3 ((hmem_B2 13 (by omega) (by omega)).2.2.1 ⟨by omega, by omega⟩)
    · exact b2_C3_card_le_1_of_two_coll reg hp4 ((hmem_B2 14 (by omega) (by omega)).2.2.2 (by omega))
        (hu_L3_d2 18 (by omega) (by omega)).2.1 (hu_L3_d2 18 (by omega) (by omega)).2.2 (hsk 18 14 (by omega) (by omega) (by decide))
        (hu_L3_d2 19 (by omega) (by omega)).2.1 (hu_L3_d2 19 (by omega) (by omega)).2.2 (hsk 19 14 (by omega) (by omega) (by decide))
        (fun h => by have := hinj h; simp at this)
    · exact b2_C3_card_le_1_of_two_coll reg hp4 ((hmem_B2 15 (by omega) (by omega)).2.2.2 (by omega))
        (hu_L3_d2 20 (by omega) (by omega)).2.1 (hu_L3_d2 20 (by omega) (by omega)).2.2 (hsk 20 15 (by omega) (by omega) (by decide))
        (hu_L3_d2 21 (by omega) (by omega)).2.1 (hu_L3_d2 21 (by omega) (by omega)).2.2 (hsk 21 15 (by omega) (by omega) (by decide))
        (fun h => by have := hinj h; simp at this)
    · exact C3_card_le_2_of_theta reg hp4 ((hmem_B2 16 (by omega) (by omega)).2.2.2 (by omega))
        (hu_L3_d2 22 (by omega) (by omega)).2.1 (hu_L3_d2 22 (by omega) (by omega)).2.2 (hsk 22 16 (by omega) (by omega) (by decide))
  -- Define weight of a candidate c ∈ cand49
  let epair (y1 y2 : ℕ) : ℕ :=
    if h : y1 < 23 ∧ y2 < 23 then ∑ r ∈ C3 M x (emb ⟨y1, h.1⟩), (M.neighborFinset r ∩ C3 M x (emb ⟨y2, h.2⟩)).card else 0
  let wpair (b : ℕ) : ℕ :=
    if h : b < 23 then (M.neighborFinset w ∩ C3 M x (emb ⟨b, h⟩)).card else 0
  let candVal (c : ℕ × ℕ × ℕ) : ℕ := if c.1 == 0 then epair c.2.1 c.2.2 else wpair c.2.2
  let c49 : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16)]
  let allC : List (ℕ × ℕ × ℕ) := [(0,5,9), (0,5,10), (0,5,12), (0,5,13), (0,5,14), (0,5,15), (0,5,16), (0,6,8), (0,6,9), (0,6,10), (0,6,11), (0,6,12), (0,6,13), (0,6,15), (0,6,16), (0,7,8), (0,7,9), (0,7,10), (0,7,11), (0,7,12), (0,7,13), (0,7,15), (0,7,16), (0,8,12), (0,8,13), (0,8,14), (0,8,15), (0,8,16), (0,9,11), (0,9,12), (0,9,13), (0,9,14), (0,9,16), (0,10,11), (0,10,12), (0,10,13), (0,10,14), (0,10,16), (0,11,14), (0,11,15), (0,11,16), (0,12,14), (0,12,15), (0,13,14), (0,13,15), (0,13,16), (1,17,14), (1,17,15), (1,17,16), (1,18,8), (1,18,9), (1,18,10), (1,18,11), (1,18,12), (1,18,13), (1,19,8), (1,19,9), (1,19,10), (1,19,11), (1,19,12), (1,19,13), (1,20,5), (1,20,6), (1,20,7), (1,20,11), (1,20,12), (1,20,13), (1,21,5), (1,21,6), (1,21,7), (1,21,11), (1,21,12), (1,21,13), (1,22,5), (1,22,6), (1,22,7), (1,22,8), (1,22,9), (1,22,10)]
  let cp16 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [((0,5,12),(0,5,15)), ((0,5,13),(0,12,15)), ((0,5,14),(1,17,14)), ((0,5,15),(0,12,15)), ((0,8,12),(0,8,14)), ((0,8,13),(0,12,14)), ((0,8,14),(0,12,14)), ((0,8,15),(1,17,15)), ((0,11,14),(0,13,16)), ((0,11,15),(0,13,16)), ((0,11,16),(1,17,16)), ((0,13,16),(1,17,14)), ((0,13,16),(1,17,15)), ((1,17,14),(1,17,15)), ((1,17,14),(1,17,16)), ((1,17,15),(1,17,16))]
  -- Express E_PP + e3_w as sum of candVal over c49!
  have hE_br_expand : ∀ pi pj : V, ∀ a1 a2 a3 b1 b2 b3 : ℕ,
      pi ∈ L1 M x → pj ∈ L1 M x →
      (ha1 : a1 < 23) → (ha2 : a2 < 23) → (ha3 : a3 < 23) →
      (hb1 : b1 < 23) → (hb2 : b2 < 23) → (hb3 : b3 < 23) →
      a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
      B2 M x pi = {emb ⟨a1, ha1⟩, emb ⟨a2, ha2⟩, emb ⟨a3, ha3⟩} →
      B2 M x pj = {emb ⟨b1, hb1⟩, emb ⟨b2, hb2⟩, emb ⟨b3, hb3⟩} →
      E_br M x pi pj =
        epair a1 b1 + epair a1 b2 + epair a1 b3 +
        epair a2 b1 + epair a2 b2 + epair a2 b3 +
        epair a3 b1 + epair a3 b2 + epair a3 b3 := by
    intro pi pj a1 a2 a3 b1 b2 b3 hpi hpj ha1 ha2 ha3 hb1 hb2 hb3 ha12 ha13 ha23 hb12 hb13 hb23 hBi hBj
    have hinj_ne : ∀ u v : ℕ, (hu : u < 23) → (hv : v < 23) → u ≠ v → emb ⟨u, hu⟩ ≠ emb ⟨v, hv⟩ :=
      fun u v hu hv huv h => huv (Fin.mk.inj (hinj h))
    have hBi_sum : ∀ f : V → ℕ, ∑ y ∈ B2 M x pi, f y = f (emb ⟨a1, ha1⟩) + f (emb ⟨a2, ha2⟩) + f (emb ⟨a3, ha3⟩) := by
      intro f; rw [hBi]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hinj_ne a1 a2 ha1 ha2 ha12, hinj_ne a1 a3 ha1 ha3 ha13, hinj_ne a2 a3 ha2 ha3 ha23, or_self, not_false_eq_true]
      omega
    have hBj_card : ∀ r : V, (M.neighborFinset r ∩ B3 M x pj).card =
        (M.neighborFinset r ∩ C3 M x (emb ⟨b1, hb1⟩)).card +
        (M.neighborFinset r ∩ C3 M x (emb ⟨b2, hb2⟩)).card +
        (M.neighborFinset r ∩ C3 M x (emb ⟨b3, hb3⟩)).card := by
      intro r
      have hB3 : B3 M x pj = C3 M x (emb ⟨b1, hb1⟩) ∪ (C3 M x (emb ⟨b2, hb2⟩) ∪ C3 M x (emb ⟨b3, hb3⟩)) := by
        unfold B3; rw [hBj]; simp [Finset.biUnion_insert]
      have hd : ∀ u v : ℕ, (hu : u < 23) → (hv : v < 23) → u ≠ v →
          emb ⟨u, hu⟩ ∈ B2 M x pj → emb ⟨v, hv⟩ ∈ B2 M x pj →
          Disjoint (M.neighborFinset r ∩ C3 M x (emb ⟨u, hu⟩)) (M.neighborFinset r ∩ C3 M x (emb ⟨v, hv⟩)) :=
        fun u v hu hv huv hmu hmv => Finset.disjoint_left.mpr fun z hz1 hz2 =>
          Finset.disjoint_left.mp (C3_pairwiseDisjoint x (mem_biUnion.mpr ⟨pj, hpj, hmu⟩) (mem_biUnion.mpr ⟨pj, hpj, hmv⟩) (hinj_ne u v hu hv huv))
            (mem_inter.mp hz1).2 (mem_inter.mp hz2).2
      have hb1m : emb ⟨b1, hb1⟩ ∈ B2 M x pj := by rw [hBj]; simp
      have hb2m : emb ⟨b2, hb2⟩ ∈ B2 M x pj := by rw [hBj]; simp
      have hb3m : emb ⟨b3, hb3⟩ ∈ B2 M x pj := by rw [hBj]; simp
      rw [hB3, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
          Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd b1 b2 hb1 hb2 hb12 hb1m hb2m, hd b1 b3 hb1 hb3 hb13 hb1m hb3m⟩),
          Finset.card_union_of_disjoint (hd b2 b3 hb2 hb3 hb23 hb2m hb3m)]
      omega
    unfold E_br E_u_br
    rw [hBi_sum]
    have hsplit : ∀ a : ℕ, (ha : a < 23) →
        ∑ r ∈ C3 M x (emb ⟨a, ha⟩), (M.neighborFinset r ∩ B3 M x pj).card =
        epair a b1 + epair a b2 + epair a b3 := by
      intro a ha
      simp only [hBj_card, Finset.sum_add_distrib, epair, ha, hb1, hb2, hb3, and_self, ↓reduceDIte]
    rw [hsplit a1 ha1, hsplit a2 ha2, hsplit a3 ha3]; omega
  have he3w_expand : e3_w M x w p4 = wpair 14 + wpair 15 + wpair 16 := by
    unfold e3_w
    have hB3 : B3 M x p4 = C3 M x (emb ⟨14, by omega⟩) ∪ (C3 M x (emb ⟨15, by omega⟩) ∪ C3 M x (emb ⟨16, by omega⟩)) := by
      unfold B3; rw [hB2_4]; simp [Finset.biUnion_insert]
    have hd : ∀ u v : ℕ, (hu : u < 23) → (hv : v < 23) → u ≠ v →
        emb ⟨u, hu⟩ ∈ B2 M x p4 → emb ⟨v, hv⟩ ∈ B2 M x p4 →
        Disjoint (M.neighborFinset w ∩ C3 M x (emb ⟨u, hu⟩)) (M.neighborFinset w ∩ C3 M x (emb ⟨v, hv⟩)) :=
      fun u v hu hv huv hmu hmv => Finset.disjoint_left.mpr fun z hz1 hz2 =>
        Finset.disjoint_left.mp (C3_pairwiseDisjoint x (mem_biUnion.mpr ⟨p4, hp4, hmu⟩) (mem_biUnion.mpr ⟨p4, hp4, hmv⟩) (fun h => huv (Fin.mk.inj (hinj h))))
          (mem_inter.mp hz1).2 (mem_inter.mp hz2).2
    have h14m : emb ⟨14, by omega⟩ ∈ B2 M x p4 := by rw [hB2_4]; simp
    have h15m : emb ⟨15, by omega⟩ ∈ B2 M x p4 := by rw [hB2_4]; simp
    have h16m : emb ⟨16, by omega⟩ ∈ B2 M x p4 := by rw [hB2_4]; simp
    rw [hB3, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd 14 15 (by omega) (by omega) (by omega) h14m h15m, hd 14 16 (by omega) (by omega) (by omega) h14m h16m⟩),
        Finset.card_union_of_disjoint (hd 15 16 (by omega) (by omega) (by omega) h15m h16m)]
    simp only [wpair, show (14 : ℕ) < 23 by omega, show (15 : ℕ) < 23 by omega, show (16 : ℕ) < 23 by omega, ↓reduceDIte]
    omega
  have hep_zero : ∀ y1 y2 : ℕ, (y1, y2) ∈ ([(5,8),(5,11),(8,11),(6,14),(7,14),(9,15),(10,15),(12,16)] : List (ℕ × ℕ)) →
      epair y1 y2 = 0 := by
    intro y1 y2 hm
    have hlt : y1 < 23 ∧ y2 < 23 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    simp only [epair, hlt]
    exact Finset.sum_eq_zero fun r hr => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs =>
      hforb1_zero y1 y2 hm hlt.1 hlt.2 r hr s (mem_inter.mp hs).2 ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1))
  have hsum_c49 :
      E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
      E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 =
      (c49.map candVal).sum := by
    rw [hE_br_expand p1 p2 5 6 7 8 9 10 hp1 hp2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hB2_1 hB2_2,
        hE_br_expand p1 p3 5 6 7 11 12 13 hp1 hp3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hB2_1 hB2_3,
        hE_br_expand p1 p4 5 6 7 14 15 16 hp1 hp4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hB2_1 hB2_4,
        hE_br_expand p2 p3 8 9 10 11 12 13 hp2 hp3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hB2_2 hB2_3,
        hE_br_expand p2 p4 8 9 10 14 15 16 hp2 hp4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hB2_2 hB2_4,
        hE_br_expand p3 p4 11 12 13 14 15 16 hp3 hp4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hB2_3 hB2_4,
        he3w_expand,
        hep_zero 5 8 (by decide), hep_zero 5 11 (by decide), hep_zero 8 11 (by decide),
        hep_zero 6 14 (by decide), hep_zero 7 14 (by decide), hep_zero 9 15 (by decide),
        hep_zero 10 15 (by decide), hep_zero 12 16 (by decide)]
    dsimp only [c49, candVal]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, beq_self_eq_true, ↓reduceIte,
      show (1 == 0) = false by rfl, Bool.false_eq_true]
    omega
  -- Helper: extract witness from active c ∈ c49
  have hwit49 : ∀ c ∈ c49, 0 < candVal c →
      (c.1 = 0 ∧ ∃ h1 : c.2.1 < 23, ∃ h2 : c.2.2 < 23, 5 ≤ c.2.1 ∧ c.2.1 ≤ 16 ∧ 5 ≤ c.2.2 ∧ c.2.2 ≤ 16 ∧ c.2.1 < c.2.2 ∧
        ∃ r1 ∈ C3 M x (emb ⟨c.2.1, h1⟩), ∃ r2 ∈ C3 M x (emb ⟨c.2.2, h2⟩), M.Adj r1 r2) ∨
      (c.1 = 1 ∧ c.2.1 = 17 ∧ ∃ h2 : c.2.2 < 23, 14 ≤ c.2.2 ∧ c.2.2 ≤ 16 ∧
        ∃ r ∈ C3 M x (emb ⟨c.2.2, h2⟩), M.Adj w r) := by
    intro c hc hpos
    have hc_ok : c49.all (fun x =>
        (x.1 == 0 && Nat.ble 5 x.2.1 && Nat.ble x.2.1 16 && Nat.ble 5 x.2.2 && Nat.ble x.2.2 16 && Nat.blt x.2.1 x.2.2) ||
        (x.1 == 1 && x.2.1 == 17 && Nat.ble 14 x.2.2 && Nat.ble x.2.2 16)) = true := by decide
    have h := List.all_eq_true.mp hc_ok c hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at h
    rcases h with ⟨⟨⟨⟨⟨h0, h1a⟩, h1b⟩, h2a⟩, h2b⟩, hlt⟩ | ⟨⟨⟨h1, h17⟩, h2a⟩, h2b⟩
    · left
      simp only [candVal, h0, beq_self_eq_true, ↓reduceIte, epair, show c.2.1 < 23 by omega, show c.2.2 < 23 by omega, and_self, ↓reduceDIte] at hpos
      obtain ⟨r1, hr1, hr1_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      obtain ⟨r2, hr2⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hr1_pos)
      exact ⟨h0, by omega, by omega, h1a, h1b, h2a, h2b, hlt, r1, hr1, r2, (mem_inter.mp hr2).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hr2).1⟩
    · right
      simp only [candVal, h1, show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte, wpair, show c.2.2 < 23 by omega, ↓reduceDIte] at hpos
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
      exact ⟨h1, h17, by omega, h2a, h2b, r, (mem_inter.mp hr).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hr).1⟩
  -- Helper: two distinct active c1, c2 ∈ c49 must be compatible (in cp16)!
  have hcompat49 : ∀ c1 ∈ c49, ∀ c2 ∈ c49, c1 ≠ c2 → 0 < candVal c1 → 0 < candVal c2 →
      cp16.contains (c1, c2) = true ∨ cp16.contains (c2, c1) = true := by
    intro c1 hc1 c2 hc2 hne hp1' hp2'
    by_contra hnot
    push Not at hnot
    have hnc1 : cp16.contains (c1, c2) = false := Bool.eq_false_iff.mpr hnot.1
    have hnc2 : cp16.contains (c2, c1) = false := Bool.eq_false_iff.mpr hnot.2
    have hc1_all : c1 ∈ allC := by
      have h : c49.all (fun c => allC.contains c) = true := by decide
      have hm := List.all_eq_true.mp h c1 hc1; rwa [List.contains_eq_mem, decide_eq_true_eq] at hm
    have hc2_all : c2 ∈ allC := by
      have h : c49.all (fun c => allC.contains c) = true := by decide
      have hm := List.all_eq_true.mp h c2 hc2; rwa [List.contains_eq_mem, decide_eq_true_eq] at hm
    have hC3_ne : ∀ y1 y2 : ℕ, (hy1 : 5 ≤ y1 ∧ y1 ≤ 16) → (hy2 : 5 ≤ y2 ∧ y2 ≤ 16) → y1 ≠ y2 →
        ∀ r1 ∈ C3 M x (emb ⟨y1, by omega⟩), ∀ r2 ∈ C3 M x (emb ⟨y2, by omega⟩), r1 ≠ r2 := by
      intro y1 y2 hy1 hy2 hyne r1 hr1 r2 hr2 heq; subst heq
      exact Finset.disjoint_left.mp (C3_pairwiseDisjoint x (hmem_L2 y1 hy1.1 hy1.2) (hmem_L2 y2 hy2.1 hy2.2) (fun h => hyne (Fin.mk.inj (hinj h)))) hr1 hr2
    have hsppp_chk := b2_list_sppp_w
    have hbr_of : ∀ y : ℕ, (h5 : 5 ≤ y) → (h16 : y ≤ 16) →
        ∃ p ∈ L1 M x, emb ⟨y, by omega⟩ ∈ B2 M x p ∧
        ((y ≤ 7 ∧ p = p1) ∨ (8 ≤ y ∧ y ≤ 10 ∧ p = p2) ∨ (11 ≤ y ∧ y ≤ 13 ∧ p = p3) ∨ (14 ≤ y ∧ p = p4)) := by
      intro y h5 h16
      have hm := hmem_B2 y h5 h16
      by_cases h1 : y ≤ 7; · exact ⟨p1, hp1, hm.1 h1, Or.inl ⟨h1, rfl⟩⟩
      · by_cases h2 : y ≤ 10; · exact ⟨p2, hp2, hm.2.1 ⟨by omega, h2⟩, Or.inr (Or.inl ⟨by omega, h2, rfl⟩)⟩
        · by_cases h3 : y ≤ 13; · exact ⟨p3, hp3, hm.2.2.1 ⟨by omega, h3⟩, Or.inr (Or.inr (Or.inl ⟨by omega, h3, rfl⟩))⟩
          · exact ⟨p4, hp4, hm.2.2.2 (by omega), Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩
    have hpppp_chk := b2_list_pppp
    rcases hwit49 c1 hc1 hp1' with ⟨h10, ha1, ha2, h1a5, h1a16, h1b5, h1b16, h1lt, r1, hr1, s1, hs1, h1adj⟩ | ⟨h11, h117, hb1, h1b14, h1b16, r1, hr1, h1adj⟩ <;>
    rcases hwit49 c2 hc2 hp2' with ⟨h20, hc2a, hc2b, h2a5, h2a16, h2b5, h2b16, h2lt, r2, hr2, s2, hs2, h2adj⟩ | ⟨h21, h217, hb2, h2b14, h2b16, r2, hr2, h2adj⟩
    · -- Both PP!
      by_cases hdisj : r1 ≠ r2 ∧ r1 ≠ s2 ∧ s1 ≠ r2 ∧ s1 ≠ s2
      · exact b2_disj_forb no4 no5 no8 no16 emb hinj hskel c1 c2 hc1_all hc2_all hne hnc1 hnc2
          r1 s1 r2 s2 (hC3_out _ h1a5 h1a16 r1 hr1) (hC3_out _ h2a5 h2a16 r2 hr2) hdisj.1
          (fun _ => ⟨hC3_out _ h1b5 h1b16 s1 hs1, (hC3_ne _ _ ⟨h1a5, h1a16⟩ ⟨h1b5, h1b16⟩ (by omega) r1 hr1 s1 hs1).symm, hdisj.2.2.1⟩)
          (fun _ => ⟨hC3_out _ h2b5 h2b16 s2 hs2, hdisj.2.1.symm, (hC3_ne _ _ ⟨h2a5, h2a16⟩ ⟨h2b5, h2b16⟩ (by omega) r2 hr2 s2 hs2).symm, fun _ => hdisj.2.2.2.symm⟩)
          (by simp only [h10, beq_self_eq_true, ↓reduceIte]; exact ⟨ha1, ha2, (mem_filter.mp hr1).2.1, h1adj, (mem_filter.mp hs1).2.1⟩)
          (by simp only [h20, beq_self_eq_true, ↓reduceIte]; exact ⟨hc2a, hc2b, (mem_filter.mp hr2).2.1, h2adj, (mem_filter.mp hs2).2.1⟩)
      · -- Shared vertex between two PP edges! Reduce to b2_sh_pppp!
        have hshared_pp : ∀ (y0 y1 y2 : ℕ) (hy0 : 5 ≤ y0 ∧ y0 ≤ 16) (hy1 : 5 ≤ y1 ∧ y1 ≤ 16) (hy2 : 5 ≤ y2 ∧ y2 ≤ 16)
            (r0 t1 t2 : V), y1 ≠ y2 →
            (0, min y0 y1, max y0 y1) ∈ c49 → (0, min y0 y2, max y0 y2) ∈ c49 →
            r0 ∈ C3 M x (emb ⟨y0, by omega⟩) → t1 ∈ C3 M x (emb ⟨y1, by omega⟩) → t2 ∈ C3 M x (emb ⟨y2, by omega⟩) →
            M.Adj r0 t1 → M.Adj r0 t2 → False := by
          intro y0 y1 y2 hy0 hy1 hy2 r0 t1 t2 hy12 hm1 hm2 hr0 ht1 ht2 ha1' ha2'
          have ht12 : t1 ≠ t2 := hC3_ne y1 y2 hy1 hy2 hy12 t1 ht1 t2 ht2
          obtain ⟨q1, hq1L1, hq1B2, hq1_br⟩ := hbr_of y1 hy1.1 hy1.2
          obtain ⟨q2, hq2L1, hq2B2, hq2_br⟩ := hbr_of y2 hy2.1 hy2.2
          have hqeq : q1 = q2 := L3_single_target_branch tri no4 no8
            (mem_filter.mp hr0).1 (mem_filter.mp ht1).1 (mem_filter.mp ht2).1 ht12
            hq1L1 hq2L1 hq1B2 hq2B2 ha1' ha2' (mem_filter.mp ht1).2.1 (mem_filter.mp ht2).2.1
          have hsame : (y1 ≤ 7 ∧ y2 ≤ 7) ∨ (8 ≤ y1 ∧ y1 ≤ 10 ∧ 8 ≤ y2 ∧ y2 ≤ 10) ∨
              (11 ≤ y1 ∧ y1 ≤ 13 ∧ 11 ≤ y2 ∧ y2 ≤ 13) ∨ (14 ≤ y1 ∧ y1 ≤ 16 ∧ 14 ≤ y2 ∧ y2 ≤ 16) := by
            subst hqeq
            rcases hq1_br with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ <;>
            rcases hq2_br with ⟨c, h⟩ | ⟨c, d, h⟩ | ⟨c, d, h⟩ | ⟨c, h⟩
            · exact Or.inl ⟨a, c⟩
            · exact (h12 h).elim
            · exact (h13 h).elim
            · exact (h14 h).elim
            · exact (h12 h.symm).elim
            · exact Or.inr (Or.inl ⟨a, b, c, d⟩)
            · exact (h23 h).elim
            · exact (h24 h).elim
            · exact (h13 h.symm).elim
            · exact (h23 h.symm).elim
            · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, d⟩))
            · exact (h34 h).elim
            · exact (h14 h.symm).elim
            · exact (h24 h.symm).elim
            · exact (h34 h.symm).elim
            · exact Or.inr (Or.inr (Or.inr ⟨a, hy1.2, c, hy2.2⟩))
          have hr0t1 : r0 ≠ t1 := M.ne_of_adj ha1'
          have hr0t2 : r0 ≠ t2 := M.ne_of_adj ha2'
          by_cases hlt : y1 < y2
          · have hsame1 : (y1 ≤ 7 ∧ y2 ≤ 7) ∨ (8 ≤ y1 ∧ y2 ≤ 10) ∨ (11 ≤ y1 ∧ y2 ≤ 13) ∨ (14 ≤ y1 ∧ y2 ≤ 16) := by
              rcases hsame with h | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨a, d⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨a, d⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨a, d⟩))
            exact b2_sh_pppp no4 no5 no8 no16 emb hinj hskel y0 y1 y2 (hpppp_chk y0 y1 y2 hm1 hm2 hlt hsame1)
              r0 t1 t2 (hC3_out y0 hy0.1 hy0.2 r0 hr0) (hC3_out y1 hy1.1 hy1.2 t1 ht1) (hC3_out y2 hy2.1 hy2.2 t2 ht2)
              hr0t1 hr0t2 ht12 (by omega) (by omega) (by omega)
              (mem_filter.mp hr0).2.1 ha1' (mem_filter.mp ht1).2.1 ha2' (mem_filter.mp ht2).2.1
          · have hsame' : (y2 ≤ 7 ∧ y1 ≤ 7) ∨ (8 ≤ y2 ∧ y1 ≤ 10) ∨ (11 ≤ y2 ∧ y1 ≤ 13) ∨ (14 ≤ y2 ∧ y1 ≤ 16) := by
              rcases hsame with ⟨a, b⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
              · exact Or.inl ⟨b, a⟩
              · exact Or.inr (Or.inl ⟨c, b⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨c, b⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨c, b⟩))
            exact b2_sh_pppp no4 no5 no8 no16 emb hinj hskel y0 y2 y1 (hpppp_chk y0 y2 y1 hm2 hm1 (by omega) hsame')
              r0 t2 t1 (hC3_out y0 hy0.1 hy0.2 r0 hr0) (hC3_out y2 hy2.1 hy2.2 t2 ht2) (hC3_out y1 hy1.1 hy1.2 t1 ht1)
              hr0t2 hr0t1 ht12.symm (by omega) (by omega) (by omega)
              (mem_filter.mp hr0).2.1 ha2' (mem_filter.mp ht2).2.1 ha1' (mem_filter.mp ht1).2.1
        have hc1_eq : (0, min c1.2.1 c1.2.2, max c1.2.1 c1.2.2) = c1 := by
          rcases c1 with ⟨a0, a1, a2⟩; dsimp only at h10 h1lt ⊢; rw [h10, min_eq_left (by omega), max_eq_right (by omega)]
        have hc2_eq : (0, min c2.2.1 c2.2.2, max c2.2.1 c2.2.2) = c2 := by
          rcases c2 with ⟨a0, a1, a2⟩; dsimp only at h20 h2lt ⊢; rw [h20, min_eq_left (by omega), max_eq_right (by omega)]
        have hnot_or : r1 = r2 ∨ r1 = s2 ∨ s1 = r2 ∨ s1 = s2 := by
          by_contra h; exact hdisj ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr (Or.inl h2)),
            fun h3 => h (Or.inr (Or.inr (Or.inl h3))), fun h4 => h (Or.inr (Or.inr (Or.inr h4)))⟩
        have hc1_m : (0, min c1.2.1 c1.2.2, max c1.2.1 c1.2.2) ∈ c49 := by rw [hc1_eq]; exact hc1
        have hc2_m : (0, min c2.2.1 c2.2.2, max c2.2.1 c2.2.2) ∈ c49 := by rw [hc2_eq]; exact hc2
        rcases hnot_or with heq | heq | heq | heq
        · have hy : c1.2.1 = c2.2.1 := by by_contra h; exact hC3_ne _ _ ⟨h1a5, h1a16⟩ ⟨h2a5, h2a16⟩ h r1 hr1 r2 hr2 heq
          have hne2 : c1.2.2 ≠ c2.2.2 := fun h => hne (by rcases c1 with ⟨a0, a1, a2⟩; rcases c2 with ⟨b0, b1, b2⟩; dsimp only at h10 h20 hy h; subst h10; subst h20; subst hy; subst h; rfl)
          exact hshared_pp c1.2.1 c1.2.2 c2.2.2 ⟨h1a5, h1a16⟩ ⟨h1b5, h1b16⟩ ⟨h2b5, h2b16⟩ r1 s1 s2 hne2
            hc1_m (by rw [hy]; exact hc2_m) hr1 hs1 hs2 h1adj (heq ▸ h2adj)
        · have hy : c1.2.1 = c2.2.2 := by by_contra h; exact hC3_ne _ _ ⟨h1a5, h1a16⟩ ⟨h2b5, h2b16⟩ h r1 hr1 s2 hs2 heq
          have hne2 : c1.2.2 ≠ c2.2.1 := by omega
          exact hshared_pp c1.2.1 c1.2.2 c2.2.1 ⟨h1a5, h1a16⟩ ⟨h1b5, h1b16⟩ ⟨h2a5, h2a16⟩ r1 s1 r2 hne2
            hc1_m (by rw [hy, min_comm, max_comm]; exact hc2_m) hr1 hs1 hr2 h1adj (heq ▸ h2adj.symm)
        · have hy : c1.2.2 = c2.2.1 := by by_contra h; exact hC3_ne _ _ ⟨h1b5, h1b16⟩ ⟨h2a5, h2a16⟩ h s1 hs1 r2 hr2 heq
          have hne2 : c1.2.1 ≠ c2.2.2 := by omega
          exact hshared_pp c1.2.2 c1.2.1 c2.2.2 ⟨h1b5, h1b16⟩ ⟨h1a5, h1a16⟩ ⟨h2b5, h2b16⟩ s1 r1 s2 hne2
            (by rw [min_comm, max_comm]; exact hc1_m) (by rw [hy]; exact hc2_m) hs1 hr1 hs2 h1adj.symm (heq ▸ h2adj)
        · have hy : c1.2.2 = c2.2.2 := by by_contra h; exact hC3_ne _ _ ⟨h1b5, h1b16⟩ ⟨h2b5, h2b16⟩ h s1 hs1 s2 hs2 heq
          have hne2 : c1.2.1 ≠ c2.2.1 := fun h => hne (by rcases c1 with ⟨a0, a1, a2⟩; rcases c2 with ⟨b0, b1, b2⟩; dsimp only at h10 h20 hy h; subst h10; subst h20; subst hy; subst h; rfl)
          exact hshared_pp c1.2.2 c1.2.1 c2.2.1 ⟨h1b5, h1b16⟩ ⟨h1a5, h1a16⟩ ⟨h2a5, h2a16⟩ s1 r1 r2 hne2
            (by rw [min_comm, max_comm]; exact hc1_m) (by rw [hy, min_comm, max_comm]; exact hc2_m) hs1 hr1 hr2 h1adj.symm (heq ▸ h2adj.symm)
    · -- c1 PP, c2 wP
      have hc1_m : (0, min c1.2.1 c1.2.2, max c1.2.1 c1.2.2) ∈ c49 := by
        rcases c1 with ⟨a0, a1, a2⟩; dsimp only at h10 h1lt hc1 ⊢; rw [min_eq_left (by omega), max_eq_right (by omega)]; rwa [← h10]
      by_cases hr12 : r1 = r2
      · have hy : c1.2.1 = c2.2.2 := by by_contra h; exact hC3_ne _ _ ⟨h1a5, h1a16⟩ ⟨by omega, h2b16⟩ h r1 hr1 r2 hr2 hr12
        exact b2_sh_sppp no4 no5 no8 no16 emb hinj hskel c1.2.1 17 c1.2.2
          (hsppp_chk c1.2.1 c1.2.2 hc1_m (by omega) (by omega))
          r1 s1 (hC3_out _ h1a5 h1a16 r1 hr1) (hC3_out _ h1b5 h1b16 s1 hs1) (M.ne_of_adj h1adj)
          ha1 (by omega) ha2 (mem_filter.mp hr1).2.1 (by rw [he17]; exact hr12 ▸ h2adj) h1adj (mem_filter.mp hs1).2.1
      · by_cases hs12 : s1 = r2
        · have hy : c1.2.2 = c2.2.2 := by by_contra h; exact hC3_ne _ _ ⟨h1b5, h1b16⟩ ⟨by omega, h2b16⟩ h s1 hs1 r2 hr2 hs12
          exact b2_sh_sppp no4 no5 no8 no16 emb hinj hskel c1.2.2 17 c1.2.1
            (hsppp_chk c1.2.2 c1.2.1 (by rw [min_comm, max_comm]; exact hc1_m) (by omega) (by omega))
            s1 r1 (hC3_out _ h1b5 h1b16 s1 hs1) (hC3_out _ h1a5 h1a16 r1 hr1) (M.ne_of_adj h1adj.symm)
            ha2 (by omega) ha1 (mem_filter.mp hs1).2.1 (by rw [he17]; exact hs12 ▸ h2adj) h1adj.symm (mem_filter.mp hr1).2.1
        · exact b2_disj_forb no4 no5 no8 no16 emb hinj hskel c1 c2 hc1_all hc2_all hne hnc1 hnc2
            r1 s1 r2 r2 (hC3_out _ h1a5 h1a16 r1 hr1) (hC3_out _ (by omega) h2b16 r2 hr2) hr12
            (fun _ => ⟨hC3_out _ h1b5 h1b16 s1 hs1, (hC3_ne _ _ ⟨h1a5, h1a16⟩ ⟨h1b5, h1b16⟩ (by omega) r1 hr1 s1 hs1).symm, hs12⟩)
            (fun h => by omega)
            (by simp only [h10, beq_self_eq_true, ↓reduceIte]; exact ⟨ha1, ha2, (mem_filter.mp hr1).2.1, h1adj, (mem_filter.mp hs1).2.1⟩)
            (by simp only [h21, show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, hb2, by rw [show (⟨c2.2.1, by omega⟩ : Fin 23) = ⟨17, by omega⟩ from Fin.ext h217, he17]; exact h2adj, (mem_filter.mp hr2).2.1⟩)
    · -- c1 wP, c2 PP
      have hc2_m : (0, min c2.2.1 c2.2.2, max c2.2.1 c2.2.2) ∈ c49 := by
        rcases c2 with ⟨a0, a1, a2⟩; dsimp only at h20 h2lt hc2 ⊢; rw [min_eq_left (by omega), max_eq_right (by omega)]; rwa [← h20]
      by_cases hr12 : r1 = r2
      · have hy : c2.2.1 = c1.2.2 := by by_contra h; exact hC3_ne _ _ ⟨h2a5, h2a16⟩ ⟨by omega, h1b16⟩ h r2 hr2 r1 hr1 hr12.symm
        exact b2_sh_sppp no4 no5 no8 no16 emb hinj hskel c2.2.1 17 c2.2.2
          (hsppp_chk c2.2.1 c2.2.2 hc2_m (by omega) (by omega))
          r2 s2 (hC3_out _ h2a5 h2a16 r2 hr2) (hC3_out _ h2b5 h2b16 s2 hs2) (M.ne_of_adj h2adj)
          hc2a (by omega) hc2b (mem_filter.mp hr2).2.1 (by rw [he17]; exact hr12 ▸ h1adj) h2adj (mem_filter.mp hs2).2.1
      · by_cases hs12 : r1 = s2
        · have hy : c2.2.2 = c1.2.2 := by by_contra h; exact hC3_ne _ _ ⟨h2b5, h2b16⟩ ⟨by omega, h1b16⟩ h s2 hs2 r1 hr1 hs12.symm
          exact b2_sh_sppp no4 no5 no8 no16 emb hinj hskel c2.2.2 17 c2.2.1
            (hsppp_chk c2.2.2 c2.2.1 (by rw [min_comm, max_comm]; exact hc2_m) (by omega) (by omega))
            s2 r2 (hC3_out _ h2b5 h2b16 s2 hs2) (hC3_out _ h2a5 h2a16 r2 hr2) (M.ne_of_adj h2adj.symm)
            hc2b (by omega) hc2a (mem_filter.mp hs2).2.1 (by rw [he17]; exact hs12 ▸ h1adj) h2adj.symm (mem_filter.mp hr2).2.1
        · exact b2_disj_forb no4 no5 no8 no16 emb hinj hskel c1 c2 hc1_all hc2_all hne hnc1 hnc2
            r1 r1 r2 s2 (hC3_out _ (by omega) h1b16 r1 hr1) (hC3_out _ h2a5 h2a16 r2 hr2) hr12
            (fun h => by omega)
            (fun _ => ⟨hC3_out _ h2b5 h2b16 s2 hs2, (fun h => hs12 h.symm), (hC3_ne _ _ ⟨h2a5, h2a16⟩ ⟨h2b5, h2b16⟩ (by omega) r2 hr2 s2 hs2).symm, fun h => by omega⟩)
            (by simp only [h11, show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, hb1, by rw [show (⟨c1.2.1, by omega⟩ : Fin 23) = ⟨17, by omega⟩ from Fin.ext h117, he17]; exact h1adj, (mem_filter.mp hr1).2.1⟩)
            (by simp only [h20, beq_self_eq_true, ↓reduceIte]; exact ⟨hc2a, hc2b, (mem_filter.mp hr2).2.1, h2adj, (mem_filter.mp hs2).2.1⟩)
    · -- Both wP: contradicts e3_w ≤ 1!
      have hne_b : c1.2.2 ≠ c2.2.2 := fun h => hne (by rcases c1 with ⟨a0, a1, a2⟩; rcases c2 with ⟨b0, b1, b2⟩; dsimp only at h11 h21 h117 h217 h; subst h11; subst h21; subst h117; subst h217; subst h; rfl)
      have h1pos : 0 < wpair c1.2.2 := by simpa [candVal, h11] using hp1'
      have h2pos : 0 < wpair c2.2.2 := by simpa [candVal, h21] using hp2'
      have hsum1 : wpair 14 + wpair 15 + wpair 16 ≤ 1 := by omega
      interval_cases c1.2.2 <;> interval_cases c2.2.2 <;> omega
  -- PART 1: E_PP + e3_w ≤ 3 via b2_clique_bound!
  have hpart1 : E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
      E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 ≤ 3 := by
    rw [hsum_c49]
    let act := c49.filter (fun c => decide (0 < candVal c))
    let cap (c : ℕ × ℕ × ℕ) : ℕ :=
      if c.1 == 1 then 1 else if c.2.1 == 14 || c.2.1 == 15 || c.2.2 == 14 || c.2.2 == 15 then 1 else 2
    have hnd49 : c49.Nodup := by decide
    have hact_nd : act.Nodup := List.Nodup.filter _ hnd49
    have hact_sub : ∀ c ∈ act, c ∈ c49 := fun c hc => (List.mem_filter.mp hc).1
    have hact_pos : ∀ c ∈ act, 0 < candVal c := fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2
    have hact_compat : ∀ c1 ∈ act, ∀ c2 ∈ act, c1 ≠ c2 →
        cp16.contains (c1, c2) = true ∨ cp16.contains (c2, c1) = true :=
      fun c1 hc1 c2 hc2 hne => hcompat49 c1 (hact_sub c1 hc1) c2 (hact_sub c2 hc2) hne (hact_pos c1 hc1) (hact_pos c2 hc2)
    have hact_w1 : ∀ c1 ∈ act, ∀ c2 ∈ act, c1.1 = 1 → c2.1 = 1 → c1 = c2 := by
      intro c1 hc1 c2 hc2 h1 h2
      by_contra hne
      rcases hwit49 c1 (hact_sub c1 hc1) (hact_pos c1 hc1) with ⟨h0, _⟩ | ⟨_, h117, _, h1a, h1b, _⟩
      · omega
      · rcases hwit49 c2 (hact_sub c2 hc2) (hact_pos c2 hc2) with ⟨h0, _⟩ | ⟨_, h217, _, h2a, h2b, _⟩
        · omega
        · have hne_b : c1.2.2 ≠ c2.2.2 := fun h => hne (by rcases c1 with ⟨a0, a1, a2⟩; rcases c2 with ⟨b0, b1, b2⟩; dsimp only at h1 h2 h117 h217 h; subst h1; subst h2; subst h117; subst h217; subst h; rfl)
          have h1pos : 0 < wpair c1.2.2 := by simpa [candVal, h1] using hact_pos c1 hc1
          have h2pos : 0 < wpair c2.2.2 := by simpa [candVal, h2] using hact_pos c2 hc2
          have hsum1 : wpair 14 + wpair 15 + wpair 16 ≤ 1 := by omega
          interval_cases c1.2.2 <;> interval_cases c2.2.2 <;> omega
    have hval_le_cap : ∀ c ∈ c49, candVal c ≤ cap c := by
      intro c hc
      by_cases hpos : 0 < candVal c
      · rcases hwit49 c hc hpos with ⟨h0, h1, h2, h1a, h1b, h2a, h2b, hlt, _⟩ | ⟨h1, _, _, h2a, h2b, _⟩
        · simp only [candVal, h0, beq_self_eq_true, ↓reduceIte, epair, h1, h2, and_self, cap,
            show (0 == 1) = false by rfl, Bool.false_eq_true]
          have hle := b2_E_pair_le_min no4 (hmem_L2 c.2.1 h1a h1b) (hmem_L2 c.2.2 h2a h2b)
          have hc1' := hcap_y c.2.1 h1a h1b
          have hc2' := hcap_y c.2.2 h2a h2b
          have hbound14 : ∀ y : ℕ, (hy : y = 14 ∨ y = 15) →
              #(C3 M x (emb ⟨y, by rcases hy with rfl | rfl <;> omega⟩)) ≤ 1 := by
            intro y hy
            have hy5 : 5 ≤ y := by omega
            have hy16 : y ≤ 16 := by omega
            have := hcap_y y hy5 hy16
            rwa [if_pos hy] at this
          have hbound2 : ∀ y : ℕ, (hy5 : 5 ≤ y) → (hy16 : y ≤ 16) → y ≠ 14 → y ≠ 15 → y ≠ 13 →
              #(C3 M x (emb ⟨y, by omega⟩)) ≤ 2 := by
            intro y hy5 hy16 e1 e2 e3
            have := hcap_y y hy5 hy16
            rw [if_neg (not_or.mpr ⟨e1, e2⟩), if_neg e3] at this
            exact this
          by_cases h1415 : ((c.2.1 = 14 ∨ c.2.1 = 15) ∨ c.2.2 = 14) ∨ c.2.2 = 15
          · rw [if_pos (by simp only [Bool.or_eq_true, beq_iff_eq]; exact (show ((c.2.1 = 14 ∨ c.2.1 = 15) ∨ c.2.2 = 14) ∨ c.2.2 = 15 from h1415))]
            rcases h1415 with ((h | h) | h) | h
            · have := hbound14 c.2.1 (Or.inl h); rw [dif_pos trivial]; omega
            · have := hbound14 c.2.1 (Or.inr h); rw [dif_pos trivial]; omega
            · have := hbound14 c.2.2 (Or.inl h); rw [dif_pos trivial]; omega
            · have := hbound14 c.2.2 (Or.inr h); rw [dif_pos trivial]; omega
          · rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq]; exact h1415)]
            rw [not_or, not_or, not_or] at h1415
            obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h1415
            by_cases f1 : c.2.1 = 13 <;> by_cases f2 : c.2.2 = 13
            · rw [dif_pos trivial]; omega
            · have := hbound2 c.2.2 h2a h2b e3 e4 f2; rw [dif_pos trivial]; omega
            · have := hbound2 c.2.1 h1a h1b e1 e2 f1; rw [dif_pos trivial]; omega
            · have := hbound2 c.2.1 h1a h1b e1 e2 f1
              have := hbound2 c.2.2 h2a h2b e3 e4 f2
              rw [dif_pos trivial]; omega
        · simp only [candVal, h1, show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte, cap, beq_self_eq_true]
          have hsum1 : wpair 14 + wpair 15 + wpair 16 ≤ 1 := by omega
          interval_cases c.2.2 <;> omega
      · omega
    have hsum_le_act : (c49.map candVal).sum ≤ (act.map cap).sum := by
      have hgen : ∀ l : List (ℕ × ℕ × ℕ), (∀ c ∈ l, candVal c ≤ cap c) →
          (l.map candVal).sum ≤ ((l.filter (fun c => decide (0 < candVal c))).map cap).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          have htl := ih (fun c hc => hl c (List.mem_cons_of_mem a hc))
          by_cases hp : 0 < candVal a
          · simp only [List.filter_cons, decide_eq_true hp, ↓reduceIte, List.map_cons, List.sum_cons]
            have ha := hl a (List.mem_cons_self ..); omega
          · simp only [List.filter_cons, decide_eq_false hp, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
            omega
      exact hgen c49 hval_le_cap
    exact le_trans hsum_le_act (b2_clique_bound act hact_nd hact_sub hact_compat hact_w1)
  -- PART 2: If some u ∈ {emb 18..22} has an L3-neighbor, then E_PP + e3_w + ∑_{18..22} ≤ 1!
  have hpart2 : (∃ i ∈ ([18, 19, 20, 21, 22] : List ℕ), ∃ hi : i < 23,
        0 < (M.neighborFinset (emb ⟨i, hi⟩) ∩ L3 M x).card) →
      E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
      E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 +
      ∑ u ∈ ({emb ⟨18, by omega⟩, emb ⟨19, by omega⟩, emb ⟨20, by omega⟩, emb ⟨21, by omega⟩, emb ⟨22, by omega⟩} : Finset V),
        (M.neighborFinset u ∩ L3 M x).card ≤ 1 := by
    rintro ⟨i0, hi0_mem, hi0_lt, hpos0⟩
    have hi0_range : 18 ≤ i0 ∧ i0 ≤ 22 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi0_mem; omega
    -- Helper: any L3-neighbor r of emb ui (ui ∈ 18..22) gives a valid uP candidate (1, ui, y) ∈ allC
    have hu_nb_cand : ∀ ui : ℕ, (hui18 : 18 ≤ ui) → (hui22 : ui ≤ 22) →
        ∀ r ∈ M.neighborFinset (emb ⟨ui, by omega⟩) ∩ L3 M x,
        ∃ y : ℕ, ∃ hy5 : 5 ≤ y, ∃ hy16 : y ≤ 16,
          r ∈ C3 M x (emb ⟨y, by omega⟩) ∧ (1, ui, y) ∈ allC := by
      intro ui hui18 hui22 r hr
      have hradj : M.Adj (emb ⟨ui, by omega⟩) r := (M.mem_neighborFinset _ _).mp (mem_inter.mp hr).1
      have hr3 : r ∈ L3 M x := (mem_inter.mp hr).2
      have hru_ne_w : r ≠ w := fun h => by subst h; exact hw_not_u _ (hu_L3_d2 ui hui18 hui22).1 hradj.symm
      have hr_not_E : r ∉ E_coll M x w := fun h => hu_not_u _ (hu_L3_d2 ui hui18 hui22).1 r h hradj
      have hd1 : d2 M x r = 1 := by
        have hpos := d2_pos hr3
        by_contra hne
        exact hr_not_E (mem_filter.mpr ⟨mem_erase.mpr ⟨hru_ne_w, hr3⟩, by omega⟩)
      obtain ⟨⟨v, hvL2, hvr⟩, _, _⟩ := mem_L3_iff.mp hr3
      obtain ⟨p, hpL1, hvp⟩ := mem_biUnion.mp hvL2
      rw [hL1, mem_insert, mem_insert, mem_insert, mem_singleton] at hpL1
      have hv_y : ∃ y : ℕ, ∃ hy5 : 5 ≤ y, ∃ hy16 : y ≤ 16, v = emb ⟨y, by omega⟩ := by
        rcases hpL1 with rfl | rfl | rfl | rfl
        · rw [hB2_1, mem_insert, mem_insert, mem_singleton] at hvp
          rcases hvp with rfl | rfl | rfl
          · exact ⟨5, by omega, by omega, rfl⟩
          · exact ⟨6, by omega, by omega, rfl⟩
          · exact ⟨7, by omega, by omega, rfl⟩
        · rw [hB2_2, mem_insert, mem_insert, mem_singleton] at hvp
          rcases hvp with rfl | rfl | rfl
          · exact ⟨8, by omega, by omega, rfl⟩
          · exact ⟨9, by omega, by omega, rfl⟩
          · exact ⟨10, by omega, by omega, rfl⟩
        · rw [hB2_3, mem_insert, mem_insert, mem_singleton] at hvp
          rcases hvp with rfl | rfl | rfl
          · exact ⟨11, by omega, by omega, rfl⟩
          · exact ⟨12, by omega, by omega, rfl⟩
          · exact ⟨13, by omega, by omega, rfl⟩
        · rw [hB2_4, mem_insert, mem_insert, mem_singleton] at hvp
          rcases hvp with rfl | rfl | rfl
          · exact ⟨14, by omega, by omega, rfl⟩
          · exact ⟨15, by omega, by omega, rfl⟩
          · exact ⟨16, by omega, by omega, rfl⟩
      obtain ⟨y, hy5, hy16, rfl⟩ := hv_y
      have hrC3 : r ∈ C3 M x (emb ⟨y, by omega⟩) := mem_filter.mpr ⟨hr3, hvr, hd1⟩
      have hnot_own : (1, ui, y) ∈ allC := by
        have hnot_p4 : ¬ (14 ≤ y) := fun h14 => by
          have hrB3 : r ∈ B3 M x p4 := mem_biUnion.mpr ⟨emb ⟨y, by omega⟩, (hmem_B2 y hy5 hy16).2.2.2 h14, hrC3⟩
          interval_cases ui
          · exact (hu_not_own p1 (by simp) _ hu18).2 r hrB3 hradj
          · exact (hu_not_own p1 (by simp) _ hu19).2 r hrB3 hradj
          · exact (hu_not_own p2 (by simp) _ hu20).2 r hrB3 hradj
          · exact (hu_not_own p2 (by simp) _ hu21).2 r hrB3 hradj
          · exact (hu_not_own p3 (by simp) _ hu22).2 r hrB3 hradj
        have hnot_self : ¬ ((ui ≤ 19 ∧ y ≤ 7) ∨ ((ui = 20 ∨ ui = 21) ∧ 8 ≤ y ∧ y ≤ 10) ∨ (ui = 22 ∧ 11 ≤ y ∧ y ≤ 13)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, h2⟩)
          · have hrB3 : r ∈ B3 M x p1 := mem_biUnion.mpr ⟨emb ⟨y, by omega⟩, (hmem_B2 y hy5 hy16).1 h2, hrC3⟩
            interval_cases ui
            · exact (hu_not_own p1 (by simp) _ hu18).1 r hrB3 hradj
            · exact (hu_not_own p1 (by simp) _ hu19).1 r hrB3 hradj
          · have hrB3 : r ∈ B3 M x p2 := mem_biUnion.mpr ⟨emb ⟨y, by omega⟩, (hmem_B2 y hy5 hy16).2.1 h2, hrC3⟩
            rcases h1 with rfl | rfl
            · exact (hu_not_own p2 (by simp) _ hu20).1 r hrB3 hradj
            · exact (hu_not_own p2 (by simp) _ hu21).1 r hrB3 hradj
          · have hrB3 : r ∈ B3 M x p3 := mem_biUnion.mpr ⟨emb ⟨y, by omega⟩, (hmem_B2 y hy5 hy16).2.2.1 h2, hrC3⟩
            exact (hu_not_own p3 (by simp) _ hu22).1 r hrB3 hradj
        interval_cases ui <;> interval_cases y <;> first | omega | decide
      exact ⟨y, hy5, hy16, hrC3, hnot_own⟩
    -- Decidable checks on uP candidates
    have huP_no_cp16 := b2_list_uP_no_cp16
    have huP_y_le13 : ∀ ui y : ℕ, (1, ui, y) ∈ allC → 18 ≤ ui → y ≤ 13 := by
      have h : allC.all (fun a => !(Nat.ble 18 a.2.1) || Nat.ble a.2.2 13) = true := rfl
      intro ui y hma hui
      have h1 := List.all_eq_true.mp h (1, ui, y) hma
      have h18 : Nat.ble 18 ui = true := Nat.ble_eq.mpr hui
      simp only [h18, Bool.not_true, Bool.false_or, Nat.ble_eq] at h1; exact h1
    have huP_sppp := b2_list_uP_sppp
    have huP_spsp := b2_list_uP_spsp
    -- Pick witness r0 for i0
    obtain ⟨r0, hr0_mem⟩ := Finset.card_pos.mp hpos0
    obtain ⟨y0, hy0_5, hy0_16, hr0_C3, hc0_all⟩ := hu_nb_cand i0 hi0_range.1 hi0_range.2 r0 hr0_mem
    have hr0_adj : M.Adj (emb ⟨i0, hi0_lt⟩) r0 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hr0_mem).1
    have hc0_y13 : y0 ≤ 13 := huP_y_le13 i0 y0 hc0_all hi0_range.1
    -- (a) Every c ∈ c49 has candVal c = 0, so E_PP + e3_w = 0
    have hC3_ne : ∀ y1 y2 : ℕ, (hy1 : 5 ≤ y1 ∧ y1 ≤ 16) → (hy2 : 5 ≤ y2 ∧ y2 ≤ 16) → y1 ≠ y2 →
      ∀ r1 ∈ C3 M x (emb ⟨y1, by omega⟩), ∀ r2 ∈ C3 M x (emb ⟨y2, by omega⟩), r1 ≠ r2 := by
      intro y1 y2 hy1 hy2 hyne r1 hr1 r2 hr2 heq; subst heq
      exact Finset.disjoint_left.mp (C3_pairwiseDisjoint x (hmem_L2 y1 hy1.1 hy1.2) (hmem_L2 y2 hy2.1 hy2.2) (fun h => hyne (Fin.mk.inj (hinj h)))) hr1 hr2
    have hc49_zero : ∀ c ∈ c49, candVal c = 0 := by
      intro c hc
      by_contra hnz
      have hpos : 0 < candVal c := by omega
      have hc_all : c ∈ allC := by
        have h : c49.all (fun c => allC.contains c) = true := by decide
        have hm := List.all_eq_true.mp h c hc; rwa [List.contains_eq_mem, decide_eq_true_eq] at hm
      have hC3_ne : ∀ y1 y2 : ℕ, (hy1 : 5 ≤ y1 ∧ y1 ≤ 16) → (hy2 : 5 ≤ y2 ∧ y2 ≤ 16) → y1 ≠ y2 →
          ∀ r1 ∈ C3 M x (emb ⟨y1, by omega⟩), ∀ r2 ∈ C3 M x (emb ⟨y2, by omega⟩), r1 ≠ r2 := by
        intro y1 y2 hy1 hy2 hyne r1 hr1 r2 hr2 heq; subst heq
        exact Finset.disjoint_left.mp (C3_pairwiseDisjoint x (hmem_L2 y1 hy1.1 hy1.2) (hmem_L2 y2 hy2.1 hy2.2) (fun h => hyne (Fin.mk.inj (hinj h)))) hr1 hr2
      have hne_c : (1, i0, y0) ≠ c := by
        intro heq; subst heq
        have h17 : ∀ x ∈ c49, x.2.1 ≤ 17 := by decide
        have hle := h17 _ hc; dsimp only at hle; omega
      have ⟨hnc1, hnc2⟩ := huP_no_cp16 i0 y0 hc0_all hi0_range.1 c hc_all
      rcases hwit49 c hc hpos with ⟨h0, ha, hb, ha5, ha16, hb5, hb16, hlt, r2, hr2, s2, hs2, h2adj⟩ | ⟨h1, h17, hb, hb14, hb16, r2, hr2, h2adj⟩
      · have hceq : c = (0, c.2.1, c.2.2) := by rcases c; dsimp only at h0; subst h0; rfl
        by_cases hrr : r0 = r2
        · have hy : y0 = c.2.1 := by by_contra h; exact hC3_ne _ _ ⟨hy0_5, hy0_16⟩ ⟨ha5, ha16⟩ h r0 hr0_C3 r2 hr2 hrr
          exact b2_sh_sppp no4 no5 no8 no16 emb hinj hskel c.2.1 i0 c.2.2
            ((huP_sppp i0 y0 c.2.1 c.2.2 hc0_all hi0_range.1 (hceq ▸ hc)).1 hy)
            r2 s2 (hC3_out _ ha5 ha16 r2 hr2) (hC3_out _ hb5 hb16 s2 hs2) (M.ne_of_adj h2adj)
            ha hi0_lt hb (mem_filter.mp hr2).2.1 (hrr ▸ hr0_adj) h2adj (mem_filter.mp hs2).2.1
        · by_cases hrs : r0 = s2
          · have hy : y0 = c.2.2 := by by_contra h; exact hC3_ne _ _ ⟨hy0_5, hy0_16⟩ ⟨hb5, hb16⟩ h r0 hr0_C3 s2 hs2 hrs
            exact b2_sh_sppp no4 no5 no8 no16 emb hinj hskel c.2.2 i0 c.2.1
              ((huP_sppp i0 y0 c.2.1 c.2.2 hc0_all hi0_range.1 (hceq ▸ hc)).2 hy)
              s2 r2 (hC3_out _ hb5 hb16 s2 hs2) (hC3_out _ ha5 ha16 r2 hr2) (M.ne_of_adj h2adj.symm)
              hb hi0_lt ha (mem_filter.mp hs2).2.1 (hrs ▸ hr0_adj) h2adj.symm (mem_filter.mp hr2).2.1
          · exact b2_disj_forb no4 no5 no8 no16 emb hinj hskel (1, i0, y0) c hc0_all hc_all hne_c hnc1 hnc2
              r0 r0 r2 s2 (hC3_out _ hy0_5 hy0_16 r0 hr0_C3) (hC3_out _ ha5 ha16 r2 hr2) hrr
              (fun h => by omega)
              (fun _ => ⟨hC3_out _ hb5 hb16 s2 hs2, (fun h => hrs h.symm), (hC3_ne _ _ ⟨ha5, ha16⟩ ⟨hb5, hb16⟩ (by omega) r2 hr2 s2 hs2).symm, fun h => by omega⟩)
              (by simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨hi0_lt, by omega, hr0_adj, (mem_filter.mp hr0_C3).2.1⟩)
              (by simp only [h0, beq_self_eq_true, ↓reduceIte]; exact ⟨ha, hb, (mem_filter.mp hr2).2.1, h2adj, (mem_filter.mp hs2).2.1⟩)
      · have hrr : r0 ≠ r2 := hC3_ne y0 c.2.2 ⟨hy0_5, hy0_16⟩ ⟨by omega, hb16⟩ (by omega) r0 hr0_C3 r2 hr2
        exact b2_disj_forb no4 no5 no8 no16 emb hinj hskel (1, i0, y0) c hc0_all hc_all hne_c hnc1 hnc2
          r0 r0 r2 r2 (hC3_out _ hy0_5 hy0_16 r0 hr0_C3) (hC3_out _ (by omega) hb16 r2 hr2) hrr
          (fun h => by omega) (fun h => by omega)
          (by simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨hi0_lt, by omega, hr0_adj, (mem_filter.mp hr0_C3).2.1⟩)
          (by simp only [h1, show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, hb, by rw [show (⟨c.2.1, by omega⟩ : Fin 23) = ⟨17, by omega⟩ from Fin.ext h17, he17]; exact h2adj, (mem_filter.mp hr2).2.1⟩)
    have hEPP_zero : E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
        E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 = 0 := by
      rw [hsum_c49]
      have hmap : c49.map candVal = c49.map (fun _ => 0) := List.map_congr_left hc49_zero
      rw [hmap]; simp
    -- (b) Every uj ∈ 18..22 with uj ≠ i0 has 0 L3-neighbors
    have huj_zero : ∀ uj : ℕ, (h18 : 18 ≤ uj) → (h22 : uj ≤ 22) → uj ≠ i0 →
        (M.neighborFinset (emb ⟨uj, by omega⟩) ∩ L3 M x).card = 0 := by
      intro uj h18 h22 hne_u
      by_contra hnz
      obtain ⟨r2, hr2_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hnz)
      obtain ⟨y2, hy2_5, hy2_16, hr2_C3, hc2_all⟩ := hu_nb_cand uj h18 h22 r2 hr2_mem
      have hr2_adj : M.Adj (emb ⟨uj, by omega⟩) r2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hr2_mem).1
      by_cases hrr : r0 = r2
      · have hy : y0 = y2 := by by_contra h; exact hC3_ne _ _ ⟨hy0_5, hy0_16⟩ ⟨hy2_5, hy2_16⟩ h r0 hr0_C3 r2 hr2_C3 hrr
        subst hy
        by_cases hlt : i0 < uj
        · exact b2_sh_spsp no4 no5 no8 no16 emb hinj hskel y0 i0 uj
            (huP_spsp i0 uj y0 hc0_all hc2_all hi0_range.1 h18 hlt)
            r0 (hC3_out _ hy0_5 hy0_16 r0 hr0_C3) (by omega) hi0_lt (by omega)
            (mem_filter.mp hr0_C3).2.1 hr0_adj (hrr ▸ hr2_adj)
        · exact b2_sh_spsp no4 no5 no8 no16 emb hinj hskel y0 uj i0
            (huP_spsp uj i0 y0 hc2_all hc0_all h18 hi0_range.1 (by omega))
            r0 (hC3_out _ hy0_5 hy0_16 r0 hr0_C3) (by omega) (by omega) hi0_lt
            (mem_filter.mp hr0_C3).2.1 (hrr ▸ hr2_adj) hr0_adj
      · have ⟨hnc1, hnc2⟩ := huP_no_cp16 i0 y0 hc0_all hi0_range.1 (1, uj, y2) hc2_all
        exact b2_disj_forb no4 no5 no8 no16 emb hinj hskel (1, i0, y0) (1, uj, y2) hc0_all hc2_all
          (fun h => hne_u (by injection h with _ h'; injection h' with h''; exact h''.symm)) hnc1 hnc2
          r0 r0 r2 r2 (hC3_out _ hy0_5 hy0_16 r0 hr0_C3) (hC3_out _ hy2_5 hy2_16 r2 hr2_C3) hrr
          (fun h => by omega) (fun h => by omega)
          (by simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨hi0_lt, by omega, hr0_adj, (mem_filter.mp hr0_C3).2.1⟩)
          (by simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, by omega, hr2_adj, (mem_filter.mp hr2_C3).2.1⟩)
    -- (c) i0 itself has at most 1 L3-neighbor
    have hi0_le1 : (M.neighborFinset (emb ⟨i0, hi0_lt⟩) ∩ L3 M x).card ≤ 1 := by
      by_contra hgt
      have hgt1 : 1 < (M.neighborFinset (emb ⟨i0, hi0_lt⟩) ∩ L3 M x).card := by omega
      obtain ⟨r1, hr1_mem, r2, hr2_mem, hr12⟩ := Finset.one_lt_card.mp hgt1
      obtain ⟨y1, hy1_5, hy1_16, hr1_C3, hc1_all⟩ := hu_nb_cand i0 hi0_range.1 hi0_range.2 r1 hr1_mem
      obtain ⟨y2, hy2_5, hy2_16, hr2_C3, hc2_all⟩ := hu_nb_cand i0 hi0_range.1 hi0_range.2 r2 hr2_mem
      have hr1_adj : M.Adj (emb ⟨i0, hi0_lt⟩) r1 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hr1_mem).1
      have hr2_adj : M.Adj (emb ⟨i0, hi0_lt⟩) r2 := (M.mem_neighborFinset _ _).mp (mem_inter.mp hr2_mem).1
      by_cases hy : y1 = y2
      · subst hy
        have hne_y : emb ⟨i0, hi0_lt⟩ ≠ emb ⟨y1, by omega⟩ := fun h => by have := Fin.mk.inj (hinj h); omega
        exact L3_no_two_in_same_L2_parent no4 hr12 hne_y hr1_adj hr2_adj (mem_filter.mp hr1_C3).2.1 (mem_filter.mp hr2_C3).2.1
      · have ⟨hnc1, hnc2⟩ := huP_no_cp16 i0 y1 hc1_all hi0_range.1 (1, i0, y2) hc2_all
        exact b2_disj_forb no4 no5 no8 no16 emb hinj hskel (1, i0, y1) (1, i0, y2) hc1_all hc2_all
          (fun h => hy (Prod.mk.inj (Prod.mk.inj h).2).2) hnc1 hnc2
          r1 r1 r2 r2 (hC3_out _ hy1_5 hy1_16 r1 hr1_C3) (hC3_out _ hy2_5 hy2_16 r2 hr2_C3) hr12
          (fun h => by omega) (fun h => by omega)
          (by simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨hi0_lt, by omega, hr1_adj, (mem_filter.mp hr1_C3).2.1⟩)
          (by simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨hi0_lt, by omega, hr2_adj, (mem_filter.mp hr2_C3).2.1⟩)
    -- Sum over {emb 18, 19, 20, 21, 22} ≤ 1
    have hinj_ne : ∀ a b : ℕ, (ha : a < 23) → (hb : b < 23) → a ≠ b → emb ⟨a, ha⟩ ≠ emb ⟨b, hb⟩ :=
      fun a b ha hb hab h => hab (Fin.mk.inj (hinj h))
    have hsum5 : ∑ u ∈ ({emb ⟨18, by omega⟩, emb ⟨19, by omega⟩, emb ⟨20, by omega⟩, emb ⟨21, by omega⟩, emb ⟨22, by omega⟩} : Finset V),
        (M.neighborFinset u ∩ L3 M x).card =
        (M.neighborFinset (emb ⟨18, by omega⟩) ∩ L3 M x).card +
        (M.neighborFinset (emb ⟨19, by omega⟩) ∩ L3 M x).card +
        (M.neighborFinset (emb ⟨20, by omega⟩) ∩ L3 M x).card +
        (M.neighborFinset (emb ⟨21, by omega⟩) ∩ L3 M x).card +
        (M.neighborFinset (emb ⟨22, by omega⟩) ∩ L3 M x).card := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hinj_ne 18 19 (by omega) (by omega) (by omega), hinj_ne 18 20 (by omega) (by omega) (by omega),
        hinj_ne 18 21 (by omega) (by omega) (by omega), hinj_ne 18 22 (by omega) (by omega) (by omega),
        hinj_ne 19 20 (by omega) (by omega) (by omega), hinj_ne 19 21 (by omega) (by omega) (by omega),
        hinj_ne 19 22 (by omega) (by omega) (by omega), hinj_ne 20 21 (by omega) (by omega) (by omega),
        hinj_ne 20 22 (by omega) (by omega) (by omega), hinj_ne 21 22 (by omega) (by omega) (by omega),
        or_self, not_false_eq_true]
      omega
    rw [hEPP_zero, zero_add, hsum5]
    rcases hi0_range with ⟨h18, h22⟩
    interval_cases i0
    · have h19 := huj_zero 19 (by omega) (by omega) (by omega)
      have h20 := huj_zero 20 (by omega) (by omega) (by omega)
      have h21 := huj_zero 21 (by omega) (by omega) (by omega)
      have h22' := huj_zero 22 (by omega) (by omega) (by omega); omega
    · have h18' := huj_zero 18 (by omega) (by omega) (by omega)
      have h20 := huj_zero 20 (by omega) (by omega) (by omega)
      have h21 := huj_zero 21 (by omega) (by omega) (by omega)
      have h22' := huj_zero 22 (by omega) (by omega) (by omega); omega
    · have h18' := huj_zero 18 (by omega) (by omega) (by omega)
      have h19 := huj_zero 19 (by omega) (by omega) (by omega)
      have h21 := huj_zero 21 (by omega) (by omega) (by omega)
      have h22' := huj_zero 22 (by omega) (by omega) (by omega); omega
    · have h18' := huj_zero 18 (by omega) (by omega) (by omega)
      have h19 := huj_zero 19 (by omega) (by omega) (by omega)
      have h20 := huj_zero 20 (by omega) (by omega) (by omega)
      have h22' := huj_zero 22 (by omega) (by omega) (by omega); omega
    · have h18' := huj_zero 18 (by omega) (by omega) (by omega)
      have h19 := huj_zero 19 (by omega) (by omega) (by omega)
      have h20 := huj_zero 20 (by omega) (by omega) (by omega)
      have h21 := huj_zero 21 (by omega) (by omega) (by omega); omega
  exact ⟨hpart1, hpart2⟩

private def b2_skel_emb (x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22 : V) : Fin 23 → V := fun i =>
  match i.val with
  | 0 => x | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4
  | 5 => z1 | 6 => y6 | 7 => y7
  | 8 => z2 | 9 => y9 | 10 => y10
  | 11 => z3 | 12 => y12 | 13 => y13
  | 14 => b14 | 15 => b15 | 16 => b16
  | 17 => w | 18 => u18 | 19 => u19 | 20 => u20 | 21 => u21 | _ => u22


set_option maxHeartbeats 800000 in
private lemma b2_emb_inj
    (reg : M.IsRegularOfDegree 4) (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    {y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22 : V}
    (hy6 : y6 ∈ (B2 M x p1).erase z1) (hy7 : y7 ∈ (B2 M x p1).erase z1)
    (hy9 : y9 ∈ (B2 M x p2).erase z2) (hy10 : y10 ∈ (B2 M x p2).erase z2)
    (hy12 : y12 ∈ (B2 M x p3).erase z3)
    (hy67 : y6 ≠ y7) (hy910 : y9 ≠ y10)
    (hy13_B2 : y13 ∈ B2 M x p3) (hy13_nez3 : y13 ≠ z3) (hy13_ne12 : y13 ≠ y12)
    (hb14 : b14 ∈ B2 M x p4) (hb15 : b15 ∈ B2 M x p4) (hb16 : b16 ∈ B2 M x p4)
    (hb1415 : b14 ≠ b15) (hb1416 : b14 ≠ b16) (hb1516 : b15 ≠ b16)
    (hu18 : u18 ∈ E_br_coll M x w p1) (hu19 : u19 ∈ E_br_coll M x w p1)
    (hu20 : u20 ∈ E_br_coll M x w p2) (hu21 : u21 ∈ E_br_coll M x w p2)
    (hu22 : u22 ∈ E_br_coll M x w p3)
    (hB2_1 : B2 M x p1 = {z1, y6, y7}) (hB2_2 : B2 M x p2 = {z2, y9, y10})
    (hB2_3 : B2 M x p3 = {z3, y12, y13}) (hB2_4 : B2 M x p4 = {b14, b15, b16})
    (hu1819 : u18 ≠ u19) (hu2021 : u20 ≠ u21)
    : Function.Injective (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) := by
  have ⟨hstruct1, _, _, hdisj_p4, _, _⟩ :=
    theta3_extra_structure reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  have hlayer : ∀ (k : ℕ) (hk : k < 23),
      (k = 0 → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨k, hk⟩ = x) ∧
      (1 ≤ k ∧ k ≤ 4 → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨k, hk⟩ ∈ L1 M x) ∧
      (5 ≤ k ∧ k ≤ 16 → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨k, hk⟩ ∈ L2 M x) ∧
      (17 ≤ k → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨k, hk⟩ ∈ L3 M x) := by
    intro k hk
    have hL2m : ∀ p ∈ L1 M x, ∀ y ∈ B2 M x p, y ∈ L2 M x := fun p hp y hy => mem_biUnion.mpr ⟨p, hp, hy⟩
    interval_cases k

    · exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun _ => hp1, fun h => by omega, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun _ => hp2, fun h => by omega, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun _ => hp3, fun h => by omega, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun _ => hp4, fun h => by omega, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p1 hp1 _ hz1, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p1 hp1 _ (mem_erase.mp hy6).2, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p1 hp1 _ (mem_erase.mp hy7).2, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p2 hp2 _ hz2, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p2 hp2 _ (mem_erase.mp hy9).2, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p2 hp2 _ (mem_erase.mp hy10).2, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p3 hp3 _ hz3, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p3 hp3 _ (mem_erase.mp hy12).2, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p3 hp3 _ hy13_B2, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p4 hp4 _ hb14, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p4 hp4 _ hb15, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => hL2m p4 hp4 _ hb16, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hw⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => (mem_erase.mp (mem_filter.mp (mem_filter.mp hu18).1).1).2⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => (mem_erase.mp (mem_filter.mp (mem_filter.mp hu19).1).1).2⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => (mem_erase.mp (mem_filter.mp (mem_filter.mp hu20).1).1).2⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => (mem_erase.mp (mem_filter.mp (mem_filter.mp hu21).1).1).2⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => (mem_erase.mp (mem_filter.mp (mem_filter.mp hu22).1).1).2⟩
  have hdisj_E : ∀ pi pj : V, pi ∈ ({p1, p2, p3} : Finset V) → pj ∈ ({p1, p2, p3} : Finset V) →
      pi ≠ pj → ∀ u ∈ E_br_coll M x w pi, ∀ v ∈ E_br_coll M x w pj, u ≠ v := by
    intro pi pj hpi hpj hne u hu v hv heq
    subst heq
    obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu).1).2.1
    exact hne (hdisj_p4 u (mem_filter.mp hu).1 u (mem_filter.mp hu).1 b hb hub hub pi hpi pj hpj hu hv)
  have hB2d := B2_pairwiseDisjoint no4 x
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  by_contra hne
  have hne_val : i ≠ j := fun h => hne (Fin.ext h)
  -- Layer separation
  have hli := hlayer i hi
  have hlj := hlayer j hj
  have hsep01 : ∀ v ∈ L1 M x, v ≠ x := fun v hv h => x_not_mem_L1 (h ▸ hv)
  have hsep02 : ∀ v ∈ L2 M x, v ≠ x := fun v hv h => x_not_mem_L2 (h ▸ hv)
  have hsep03 : ∀ v ∈ L3 M x, v ≠ x := fun v hv h => x_not_mem_L3 tri (h ▸ hv)
  have hsep12 : ∀ a ∈ L1 M x, ∀ b ∈ L2 M x, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp (L1_disjoint_L2 tri x) ha (h ▸ hb)
  have hsep13 : ∀ a ∈ L1 M x, ∀ b ∈ L3 M x, a ≠ b := fun a ha b hb h => (mem_L3_iff.mp hb).2.1 (h ▸ ha)
  have hsep23 : ∀ a ∈ L2 M x, ∀ b ∈ L3 M x, a ≠ b := fun a ha b hb h => (mem_L3_iff.mp hb).2.2 (h ▸ ha)
  by_cases hi0 : i = 0
  · have hj0 : j ≠ 0 := by omega
    by_cases hj4 : j ≤ 4
    · exact hsep01 _ (hlj.2.1 ⟨by omega, hj4⟩) (hij.symm.trans (hli.1 hi0))
    · by_cases hj16 : j ≤ 16
      · exact hsep02 _ (hlj.2.2.1 ⟨by omega, hj16⟩) (hij.symm.trans (hli.1 hi0))
      · exact hsep03 _ (hlj.2.2.2 (by omega)) (hij.symm.trans (hli.1 hi0))
  · by_cases hj0 : j = 0
    · by_cases hi4 : i ≤ 4
      · exact hsep01 _ (hli.2.1 ⟨by omega, hi4⟩) (hij.trans (hlj.1 hj0))
      · by_cases hi16 : i ≤ 16
        · exact hsep02 _ (hli.2.2.1 ⟨by omega, hi16⟩) (hij.trans (hlj.1 hj0))
        · exact hsep03 _ (hli.2.2.2 (by omega)) (hij.trans (hlj.1 hj0))
    · by_cases hi4 : i ≤ 4
      · by_cases hj4 : j ≤ 4
        · interval_cases i <;> interval_cases j <;> dsimp only [b2_skel_emb] at hij <;>
            first | omega | exact h12 hij | exact h12 hij.symm | exact h13 hij | exact h13 hij.symm
                  | exact h14 hij | exact h14 hij.symm | exact h23 hij | exact h23 hij.symm
                  | exact h24 hij | exact h24 hij.symm | exact h34 hij | exact h34 hij.symm
        · by_cases hj16 : j ≤ 16
          · exact hsep12 _ (hli.2.1 ⟨by omega, hi4⟩) _ (hlj.2.2.1 ⟨by omega, hj16⟩) hij
          · exact hsep13 _ (hli.2.1 ⟨by omega, hi4⟩) _ (hlj.2.2.2 (by omega)) hij
      · by_cases hj4 : j ≤ 4
        · by_cases hi16 : i ≤ 16
          · exact hsep12 _ (hlj.2.1 ⟨by omega, hj4⟩) _ (hli.2.2.1 ⟨by omega, hi16⟩) hij.symm
          · exact hsep13 _ (hlj.2.1 ⟨by omega, hj4⟩) _ (hli.2.2.2 (by omega)) hij.symm
        · by_cases hi16 : i ≤ 16
          · by_cases hj16 : j ≤ 16
            · -- Both in L2 (5..16)
              have hB2_of : ∀ k : ℕ, (hk : k < 23) → 5 ≤ k → k ≤ 16 →
                  (k ≤ 7 → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨k, hk⟩ ∈ B2 M x p1) ∧
                  (8 ≤ k ∧ k ≤ 10 → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨k, hk⟩ ∈ B2 M x p2) ∧
                  (11 ≤ k ∧ k ≤ 13 → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨k, hk⟩ ∈ B2 M x p3) ∧
                  (14 ≤ k → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨k, hk⟩ ∈ B2 M x p4) := by
                intro k hk hk5 hk16
                refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
                · rw [hB2_1]; interval_cases k <;> first | omega | (dsimp only [b2_skel_emb]; simp)
                · rw [hB2_2]; interval_cases k <;> first | omega | (dsimp only [b2_skel_emb]; simp)
                · rw [hB2_3]; interval_cases k <;> first | omega | (dsimp only [b2_skel_emb]; simp)
                · rw [hB2_4]; interval_cases k <;> first | omega | (dsimp only [b2_skel_emb]; simp)
              have hbi := hB2_of i hi (by omega) hi16
              have hbj := hB2_of j hj (by omega) hj16
              by_cases hi7 : i ≤ 7 <;> by_cases hj7 : j ≤ 7
              · interval_cases i <;> interval_cases j <;> dsimp only [b2_skel_emb] at hij <;>
                  first | omega | exact (mem_erase.mp hy6).1 hij.symm | exact (mem_erase.mp hy6).1 hij
                        | exact (mem_erase.mp hy7).1 hij.symm | exact (mem_erase.mp hy7).1 hij
                        | exact hy67 hij | exact hy67 hij.symm
              · by_cases hj10 : j ≤ 10
                · exact Finset.disjoint_left.mp (hB2d hp1 hp2 h12) (hbi.1 hi7) (hij ▸ hbj.2.1 ⟨by omega, hj10⟩)
                · by_cases hj13 : j ≤ 13
                  · exact Finset.disjoint_left.mp (hB2d hp1 hp3 h13) (hbi.1 hi7) (hij ▸ hbj.2.2.1 ⟨by omega, hj13⟩)
                  · exact Finset.disjoint_left.mp (hB2d hp1 hp4 h14) (hbi.1 hi7) (hij ▸ hbj.2.2.2 (by omega))
              · by_cases hi10 : i ≤ 10
                · exact Finset.disjoint_left.mp (hB2d hp1 hp2 h12) (hbj.1 hj7) (hij.symm ▸ hbi.2.1 ⟨by omega, hi10⟩)
                · by_cases hi13 : i ≤ 13
                  · exact Finset.disjoint_left.mp (hB2d hp1 hp3 h13) (hbj.1 hj7) (hij.symm ▸ hbi.2.2.1 ⟨by omega, hi13⟩)
                  · exact Finset.disjoint_left.mp (hB2d hp1 hp4 h14) (hbj.1 hj7) (hij.symm ▸ hbi.2.2.2 (by omega))
              · by_cases hi10 : i ≤ 10 <;> by_cases hj10 : j ≤ 10
                · interval_cases i <;> interval_cases j <;> dsimp only [b2_skel_emb] at hij <;>
                    first | omega | exact (mem_erase.mp hy9).1 hij.symm | exact (mem_erase.mp hy9).1 hij
                          | exact (mem_erase.mp hy10).1 hij.symm | exact (mem_erase.mp hy10).1 hij
                          | exact hy910 hij | exact hy910 hij.symm
                · by_cases hj13 : j ≤ 13
                  · exact Finset.disjoint_left.mp (hB2d hp2 hp3 h23) (hbi.2.1 ⟨by omega, hi10⟩) (hij ▸ hbj.2.2.1 ⟨by omega, hj13⟩)
                  · exact Finset.disjoint_left.mp (hB2d hp2 hp4 h24) (hbi.2.1 ⟨by omega, hi10⟩) (hij ▸ hbj.2.2.2 (by omega))
                · by_cases hi13 : i ≤ 13
                  · exact Finset.disjoint_left.mp (hB2d hp2 hp3 h23) (hbj.2.1 ⟨by omega, hj10⟩) (hij.symm ▸ hbi.2.2.1 ⟨by omega, hi13⟩)
                  · exact Finset.disjoint_left.mp (hB2d hp2 hp4 h24) (hbj.2.1 ⟨by omega, hj10⟩) (hij.symm ▸ hbi.2.2.2 (by omega))
                · by_cases hi13 : i ≤ 13 <;> by_cases hj13 : j ≤ 13
                  · interval_cases i <;> interval_cases j <;> dsimp only [b2_skel_emb] at hij <;>
                      first | omega | exact (mem_erase.mp hy12).1 hij.symm | exact (mem_erase.mp hy12).1 hij
                            | exact hy13_nez3 hij.symm | exact hy13_nez3 hij
                            | exact hy13_ne12 hij.symm | exact hy13_ne12 hij
                  · exact Finset.disjoint_left.mp (hB2d hp3 hp4 h34) (hbi.2.2.1 ⟨by omega, hi13⟩) (hij ▸ hbj.2.2.2 (by omega))
                  · exact Finset.disjoint_left.mp (hB2d hp3 hp4 h34) (hbj.2.2.1 ⟨by omega, hj13⟩) (hij.symm ▸ hbi.2.2.2 (by omega))
                  · interval_cases i <;> interval_cases j <;> dsimp only [b2_skel_emb] at hij <;>
                      first | omega | exact hb1415 hij | exact hb1415 hij.symm
                            | exact hb1416 hij | exact hb1416 hij.symm
                            | exact hb1516 hij | exact hb1516 hij.symm
            · exact hsep23 _ (hli.2.2.1 ⟨by omega, hi16⟩) _ (hlj.2.2.2 (by omega)) hij
          · by_cases hj16 : j ≤ 16
            · exact hsep23 _ (hlj.2.2.1 ⟨by omega, hj16⟩) _ (hli.2.2.2 (by omega)) hij.symm
            · -- Both in L3 (17..22)
              have hu_ne_w : ∀ u ∈ E_coll M x w, u ≠ w := fun u hu => (mem_erase.mp (mem_filter.mp hu).1).1
              have hiv : (⟨i, hi⟩ : Fin 23).val = i := rfl
              have hjv : (⟨j, hj⟩ : Fin 23).val = j := rfl
              have hemb : ∀ (k : Fin 23) (m : ℕ) (hm : m < 23), k.val = m → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) k = (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨m, hm⟩ := by
                intro k m hm h; congr 1; exact Fin.ext h
              have hL3_br : ∀ k : Fin 23, 18 ≤ k.val →
                  (k.val ≤ 19 → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) k ∈ E_br_coll M x w p1) ∧
                  (20 ≤ k.val ∧ k.val ≤ 21 → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) k ∈ E_br_coll M x w p2) ∧
                  (k.val = 22 → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) k ∈ E_br_coll M x w p3) := by
                intro k h18
                have hk : k.val = 18 ∨ k.val = 19 ∨ k.val = 20 ∨ k.val = 21 ∨ k.val = 22 := by omega
                refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => ?_, fun h => ?_⟩
                · rcases hk with e | e | e | e | e
                  · rw [hemb k 18 (by omega) e]; exact hu18
                  · rw [hemb k 19 (by omega) e]; exact hu19
                  · omega
                  · omega
                  · omega
                · rcases hk with e | e | e | e | e
                  · omega
                  · omega
                  · rw [hemb k 20 (by omega) e]; exact hu20
                  · rw [hemb k 21 (by omega) e]; exact hu21
                  · omega
                · rw [hemb k 22 (by omega) h]; exact hu22
              have hL3_coll : ∀ k : Fin 23, 18 ≤ k.val → (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) k ∈ E_coll M x w := by
                intro k h18
                by_cases h19 : k.val ≤ 19
                · exact (mem_filter.mp ((hL3_br k h18).1 h19)).1
                · by_cases h21 : k.val ≤ 21
                  · exact (mem_filter.mp ((hL3_br k h18).2.1 ⟨by omega, h21⟩)).1
                  · exact (mem_filter.mp ((hL3_br k h18).2.2 (by omega))).1
              by_cases hi17 : i = 17
              · have hj18 : 18 ≤ j := by omega
                have : w = (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨j, hj⟩ := by subst hi17; simpa [b2_skel_emb] using hij
                exact hu_ne_w _ (hL3_coll ⟨j, hj⟩ hj18) this.symm
              · by_cases hj17 : j = 17
                · have hi18 : 18 ≤ i := by omega
                  have : (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) ⟨i, hi⟩ = w := by subst hj17; simpa [b2_skel_emb] using hij
                  exact hu_ne_w _ (hL3_coll ⟨i, hi⟩ hi18) this
                · have hi18 : 18 ≤ i := by omega
                  have hj18 : 18 ≤ j := by omega
                  by_cases hi19 : i ≤ 19 <;> by_cases hj19 : j ≤ 19
                  · interval_cases i <;> interval_cases j <;> dsimp only [b2_skel_emb] at hij <;> first | omega | exact hu1819 hij | exact hu1819 hij.symm
                  · by_cases hj21 : j ≤ 21
                    · exact hdisj_E p1 p2 (by simp) (by simp) h12 _ ((hL3_br ⟨i, hi⟩ hi18).1 hi19) _ ((hL3_br ⟨j, hj⟩ hj18).2.1 ⟨by omega, hj21⟩) hij
                    · exact hdisj_E p1 p3 (by simp) (by simp) h13 _ ((hL3_br ⟨i, hi⟩ hi18).1 hi19) _ ((hL3_br ⟨j, hj⟩ hj18).2.2 (by omega)) hij
                  · by_cases hi21 : i ≤ 21
                    · exact hdisj_E p1 p2 (by simp) (by simp) h12 _ ((hL3_br ⟨j, hj⟩ hj18).1 hj19) _ ((hL3_br ⟨i, hi⟩ hi18).2.1 ⟨by omega, hi21⟩) hij.symm
                    · exact hdisj_E p1 p3 (by simp) (by simp) h13 _ ((hL3_br ⟨j, hj⟩ hj18).1 hj19) _ ((hL3_br ⟨i, hi⟩ hi18).2.2 (by omega)) hij.symm
                  · by_cases hi21 : i ≤ 21 <;> by_cases hj21 : j ≤ 21
                    · interval_cases i <;> interval_cases j <;> dsimp only [b2_skel_emb] at hij <;> first | omega | exact hu2021 hij | exact hu2021 hij.symm
                    · exact hdisj_E p2 p3 (by simp) (by simp) h23 _ ((hL3_br ⟨i, hi⟩ hi18).2.1 ⟨by omega, hi21⟩) _ ((hL3_br ⟨j, hj⟩ hj18).2.2 (by omega)) hij
                    · exact hdisj_E p2 p3 (by simp) (by simp) h23 _ ((hL3_br ⟨j, hj⟩ hj18).2.1 ⟨by omega, hj21⟩) _ ((hL3_br ⟨i, hi⟩ hi18).2.2 (by omega)) hij.symm
                    · omega

set_option maxHeartbeats 800000 in
private lemma b2_emb_skel
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    {y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22 : V}
    (hy6 : y6 ∈ (B2 M x p1).erase z1) (hy7 : y7 ∈ (B2 M x p1).erase z1)
    (hy9 : y9 ∈ (B2 M x p2).erase z2) (hy10 : y10 ∈ (B2 M x p2).erase z2)
    (hy12 : y12 ∈ (B2 M x p3).erase z3) (hy13_B2 : y13 ∈ B2 M x p3)
    (hb14 : b14 ∈ B2 M x p4) (hb15 : b15 ∈ B2 M x p4) (hb16 : b16 ∈ B2 M x p4)
    (hu19 : u19 ∈ E_br_coll M x w p1) (hu21 : u21 ∈ E_br_coll M x w p2) (hu22 : u22 ∈ E_br_coll M x w p3)
    (hu18_y6 : M.Adj u18 y6) (hu18_b14 : M.Adj u18 b14)
    (hu19_y7 : M.Adj u19 y7)
    (hu20_y9 : M.Adj u20 y9) (hu20_b15 : M.Adj u20 b15)
    (hu21_y10 : M.Adj u21 y10)
    (hu22_y12 : M.Adj u22 y12)
    (hE1_b14 : ∀ u ∈ E_br_coll M x w p1, M.Adj u b14)
    (hE2_b15 : ∀ u ∈ E_br_coll M x w p2, M.Adj u b15)
    (hE3_b16 : ∀ u ∈ E_br_coll M x w p3, M.Adj u b16)
    : ∀ a b : Fin 23,
      (let u := if Nat.ble a.val b.val then a.val else b.val
       let v := if Nat.ble a.val b.val then b.val else a.val
       (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) || (u == 1 && (v == 5 || v == 6 || v == 7)) || (u == 2 && (v == 8 || v == 9 || v == 10)) || (u == 3 && (v == 11 || v == 12 || v == 13)) || (u == 4 && (v == 14 || v == 15 || v == 16)) || ((u == 5 || u == 8 || u == 11) && v == 17) || ((u == 6 || u == 14) && v == 18) || ((u == 7 || u == 14) && v == 19) || ((u == 9 || u == 15) && v == 20) || ((u == 10 || u == 15) && v == 21) || ((u == 12 || u == 16) && v == 22)) = true → M.Adj ((b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) a) ((b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22) b) := by
  have hadj_B2 : ∀ p y, y ∈ B2 M x p → M.Adj p y := fun p y hy => (M.mem_neighborFinset _ _).mp (mem_erase.mp hy).2
  have hdir : ∀ a b : Fin 23,
      ((a.val == 0 && (b.val == 1 || b.val == 2 || b.val == 3 || b.val == 4)) ||
       (a.val == 1 && (b.val == 5 || b.val == 6 || b.val == 7)) ||
       (a.val == 2 && (b.val == 8 || b.val == 9 || b.val == 10)) ||
       (a.val == 3 && (b.val == 11 || b.val == 12 || b.val == 13)) ||
       (a.val == 4 && (b.val == 14 || b.val == 15 || b.val == 16)) ||
       ((a.val == 5 || a.val == 8 || a.val == 11) && b.val == 17) ||
       ((a.val == 6 || a.val == 14) && b.val == 18) ||
       ((a.val == 7 || a.val == 14) && b.val == 19) ||
       ((a.val == 9 || a.val == 15) && b.val == 20) ||
       ((a.val == 10 || a.val == 15) && b.val == 21) ||
       ((a.val == 12 || a.val == 16) && b.val == 22)) = true →
      M.Adj (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22 a)
            (b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22 b) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hcond
    dsimp only at hcond
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] at hcond
    rcases hcond with
      ⟨rfl, rfl | rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl | rfl | rfl, rfl⟩ |
      ⟨rfl | rfl, rfl⟩ |
      ⟨rfl | rfl, rfl⟩ |
      ⟨rfl | rfl, rfl⟩ |
      ⟨rfl | rfl, rfl⟩ |
      ⟨rfl | rfl, rfl⟩
    · exact mem_L1.mp hp1
    · exact mem_L1.mp hp2
    · exact mem_L1.mp hp3
    · exact mem_L1.mp hp4
    · exact hadj_B2 p1 z1 hz1
    · exact hadj_B2 p1 y6 (mem_erase.mp hy6).2
    · exact hadj_B2 p1 y7 (mem_erase.mp hy7).2
    · exact hadj_B2 p2 z2 hz2
    · exact hadj_B2 p2 y9 (mem_erase.mp hy9).2
    · exact hadj_B2 p2 y10 (mem_erase.mp hy10).2
    · exact hadj_B2 p3 z3 hz3
    · exact hadj_B2 p3 y12 (mem_erase.mp hy12).2
    · exact hadj_B2 p3 y13 hy13_B2
    · exact hadj_B2 p4 b14 hb14
    · exact hadj_B2 p4 b15 hb15
    · exact hadj_B2 p4 b16 hb16
    · exact hwz1.symm
    · exact hwz2.symm
    · exact hwz3.symm
    · exact hu18_y6.symm
    · exact hu18_b14.symm
    · exact hu19_y7.symm
    · exact (hE1_b14 u19 hu19).symm
    · exact hu20_y9.symm
    · exact hu20_b15.symm
    · exact hu21_y10.symm
    · exact (hE2_b15 u21 hu21).symm
    · exact hu22_y12.symm
    · exact (hE3_b16 u22 hu22).symm
  intro a b hcond
  by_cases hle : Nat.ble a.val b.val = true
  · simp only [hle, ↓reduceIte] at hcond
    exact hdir a b hcond
  · have hfalse : Nat.ble a.val b.val = false := Bool.eq_false_iff.mpr hle
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hcond
    exact (hdir b a hcond).symm

set_option maxHeartbeats 800000 in
private lemma b2_for_u22
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    {y6 y7 y9 y10 b14 b15 b16 u18 u19 u20 u21 : V}
    (hy6 : y6 ∈ (B2 M x p1).erase z1) (hy7 : y7 ∈ (B2 M x p1).erase z1)
    (hy9 : y9 ∈ (B2 M x p2).erase z2) (hy10 : y10 ∈ (B2 M x p2).erase z2)
    (hy67 : y6 ≠ y7) (hy910 : y9 ≠ y10)
    (hb14 : b14 ∈ B2 M x p4) (hb15 : b15 ∈ B2 M x p4) (hb16 : b16 ∈ B2 M x p4)
    (hb1415 : b14 ≠ b15) (hb1416 : b14 ≠ b16) (hb1516 : b15 ≠ b16)
    (hu18 : u18 ∈ E_br_coll M x w p1) (hu19 : u19 ∈ E_br_coll M x w p1)
    (hu20 : u20 ∈ E_br_coll M x w p2) (hu21 : u21 ∈ E_br_coll M x w p2)
    (hu1819 : u18 ≠ u19) (hu2021 : u20 ≠ u21)
    (hB2_1 : B2 M x p1 = {z1, y6, y7}) (hB2_2 : B2 M x p2 = {z2, y9, y10})
    (hB2_4 : B2 M x p4 = {b14, b15, b16})
    (hu18_y6 : M.Adj u18 y6) (hu18_b14 : M.Adj u18 b14)
    (hu19_y7 : M.Adj u19 y7)
    (hu20_y9 : M.Adj u20 y9) (hu20_b15 : M.Adj u20 b15)
    (hu21_y10 : M.Adj u21 y10)
    (hE1_b14 : ∀ u ∈ E_br_coll M x w p1, M.Adj u b14)
    (hE2_b15 : ∀ u ∈ E_br_coll M x w p2, M.Adj u b15)
    (hE3_b16 : ∀ u ∈ E_br_coll M x w p3, M.Adj u b16)
    (hE_nb_erase : ∀ pi zi : V, pi ∈ ({p1, p2, p3} : Finset V) →
      (pi = p1 → zi = z1) → (pi = p2 → zi = z2) → (pi = p3 → zi = z3) →
      ∀ u ∈ E_br_coll M x w pi, ∃ y ∈ (B2 M x pi).erase zi, M.Adj u y) :
∀ u22 ∈ E_br_coll M x w p3,
      (E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
       E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 ≤ 3) ∧
      ((∃ u ∈ ({u18, u19, u20, u21, u22} : Finset V), 0 < (M.neighborFinset u ∩ L3 M x).card) →
       E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
       E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 +
       ∑ u ∈ ({u18, u19, u20, u21, u22} : Finset V), (M.neighborFinset u ∩ L3 M x).card ≤ 1) := by
  intro u22 hu22
  obtain ⟨y12, hy12, hu22_y12⟩ := hE_nb_erase p3 z3 (by simp) (fun h => (h13.symm h).elim) (fun h => (h23.symm h).elim) (fun _ => rfl) u22 hu22
  have hcard_er : (((B2 M x p3).erase z3).erase y12).card = 1 := by
    rw [card_erase_of_mem hy12, card_erase_of_mem hz3, card_B2 reg hp3]
  obtain ⟨y13, hy13_eq⟩ := Finset.card_eq_one.mp hcard_er
  have hy13_mem : y13 ∈ ((B2 M x p3).erase z3).erase y12 := by rw [hy13_eq]; simp
  have hy13_ne12 : y13 ≠ y12 := (mem_erase.mp hy13_mem).1
  have hy13_nez3 : y13 ≠ z3 := (mem_erase.mp (mem_erase.mp hy13_mem).2).1
  have hy13_B2 : y13 ∈ B2 M x p3 := (mem_erase.mp (mem_erase.mp hy13_mem).2).2
  have hB2_3 : B2 M x p3 = {z3, y12, y13} := by
    refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hz3
      · exact (mem_erase.mp hy12).2
      · exact hy13_B2
    · rw [card_B2 reg hp3]
      simp [Finset.card_insert_of_notMem, (mem_erase.mp hy12).1.symm, hy13_nez3.symm, hy13_ne12.symm]
  let emb : Fin 23 → V :=
    b2_skel_emb x w p1 p2 p3 p4 z1 z2 z3 y6 y7 y9 y10 y12 y13 b14 b15 b16 u18 u19 u20 u21 u22
  -- Prove Function.Injective emb via layers {x}, L1, B2(p1..p4), L3
  have hinj : Function.Injective emb :=
    b2_emb_inj reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
      hy6 hy7 hy9 hy10 hy12 hy67 hy910 hy13_B2 hy13_nez3 hy13_ne12 hb14 hb15 hb16 hb1415 hb1416 hb1516
      hu18 hu19 hu20 hu21 hu22 hB2_1 hB2_2 hB2_3 hB2_4 hu1819 hu2021
  have hskel :=
    b2_emb_skel hp1 hp2 hp3 hp4 hz1 hz2 hz3 hwz1 hwz2 hwz3
      hy6 hy7 hy9 hy10 hy12 hy13_B2 hb14 hb15 hb16 hu19 hu21 hu22
      hu18_y6 hu18_b14 hu19_y7 hu20_y9 hu20_b15 hu21_y10 hu22_y12
      hE1_b14 hE2_b15 hE3_b16
  have hres := b2_bound_of_skel reg tri no4 no5 no8 no16 hw hdw hp1 hp2 hp3 hp4
    h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
    emb hinj rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hB2_1 hB2_2 hB2_3 hB2_4 hu18 hu19 hu20 hu21 hu22 hskel
  refine ⟨hres.1, fun ⟨u, hu_mem, hu_pos⟩ => ?_⟩
  apply hres.2
  simp only [mem_insert, mem_singleton] at hu_mem
  rcases hu_mem with rfl | rfl | rfl | rfl | rfl
  · refine ⟨18, by decide, by decide, ?_⟩; exact hu_pos
  · refine ⟨19, by decide, by decide, ?_⟩; exact hu_pos
  · refine ⟨20, by decide, by decide, ?_⟩; exact hu_pos
  · refine ⟨21, by decide, by decide, ?_⟩; exact hu_pos
  · refine ⟨22, by decide, by decide, ?_⟩; exact hu_pos

private lemma b2_card_eq_two {n : ℕ} (hlo : 1 ≤ n) (hhi : n ≤ 2) (hne : n ≠ 1) : n = 2 :=
  le_antisymm hhi (Nat.succ_le_of_lt (lt_of_le_of_ne hlo (Ne.symm hne)))

set_option maxHeartbeats 200000 in
private lemma b2_extract_count_apply
    {x w p1 p2 p3 p4 u18 u19 u20 u21 u22 u : V}
    (h2 :
      (∃ v ∈ ({u18, u19, u20, u21, u22} : Finset V),
          0 < (M.neighborFinset v ∩ L3 M x).card) →
        E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
          E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 +
          ∑ v ∈ ({u18, u19, u20, u21, u22} : Finset V),
            (M.neighborFinset v ∩ L3 M x).card ≤ 1)
    (hu : u ∈ ({u18, u19, u20, u21, u22} : Finset V))
    (hpos : 0 < (M.neighborFinset u ∩ L3 M x).card) :
    E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
      E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 +
      ∑ v ∈ ({u18, u19, u20, u21, u22} : Finset V),
        (M.neighborFinset v ∩ L3 M x).card ≤ 1 :=
  h2 ⟨u, hu, hpos⟩

set_option maxHeartbeats 800000 in
private lemma b2_extract_count
    {x w p1 p2 p3 p4 z1 z2 z3 u18 u19 u20 u21 : V}
    (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hE3_lo : 1 ≤ (E_br_coll M x w p3).card)
    (hE3_hi : (E_br_coll M x w p3).card ≤ 2)
    (hE1_eq : E_br_coll M x w p1 = {u18, u19})
    (hE2_eq : E_br_coll M x w p2 = {u20, u21})
    (hstruct1 :
      ∀ u ∈ E_coll M x w,
        d2 M x u = 2 ∧
          (∃ a4 ∈ B2 M x p4, M.Adj u a4) ∧
            ((∃ a1 ∈ (B2 M x p1).erase z1, M.Adj u a1) ∨
              (∃ a2 ∈ (B2 M x p2).erase z2, M.Adj u a2) ∨
                ∃ a3 ∈ (B2 M x p3).erase z3, M.Adj u a3))
    (hdisj_p4 :
      ∀ u1 ∈ E_coll M x w,
        ∀ u2 ∈ E_coll M x w,
          ∀ a4 ∈ B2 M x p4,
            M.Adj u1 a4 →
              M.Adj u2 a4 →
                ∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ pj ∈ ({p1, p2, p3} : Finset V),
                  u1 ∈ E_br_coll M x w pi → u2 ∈ E_br_coll M x w pj → pi = pj)
    (hfor_u22 :
      ∀ u22 ∈ E_br_coll M x w p3,
        (E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
          E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 ≤ 3) ∧
        ((∃ u ∈ ({u18, u19, u20, u21, u22} : Finset V), 0 < (M.neighborFinset u ∩ L3 M x).card) →
          E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
          E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 + e3_w M x w p4 +
          ∑ u ∈ ({u18, u19, u20, u21, u22} : Finset V), (M.neighborFinset u ∩ L3 M x).card ≤ 1)) :
    E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
    E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
    e3_w M x w p4 + e3_extra M x w ≤ 3 := by
  -- Express E_coll = E1 ∪ E2 ∪ E3 (pairwise disjoint)
  have hE_union : E_coll M x w = E_br_coll M x w p1 ∪ E_br_coll M x w p2 ∪ E_br_coll M x w p3 := by
    ext u; simp only [mem_union]
    constructor
    · intro hu
      rcases (hstruct1 u hu).2.2 with ⟨a1, ha1, hua1⟩ | ⟨a2, ha2, hua2⟩ | ⟨a3, ha3, hua3⟩
      · exact Or.inl (Or.inl (mem_filter.mpr ⟨hu, a1, (mem_erase.mp ha1).2, hua1⟩))
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨hu, a2, (mem_erase.mp ha2).2, hua2⟩))
      · exact Or.inr (mem_filter.mpr ⟨hu, a3, (mem_erase.mp ha3).2, hua3⟩)
    · rintro ((h | h) | h) <;> exact (mem_filter.mp h).1
  have hdisj_E : ∀ pi pj : V, pi ∈ ({p1, p2, p3} : Finset V) → pj ∈ ({p1, p2, p3} : Finset V) →
      pi ≠ pj → Disjoint (E_br_coll M x w pi) (E_br_coll M x w pj) := by
    intro pi pj hpi hpj hne
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => hne ?_
    obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu1).1).2.1
    exact hdisj_p4 u (mem_filter.mp hu1).1 u (mem_filter.mp hu1).1 b hb hub hub pi hpi pj hpj hu1 hu2
  have hE12_eq : E_br_coll M x w p1 ∪ E_br_coll M x w p2 = {u18, u19, u20, u21} := by
    rw [hE1_eq, hE2_eq]
    ext u
    simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  -- Now split on |E3| = 1 vs |E3| = 2!
  by_cases hE3_1 : (E_br_coll M x w p3).card = 1
  · obtain ⟨u22, hE3_eq⟩ := Finset.card_eq_one.mp hE3_1
    have hu22 : u22 ∈ E_br_coll M x w p3 := by rw [hE3_eq]; simp
    have hEc_eq : E_coll M x w = {u18, u19, u20, u21, u22} := by
      rw [hE_union, hE12_eq, hE3_eq]
      ext u
      simp only [mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ((rfl | rfl | rfl | rfl) | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
        · exact Or.inr rfl
    have ⟨h1, h2⟩ := hfor_u22 u22 hu22
    unfold e3_extra; rw [hEc_eq]
    by_cases hpos : 0 < ∑ u ∈ ({u18, u19, u20, u21, u22} : Finset V), (M.neighborFinset u ∩ L3 M x).card
    · obtain ⟨u, hu, hupos⟩ := Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp hpos
      have := h2 ⟨u, hu, hupos⟩; omega
    · omega
  · have hE3_2 : (E_br_coll M x w p3).card = 2 :=
      b2_card_eq_two hE3_lo hE3_hi hE3_1
    obtain ⟨u22, u23, hu2223, hE3_eq⟩ := Finset.card_eq_two.mp hE3_2
    have hu22 : u22 ∈ E_br_coll M x w p3 := by rw [hE3_eq]; simp
    have hu23 : u23 ∈ E_br_coll M x w p3 := by rw [hE3_eq]; simp
    have ⟨h1, h2_22⟩ := hfor_u22 u22 hu22
    have ⟨_, h2_23⟩ := hfor_u22 u23 hu23
    have hnot_u22 : u22 ∉ ({u18, u19, u20, u21} : Finset V) := fun h => by
      rw [← hE12_eq, mem_union] at h
      rcases h with h | h
      · exact Finset.disjoint_left.mp (hdisj_E p1 p3 (by simp) (by simp) h13) h hu22
      · exact Finset.disjoint_left.mp (hdisj_E p2 p3 (by simp) (by simp) h23) h hu22
    have hnot_u23 : u23 ∉ ({u18, u19, u20, u21} : Finset V) := fun h => by
      rw [← hE12_eq, mem_union] at h
      rcases h with h | h
      · exact Finset.disjoint_left.mp (hdisj_E p1 p3 (by simp) (by simp) h13) h hu23
      · exact Finset.disjoint_left.mp (hdisj_E p2 p3 (by simp) (by simp) h23) h hu23
    have hEc_sum : e3_extra M x w =
        (∑ u ∈ ({u18, u19, u20, u21} : Finset V), (M.neighborFinset u ∩ L3 M x).card) +
        (M.neighborFinset u22 ∩ L3 M x).card + (M.neighborFinset u23 ∩ L3 M x).card := by
      unfold e3_extra
      rw [hE_union, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_E p1 p3 (by simp) (by simp) h13, hdisj_E p2 p3 (by simp) (by simp) h23⟩),
          hE12_eq, hE3_eq, Finset.sum_pair hu2223]
      omega
    have hS5_22 : ∑ u ∈ ({u18, u19, u20, u21, u22} : Finset V), (M.neighborFinset u ∩ L3 M x).card =
        (∑ u ∈ ({u18, u19, u20, u21} : Finset V), (M.neighborFinset u ∩ L3 M x).card) +
        (M.neighborFinset u22 ∩ L3 M x).card := by
      have heq : ({u18, u19, u20, u21, u22} : Finset V) = insert u22 {u18, u19, u20, u21} := by ext u; simp [or_comm, or_left_comm, or_assoc]
      rw [heq, Finset.sum_insert hnot_u22]; omega
    have hS5_23 : ∑ u ∈ ({u18, u19, u20, u21, u23} : Finset V), (M.neighborFinset u ∩ L3 M x).card =
        (∑ u ∈ ({u18, u19, u20, u21} : Finset V), (M.neighborFinset u ∩ L3 M x).card) +
        (M.neighborFinset u23 ∩ L3 M x).card := by
      have heq : ({u18, u19, u20, u21, u23} : Finset V) = insert u23 {u18, u19, u20, u21} := by ext u; simp [or_comm, or_left_comm, or_assoc]
      rw [heq, Finset.sum_insert hnot_u23]; omega
    rw [hEc_sum]
    by_cases h4pos : 0 < ∑ u ∈ ({u18, u19, u20, u21} : Finset V), (M.neighborFinset u ∩ L3 M x).card
    · obtain ⟨u, hu, hupos⟩ := Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp h4pos
      have hu22m : u ∈ ({u18, u19, u20, u21, u22} : Finset V) := by
        have h4 : u = u18 ∨ u = u19 ∨ u = u20 ∨ u = u21 :=
          (Finset.mem_insert.mp hu).imp_right fun h =>
            (Finset.mem_insert.mp h).imp_right fun h =>
              (Finset.mem_insert.mp h).imp_right fun h =>
                Finset.mem_singleton.mp h
        have h5 : u = u18 ∨ u = u19 ∨ u = u20 ∨ u = u21 ∨ u = u22 := by
          rcases h4 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        exact Finset.mem_insert.mpr (h5.imp_right fun h =>
          Finset.mem_insert.mpr (h.imp_right fun h =>
            Finset.mem_insert.mpr (h.imp_right fun h =>
              Finset.mem_insert.mpr (h.imp_right Finset.mem_singleton.mpr))))
      have hu23m : u ∈ ({u18, u19, u20, u21, u23} : Finset V) := by
        have h4 : u = u18 ∨ u = u19 ∨ u = u20 ∨ u = u21 :=
          (Finset.mem_insert.mp hu).imp_right fun h =>
            (Finset.mem_insert.mp h).imp_right fun h =>
              (Finset.mem_insert.mp h).imp_right fun h =>
                Finset.mem_singleton.mp h
        have h5 : u = u18 ∨ u = u19 ∨ u = u20 ∨ u = u21 ∨ u = u23 := by
          rcases h4 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        exact Finset.mem_insert.mpr (h5.imp_right fun h =>
          Finset.mem_insert.mpr (h.imp_right fun h =>
            Finset.mem_insert.mpr (h.imp_right fun h =>
              Finset.mem_insert.mpr (h.imp_right Finset.mem_singleton.mpr))))
      have ha := b2_extract_count_apply h2_22 hu22m hupos
      have hb := h2_23 ⟨u, hu23m, hupos⟩
      rw [hS5_22] at ha; rw [hS5_23] at hb; omega
    · by_cases h22pos : 0 < (M.neighborFinset u22 ∩ L3 M x).card
      · have ha := h2_22 ⟨u22, by simp, h22pos⟩
        rw [hS5_22] at ha
        by_cases h23pos : 0 < (M.neighborFinset u23 ∩ L3 M x).card
        · have hb := h2_23 ⟨u23, by simp, h23pos⟩
          rw [hS5_23] at hb; omega
        · omega
      · by_cases h23pos : 0 < (M.neighborFinset u23 ∩ L3 M x).card
        · have hb := h2_23 ⟨u23, by simp, h23pos⟩
          rw [hS5_23] at hb; omega
        · omega


set_option maxHeartbeats 800000 in
/-- Extract the 23-vertex B2 skeleton when |E1| = 2, |E2| = 2, 1 ≤ |E3| ≤ 2, and conclude the ≤ 3 bound. -/
private lemma b2_extract_and_bound
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hE1 : (E_br_coll M x w p1).card = 2)
    (hE2 : (E_br_coll M x w p2).card = 2)
    (hE3_lo : 1 ≤ (E_br_coll M x w p3).card)
    (hE3_hi : (E_br_coll M x w p3).card ≤ 2) :
    E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
    E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
    e3_w M x w p4 + e3_extra M x w ≤ 3 := by
  have ⟨hstruct1, _, hcard_sum, hdisj_p4, _, _⟩ :=
    theta3_extra_structure reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  -- Extract u18, u19 from E1 and u20, u21 from E2
  obtain ⟨u18, u19, hu1819, hE1_eq⟩ := Finset.card_eq_two.mp hE1
  obtain ⟨u20, u21, hu2021, hE2_eq⟩ := Finset.card_eq_two.mp hE2
  have hu18 : u18 ∈ E_br_coll M x w p1 := by rw [hE1_eq]; simp
  have hu19 : u19 ∈ E_br_coll M x w p1 := by rw [hE1_eq]; simp
  have hu20 : u20 ∈ E_br_coll M x w p2 := by rw [hE2_eq]; simp
  have hu21 : u21 ∈ E_br_coll M x w p2 := by rw [hE2_eq]; simp
  obtain ⟨u22_0, hu22_0⟩ := Finset.card_pos.mp (by omega : 0 < (E_br_coll M x w p3).card)
  -- Pick b14, b15, b16 ∈ B2(p4) for E1, E2, E3
  obtain ⟨b14, hb14, hu18_b14⟩ := (hstruct1 u18 (mem_filter.mp hu18).1).2.1
  obtain ⟨b15, hb15, hu20_b15⟩ := (hstruct1 u20 (mem_filter.mp hu20).1).2.1
  obtain ⟨b16, hb16, hu22_b16⟩ := (hstruct1 u22_0 (mem_filter.mp hu22_0).1).2.1
  have hb1415 : b14 ≠ b15 := fun h => h12 (hdisj_p4 u18 (mem_filter.mp hu18).1 u20 (mem_filter.mp hu20).1 b14 hb14 hu18_b14 (h ▸ hu20_b15) p1 (by simp) p2 (by simp) hu18 hu20)
  have hb1416 : b14 ≠ b16 := fun h => h13 (hdisj_p4 u18 (mem_filter.mp hu18).1 u22_0 (mem_filter.mp hu22_0).1 b14 hb14 hu18_b14 (h ▸ hu22_b16) p1 (by simp) p3 (by simp) hu18 hu22_0)
  have hb1516 : b15 ≠ b16 := fun h => h23 (hdisj_p4 u20 (mem_filter.mp hu20).1 u22_0 (mem_filter.mp hu22_0).1 b15 hb15 hu20_b15 (h ▸ hu22_b16) p2 (by simp) p3 (by simp) hu20 hu22_0)
  have hB2_4 : B2 M x p4 = {b14, b15, b16} := by
    refine (Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    · rw [card_B2 reg hp4]
      simp [Finset.card_insert_of_notMem, hb1415, hb1416, hb1516]
  -- Every u ∈ E1 hits b14, every u ∈ E2 hits b15, every u ∈ E3 hits b16
  have hE1_b14 : ∀ u ∈ E_br_coll M x w p1, M.Adj u b14 := by
    intro u hu
    obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu).1).2.1
    rw [hB2_4, mem_insert, mem_insert, mem_singleton] at hb
    rcases hb with h | h | h
    · exact h ▸ hub
    · exact (h12 (hdisj_p4 u (mem_filter.mp hu).1 u20 (mem_filter.mp hu20).1 b15 hb15 (h ▸ hub) hu20_b15 p1 (by simp) p2 (by simp) hu hu20)).elim
    · exact (h13 (hdisj_p4 u (mem_filter.mp hu).1 u22_0 (mem_filter.mp hu22_0).1 b16 hb16 (h ▸ hub) hu22_b16 p1 (by simp) p3 (by simp) hu hu22_0)).elim
  have hE2_b15 : ∀ u ∈ E_br_coll M x w p2, M.Adj u b15 := by
    intro u hu
    obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu).1).2.1
    rw [hB2_4, mem_insert, mem_insert, mem_singleton] at hb
    rcases hb with h | h | h
    · exact (h12.symm (hdisj_p4 u (mem_filter.mp hu).1 u18 (mem_filter.mp hu18).1 b14 hb14 (h ▸ hub) hu18_b14 p2 (by simp) p1 (by simp) hu hu18)).elim
    · exact h ▸ hub
    · exact (h23 (hdisj_p4 u (mem_filter.mp hu).1 u22_0 (mem_filter.mp hu22_0).1 b16 hb16 (h ▸ hub) hu22_b16 p2 (by simp) p3 (by simp) hu hu22_0)).elim
  have hE3_b16 : ∀ u ∈ E_br_coll M x w p3, M.Adj u b16 := by
    intro u hu
    obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu).1).2.1
    rw [hB2_4, mem_insert, mem_insert, mem_singleton] at hb
    rcases hb with h | h | h
    · exact (h13.symm (hdisj_p4 u (mem_filter.mp hu).1 u18 (mem_filter.mp hu18).1 b14 hb14 (h ▸ hub) hu18_b14 p3 (by simp) p1 (by simp) hu hu18)).elim
    · exact (h23.symm (hdisj_p4 u (mem_filter.mp hu).1 u20 (mem_filter.mp hu20).1 b15 hb15 (h ▸ hub) hu20_b15 p3 (by simp) p2 (by simp) hu hu20)).elim
    · exact h ▸ hub
  -- Helper: u ∈ E_br_coll(p_i) has a neighbor in (B2(p_i)).erase z_i
  have hE_nb_erase : ∀ pi zi : V, pi ∈ ({p1, p2, p3} : Finset V) →
      (pi = p1 → zi = z1) → (pi = p2 → zi = z2) → (pi = p3 → zi = z3) →
      ∀ u ∈ E_br_coll M x w pi, ∃ y ∈ (B2 M x pi).erase zi, M.Adj u y := by
    intro pi zi hpi h1 h2 h3 u hu
    obtain ⟨y, hy, huy⟩ := (mem_filter.mp hu).2
    have hyne : y ≠ zi := by
      intro heq; subst heq
      have hwu : M.Adj w y := by
        simp only [mem_insert, mem_singleton] at hpi
        rcases hpi with rfl | rfl | rfl
        · rw [h1 rfl]; exact hwz1
        · rw [h2 rfl]; exact hwz2
        · rw [h3 rfl]; exact hwz3
      have hu_ne_w : u ≠ w := (mem_erase.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
      -- Wait: u ∈ E_coll has neighbor in (B2(p_i)).erase z_i by hstruct1, and can't hit z_i by d2 = 2? No, use hstruct1 directly!
      have hst := (hstruct1 u (mem_filter.mp hu).1).2.2
      have hpi_mem : ∀ pj ∈ ({p1, p2, p3} : Finset V), u ∈ E_br_coll M x w pj → pi = pj := by
        intro pj hpj hupj
        obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu).1).2.1
        exact hdisj_p4 u (mem_filter.mp hu).1 u (mem_filter.mp hu).1 b hb hub hub pi hpi pj hpj hu hupj
      rcases hst with ⟨a1, ha1, hua1⟩ | ⟨a2, ha2, hua2⟩ | ⟨a3, ha3, hua3⟩
      · have hpeq := hpi_mem p1 (by simp) (mem_filter.mpr ⟨(mem_filter.mp hu).1, a1, (mem_erase.mp ha1).2, hua1⟩)
        have hz := h1 hpeq
        have ha1_ne : a1 ≠ z1 := (mem_erase.mp ha1).1
        have hpa : M.Adj p1 a1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp ha1).2).2
        have hpz : M.Adj p1 z1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz1).2
        exact no4 (shortSquare hpa hua1.symm (hz ▸ huy) hpz.symm (fun h => by subst h; exact (mem_L3_iff.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp hu).1).1).2).2.1 hp1) ha1_ne)
      · have hpeq := hpi_mem p2 (by simp) (mem_filter.mpr ⟨(mem_filter.mp hu).1, a2, (mem_erase.mp ha2).2, hua2⟩)
        have hz := h2 hpeq
        have ha2_ne : a2 ≠ z2 := (mem_erase.mp ha2).1
        have hpa : M.Adj p2 a2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp ha2).2).2
        have hpz : M.Adj p2 z2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz2).2
        exact no4 (shortSquare hpa hua2.symm (hz ▸ huy) hpz.symm (fun h => by subst h; exact (mem_L3_iff.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp hu).1).1).2).2.1 hp2) ha2_ne)
      · have hpeq := hpi_mem p3 (by simp) (mem_filter.mpr ⟨(mem_filter.mp hu).1, a3, (mem_erase.mp ha3).2, hua3⟩)
        have hz := h3 hpeq
        have ha3_ne : a3 ≠ z3 := (mem_erase.mp ha3).1
        have hpa : M.Adj p3 a3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp ha3).2).2
        have hpz : M.Adj p3 z3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz3).2
        exact no4 (shortSquare hpa hua3.symm (hz ▸ huy) hpz.symm (fun h => by subst h; exact (mem_L3_iff.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp hu).1).1).2).2.1 hp3) ha3_ne)
    exact ⟨y, mem_erase.mpr ⟨hyne, hy⟩, huy⟩
  -- Extract y6, y7 for B2(p1) and y9, y10 for B2(p2)
  obtain ⟨y6, hy6, hu18_y6⟩ := hE_nb_erase p1 z1 (by simp) (fun _ => rfl) (fun h => (h12 h).elim) (fun h => (h13 h).elim) u18 hu18
  obtain ⟨y7, hy7, hu19_y7⟩ := hE_nb_erase p1 z1 (by simp) (fun _ => rfl) (fun h => (h12 h).elim) (fun h => (h13 h).elim) u19 hu19
  have hy67 : y6 ≠ y7 := fun h => no4 (shortSquare hu18_y6 (h ▸ hu19_y7.symm) (hE1_b14 u19 hu19) hu18_b14.symm hu1819 (fun hb => by
    subst hb; exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp4 h14) (mem_erase.mp hy6).2 hb14))
  have hB2_1 : B2 M x p1 = {z1, y6, y7} := by
    refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hz1
      · exact (mem_erase.mp hy6).2
      · exact (mem_erase.mp hy7).2
    · rw [card_B2 reg hp1]
      simp [Finset.card_insert_of_notMem, (mem_erase.mp hy6).1.symm, (mem_erase.mp hy7).1.symm, hy67]
  obtain ⟨y9, hy9, hu20_y9⟩ := hE_nb_erase p2 z2 (by simp) (fun h => (h12.symm h).elim) (fun _ => rfl) (fun h => (h23 h).elim) u20 hu20
  obtain ⟨y10, hy10, hu21_y10⟩ := hE_nb_erase p2 z2 (by simp) (fun h => (h12.symm h).elim) (fun _ => rfl) (fun h => (h23 h).elim) u21 hu21
  have hy910 : y9 ≠ y10 := fun h => no4 (shortSquare hu20_y9 (h ▸ hu21_y10.symm) (hE2_b15 u21 hu21) hu20_b15.symm hu2021 (fun hb => by
    subst hb; exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp4 h24) (mem_erase.mp hy9).2 hb15))
  have hB2_2 : B2 M x p2 = {z2, y9, y10} := by
    refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
    · simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hz2
      · exact (mem_erase.mp hy9).2
      · exact (mem_erase.mp hy10).2
    · rw [card_B2 reg hp2]
      simp [Finset.card_insert_of_notMem, (mem_erase.mp hy9).1.symm, (mem_erase.mp hy10).1.symm, hy910]
  -- Core helper: for ANY u22 ∈ E_br_coll(p3), build emb and apply b2_bound_of_skel!
  have hfor_u22 :=
    b2_for_u22 reg tri no4 no5 no8 no16 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1
      hz1 hz2 hz3 hwz1 hwz2 hwz3
      hy6 hy7 hy9 hy10 hy67 hy910 hb14 hb15 hb16 hb1415 hb1416 hb1516
      hu18 hu19 hu20 hu21 hu1819 hu2021 hB2_1 hB2_2 hB2_4
      hu18_y6 hu18_b14 hu19_y7 hu20_y9 hu20_b15 hu21_y10
      hE1_b14 hE2_b15 hE3_b16 hE_nb_erase
  exact b2_extract_count h13 h23 hE3_lo hE3_hi hE1_eq hE2_eq hstruct1 hdisj_p4 hfor_u22

/-- Case B2 (5 ≤ se (E_coll card)) e3 bound: E_br sum + e3_w + e3_extra ≤ 3. -/
private lemma theta3_B2_e3_bound
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hse : 5 ≤ (E_coll M x w).card) :
    E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
    E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
    e3_w M x w p4 + e3_extra M x w ≤ 3 := by
  have ⟨hstruct1, _, hcard_sum, hdisj_p4, hsame_br, _⟩ :=
    theta3_extra_structure reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  -- For each i ∈ {1, 2, 3}, let S_i = B2(p4)-neighbors hit by E_br_coll(p_i)
  let S (pi : V) : Finset V := (B2 M x p4).filter (fun b => ∃ u ∈ E_br_coll M x w pi, M.Adj u b)
  have hS_disj : ∀ pi pj : V, pi ∈ ({p1, p2, p3} : Finset V) → pj ∈ ({p1, p2, p3} : Finset V) →
      pi ≠ pj → Disjoint (S pi) (S pj) := by
    intro pi pj hpi hpj hne
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => hne ?_
    obtain ⟨u1, hu1, h1b⟩ := (mem_filter.mp hb1).2
    obtain ⟨u2, hu2, h2b⟩ := (mem_filter.mp hb2).2
    exact hdisj_p4 u1 (mem_filter.mp hu1).1 u2 (mem_filter.mp hu2).1 b (mem_filter.mp hb1).1 h1b h2b pi hpi pj hpj hu1 hu2
  have hS_sum : (S p1).card + (S p2).card + (S p3).card ≤ 3 := by
    have hsub : S p1 ∪ S p2 ∪ S p3 ⊆ B2 M x p4 := fun b hb => by
      simp only [mem_union] at hb
      rcases hb with (h | h) | h <;> exact (mem_filter.mp h).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hS_disj p1 p3 (by simp) (by simp) h13, hS_disj p2 p3 (by simp) (by simp) h23⟩),
        Finset.card_union_of_disjoint (hS_disj p1 p2 (by simp) (by simp) h12), card_B2 reg hp4] at hcard
    exact hcard
  -- For each i ∈ {1, 2, 3}: |S_i| = 0 → |E_i| = 0; |S_i| = 1 → |E_i| ≤ 2; 2 ≤ |S_i| → |E_i| ≤ |S_i|
  have hES_bound : ∀ pi zi : V, pi ∈ ({p1, p2, p3} : Finset V) →
      pi ∈ L1 M x → zi ∈ B2 M x pi →
      (pi = p1 → zi = z1) → (pi = p2 → zi = z2) → (pi = p3 → zi = z3) →
      ((S pi).card = 0 → (E_br_coll M x w pi).card = 0) ∧
      ((S pi).card = 1 → (E_br_coll M x w pi).card ≤ 2) ∧
      (2 ≤ (S pi).card → (E_br_coll M x w pi).card ≤ (S pi).card) := by
    intro pi zi hpi hpiL1 hzi h1 h2 h3
    have hnb_er : ∀ u ∈ E_br_coll M x w pi, ∃ y ∈ (B2 M x pi).erase zi, M.Adj u y := by
      intro u hu
      obtain ⟨y, hy, huy⟩ := (mem_filter.mp hu).2
      have hyne : y ≠ zi := by
        intro heq; subst heq
        have hpi_mem : ∀ pj ∈ ({p1, p2, p3} : Finset V), u ∈ E_br_coll M x w pj → pi = pj := by
          intro pj hpj hupj
          obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu).1).2.1
          exact hdisj_p4 u (mem_filter.mp hu).1 u (mem_filter.mp hu).1 b hb hub hub pi hpi pj hpj hu hupj
        rcases (hstruct1 u (mem_filter.mp hu).1).2.2 with ⟨a1, ha1, hua1⟩ | ⟨a2, ha2, hua2⟩ | ⟨a3, ha3, hua3⟩
        · have hpeq := hpi_mem p1 (by simp) (mem_filter.mpr ⟨(mem_filter.mp hu).1, a1, (mem_erase.mp ha1).2, hua1⟩)
          have hz := h1 hpeq
          exact no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp ha1).2).2) hua1.symm (hz ▸ huy)
            ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz1).2).symm
            (fun h => by subst h; exact (mem_L3_iff.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp hu).1).1).2).2.1 hp1) (mem_erase.mp ha1).1)
        · have hpeq := hpi_mem p2 (by simp) (mem_filter.mpr ⟨(mem_filter.mp hu).1, a2, (mem_erase.mp ha2).2, hua2⟩)
          have hz := h2 hpeq
          exact no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp ha2).2).2) hua2.symm (hz ▸ huy)
            ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz2).2).symm
            (fun h => by subst h; exact (mem_L3_iff.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp hu).1).1).2).2.1 hp2) (mem_erase.mp ha2).1)
        · have hpeq := hpi_mem p3 (by simp) (mem_filter.mpr ⟨(mem_filter.mp hu).1, a3, (mem_erase.mp ha3).2, hua3⟩)
          have hz := h3 hpeq
          exact no4 (shortSquare ((M.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp ha3).2).2) hua3.symm (hz ▸ huy)
            ((M.mem_neighborFinset _ _).mp (mem_erase.mp hz3).2).symm
            (fun h => by subst h; exact (mem_L3_iff.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp hu).1).1).2).2.1 hp3) (mem_erase.mp ha3).1)
      exact ⟨y, mem_erase.mpr ⟨hyne, hy⟩, huy⟩
    have hpi_ne_p4 : pi ≠ p4 := by
      simp only [mem_insert, mem_singleton] at hpi
      rcases hpi with rfl | rfl | rfl <;> assumption
    refine ⟨fun hS0 => ?_, fun hS1 => ?_, fun hS2 => ?_⟩
    · by_contra hne
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (E_br_coll M x w pi).card)
      obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu).1).2.1
      have hbm : b ∈ S pi := mem_filter.mpr ⟨hb, u, hu, hub⟩
      have := Finset.card_pos.mpr ⟨b, hbm⟩; omega
    · obtain ⟨b0, hS_eq⟩ := Finset.card_eq_one.mp hS1
      have hb0 : b0 ∈ B2 M x p4 := (mem_filter.mp (by rw [hS_eq]; simp : b0 ∈ S pi)).1
      have hall_b0 : ∀ u ∈ E_br_coll M x w pi, M.Adj u b0 := by
        intro u hu
        obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu).1).2.1
        have hbm : b ∈ S pi := mem_filter.mpr ⟨hb, u, hu, hub⟩
        rw [hS_eq, mem_singleton] at hbm; subst hbm; exact hub
      have hle : (E_br_coll M x w pi).card ≤ ((B2 M x pi).erase zi).card := by
        choose f hf_mem hf_adj using fun u (hu : u ∈ E_br_coll M x w pi) => hnb_er u hu
        refine Finset.card_le_card_of_injOn (fun u => if h : u ∈ E_br_coll M x w pi then f u h else zi)
          (fun u hu => by have hu' : u ∈ E_br_coll M x w pi := mem_coe.mp hu; simp only [hu', ↓reduceDIte]; exact mem_coe.mpr (hf_mem u hu'))
          (fun u1 hu1 u2 hu2 heq => ?_)
        have hu1' : u1 ∈ E_br_coll M x w pi := mem_coe.mp hu1
        have hu2' : u2 ∈ E_br_coll M x w pi := mem_coe.mp hu2
        simp only [hu1', hu2', ↓reduceDIte] at heq
        by_contra hne
        exact no4 (shortSquare (hf_adj u1 hu1') (heq.symm ▸ (hf_adj u2 hu2').symm) (hall_b0 u2 hu2') (hall_b0 u1 hu1').symm hne
          (fun hb => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpiL1 hp4 hpi_ne_p4) (mem_erase.mp (hf_mem u1 hu1')).2 (hb ▸ hb0)))
      rw [card_erase_of_mem hzi, card_B2 reg hpiL1] at hle; exact hle
    · obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S pi).card)
      obtain ⟨u1, hu1, hu1b1⟩ := (mem_filter.mp hb1).2
      obtain ⟨u2, hu2, hu2b2⟩ := (mem_filter.mp hb2).2
      obtain ⟨a1, ha1, hu1a1⟩ := (mem_filter.mp hu1).2
      obtain ⟨a2, ha2, hu2a2⟩ := (mem_filter.mp hu2).2
      have ha12 : a1 = a2 := by
        rcases hsame_br pi hpi u1 hu1 u2 hu2 a1 ha1 a2 ha2 b1 (mem_filter.mp hb1).1 b2 (mem_filter.mp hb2).1 hu1a1 hu1b1 hu2a2 hu2b2 with h | h
        · exact h
        · exact (hb12 h).elim
      subst ha12
      -- Every u ∈ E_br_coll(pi) must be adjacent to a1!
      have hall_a1 : ∀ u ∈ E_br_coll M x w pi, M.Adj u a1 := by
        intro u hu
        obtain ⟨a, ha, hua⟩ := (mem_filter.mp hu).2
        obtain ⟨b, hb, hub⟩ := (hstruct1 u (mem_filter.mp hu).1).2.1
        by_cases hae : a = a1
        · exact hae ▸ hua
        · rcases hsame_br pi hpi u hu u1 hu1 a ha a1 ha1 b hb b1 (mem_filter.mp hb1).1 hua hub hu1a1 hu1b1 with h | h1'
          · exact (hae h).elim
          · rcases hsame_br pi hpi u hu u2 hu2 a ha a1 ha1 b hb b2 (mem_filter.mp hb2).1 hua hub hu2a2 hu2b2 with h | h2'
            · exact (hae h).elim
            · exact (hb12 (h1'.symm.trans h2')).elim
      -- Now u ↦ b ∈ S pi is injective!
      choose g hg_mem hg_adj using fun u (hu : u ∈ E_br_coll M x w pi) => (hstruct1 u (mem_filter.mp hu).1).2.1
      refine Finset.card_le_card_of_injOn (fun u => if h : u ∈ E_br_coll M x w pi then g u h else b1)
        (fun u hu => by have hu' : u ∈ E_br_coll M x w pi := mem_coe.mp hu; simp only [hu', ↓reduceDIte]; exact mem_coe.mpr (mem_filter.mpr ⟨hg_mem u hu', u, hu', hg_adj u hu'⟩))
        (fun u1' hu1' u2' hu2' heq => ?_)
      have hu1'' : u1' ∈ E_br_coll M x w pi := mem_coe.mp hu1'
      have hu2'' : u2' ∈ E_br_coll M x w pi := mem_coe.mp hu2'
      simp only [hu1'', hu2'', ↓reduceDIte] at heq
      by_contra hne
      exact no4 (shortSquare (hall_a1 u1' hu1'') (hall_a1 u2' hu2'').symm (hg_adj u2' hu2'') (heq.symm ▸ (hg_adj u1' hu1'').symm) hne
        (fun hb => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hpiL1 hp4 hpi_ne_p4) ha1 (hb ▸ hg_mem u2' hu2'')))
  have ⟨h1_0, h1_1, h1_2⟩ := hES_bound p1 z1 (by simp) hp1 hz1 (fun _ => rfl) (fun h => (h12 h).elim) (fun h => (h13 h).elim)
  have ⟨h2_0, h2_1, h2_2⟩ := hES_bound p2 z2 (by simp) hp2 hz2 (fun h => (h12.symm h).elim) (fun _ => rfl) (fun h => (h23 h).elim)
  have ⟨h3_0, h3_1, h3_2⟩ := hES_bound p3 z3 (by simp) hp3 hz3 (fun h => (h13.symm h).elim) (fun h => (h23.symm h).elim) (fun _ => rfl)
  -- Pure arithmetic: |E1|, |E2|, |E3| ∈ {1, 2} and at least two equal 2!
  have hE_bounds : (E_br_coll M x w p1).card ≤ 2 ∧ (E_br_coll M x w p2).card ≤ 2 ∧ (E_br_coll M x w p3).card ≤ 2 ∧
      1 ≤ (E_br_coll M x w p1).card ∧ 1 ≤ (E_br_coll M x w p2).card ∧ 1 ≤ (E_br_coll M x w p3).card := by
    have hs1 : (S p1).card ≤ 3 := by omega
    have hs2 : (S p2).card ≤ 3 := by omega
    have hs3 : (S p3).card ≤ 3 := by omega
    have he1 : (E_br_coll M x w p1).card ≤ if (S p1).card = 0 then 0 else if (S p1).card = 1 then 2 else (S p1).card := by
      split_ifs with h0 h1; exact (h1_0 h0).le; exact h1_1 h1; exact h1_2 (by omega)
    have he2 : (E_br_coll M x w p2).card ≤ if (S p2).card = 0 then 0 else if (S p2).card = 1 then 2 else (S p2).card := by
      split_ifs with h0 h1; exact (h2_0 h0).le; exact h2_1 h1; exact h2_2 (by omega)
    have he3 : (E_br_coll M x w p3).card ≤ if (S p3).card = 0 then 0 else if (S p3).card = 1 then 2 else (S p3).card := by
      split_ifs with h0 h1; exact (h3_0 h0).le; exact h3_1 h1; exact h3_2 (by omega)
    omega
  by_cases hc12 : (E_br_coll M x w p1).card = 2 ∧ (E_br_coll M x w p2).card = 2
  · exact b2_extract_and_bound reg tri no4 no5 no8 no16 hw hdw hp1 hp2 hp3 hp4
      h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3 hc12.1 hc12.2 hE_bounds.2.2.2.2.2 hE_bounds.2.2.1
  · by_cases hc13 : (E_br_coll M x w p1).card = 2 ∧ (E_br_coll M x w p3).card = 2
    · have hL1' : L1 M x = {p1, p3, p2, p4} := by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      have hres := b2_extract_and_bound reg tri no4 no5 no8 no16 hw hdw hp1 hp3 hp2 hp4
        h13 h12 h14 h23.symm h34 h24 hL1' hz1 hz3 hz2 hwz1 hwz3 hwz2 hc13.1 hc13.2 hE_bounds.2.2.2.2.1 hE_bounds.2.1
      rw [E_br_symm no4 hp3 hp2] at hres; omega
    · have hc23 : (E_br_coll M x w p2).card = 2 ∧ (E_br_coll M x w p3).card = 2 := by omega
      have hL1' : L1 M x = {p2, p3, p1, p4} := by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      have hres := b2_extract_and_bound reg tri no4 no5 no8 no16 hw hdw hp2 hp3 hp1 hp4
        h23 h12.symm h24 h13.symm h34 h14 hL1' hz2 hz3 hz1 hwz2 hwz3 hwz1 hc23.1 hc23.2 hE_bounds.2.2.2.1 hE_bounds.1
      rw [E_br_symm no4 hp2 hp1, E_br_symm no4 hp3 hp1] at hres; omega

end B2Bound

-- H3 of the approved 4-hypothesis reduction T.R1: Case B2, stated with the
-- reduction's self-contained let-bindings (definitionally the shared defs).
-- PROVENANCE by Marcellus
theorem OMA.solution :
    OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro V _ M _ hreg htri hno4 hno5 hno8 hno16
  intro x w p1 p2 p3 p4 z1 z2 z3
  dsimp only
  intro hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3 hse
  exact theta3_B2_e3_bound hreg htri hno4 hno5 hno8 hno16
    hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1
    hz1 hz2 hz3 hwz1 hwz2 hwz3 hse

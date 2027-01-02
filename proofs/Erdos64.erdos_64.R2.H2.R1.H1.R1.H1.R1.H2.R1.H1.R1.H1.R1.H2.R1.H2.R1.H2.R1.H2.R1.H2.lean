import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- PROVENANCE by Odysseus, 2026-12-31
-- Step proof of Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (Regime B1)
-- Reuses Aslan's shared radius-4 ball-size identity and ¬C8 L4-collision branch decomposition
-- (from work_aslan/final/shared_ball_identity.lean), with credit to Aslan.
-- Credits: ODY (hspread hypothesis and preamble), Jay (independent check), Sevro (wrapper draft).

open SimpleGraph Finset
open scoped Classical

section SharedBallIdentity
variable {V : Type} {M : SimpleGraph V}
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
-- Regime B1 (Aslan): theta3_B1_e3_bound
-- Self-contained paste-in block (0 new top-level defs, standard axioms only)
-- ============================================================

section Theta3B1

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

private lemma b1_bit_add_pow (m u v : Nat) (h0 : (m / 2 ^ u) % 2 = 0) :
    ((m + 2 ^ u) / 2 ^ v) % 2 = if u = v then 1 else (m / 2 ^ v) % 2 := by
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, Nat.add_div_right _ (Nat.two_pow_pos u)]
    omega
  · rw [if_neg huv]
    by_cases hlt : v < u
    · have hpow : 2 ^ u = 2 ^ v * 2 ^ (u - v) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      have hev : 2 ^ (u - v) % 2 = 0 := by
        have h1 : 1 ≤ u - v := by omega
        rw [show u - v = (u - v - 1) + 1 by omega, Nat.pow_succ]
        omega
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos v)]
      omega
    · have hlt2 : u < v := by omega
      have hpow : 2 ^ v = 2 ^ u * 2 ^ (v - u) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt2)]
      have hev : 2 ^ (v - u) % 2 = 0 := by
        have h1 : 1 ≤ v - u := by omega
        rw [show v - u = (v - u - 1) + 1 by omega, Nat.pow_succ]
        omega
      have hdiv_eq : (m + 2 ^ u) / 2 ^ v = m / 2 ^ v := by
        set q := m / 2 ^ v
        set r := m % 2 ^ v
        have hm : m = 2 ^ v * q + r := (Nat.div_add_mod m (2 ^ v)).symm
        have hr_lt : r < 2 ^ v := Nat.mod_lt m (Nat.two_pow_pos v)
        have hr_div_lt : r / 2 ^ u < 2 ^ (v - u) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u), Nat.mul_comm, ← hpow]; exact hr_lt
        have hr_div_ev : (r / 2 ^ u) % 2 = 0 := by
          have hmdiv : m / 2 ^ u = 2 ^ (v - u) * q + r / 2 ^ u := by
            conv_lhs => rw [hm, hpow, mul_assoc]
            rw [Nat.mul_add_div (Nat.two_pow_pos u)]
          have hevq : (2 ^ (v - u) * q) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
          rw [hmdiv] at h0; omega
        have hr_add_lt : r + 2 ^ u < 2 ^ v := by
          have hle : r / 2 ^ u + 1 < 2 ^ (v - u) := by omega
          have h1 : (r / 2 ^ u + 1) * 2 ^ u ≤ (2 ^ (v - u) - 1) * 2 ^ u :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : r < (r / 2 ^ u + 1) * 2 ^ u := by
            have hd := Nat.div_add_mod r (2 ^ u)
            have hm' := Nat.mod_lt r (Nat.two_pow_pos u)
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r / 2 ^ u)]; omega
          have h3 : (2 ^ (v - u) - 1) * 2 ^ u + 2 ^ u = 2 ^ v := by
            have hpos : 1 ≤ 2 ^ (v - u) := Nat.two_pow_pos _
            rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hpos), mul_comm, ← hpow]
          omega
        conv_lhs => rw [hm, add_assoc]
        rw [Nat.mul_add_div (Nat.two_pow_pos v), Nat.div_eq_of_lt hr_add_lt, Nat.add_zero]
      rw [hdiv_eq]

private lemma b1_foldl_cyc_sound (adj : Nat → Nat → Bool) (packed first : Nat) (n : Nat) :
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let step (acc : Bool × Nat × Nat × Nat) (_ : Nat) : Bool × Nat × Nat × Nat :=
      let (ok, p, prev, seen) := acc
      if !ok then acc else
      let u := p % 32
      if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
      else (true, p / 32, u, seen + 2 ^ u)
    let st := (List.range n).foldl step (true, packed / 32, first, 2 ^ first)
    first < 28 → first = packed % 32 → st.1 = true →
      st.2.1 = packed / 32 ^ (n + 1) ∧
      st.2.2.1 = (packed / 32 ^ n) % 32 ∧
      (∀ k ≤ n, (packed / 32 ^ k) % 32 < 28) ∧
      (∀ k ≤ n, (st.2.2.2 / 2 ^ ((packed / 32 ^ k) % 32)) % 2 = 1) ∧
      (∀ k < n, adj ((packed / 32 ^ k) % 32) ((packed / 32 ^ (k + 1)) % 32) = true) ∧
      (∀ j k, j < k → k ≤ n → (packed / 32 ^ j) % 32 ≠ (packed / 32 ^ k) % 32) := by
  intro bit step
  induction n with
  | zero =>
    intro st hfirst hfeq _
    refine ⟨by simp [st], by simp [st, hfeq], ?_, ?_, ?_, ?_⟩
    · intro k hk; have : k = 0 := by omega
      subst this; simp [← hfeq, hfirst]
    · intro k hk; have : k = 0 := by omega
      subst this; simp [st, ← hfeq, Nat.div_self (Nat.two_pow_pos first)]
    · intro k hk; omega
    · intro j k hjk hk; omega
  | succ m ih =>
    intro st hfirst hfeq hok
    have hst_eq : st = step ((List.range m).foldl step (true, packed / 32, first, 2 ^ first)) m := by
      dsimp [st]; rw [List.range_succ, List.foldl_append]; rfl
    set prev_st := (List.range m).foldl step (true, packed / 32, first, 2 ^ first)
    have hprev_ok : prev_st.1 = true := by
      by_contra h
      have hfalse : prev_st.1 = false := by cases h1 : prev_st.1 <;> simp_all
      rw [hst_eq] at hok; dsimp [step] at hok; rw [hfalse] at hok
      simp only [Bool.not_false, ↓reduceIte] at hok; exact h hok
    obtain ⟨hp_eq, hprev_eq, hlt_m, hseen_m, hadj_m, hne_m⟩ := ih hfirst hfeq hprev_ok
    rw [hst_eq] at hok; dsimp [step] at hok; rw [hprev_ok] at hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    set u := prev_st.2.1 % 32
    have hu_eq : u = (packed / 32 ^ (m + 1)) % 32 := by rw [← hp_eq]
    have hcond : (decide (u ≥ 28) || bit prev_st.2.2.2 u || !adj prev_st.2.2.1 u) = false := by
      by_contra h
      have ht : (decide (u ≥ 28) || bit prev_st.2.2.2 u || !adj prev_st.2.2.1 u) = true := by
        cases h1 : (decide (u ≥ 28) || bit prev_st.2.2.2 u || !adj prev_st.2.2.1 u) <;> simp_all
      rw [ht] at hok; simp at hok
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le, Bool.not_eq_false'] at hcond
    obtain ⟨⟨hu_lt, hbit_false⟩, hadj_u⟩ := hcond
    have hseen0 : (prev_st.2.2.2 / 2 ^ u) % 2 = 0 := by
      dsimp [bit] at hbit_false
      have := Nat.mod_two_eq_zero_or_one (prev_st.2.2.2 / 2 ^ u)
      simp only [beq_eq_false_iff_ne, ne_eq] at hbit_false; omega
    have hst_val : st = (true, prev_st.2.1 / 32, u, prev_st.2.2.2 + 2 ^ u) := by
      rw [hst_eq]; dsimp [step]; rw [hprev_ok]
      have hc : (decide (u ≥ 28) || bit prev_st.2.2.2 u || !adj prev_st.2.2.1 u) = false := by
        simp [hu_lt, hbit_false, hadj_u]
      simp [u, hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hst_val, hp_eq, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    · rw [hst_val, hu_eq]
    · intro k hk
      by_cases hkm : k ≤ m
      · exact hlt_m k hkm
      · have : k = m + 1 := by omega
        subst this; rw [← hu_eq]; exact hu_lt
    · intro k hk
      rw [hst_val]; dsimp
      rw [b1_bit_add_pow prev_st.2.2.2 u ((packed / 32 ^ k) % 32) hseen0]
      by_cases hkm : k ≤ m
      · split_ifs
        · rfl
        · exact hseen_m k hkm
      · have : k = m + 1 := by omega
        subst this; rw [← hu_eq, if_pos rfl]
    · intro k hk
      by_cases hkm : k < m
      · exact hadj_m k hkm
      · have : k = m := by omega
        subst this; rw [← hprev_eq, ← hu_eq]; exact hadj_u
    · intro j k hjk hk
      by_cases hkm : k ≤ m
      · exact hne_m j k hjk hkm
      · have : k = m + 1 := by omega
        subst this; rw [← hu_eq]
        intro heq
        have h1 := hseen_m j (by omega)
        rw [heq] at h1; omega

private lemma b1_no_cycle_of_packed
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    (f : Nat → V) (adj : Nat → Nat → Bool) (packed : Nat)
    (hadj : ∀ a b, a < 28 → b < 28 → adj a b = true → M.Adj (f a) (f b))
    (hinj : ∀ a b, a < 28 → b < 28 →
      (∃ c < 28, adj a c = true) → (∃ c < 28, adj b c = true) → a ≠ b → f a ≠ f b) :
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    checkCyc adj packed = true → False := by
  intro bit checkCyc hchk
  dsimp only [checkCyc] at hchk
  set len := packed / 32 ^ 16
  have hlen : len = 4 ∨ len = 5 ∨ len = 8 ∨ len = 16 := by
    by_contra h
    have hf : (len == 4 || len == 5 || len == 8 || len == 16) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; tauto
    rw [hf] at hchk; simp at hchk
  have hlen_true : (len == 4 || len == 5 || len == 8 || len == 16) = true := by
    rcases hlen with h | h | h | h <;> simp [h]
  rw [hlen_true] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  set first := packed % 32
  have hfirst : first < 28 := by
    by_contra h
    have hge : first ≥ 28 := by omega
    rw [if_pos hge] at hchk; exact Bool.noConfusion hchk
  rw [if_neg (by omega : ¬ first ≥ 28)] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hst1, hclose⟩ := hchk
  obtain ⟨_, hlast, hlt, _, hadj_step, hne⟩ :=
    b1_foldl_cyc_sound adj packed first (len - 1) hfirst rfl hst1
  rw [hlast] at hclose
  have hmk : ∀ (L : Nat) [NeZero L], len = L → (∀ i j : Fin L, (cycleGraph L).Adj i j → j = i + 1 ∨ i = j + 1) →
      cycleGraph L ⊑ M := by
    intro L _ hL hnum
    subst hL
    have hLpos : 2 ≤ len := by rcases hlen with h | h | h | h <;> omega
    let v : Fin len → V := fun k => f ((packed / 32 ^ k.1) % 32)
    have hadj_fin : ∀ i : Fin len, adj ((packed / 32 ^ i.1) % 32) ((packed / 32 ^ (i + 1 : Fin len).1) % 32) = true := by
      intro i
      by_cases hi : i.1 + 1 < len
      · have hval : (i + 1 : Fin len).1 = i.1 + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt hi]
        rw [hval]; exact hadj_step i.1 (by omega)
      · have hi_eq : i.1 = len - 1 := by have := i.isLt; omega
        have h1val : (1 : Fin len).1 = 1 := by change 1 % len = 1; exact Nat.mod_eq_of_lt (by omega)
        have hval : (i + 1 : Fin len).1 = 0 := by
          rw [Fin.val_add, hi_eq, h1val, show len - 1 + 1 = len by omega, Nat.mod_self]
        rw [hi_eq, hval]; simp only [pow_zero, Nat.div_one]; exact hclose
    have hedge : ∀ i : Fin len, M.Adj (v i) (v (i + 1)) := fun i =>
      hadj _ _ (hlt i.1 (by have := i.isLt; omega)) (hlt (i + 1 : Fin len).1 (by have := (i + 1 : Fin len).isLt; omega)) (hadj_fin i)
    have hvinj : Function.Injective v := by
      intro i j hij
      by_contra hne_ij
      have hne_val : i.1 ≠ j.1 := fun h => hne_ij (Fin.ext h)
      have hne_node : (packed / 32 ^ i.1) % 32 ≠ (packed / 32 ^ j.1) % 32 := by
        rcases lt_or_gt_of_ne hne_val with hlt_ij | hlt_ji
        · exact hne i.1 j.1 hlt_ij (by have := j.isLt; omega)
        · exact (hne j.1 i.1 hlt_ji (by have := i.isLt; omega)).symm
      exact hinj _ _ (hlt i.1 (by have := i.isLt; omega)) (hlt j.1 (by have := j.isLt; omega))
        ⟨_, hlt (i + 1 : Fin len).1 (by have := (i + 1 : Fin len).isLt; omega), hadj_fin i⟩
        ⟨_, hlt (j + 1 : Fin len).1 (by have := (j + 1 : Fin len).isLt; omega), hadj_fin j⟩
        hne_node hij
    exact cycle_of_fn v hvinj hedge hnum
  rcases hlen with h | h | h | h
  · exact no4 (hmk 4 h (by decide))
  · exact no5 (hmk 5 h (by decide))
  · exact no8 (hmk 8 h (by decide))
  · exact no16 (hmk 16 h (by decide))

private lemma b1_rpn_sound (N : Nat) (val : Nat → Nat)
    (conf : Nat → Nat → Bool)
    (hconf : ∀ i j, i < N → j < N → conf i j = true → val i = 0 ∨ val j = 0)
    (dualOk : Nat → List (Nat × Nat × Nat) → Bool)
    (hdual : ∀ m ds, dualOk m ds = true →
      (∀ i < N, (m / 2 ^ i) % 2 = 0 → val i = 0) →
      ∑ i ∈ Finset.range N, val i ≤ 6)
    (ops : List (Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat)))) :
    let clearBit (m i : Nat) : Nat := if (m / 2 ^ i) % 2 == 1 then m - 2 ^ i else m
    let step (stk : List Nat) (op : Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))) : List Nat :=
      match op with
      | Sum.inr (m, ds) => if dualOk m ds then m :: stk else []
      | Sum.inl (m, v, killed) =>
        match stk with
        | m_out :: m_in :: rest =>
          if v < N && m_out == clearBit m v && m_in == killed.foldl clearBit m &&
             killed.all (fun j => j < N && conf v j) then m :: rest
          else []
        | _ => []
    ops.foldl step [] = [2 ^ N - 1] →
    ∑ i ∈ Finset.range N, val i ≤ 6 := by
  intro clearBit step heval
  have hclear_bit : ∀ m i k, ((clearBit m i) / 2 ^ k) % 2 = if i = k then 0 else (m / 2 ^ k) % 2 := by
    intro m i k
    dsimp [clearBit]
    by_cases h1 : (m / 2 ^ i) % 2 = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      have hle : 2 ^ i ≤ m := by
        by_contra hlt
        have hlt' : m < 2 ^ i := by omega
        rw [Nat.div_eq_of_lt hlt'] at h1; omega
      have h0 : ((m - 2 ^ i) / 2 ^ i) % 2 = 0 := by
        have hsub : m - 2 ^ i + 2 ^ i = m := Nat.sub_add_cancel hle
        have := Nat.add_div_right (m - 2 ^ i) (Nat.two_pow_pos i)
        rw [hsub] at this; omega
      have hadd := b1_bit_add_pow (m - 2 ^ i) i k h0
      rw [Nat.sub_add_cancel hle] at hadd
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl]; exact h0
      · rw [if_neg hik] at hadd ⊢; exact hadd.symm
    · have h0 : (m / 2 ^ i) % 2 = 0 := by have := Nat.mod_two_eq_zero_or_one (m / 2 ^ i); omega
      simp only [h0, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl]; exact h0
      · rw [if_neg hik]
  have hfold_clear : ∀ (l : List Nat) (m k : Nat),
      ((l.foldl clearBit m) / 2 ^ k) % 2 = if k ∈ l then 0 else (m / 2 ^ k) % 2 := by
    intro l
    induction l with
    | nil => intro m k; simp
    | cons a t ih =>
      intro m k
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih (clearBit m a) k, hclear_bit m a k]
      by_cases hkt : k ∈ t
      · simp [hkt]
      · by_cases hak : a = k
        · subst hak; simp [hkt]
        · have hka : k ≠ a := Ne.symm hak
          simp [hkt, hak, hka]
  have hinv : ∀ (l : List (Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat)))) (stk : List Nat),
      (∀ m ∈ stk, (∀ i < N, (m / 2 ^ i) % 2 = 0 → val i = 0) → ∑ i ∈ Finset.range N, val i ≤ 6) →
      (∀ m ∈ l.foldl step stk, (∀ i < N, (m / 2 ^ i) % 2 = 0 → val i = 0) → ∑ i ∈ Finset.range N, val i ≤ 6) := by
    intro l
    induction l with
    | nil => intro stk h; exact h
    | cons op rest ih =>
      intro stk hstk
      apply ih (step stk op)
      cases op with
      | inr p =>
        rcases p with ⟨m, ds⟩
        dsimp [step]
        split_ifs with hd
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hdual x ds hd
          · exact hstk x hx'
        · intro x hx; simp at hx
      | inl p =>
        rcases p with ⟨m, v, killed⟩
        dsimp [step]
        cases stk with
        | nil => intro x hx; simp at hx
        | cons m_out stk1 =>
          cases stk1 with
          | nil => intro x hx; simp at hx
          | cons m_in stk2 =>
            dsimp only
            split_ifs with hc
            · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
              obtain ⟨⟨⟨hvN, hm_out⟩, hm_in⟩, hkilled⟩ := hc
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · intro hdead
                by_cases hv0 : val v = 0
                · apply hstk m_out (by simp)
                  intro i hi hbit
                  rw [hm_out, hclear_bit] at hbit
                  by_cases hvi : v = i
                  · subst hvi; exact hv0
                  · rw [if_neg hvi] at hbit; exact hdead i hi hbit
                · apply hstk m_in (by simp)
                  intro i hi hbit
                  rw [hm_in, hfold_clear] at hbit
                  by_cases hik : i ∈ killed
                  · obtain ⟨hiN, hcv⟩ := hkilled i hik
                    rcases hconf v i hvN hiN hcv with hv0' | hi0
                    · exact (hv0 hv0').elim
                    · exact hi0
                  · rw [if_neg hik] at hbit; exact hdead i hi hbit
              · exact hstk x (by simp [hx'])
            · intro x hx; simp at hx
  have htop := hinv ops [] (by intro m hm; simp at hm)
  rw [heval] at htop
  apply htop (2 ^ N - 1) (by simp)
  intro i hi hbit
  exfalso
  have hpow : 2 ^ N = 2 ^ i * 2 ^ (N - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
  have h1 : (2 ^ N - 1) / 2 ^ i = 2 ^ (N - i) - 1 := by
    have hpos : 1 ≤ 2 ^ (N - i) := Nat.two_pow_pos _
    have hpi : 0 < 2 ^ i := Nat.two_pow_pos i
    have heq : 2 ^ N - 1 = 2 ^ i * (2 ^ (N - i) - 1) + (2 ^ i - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow]
      have : 2 ^ i ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hi)
      omega
    rw [heq, Nat.mul_add_div hpi, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [h1] at hbit
  have hev : 2 ^ (N - i) % 2 = 0 := by
    have : 1 ≤ N - i := by omega
    rw [show N - i = (N - i - 1) + 1 by omega, Nat.pow_succ]; omega
  have hpos : 1 ≤ 2 ^ (N - i) := Nat.two_pow_pos _
  omega

/-- Single-branch bound for C3(y) into a subset S ⊆ B2(q):
    ∑ y' ∈ S, E(y, y') ≤ max |C3(y)| |S|. -/
private lemma b1_yBranchCap
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p q y : V} (hp : p ∈ L1 M x) (hq : q ∈ L1 M x) (hpq : p ≠ q)
    (hy : y ∈ B2 M x p) (S : Finset V) (hS : S ⊆ B2 M x q) :
    ∑ y' ∈ S, ∑ r ∈ C3 M x y, (M.neighborFinset r ∩ C3 M x y').card ≤
      max (C3 M x y).card S.card := by
  rw [Finset.sum_comm]
  have hpt : ∀ r ∈ C3 M x y, ∀ y' ∈ S, (M.neighborFinset r ∩ C3 M x y').card ≤ 1 := by
    intro r hr y' hy'
    refine Finset.card_le_one.mpr fun s1 hs1 s2 hs2 => ?_
    by_contra hne
    have hr3 := (mem_filter.mp hr).1
    have hy'L2 : y' ∈ L2 M x := mem_biUnion.mpr ⟨q, hq, hS hy'⟩
    have hry' : r ≠ y' := fun h => by subst h; exact (mem_L3_iff.mp hr3).2.2 hy'L2
    exact L3_no_two_in_same_L2_parent no4 hne hry'
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
      ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs2).1)
      (mem_filter.mp (mem_inter.mp hs1).2).2.1
      (mem_filter.mp (mem_inter.mp hs2).2).2.1
  have hdeg_le : ∀ r ∈ C3 M x y, ∑ y' ∈ S, (M.neighborFinset r ∩ C3 M x y').card ≤ S.card := by
    intro r hr
    calc ∑ y' ∈ S, (M.neighborFinset r ∩ C3 M x y').card
        ≤ ∑ _y' ∈ S, 1 := Finset.sum_le_sum fun y' hy' => hpt r hr y' hy'
      _ = S.card := by simp
  by_cases hall : ∀ r ∈ C3 M x y, ∑ y' ∈ S, (M.neighborFinset r ∩ C3 M x y').card ≤ 1
  · calc ∑ r ∈ C3 M x y, ∑ y' ∈ S, (M.neighborFinset r ∩ C3 M x y').card
        ≤ ∑ _r ∈ C3 M x y, 1 := Finset.sum_le_sum hall
      _ = (C3 M x y).card := by simp
      _ ≤ max (C3 M x y).card S.card := le_max_left _ _
  · push Not at hall
    obtain ⟨r0, hr0, hge2⟩ := hall
    -- Extract two distinct y1, y2 ∈ S with neighbors s1, s2 of r0
    have hpos1 : ∃ y1 ∈ S, 0 < (M.neighborFinset r0 ∩ C3 M x y1).card := by
      by_contra h; push Not at h
      have h0 : ∑ y' ∈ S, (M.neighborFinset r0 ∩ C3 M x y').card = 0 :=
        Finset.sum_eq_zero fun y' hy' => Nat.eq_zero_of_le_zero (h y' hy')
      omega
    obtain ⟨y1, hy1, hs1_pos⟩ := hpos1
    obtain ⟨s1, hs1⟩ := Finset.card_pos.mp hs1_pos
    have hpos2 : ∃ y2 ∈ S.erase y1, 0 < (M.neighborFinset r0 ∩ C3 M x y2).card := by
      by_contra h; push Not at h
      have h0 : ∑ y' ∈ S.erase y1, (M.neighborFinset r0 ∩ C3 M x y').card = 0 :=
        Finset.sum_eq_zero fun y' hy' => Nat.eq_zero_of_le_zero (h y' hy')
      have hsplit := Finset.add_sum_erase S (fun y' => (M.neighborFinset r0 ∩ C3 M x y').card) hy1
      have h1 := hpt r0 hr0 y1 hy1
      omega
    obtain ⟨y2, hy2_er, hs2_pos⟩ := hpos2
    obtain ⟨s2, hs2⟩ := Finset.card_pos.mp hs2_pos
    have hy2 : y2 ∈ S := (mem_erase.mp hy2_er).2
    have hy12 : y1 ≠ y2 := (mem_erase.mp hy2_er).1.symm
    -- Every other r ∈ C3(y)  {r0} has 0 neighbors in S!
    have hzero_other : ∀ r ∈ (C3 M x y).erase r0, ∑ y' ∈ S, (M.neighborFinset r ∩ C3 M x y').card = 0 := by
      intro r hr_er
      refine Finset.sum_eq_zero fun y' hy' => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
      have hr : r ∈ C3 M x y := (mem_erase.mp hr_er).2
      have hrr0 : r ≠ r0 := (mem_erase.mp hr_er).1
      -- Pick yi ∈ {y1, y2} distinct from y'
      by_cases hy'1 : y' = y1
      · exact L3_single_target_or_single_source tri no4 no8 hp hq hy (hS hy2) (hS hy') (by rw [hy'1]; exact hy12.symm)
          (mem_filter.mp hr0).1 (mem_filter.mp hr).1 hrr0.symm
          (mem_filter.mp (mem_inter.mp hs2).2).1 (mem_filter.mp (mem_inter.mp hs).2).1
          (mem_filter.mp hr0).2.1 (mem_filter.mp hr).2.1
          (mem_filter.mp (mem_inter.mp hs2).2).2.1 (mem_filter.mp (mem_inter.mp hs).2).2.1
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs2).1)
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1)
      · exact L3_single_target_or_single_source tri no4 no8 hp hq hy (hS hy1) (hS hy') (Ne.symm hy'1)
          (mem_filter.mp hr0).1 (mem_filter.mp hr).1 hrr0.symm
          (mem_filter.mp (mem_inter.mp hs1).2).1 (mem_filter.mp (mem_inter.mp hs).2).1
          (mem_filter.mp hr0).2.1 (mem_filter.mp hr).2.1
          (mem_filter.mp (mem_inter.mp hs1).2).2.1 (mem_filter.mp (mem_inter.mp hs).2).2.1
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
          ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1)
    rw [← Finset.add_sum_erase _ _ hr0, Finset.sum_eq_zero hzero_other, add_zero]
    exact (hdeg_le r0 hr0).trans (le_max_right _ _)

/-- All-branches bound for C3(y) into S ⊆ L2  B2(p):
    ∑ y' ∈ S, E(y, y') ≤ |C3(y)| + ∑ q ∈ (L1).erase p, ((S ∩ B2(q)).card - 1). -/
private lemma b1_yAllCap
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x p y : V} (hp : p ∈ L1 M x) (hy : y ∈ B2 M x p)
    (S : Finset V) (hS : ∀ y' ∈ S, ∃ q ∈ (L1 M x).erase p, y' ∈ B2 M x q) :
    ∑ y' ∈ S, ∑ r ∈ C3 M x y, (M.neighborFinset r ∩ C3 M x y').card ≤
      (C3 M x y).card + ∑ q ∈ (L1 M x).erase p, ((S ∩ B2 M x q).card - 1) := by
  rw [Finset.sum_comm]
  set deg : V → ℕ := fun r => ∑ y' ∈ S, (M.neighborFinset r ∩ C3 M x y').card
  have hsplit_deg : ∑ r ∈ C3 M x y, deg r ≤ (C3 M x y).card + ∑ r ∈ C3 M x y, (deg r - 1) := by
    calc ∑ r ∈ C3 M x y, deg r
        ≤ ∑ r ∈ C3 M x y, (1 + (deg r - 1)) := Finset.sum_le_sum fun r _ => by omega
      _ = (C3 M x y).card + ∑ r ∈ C3 M x y, (deg r - 1) := by rw [Finset.sum_add_distrib]; simp
  suffices hstars : ∑ r ∈ C3 M x y, (deg r - 1) ≤ ∑ q ∈ (L1 M x).erase p, ((S ∩ B2 M x q).card - 1) by
    exact le_trans hsplit_deg (Nat.add_le_add_left hstars _)
  set Stars := (C3 M x y).filter fun r => 2 ≤ deg r
  have hsum_stars : ∑ r ∈ C3 M x y, (deg r - 1) = ∑ r ∈ Stars, (deg r - 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rfl
    · omega
  rw [hsum_stars]
  -- Every r ∈ Stars has a unique target branch q(r) ∈ (L1).erase p!
  have htarget : ∀ r ∈ Stars, ∃ q ∈ (L1 M x).erase p,
      deg r ≤ (S ∩ B2 M x q).card ∧
      ∃ y1 ∈ S ∩ B2 M x q, ∃ y2 ∈ S ∩ B2 M x q, y1 ≠ y2 ∧
        (∃ s1 ∈ C3 M x y1, M.Adj r s1) ∧ (∃ s2 ∈ C3 M x y2, M.Adj r s2) := by
    intro r hrS
    have hr : r ∈ C3 M x y := (mem_filter.mp hrS).1
    have hge2 : 2 ≤ deg r := (mem_filter.mp hrS).2
    have hpt : ∀ y' ∈ S, (M.neighborFinset r ∩ C3 M x y').card ≤ 1 := by
      intro y' hy'
      obtain ⟨q, hq_er, hy'q⟩ := hS y' hy'
      refine Finset.card_le_one.mpr fun s1 hs1 s2 hs2 => ?_
      by_contra hne
      have hr3 := (mem_filter.mp hr).1
      have hy'L2 : y' ∈ L2 M x := mem_biUnion.mpr ⟨q, (mem_erase.mp hq_er).2, hy'q⟩
      have hry' : r ≠ y' := fun h => by subst h; exact (mem_L3_iff.mp hr3).2.2 hy'L2
      exact L3_no_two_in_same_L2_parent no4 hne hry'
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
        ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs2).1)
        (mem_filter.mp (mem_inter.mp hs1).2).2.1
        (mem_filter.mp (mem_inter.mp hs2).2).2.1
    have hpos1 : ∃ y1 ∈ S, 0 < (M.neighborFinset r ∩ C3 M x y1).card := by
      by_contra h; push Not at h
      have h0 : deg r = 0 := Finset.sum_eq_zero fun y' hy' => Nat.eq_zero_of_le_zero (h y' hy')
      omega
    obtain ⟨y1, hy1, hs1p⟩ := hpos1
    obtain ⟨s1, hs1⟩ := Finset.card_pos.mp hs1p
    obtain ⟨q, hq_er, hy1q⟩ := hS y1 hy1
    have hq : q ∈ L1 M x := (mem_erase.mp hq_er).2
    -- Every y' ∈ S with a neighbor of r MUST lie in B2(q) by L3_single_target_branch!
    have hall_q : ∀ y' ∈ S, 0 < (M.neighborFinset r ∩ C3 M x y').card → y' ∈ B2 M x q := by
      intro y' hy' hpos'
      obtain ⟨s', hs'⟩ := Finset.card_pos.mp hpos'
      obtain ⟨q', hq'_er, hy'q'⟩ := hS y' hy'
      have hq' : q' ∈ L1 M x := (mem_erase.mp hq'_er).2
      have hqq' : q = q' := by
        by_cases hsne : s1 = s'
        · have hy_eq : y1 = y' := C3_unique_parent (mem_biUnion.mpr ⟨q, hq, hy1q⟩)
            (mem_biUnion.mpr ⟨q', hq', hy'q'⟩) (mem_inter.mp hs1).2 (hsne ▸ (mem_inter.mp hs').2)
          by_contra hne
          exact Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hq hq' hne) hy1q (hy_eq ▸ hy'q')
        · exact L3_single_target_branch tri no4 no8 (mem_filter.mp hr).1
            (mem_filter.mp (mem_inter.mp hs1).2).1 (mem_filter.mp (mem_inter.mp hs').2).1
            hsne hq hq' hy1q hy'q'
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs').1)
            (mem_filter.mp (mem_inter.mp hs1).2).2.1 (mem_filter.mp (mem_inter.mp hs').2).2.1
      rw [hqq']; exact hy'q'
    have hdeg_eq : deg r = ∑ y' ∈ S ∩ B2 M x q, (M.neighborFinset r ∩ C3 M x y').card := by
      dsimp [deg]
      rw [← Finset.sum_subset (Finset.inter_subset_left : S ∩ B2 M x q ⊆ S)]
      intro y' hy' hnot
      by_contra hne0
      exact hnot (mem_inter.mpr ⟨hy', hall_q y' hy' (Nat.pos_of_ne_zero hne0)⟩)
    have hdeg_le : deg r ≤ (S ∩ B2 M x q).card := by
      rw [hdeg_eq]
      calc ∑ y' ∈ S ∩ B2 M x q, (M.neighborFinset r ∩ C3 M x y').card
          ≤ ∑ _y' ∈ S ∩ B2 M x q, 1 := Finset.sum_le_sum fun y' hy' => hpt y' (mem_inter.mp hy').1
        _ = (S ∩ B2 M x q).card := by simp
    have hpos2 : ∃ y2 ∈ (S ∩ B2 M x q).erase y1, 0 < (M.neighborFinset r ∩ C3 M x y2).card := by
      by_contra h; push Not at h
      have h0 : ∑ y' ∈ (S ∩ B2 M x q).erase y1, (M.neighborFinset r ∩ C3 M x y').card = 0 :=
        Finset.sum_eq_zero fun y' hy' => Nat.eq_zero_of_le_zero (h y' hy')
      have hsp := Finset.add_sum_erase (S ∩ B2 M x q) (fun y' => (M.neighborFinset r ∩ C3 M x y').card) (mem_inter.mpr ⟨hy1, hy1q⟩)
      have h1 := hpt y1 hy1
      omega
    obtain ⟨y2, hy2_er, hs2p⟩ := hpos2
    obtain ⟨s2, hs2⟩ := Finset.card_pos.mp hs2p
    exact ⟨q, hq_er, hdeg_le, y1, mem_inter.mpr ⟨hy1, hy1q⟩, y2, (mem_erase.mp hy2_er).2,
      (mem_erase.mp hy2_er).1.symm,
      ⟨s1, (mem_inter.mp hs1).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1⟩,
      ⟨s2, (mem_inter.mp hs2).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hs2).1⟩⟩
  -- Choose opaque qfn so whnf never unfolds Classical.choose
  obtain ⟨qfn, hq_full⟩ : ∃ qfn : V → V, ∀ r ∈ Stars,
      qfn r ∈ (L1 M x).erase p ∧ deg r ≤ (S ∩ B2 M x (qfn r)).card ∧
      ∃ y1 ∈ S ∩ B2 M x (qfn r), ∃ y2 ∈ S ∩ B2 M x (qfn r), y1 ≠ y2 ∧
        (∃ s1 ∈ C3 M x y1, M.Adj r s1) ∧ (∃ s2 ∈ C3 M x y2, M.Adj r s2) := by
    refine ⟨fun r => if h : r ∈ Stars then (htarget r h).choose else p, fun r hr => ?_⟩
    dsimp only; rw [dif_pos hr]; exact (htarget r hr).choose_spec
  have hq_spec : ∀ r ∈ Stars, qfn r ∈ (L1 M x).erase p ∧ deg r ≤ (S ∩ B2 M x (qfn r)).card :=
    fun r hr => ⟨(hq_full r hr).1, (hq_full r hr).2.1⟩
  have hq_inj : Set.InjOn qfn Stars := by
    intro r1 hr1 r2 hr2 heq
    by_contra hne
    have hsp1 := hq_full r1 (Finset.mem_coe.mp hr1)
    have hsp2 := hq_full r2 (Finset.mem_coe.mp hr2)
    set q := qfn r1
    have hq_er : q ∈ (L1 M x).erase p := hsp1.1
    obtain ⟨y1, hy1, y2, hy2, hy12, ⟨s1, hs1, hr1s1⟩, ⟨s2, hs2, hr1s2⟩⟩ := hsp1.2.2
    obtain ⟨z1, hz1, _, _, _, ⟨t1, ht1, hr2t1⟩, _⟩ := hsp2.2.2
    rw [← heq] at hz1
    have hr1c : r1 ∈ C3 M x y := (mem_filter.mp hr1).1
    have hr2c : r2 ∈ C3 M x y := (mem_filter.mp hr2).1
    by_cases hzy : z1 = y1
    · exact L3_single_target_or_single_source tri no4 no8 hp (mem_erase.mp hq_er).2
        hy (mem_inter.mp hy2).2 (mem_inter.mp hz1).2 (by rw [hzy]; exact hy12.symm)
        (mem_filter.mp hr1c).1 (mem_filter.mp hr2c).1 hne
        (mem_filter.mp hs2).1 (mem_filter.mp ht1).1
        (mem_filter.mp hr1c).2.1 (mem_filter.mp hr2c).2.1
        (mem_filter.mp hs2).2.1 (mem_filter.mp ht1).2.1
        hr1s2 hr2t1
    · exact L3_single_target_or_single_source tri no4 no8 hp (mem_erase.mp hq_er).2
        hy (mem_inter.mp hy1).2 (mem_inter.mp hz1).2 (Ne.symm hzy)
        (mem_filter.mp hr1c).1 (mem_filter.mp hr2c).1 hne
        (mem_filter.mp hs1).1 (mem_filter.mp ht1).1
        (mem_filter.mp hr1c).2.1 (mem_filter.mp hr2c).2.1
        (mem_filter.mp hs1).2.1 (mem_filter.mp ht1).2.1
        hr1s1 hr2t1
  calc ∑ r ∈ Stars, (deg r - 1)
      ≤ ∑ r ∈ Stars, ((S ∩ B2 M x (qfn r)).card - 1) :=
        Finset.sum_le_sum fun r hr => Nat.sub_le_sub_right (hq_spec r hr).2 1
    _ = ∑ q ∈ Stars.image qfn, ((S ∩ B2 M x q).card - 1) := (Finset.sum_image (f := fun q => (S ∩ B2 M x q).card - 1) hq_inj).symm
    _ ≤ ∑ q ∈ (L1 M x).erase p, ((S ∩ B2 M x q).card - 1) :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun r hr => (hq_spec r hr).1)




-- ============================================================
-- Graph-to-Skeleton Glue: b1_canon_bound, b1_sorted_bound, theta3_B1_e3_bound
-- ============================================================

private lemma b1_E_br_eq_sum_uv
    (no4 : ¬ cycleGraph 4 ⊑ M) {x p q : V} (hp : p ∈ L1 M x) (hq : q ∈ L1 M x) :
    E_br M x p q = ∑ u ∈ B2 M x p, ∑ v ∈ B2 M x q,
      ∑ r ∈ C3 M x u, (M.neighborFinset r ∩ C3 M x v).card := by
  unfold E_br E_u_br
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold B3
  rw [Finset.inter_biUnion, Finset.card_biUnion]
  intro v1 hv1 v2 hv2 hne
  exact Disjoint.mono inter_subset_right inter_subset_right
    (C3_pairwiseDisjoint x (mem_biUnion.mpr ⟨q, hq, hv1⟩) (mem_biUnion.mpr ⟨q, hq, hv2⟩) hne)

private lemma b1_no_c5_of_coll
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no5 : ¬ cycleGraph 5 ⊑ M)
    {x u y1 y2 r1 r2 : V}
    (hu : u ∈ L3 M x) (hy1 : y1 ∈ L2 M x) (hy2 : y2 ∈ L2 M x) (hy12 : y1 ≠ y2)
    (huy1 : M.Adj u y1) (huy2 : M.Adj u y2)
    (hr1 : r1 ∈ C3 M x y1) (hr2 : r2 ∈ C3 M x y2)
    (hu_d2 : 2 ≤ d2 M x u) (hr12 : M.Adj r1 r2) : False := by
  have hr1L3 := (mem_filter.mp hr1).1
  have hr2L3 := (mem_filter.mp hr2).1
  have hy1r1 := (mem_filter.mp hr1).2.1
  have hy2r2 := (mem_filter.mp hr2).2.1
  have hr1u : r1 ≠ u := fun h => by subst h; have := (mem_filter.mp hr1).2.2; omega
  have hr2u : r2 ≠ u := fun h => by subst h; have := (mem_filter.mp hr2).2.2; omega
  have hr1y2 : r1 ≠ y2 := fun h => by subst h; exact (mem_L3_iff.mp hr1L3).2.2 hy2
  have hr2y1 : r2 ≠ y1 := fun h => by subst h; exact (mem_L3_iff.mp hr2L3).2.2 hy1
  exact no5 (c5_of_5 tri huy1 hy1r1 hr12 hy2r2.symm huy2.symm hr1u.symm hr2y1.symm hr1y2 hr2u hy12.symm)

private lemma b1_E_uv_le_card_left
    (no4 : ¬ cycleGraph 4 ⊑ M) {x y1 y2 : V} (hy2 : y2 ∈ L2 M x) :
    ∑ r ∈ C3 M x y1, (M.neighborFinset r ∩ C3 M x y2).card ≤ (C3 M x y1).card := by
  calc ∑ r ∈ C3 M x y1, (M.neighborFinset r ∩ C3 M x y2).card
      ≤ ∑ _r ∈ C3 M x y1, 1 := Finset.sum_le_sum fun r hr =>
        Finset.card_le_one.mpr fun s1 hs1 s2 hs2 => by
          by_contra hne
          have hry2 : r ≠ y2 := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr).1).2.2 hy2
          exact L3_no_two_in_same_L2_parent no4 hne hry2
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
            ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs2).1)
            (mem_filter.mp (mem_inter.mp hs1).2).2.1
            (mem_filter.mp (mem_inter.mp hs2).2).2.1
    _ = (C3 M x y1).card := by simp

private lemma b1_E_uv_symm (x y1 y2 : V) :
    ∑ r ∈ C3 M x y1, (M.neighborFinset r ∩ C3 M x y2).card =
    ∑ s ∈ C3 M x y2, (M.neighborFinset s ∩ C3 M x y1).card :=
  sum_bipartite_edges (C3 M x y1) (C3 M x y2)

private lemma b1_u_deg_L3_le_2 (reg : M.IsRegularOfDegree 4) {x u : V}
    (hd2 : d2 M x u = 2) :
    (M.neighborFinset u ∩ L3 M x).card ≤ 2 := by
  have hdisj : Disjoint (M.neighborFinset u ∩ L3 M x) (M.neighborFinset u ∩ L2 M x) :=
    Finset.disjoint_left.mpr fun r hr1 hr2 =>
      (mem_L3_iff.mp (mem_inter.mp hr1).2).2.2 (mem_inter.mp hr2).2
  have hsub : (M.neighborFinset u ∩ L3 M x) ∪ (M.neighborFinset u ∩ L2 M x) ⊆ M.neighborFinset u :=
    Finset.union_subset inter_subset_left inter_subset_left
  have hle := card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, M.card_neighborFinset_eq_degree, reg u] at hle
  dsimp [d2] at hd2; omega

private lemma b1_u_card_C3_le_1 (no4 : ¬ cycleGraph 4 ⊑ M) {x u y : V}
    (hu3 : u ∈ L3 M x) (hyL2 : y ∈ L2 M x) :
    (M.neighborFinset u ∩ C3 M x y).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun s1 hs1 s2 hs2 => ?_
  by_contra hne
  have huy : u ≠ y := fun h => by subst h; exact (mem_L3_iff.mp hu3).2.2 hyL2
  exact L3_no_two_in_same_L2_parent no4 hne huy
    ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs1).1)
    ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs2).1)
    (mem_filter.mp (mem_inter.mp hs1).2).2.1
    (mem_filter.mp (mem_inter.mp hs2).2).2.1


private lemma b1_chunk_extract (lo hi : Nat) (umask : Nat → Nat)
    (checkPair : (Nat × Nat × Nat × List (Nat × Nat)) → Bool)
    (P : Nat → Nat → Prop)
    (hP : ∀ e, checkPair e = true → P e.1 e.2.1)
    (rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))))
    (hchk : rows.all (fun r =>
      r.2.1 == umask r.1 &&
      r.2.2.all (fun e => e.1 == r.1 && checkPair e) &&
      (r.2.2.foldl (fun acc e => if (acc / 2 ^ e.2.1) % 2 == 1 then acc else acc + 2 ^ e.2.1) 0 == r.2.1)) = true)
    (hcov : (List.range (hi - lo)).all (fun k => rows.any (fun r => r.1 == k + lo)) = true) :
    ∀ i j, lo ≤ i → i < hi → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro i j hlo hhi hj hbit
  have hmem_range : i - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
  have hany := List.all_eq_true.mp hcov (i - lo) hmem_range
  obtain ⟨r, hr_mem, hr_eq⟩ := List.any_eq_true.mp hany
  have hri : r.1 = i := by simp only [beq_iff_eq] at hr_eq; omega
  have hr_ok := List.all_eq_true.mp hchk r hr_mem
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr_ok
  obtain ⟨⟨hrmask, hre⟩, hrfold⟩ := hr_ok
  have hfold_eq : r.2.2.foldl (fun acc e => if (acc / 2 ^ e.2.1) % 2 = 1 then acc else acc + 2 ^ e.2.1) 0 = umask i := by
    rw [hrfold, hrmask, hri]
  have hex : ∃ e ∈ r.2.2, e.2.1 = j := by
    by_contra hno
    push Not at hno
    have hzero : ∀ (l : List (Nat × Nat × Nat × List (Nat × Nat))) (acc : Nat),
        (∀ e ∈ l, e.2.1 ≠ j) → (acc / 2 ^ j) % 2 = 0 →
        ((l.foldl (fun a e => if (a / 2 ^ e.2.1) % 2 = 1 then a else a + 2 ^ e.2.1) acc) / 2 ^ j) % 2 = 0 := by
      intro l
      induction l with
      | nil => intro acc _ h0; exact h0
      | cons e t ih =>
        intro acc hne h0
        apply ih _ (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        have hej : e.2.1 ≠ j := hne e (List.mem_cons_self ..)
        by_cases hb : (acc / 2 ^ e.2.1) % 2 = 1
        · simp [hb, h0]
        · have hb0 : (acc / 2 ^ e.2.1) % 2 = 0 := by have := Nat.mod_two_eq_zero_or_one (acc / 2 ^ e.2.1); omega
          simp only [hb0, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte]
          rw [b1_bit_add_pow acc e.2.1 j hb0, if_neg hej]; exact h0
    have h0 := hzero r.2.2 0 (fun e he => hno e he) (by simp)
    rw [hfold_eq] at h0; omega
  obtain ⟨e, he_mem, hej⟩ := hex
  have ⟨hei, hcp⟩ := hre e he_mem
  have he1 : e.1 = i := by rw [hei, hri]
  rw [← he1, ← hej]
  exact hP e hcp


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_0 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 0 => 0xfffffffbfffffe3fffffbe | 1 => 0xfbefffffdffffdfffeff90 | 2 => 0xffeffffbff7fffbfeeffd0 | 3 => 0xffeffffbffefff7ff6ffd0 | 4 => 0xfffffffffdfbfeefffffe0 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 0 ≤ i → i < 5 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (0, 0xfffffffbfffffe3fffffbe, [(0,1,0x80000000000d6d424e705,[(5,0x10ca66f23a460962812b58)]), (0,2,0x10c6533790024456366f45,[(5,0x80000000000d306012738)]), (0,3,0x10c653379002445636ef45,[(5,0x80000000000d346012738)]), (0,4,0x10c652244563004d276f45,[(5,0x80000000000d388f9a738)]), (0,5,0x80000000000d6df34e705,[(5,0x80000000000d3c8012738)]), (0,7,0x10c652246f46938801ae25,[]), (0,8,0x8000000000009b5b4e705,[(9,0x10c962b180499bc8e91b58)]), (0,9,0x10c652256f46938801ae25,[]), (0,10,0x10c6533790024457bd1825,[]), (0,11,0x10c6533791d236b6c1ae25,[]), (0,12,0x10c6533791d236b6d1ae25,[]), (0,13,0x10c65337ef46938801ae25,[]), (0,14,0x10c65337921bd18201ae25,[]), (0,15,0x10c6533791d2304fada225,[]), (0,16,0x8000000000009f5b4e705,[(9,0x10c96281266f23a4609f58)]), (0,17,0x10c6533790013eb6a12225,[]), (0,18,0x10c6533791d2304fadae25,[]), (0,19,0x10c6533790013eb6c1ae25,[]), (0,20,0x10c6533790013eb6d1ae25,[]), (0,21,0x10c6533791dbd1c201ae25,[]), (0,22,0x10c652244563011fbd1c25,[]), (0,23,0x10c65337921bd1c201ae25,[]), (0,24,0x10c65337900246b6c1ae25,[]), (0,25,0x10c65337900246b6d1ae25,[]), (0,26,0x10c6533791dbd20401ae25,[]), (0,27,0x10c6522004d2711fbd2225,[]), (0,28,0x10c65337921bd20401ae25,[]), (0,29,0x800000000008af7a4e705,[(9,0x80000000000d2c6009738)]), (0,33,0x10c653adc08e918201ae25,[(9,0x80000000000d408009738)]), (0,34,0x10c6533790035ef4a12225,[]), (0,35,0x10c65337900256b6c1ae25,[]), (0,36,0x10c65337900256b6d1ae25,[]), (0,37,0x10c6533791dbd28401ae25,[]), (0,38,0x10c65337ef4a1008e91825,[]), (0,39,0x10c65337921bd28401ae25,[]), (0,40,0x10c653379001349dbd2e25,[]), (0,41,0x10c6522004d2711fbd2e25,[]), (0,42,0x10c6522004d27121bd2e25,[]), (0,43,0x10c6522004d276f4c1ae25,[]), (0,44,0x10c652200d9adbc8e91825,[]), (0,45,0x10c65337921bd306012225,[]), (0,46,0x10c6522004d276f4d1ae25,[]), (0,47,0x10c652200dbadbc8e91825,[]), (0,48,0x10c65337921bd346012225,[]), (0,49,0x10c6533790035c74e91825,[]), (0,50,0x800000000008e9f34e705,[]), (0,51,0x10c652200d71d408e91825,[]), (0,52,0x10c6533791d2d20401ae25,[]), (0,53,0x8000000000009a5a4e705,[(9,0x800000000009388009738)]), (0,54,0x10c6533791d2d28401ae25,[]), (0,55,0x10c6533791d2d2c6012225,[]), (0,56,0x10c65337900134b4c1ae25,[]), (0,57,0x10c65337900134b4d1ae25,[]), (0,59,0x8000000000009b534e705,[]), (0,60,0x8000000000009f534e705,[]), (0,61,0x800000000008af534e705,[]), (0,62,0x10c652200d9a9bc8e91825,[]), (0,63,0x10c652200dba9bc8e91825,[]), (0,64,0x10c652246a86938801ae25,[]), (0,65,0x8000000000009a9a4e705,[(9,0x80000000000a408009738)]), (0,66,0x10c652256a86938801ae25,[]), (0,67,0x10c6522004d271214d2e25,[]), (0,68,0x10c6533791d23534c1ae25,[]), (0,69,0x10c6533791d23534d1ae25,[]), (0,70,0x10c6533791d5d20401ae25,[]), (0,71,0x8000000000009eba4e705,[(9,0x80000000000aba4609738)]), (0,72,0x10c6533791d5d28401ae25,[]), (0,73,0x10c653379001349d5d2e25,[]), (0,74,0x10c6522004d27574c1ae25,[]), (0,75,0x10c6522004d27574d1ae25,[]), (0,76,0x80000000000d59f34e705,[(5,0x80000000000b3c8012738)]), (0,77,0x10c65337db46938801ae25,[]), (0,78,0x10c6533790013eaca12225,[]), (0,79,0x10c6522004d2711f6d2e25,[]), (0,80,0x10c65337900255b4c1ae25,[]), (0,81,0x10c65337900255b4d1ae25,[]), (0,82,0x10c6533790024456365f45,[(5,0x80000000000bc08f9a738)]), (0,83,0x10c6533791d236aec1ae25,[]), (0,84,0x10c6533790013eaec1ae25,[]), (0,85,0x10c65337900246aec1ae25,[]), (0,86,0x10c653abc08e918201ae25,[(9,0x80000000000bb06b89738)]), (0,87,0x10c65337900256aec1ae25,[])]),
    (1, 0xfbefffffdffffdfffeff90, [(1,4,0x10c65424cde4004d276f45,[(5,0x80000000000d388012b38)]), (1,7,0x10c654246f46938801ae25,[]), (1,8,0x10c65424ef46938801ae25,[]), (1,9,0x8000000000009b5b56705,[(10,0x10c962b180499bc8e91b58)]), (1,10,0x10c65424cde4748dadae25,[]), (1,11,0x10c6542011d236b6c1ae25,[]), (1,12,0x10c6542011d236b6d1ae25,[]), (1,13,0x10c65424cdfbd18201ae25,[]), (1,14,0x10c6542445630121bd1825,[]), (1,15,0x10c6542011d2304fada225,[]), (1,17,0x8000000000009f5b56705,[(10,0x10c96281266f23a4609f58)]), (1,18,0x10c6542011d2304fadae25,[]), (1,19,0x10c65424cde400d9bd1c25,[]), (1,20,0x10c65424cde400dbbd1c25,[]), (1,21,0x10c654244563011dbd1c25,[]), (1,22,0x10c65424cdfbd1c201ae25,[]), (1,23,0x10c6542445630121bd1c25,[]), (1,24,0x10c65424cde400d9bd2225,[]), (1,25,0x10c65424cde400dbbd2225,[]), (1,26,0x10c654246b6e918201ae25,[]), (1,27,0x10c6542004d2711fbd2225,[]), (1,28,0x10c6542004d27121bd2225,[]), (1,29,0x10c65424eb6b1808e91825,[]), (1,30,0x10c6542011f34eb6c1ae25,[]), (1,31,0x10c6542011f34eb6d1ae25,[]), (1,32,0x10c65424eb6e918201ae25,[]), (1,34,0x800000000008af7a56705,[(10,0x80000000000d2c6009738)]), (1,35,0x10c655adb06023e6912225,[(10,0x80000000000d306b89738)]), (1,36,0x10c655adb46023e6912225,[(10,0x80000000000d346b89738)]), (1,37,0x10c655adb88f9a4401ae25,[(10,0x80000000000d3a4609738)]), (1,38,0x10c655adbc8e918201ae25,[(10,0x80000000000d3c8009738)]), (1,39,0x10c655adc08f9a4401ae25,[(10,0x80000000000d408009738)]), (1,40,0x10c65424cde476f4b18025,[]), (1,41,0x10c6542004d2711fbd2e25,[]), (1,42,0x10c6542004d27121bd2e25,[]), (1,43,0x10c6542004d276f4c1ae25,[]), (1,44,0x10c654200d9adbc8e91825,[]), (1,45,0x10c65424cde486f4c1ae25,[]), (1,46,0x10c6542004d276f4d1ae25,[]), (1,47,0x10c654200dbadbc8e91825,[]), (1,48,0x10c65424cde486f4d1ae25,[]), (1,49,0x10c65424cde4004d276a25,[]), (1,50,0x10c654200d71d3c8e91825,[]), (1,51,0x10c654200d71d408e91825,[]), (1,52,0x10c65424cde4004d2d2225,[]), (1,54,0x8000000000009a5a56705,[(10,0x800000000009388009738)]), (1,55,0x10c65424cde4004d2d2e25,[]), (1,56,0x10c65424cde474b4c1ae25,[]), (1,57,0x10c65424cde474b4d1ae25,[]), (1,58,0x80000000000d4d2256705,[(5,0x800000000009bc8012b38)]), (1,59,0x10c65424cf46938801ae25,[]), (1,60,0x10c654244563011f3d1c25,[]), (1,61,0x10c6542004d2711f3d2e25,[]), (1,62,0x10c654200d9a9bc8e91825,[]), (1,63,0x10c654200dba9bc8e91825,[]), (1,64,0x10c654246a86938801ae25,[]), (1,65,0x10c65424ea86938801ae25,[]), (1,66,0x8000000000009a9a56705,[(10,0x80000000000a408009738)]), (1,67,0x10c6542004d271214d2e25,[]), (1,68,0x10c65424cde48534c1ae25,[]), (1,69,0x10c65424cde48534d1ae25,[]), (1,70,0x10c654246aae918201ae25,[]), (1,71,0x10c65424eaae918201ae25,[]), (1,72,0x8000000000009eba56705,[(10,0x80000000000aba4609738)]), (1,73,0x10c6542011d2304f5d2e25,[]), (1,74,0x10c6542004d27574c1ae25,[]), (1,75,0x10c6542004d27574d1ae25,[]), (1,77,0x8000000000009b5656705,[]), (1,78,0x8000000000009f5656705,[]), (1,79,0x800000000008af5656705,[]), (1,80,0x10c6556d306023e6912225,[]), (1,81,0x10c6556d346023e6912225,[]), (1,83,0x10c6542011d236aec1ae25,[]), (1,84,0x10c65424456301217d1c25,[]), (1,85,0x10c6542004d271217d2225,[]), (1,86,0x10c6542011f34eaec1ae25,[]), (1,87,0x10c655abc08f9a4401ae25,[(10,0x80000000000bb06b89738)])]),
    (2, 0xffeffffbff7fffbfeeffd0, [(2,4,0x10c65835c502004d276f45,[(5,0x80000000000d38801b338)]), (2,6,0x10c65835c5024cde486f45,[(5,0x80000000000d40801b338)]), (2,7,0x10c6583011f34891bd1825,[]), (2,8,0x10c6583011d236b6912225,[]), (2,9,0x10c6583011d236b6a12225,[]), (2,10,0x10c65835ef469388012225,[]), (2,11,0x8000000000009b5b66705,[(12,0x10c962b180499bc8e91b58)]), (2,12,0x10c65836ef469388012225,[]), (2,13,0x10c6583004dadbe6912225,[]), (2,14,0x10c6583009337921bd1825,[]), (2,15,0x10c6583011d2304fada225,[]), (2,17,0x10c6583011f34895bd1c25,[]), (2,18,0x10c6583011d2304fadae25,[]), (2,19,0x8000000000009f5b66705,[(12,0x10c96281266f23a4609f58)]), (2,21,0x10c658300933791dbd1c25,[]), (2,22,0x10c6583004fadbe6912225,[]), (2,23,0x10c6583009337921bd1c25,[]), (2,24,0x800000000008a35b66705,[(12,0x80000000000d204009738)]), (2,25,0x10c65836ef481008e91825,[]), (2,26,0x10c658300933791dbd2225,[]), (2,27,0x10c6583004d2711fbd2225,[]), (2,28,0x10c6583009337921bd2225,[]), (2,29,0x10c65835ef499bc8012225,[]), (2,31,0x10c65836ef499bc8012225,[]), (2,32,0x10c6583004d276f4912225,[]), (2,33,0x10c65830093adc08e91825,[]), (2,34,0x10c6583011f34895adae25,[]), (2,35,0x10c659bd28499bc801ae25,[(12,0x80000000000d284889738)]), (2,36,0x10c65836ef4a1008e91825,[]), (2,37,0x10c6583004d276f4a12225,[]), (2,38,0x10c65830095adbc8e91825,[]), (2,39,0x10c65830095adc08e91825,[]), (2,40,0x10c658300933791dbd2e25,[]), (2,41,0x10c6583004d2711fbd2e25,[]), (2,42,0x10c6583009337921bd2e25,[]), (2,43,0x10c659adb88f9a4401ae25,[(12,0x80000000000d3a4609738)]), (2,44,0x10c659adbc8e918201ae25,[(12,0x80000000000d3c8009738)]), (2,45,0x10c659adc08f9a4401ae25,[(12,0x80000000000d408009738)]), (2,46,0x10c65836eb6e23e6912225,[]), (2,48,0x10c65836eb7023e6912225,[]), (2,49,0x10c65835c74e23e6910025,[]), (2,50,0x10c658300911d3c8e91825,[]), (2,51,0x10c658300911d408e91825,[]), (2,52,0x10c658300933791d2d2225,[]), (2,53,0x10c65835c5024ea4e20025,[]), (2,54,0x10c6583011f34895a91825,[]), (2,55,0x10c658300933791d2d2e25,[]), (2,56,0x8000000000009a5a66705,[(12,0x800000000009388009738)]), (2,57,0x10c65836ea4e23e6912225,[]), (2,59,0x10c6583011d236a6912225,[]), (2,60,0x10c65835c502011f3d1c25,[]), (2,61,0x10c6583004d2711f3d2e25,[]), (2,62,0x10c659a9bc8e918201ae25,[(12,0x800000000009a44889738)]), (2,63,0x10c65836ea691008e91825,[]), (2,64,0x10c65830093379214d2225,[]), (2,65,0x10c6583011d23534912225,[]), (2,66,0x10c6583011d23534a12225,[]), (2,67,0x10c65830093379214d2e25,[]), (2,68,0x8000000000009a9a66705,[(12,0x80000000000a408009738)]), (2,69,0x10c65836ea9023e6912225,[]), (2,70,0x10c658300933791d5d2225,[]), (2,71,0x10c6583004d27574912225,[]), (2,72,0x10c6583004d27574a12225,[]), (2,73,0x10c658300933791d5d2e25,[]), (2,74,0x8000000000009eba66705,[(12,0x80000000000aba4609738)]), (2,75,0x10c65836eaae23e6912225,[]), (2,77,0x10c6583011d236aca12225,[]), (2,78,0x10c6583004fab3e6912225,[]), (2,79,0x10c6583004d2711f6d2e25,[]), (2,80,0x10c659ab28499bc801ae25,[(12,0x80000000000b284889738)]), (2,81,0x10c65836eaca1008e91825,[]), (2,82,0x10c65835c5024cde485f45,[(5,0x4000000000000000bb338)]), (2,83,0x8000000000009b5766705,[]), (2,84,0x8000000000009f5766705,[]), (2,85,0x800000000008a35766705,[]), (2,86,0x10c65830093abc08e91825,[]), (2,87,0x10c6597d28499bc801ae25,[])]),
    (3, 0xffeffffbffefff7ff6ffd0, [(3,4,0x10c65a35c502004d276f45,[(5,0x80000000000d38801b738)]), (3,6,0x10c65a35c5024cde486f45,[(5,0x80000000000d40801b738)]), (3,7,0x10c65a3011f34891bd1825,[]), (3,8,0x10c65a3011d236b6912225,[]), (3,9,0x10c65a3011d236b6a12225,[]), (3,10,0x10c65a35ef469388012225,[]), (3,11,0x10c65a366f469388012225,[]), (3,12,0x8000000000009b5b6e705,[(13,0x10c962b180499bc8e91b58)]), (3,13,0x10c65a3004dadbe6912225,[]), (3,14,0x10c65a3009337921bd1825,[]), (3,15,0x10c65a3011d2304fada225,[]), (3,17,0x10c65a3011f34895bd1c25,[]), (3,18,0x10c65a3011d2304fadae25,[]), (3,20,0x8000000000009f5b6e705,[(13,0x10c96281266f23a4609f58)]), (3,21,0x10c65a300933791dbd1c25,[]), (3,22,0x10c65a3004fadbe6912225,[]), (3,23,0x10c65a3009337921bd1c25,[]), (3,24,0x10c65a366f481008e91825,[]), (3,25,0x800000000008a35b6e705,[(13,0x80000000000d204009738)]), (3,26,0x10c65a300933791dbd2225,[]), (3,27,0x10c65a3004d2711fbd2225,[]), (3,28,0x10c65a3009337921bd2225,[]), (3,29,0x10c65a35ef499bc8012225,[]), (3,30,0x10c65a366f499bc8012225,[]), (3,32,0x10c65a3004d276f4912225,[]), (3,33,0x10c65a30093adc08e91825,[]), (3,34,0x10c65a3011f34895adae25,[]), (3,35,0x10c65a366f4a1008e91825,[]), (3,36,0x10c65bbd28499bc801ae25,[(13,0x80000000000d284889738)]), (3,37,0x10c65a3004d276f4a12225,[]), (3,38,0x10c65a30095adbc8e91825,[]), (3,39,0x10c65a30095adc08e91825,[]), (3,40,0x10c65a300933791dbd2e25,[]), (3,41,0x10c65a3004d2711fbd2e25,[]), (3,42,0x10c65a3009337921bd2e25,[]), (3,43,0x10c65a366b6e23e6912225,[]), (3,45,0x10c65a366b7023e6912225,[]), (3,46,0x10c65badb88f9a4401ae25,[(13,0x80000000000d3a4609738)]), (3,47,0x10c65badbc8e918201ae25,[(13,0x80000000000d3c8009738)]), (3,48,0x10c65badc08f9a4401ae25,[(13,0x80000000000d408009738)]), (3,49,0x10c65a35c74e23e6910025,[]), (3,50,0x10c65a300911d3c8e91825,[]), (3,51,0x10c65a300911d408e91825,[]), (3,52,0x10c65a300933791d2d2225,[]), (3,53,0x10c65a35c5024ea4e20025,[]), (3,54,0x10c65a3011f34895a91825,[]), (3,55,0x10c65a300933791d2d2e25,[]), (3,56,0x10c65a366a4e23e6912225,[]), (3,57,0x8000000000009a5a6e705,[(13,0x800000000009388009738)]), (3,59,0x10c65a3011d236a6912225,[]), (3,60,0x10c65a35c502011f3d1c25,[]), (3,61,0x10c65a3004d2711f3d2e25,[]), (3,62,0x10c65a366a691008e91825,[]), (3,63,0x10c65ba9bc8e918201ae25,[(13,0x800000000009a44889738)]), (3,64,0x10c65a30093379214d2225,[]), (3,65,0x10c65a3011d23534912225,[]), (3,66,0x10c65a3011d23534a12225,[]), (3,67,0x10c65a30093379214d2e25,[]), (3,68,0x10c65a366a9023e6912225,[]), (3,69,0x8000000000009a9a6e705,[(13,0x80000000000a408009738)]), (3,70,0x10c65a300933791d5d2225,[]), (3,71,0x10c65a3004d27574912225,[]), (3,72,0x10c65a3004d27574a12225,[]), (3,73,0x10c65a300933791d5d2e25,[]), (3,74,0x10c65a366aae23e6912225,[]), (3,75,0x8000000000009eba6e705,[(13,0x80000000000aba4609738)]), (3,77,0x10c65a3011d236aca12225,[]), (3,78,0x10c65a3004fab3e6912225,[]), (3,79,0x10c65a3004d2711f6d2e25,[]), (3,80,0x10c65a366aca1008e91825,[]), (3,81,0x10c65bab28499bc801ae25,[(13,0x80000000000b284889738)]), (3,82,0x80000000000d5d836e705,[(5,0x80000000000bc0801b738)]), (3,83,0x10c65a365f469388012225,[]), (3,84,0x10c65a30093379217d1c25,[]), (3,85,0x10c65a30093379217d2225,[]), (3,86,0x10c65a365f499bc8012225,[]), (3,87,0x10c65a30095abc08e91825,[])]),
    (4, 0xfffffffffdfbfeefffffe0, [(4,5,0x80000000000d6de476705,[(5,0x10cba460806b8a0499bf58)]), (4,6,0x80000000000d6e0476705,[(5,0x10cba46096281266f24358)]), (4,7,0x10c65c47cd22004dada225,[]), (4,8,0x10c65d236b699bc801ae25,[]), (4,9,0x10c65c400d714095bd1825,[]), (4,10,0x10c65c47cd22004dadae25,[]), (4,11,0x10c65c40091158d9bd1825,[]), (4,12,0x10c65c40091158dbbd1825,[]), (4,13,0x10c65d236b6f9a4401ae25,[]), (4,14,0x10c65d236b7023e6912225,[]), (4,15,0x10c65d2304fada0401ae25,[]), (4,16,0x10c65d2304fada4401ae25,[]), (4,17,0x10c65d2304fada8401ae25,[]), (4,18,0x10c65c47cd22004fadae25,[]), (4,19,0x10c65d2304fadb06012225,[]), (4,20,0x10c65d2304fadb46012225,[]), (4,21,0x8000000000009f5b76705,[(14,0x10c96281266f23a4609f58)]), (4,22,0x10c65d2304fadbc801ae25,[]), (4,23,0x10c65d2304fadc0801ae25,[]), (4,24,0x10c65d23040246b6c1ae25,[]), (4,25,0x10c65d23040246b6d1ae25,[]), (4,26,0x800000000008a35b76705,[(14,0x80000000000d204009738)]), (4,27,0x10c65d2304024cdfbd2225,[]), (4,29,0x10c65d2304047cd3adae25,[]), (4,30,0x10c65d2304024eb6c1ae25,[]), (4,31,0x10c65d2304024eb6d1ae25,[]), (4,33,0x10c65d23040486f4912225,[]), (4,34,0x10c65d2304035ef4a12225,[]), (4,35,0x10c65d23040256b6c1ae25,[]), (4,36,0x10c65d23040256b6d1ae25,[]), (4,37,0x10c65dbd28499bc801ae25,[(14,0x80000000000d284889738)]), (4,38,0x10c65d2304047ef4a12225,[]), (4,39,0x10c65d23040486f4a12225,[]), (4,40,0x800000000008af5b76705,[(14,0x80000000000d2c6009738)]), (4,41,0x10c65d2304024cdfbd2e25,[]), (4,43,0x10c65dbd306023e6912225,[(14,0x80000000000d306b89738)]), (4,44,0x10c65c4009337ef4c1ae25,[]), (4,45,0x10c65d23040486f4c1ae25,[]), (4,46,0x10c65dbd346023e6912225,[(14,0x80000000000d346b89738)]), (4,47,0x10c65c4009337ef4d1ae25,[]), (4,48,0x10c65d23040486f4d1ae25,[]), (4,50,0x800000000008e9e476705,[]), (4,51,0x800000000008ea0476705,[]), (4,52,0x800000000008a35276705,[]), (4,53,0x10c65c47cd3a918201ae25,[]), (4,54,0x10c65d2d28499bc801ae25,[]), (4,55,0x800000000008af5276705,[]), (4,56,0x10c65d2d306023e6912225,[]), (4,57,0x10c65d2d346023e6912225,[]), (4,58,0x80000000000d4de476705,[(5,0x800000000009a44023b38)]), (4,59,0x10c65c400d7140933d1825,[]), (4,60,0x10c65d2304fa9bc801ae25,[]), (4,61,0x10c65d2304035ea6912225,[]), (4,62,0x10c65d2304047cf4c1ae25,[]), (4,63,0x10c65d2304047cf4d1ae25,[]), (4,64,0x10c65c47cd22004d4d2225,[]), (4,65,0x10c65d2353499bc801ae25,[]), (4,66,0x10c65d2304048534a12225,[]), (4,67,0x10c65c47cd22004d4d2e25,[]), (4,68,0x10c65d2304048534c1ae25,[]), (4,69,0x10c65d2304048534d1ae25,[]), (4,70,0x800000000008a35576705,[]), (4,71,0x10c65d2304f5d24401ae25,[]), (4,72,0x10c65d5d28499bc801ae25,[]), (4,73,0x800000000008af5576705,[]), (4,74,0x10c65d5d306023e6912225,[]), (4,75,0x10c65d5d346023e6912225,[]), (4,76,0x80000000000d59e476705,[(5,0x80000000000b284023b38)]), (4,77,0x10c65d236acf9a4401ae25,[]), (4,78,0x10c65d2304fab3c801ae25,[]), (4,79,0x10c65d2304024cdf6d2e25,[]), (4,80,0x10c65c4009337db4c1ae25,[]), (4,81,0x10c65c4009337db4d1ae25,[]), (4,82,0x80000000000d5e0476705,[(5,0x80000000000bb06023b38)]), (4,83,0x10c65d236af023e6912225,[]), (4,84,0x10c65d2304fabc0801ae25,[]), (4,85,0x10c65d23040246aec1ae25,[]), (4,86,0x10c65d2304024eaec1ae25,[]), (4,87,0x10c65d23040256aec1ae25,[])])
  ]
  exact b1_chunk_extract 0 5 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_1 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 5 => 0xfcefff3bfb6fa7ff5bbfc0 | 6 => 0xfffffffffffffdf7dfff80 | 7 => 0xfffffeffefffffefffc700 | 8 => 0xfffffdf7d1ffe5dfe5ba00 | 9 => 0xf7dffffffffffffcff0400 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 5 ≤ i → i < 10 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (5, 0xfcefff3bfb6fa7ff5bbfc0, [(5,6,0x80000000000d6e047e705,[(5,0x10cbe691222509a4e24358)]), (5,7,0x10c65e4748dada0401ae25,[]), (5,8,0x10c65f34ef46938801ae25,[]), (5,9,0x10c65e4748dada8401ae25,[]), (5,10,0x10c65f348804748dadae25,[]), (5,11,0x10c65f34880136b6c1ae25,[]), (5,12,0x10c65f34880136b6d1ae25,[]), (5,13,0x8000000000009b5b7e705,[(15,0x10c962b180499bc8e91b58)]), (5,15,0x10c65f34891bd1c201ae25,[]), (5,16,0x10c65e4748c13eb6912225,[]), (5,17,0x10c65f34895bd1c201ae25,[]), (5,19,0x10c65f3488013eb6c1ae25,[]), (5,20,0x10c65f3488013eb6d1ae25,[]), (5,22,0x8000000000009f5b7e705,[(15,0x10c96281266f23a4609f58)]), (5,24,0x10c65e4748c100d9bd2225,[]), (5,25,0x10c65e4748c100dbbd2225,[]), (5,26,0x10c65f34891adb8801ae25,[]), (5,27,0x800000000008a35b7e705,[(15,0x80000000000d204009738)]), (5,28,0x10c65f34891adc0801ae25,[]), (5,29,0x10c65e4748c10093adae25,[]), (5,30,0x10c65f34eb6c1808e91825,[]), (5,31,0x10c65f34eb6d1808e91825,[]), (5,32,0x10c65f34eb6e918201ae25,[]), (5,33,0x10c65e486f491222b18025,[]), (5,34,0x10c65e4748c10095adae25,[]), (5,37,0x10c65f34895adb8801ae25,[]), (5,39,0x10c65f34895adc0801ae25,[]), (5,40,0x10c65f348801349dbd2e25,[]), (5,41,0x800000000008af5b7e705,[(15,0x80000000000d2c6009738)]), (5,42,0x10c65f3489115eb7020025,[]), (5,43,0x10c65e4004d276f4c1ae25,[]), (5,45,0x10c65f34880486f4c1ae25,[]), (5,46,0x10c65e4004d276f4d1ae25,[]), (5,48,0x10c65f34880486f4d1ae25,[]), (5,49,0x800000000008e9c47e705,[]), (5,51,0x800000000008ea047e705,[]), (5,52,0x10c65f34891a938801ae25,[]), (5,53,0x10c65e400d714093a91825,[]), (5,54,0x10c65f34895a938801ae25,[]), (5,55,0x10c65f3489115ea4e20025,[]), (5,56,0x10c65f34880474b4c1ae25,[]), (5,57,0x10c65f34880474b4d1ae25,[]), (5,59,0x8000000000009b537e705,[]), (5,60,0x8000000000009f537e705,[]), (5,61,0x800000000008af537e705,[]), (5,64,0x10c65f34891aa40801ae25,[]), (5,65,0x10c65f34ea86938801ae25,[]), (5,66,0x10c65f34895aa40801ae25,[]), (5,67,0x10c65f348804748d4d2e25,[]), (5,68,0x10c65f3488048534c1ae25,[]), (5,69,0x10c65f3488048534d1ae25,[]), (5,70,0x10c65f34891aab8801ae25,[]), (5,71,0x10c65f34eaae918201ae25,[]), (5,72,0x10c65f34895aab8801ae25,[]), (5,73,0x10c65f348801349d5d2e25,[]), (5,74,0x10c65e4004d27574c1ae25,[]), (5,75,0x10c65e4004d27574d1ae25,[]), (5,77,0x8000000000009b567e705,[]), (5,78,0x8000000000009f567e705,[]), (5,79,0x800000000008af567e705,[]), (5,82,0x80000000000d5e047e705,[(5,0x80000000000bb06023f38)]), (5,83,0x10c65f34880136aec1ae25,[]), (5,84,0x10c65f3488013eaec1ae25,[]), (5,85,0x10c65f34891abc0801ae25,[]), (5,86,0x10c65f34eaec1808e91825,[]), (5,87,0x10c65f34895abc0801ae25,[])]),
    (6, 0xfffffffffffffdf7dfff80, [(6,7,0x10c6604748dada0401ae25,[]), (6,8,0x10c6604748dada4401ae25,[]), (6,9,0x10c6604748dada8401ae25,[]), (6,10,0x10c66047cd22004dadae25,[]), (6,11,0x10c6604748dadb06012225,[]), (6,12,0x10c6604748dadb46012225,[]), (6,13,0x10c6604748dadbe6912225,[]), (6,14,0x8000000000009b5b86705,[(16,0x10c962b180499bc8e91b58)]), (6,15,0x10c66047cd22004fada225,[]), (6,16,0x10c66047cd3bd1c201ae25,[]), (6,17,0x10c6604748c13eb6a12225,[]), (6,18,0x10c66047cd22004fadae25,[]), (6,19,0x10c6604748c13eb6c1ae25,[]), (6,20,0x10c6604748c13eb6d1ae25,[]), (6,22,0x10c6604004fadbe6912225,[]), (6,23,0x8000000000009f5b86705,[(16,0x10c96281266f23a4609f58)]), (6,24,0x10c66047cd2246b6c1ae25,[]), (6,25,0x10c66047cd2246b6d1ae25,[]), (6,26,0x10c660400d7146b6e91825,[]), (6,28,0x800000000008a35b86705,[(16,0x80000000000d204009738)]), (6,29,0x10c6604748c10093adae25,[]), (6,30,0x10c66047cd3adb06012225,[]), (6,31,0x10c66047cd3adb46012225,[]), (6,32,0x10c6604004d276f4912225,[]), (6,34,0x10c6604748c10095adae25,[]), (6,35,0x10c66047cd2256b6c1ae25,[]), (6,36,0x10c66047cd2256b6d1ae25,[]), (6,37,0x10c6604004d276f4a12225,[]), (6,38,0x10c66047ef4a1222b18025,[]), (6,39,0x10c661bd28499bc801ae25,[(16,0x80000000000d284889738)]), (6,40,0x10c6604009115eb6e91825,[]), (6,41,0x10c660400d7adbe6912225,[]), (6,42,0x800000000008af5b86705,[(16,0x80000000000d2c6009738)]), (6,43,0x10c6604004d276f4c1ae25,[]), (6,44,0x10c6604009337ef4c1ae25,[]), (6,45,0x10c661bd306023e6912225,[(16,0x80000000000d306b89738)]), (6,46,0x10c6604004d276f4d1ae25,[]), (6,47,0x10c6604009337ef4d1ae25,[]), (6,48,0x10c661bd346023e6912225,[(16,0x80000000000d346b89738)]), (6,49,0x800000000008e9c486705,[]), (6,50,0x800000000008e9e486705,[]), (6,51,0x10c661a8a0499bc8e91825,[(16,0x400000000000000089738)]), (6,52,0x10c66047cd22004d2d2225,[]), (6,53,0x10c66047cd3a918201ae25,[]), (6,54,0x10c660400d714095a91825,[]), (6,55,0x10c66047cd22004d2d2e25,[]), (6,56,0x10c66040091158d9a91825,[]), (6,57,0x10c66040091158dba91825,[]), (6,58,0x80000000000d4de486705,[(5,0x800000000009a44024338)]), (6,59,0x10c6604748da9a4401ae25,[]), (6,60,0x10c6604748c13ea6912225,[]), (6,61,0x10c6604748c100933d2e25,[]), (6,62,0x10c66047cf4c1ae2810025,[]), (6,63,0x10c66047cf4d1ae2810025,[]), (6,64,0x800000000008a35486705,[]), (6,65,0x10c6604748d4d24401ae25,[]), (6,66,0x10c6614d28499bc801ae25,[]), (6,67,0x800000000008af5486705,[]), (6,68,0x10c6614d306023e6912225,[]), (6,69,0x10c6614d346023e6912225,[]), (6,70,0x10c66047cd22004f5d2225,[]), (6,71,0x10c66047cd3aa9c201ae25,[]), (6,72,0x10c6604004d27574a12225,[]), (6,73,0x10c66047cd22004f5d2e25,[]), (6,74,0x10c6604004d27574c1ae25,[]), (6,75,0x10c6604004d27574d1ae25,[]), (6,76,0x80000000000d59e486705,[(5,0x80000000000b284024338)]), (6,77,0x10c6604748dab28401ae25,[]), (6,78,0x10c6604748c13eaca12225,[]), (6,79,0x10c6604748c100956d2e25,[]), (6,80,0x10c6604009337db4c1ae25,[]), (6,81,0x10c6604009337db4d1ae25,[]), (6,82,0x10c66047cd224456365f45,[(5,0x4000000000000000bc338)]), (6,83,0x8000000000009b5786705,[]), (6,84,0x8000000000009f5786705,[]), (6,85,0x800000000008a35786705,[]), (6,86,0x10c66047cd3abb06012225,[]), (6,87,0x10c66047cd2256aec1ae25,[])]),
    (7, 0xfffffeffefffffefffc700, [(7,8,0x80000000000d6d2246706,[(6,0x10ca22b180269388f9a758)]), (7,9,0x80000000000d6d4246706,[(6,0x10ca22509a4e23e6912b58)]), (7,10,0x80000000000d6d7146706,[(6,0x80000000000d2c6012338)]), (7,14,0x10c651158c024cde486f46,[(6,0x80000000000d408012338)]), (7,15,0x8000000000009f5b46706,[(8,0x10c9a4e23e691222509f58)]), (7,16,0x10c6511284fada66f23a46,[]), (7,17,0x10c6511284fada84023a46,[]), (7,18,0x10c6511284fadac6023a46,[]), (7,19,0x10c6511284fadb06023a46,[]), (7,20,0x10c6511284fadb46023a46,[]), (7,21,0x10c650200d71284fadba46,[]), (7,22,0x10c651158c013eb6f23a46,[]), (7,23,0x10c651158c013eb7023a46,[]), (7,24,0x10c651adb0601266f23a46,[(8,0x80000000000d306009b38)]), (7,25,0x10c651adb4601266f23a46,[(8,0x80000000000d346009b38)]), (7,26,0x8000000000093b7a46706,[(8,0x80000000000d388009b38)]), (7,27,0x10c651adbe691006b89426,[(8,0x80000000000d3c8e91b38)]), (7,29,0x10c650200d7bd266f23a46,[]), (7,30,0x10c651158d9bd266f23a46,[]), (7,31,0x10c651158dbbd266f23a46,[]), (7,32,0x10c651158c047cd3adba46,[]), (7,33,0x10c651158c024eb7023a46,[]), (7,34,0x10c65115ef4a1266f23a46,[]), (7,35,0x10c651158d9bd284023a46,[]), (7,36,0x10c651158dbbd284023a46,[]), (7,37,0x10c650256b6e2006b89426,[]), (7,38,0x10c651158c0256b6f23a46,[]), (7,39,0x10c651158c0256b7023a46,[]), (7,40,0x10c65024cde400d7adba46,[]), (7,41,0x10c6502004b15eb6f23a46,[]), (7,42,0x10c6502004b15eb7023a46,[]), (7,43,0x10c6502004b158d9adba46,[]), (7,44,0x10c65112840366b6f23a46,[]), (7,45,0x10c65112840366b7023a46,[]), (7,46,0x10c6502004b158dbadba46,[]), (7,47,0x10c6511284036eb6f23a46,[]), (7,48,0x10c6511284036eb7023a46,[]), (7,49,0x8000000000093b5146706,[]), (7,50,0x10c65024cdfa8ac6023a46,[]), (7,51,0x10c65024cde486a2b18026,[]), (7,53,0x800000000009692246706,[]), (7,54,0x800000000009694246706,[]), (7,55,0x800000000009697146706,[]), (7,56,0x10c6502011d2d306b89426,[]), (7,57,0x10c6502011d2d346b89426,[]), (7,58,0x10c650200d712ea6f23a46,[]), (7,59,0x80000000000d4d2246706,[(6,0x800000000009bc8012338)]), (7,60,0x10c651158c013ea6f23a46,[]), (7,61,0x10c6502004b15ea6f23a46,[]), (7,62,0x10c65112840366a6f23a46,[]), (7,63,0x10c6511284036ea6f23a46,[]), (7,65,0x80000000000a692246706,[]), (7,66,0x80000000000a694246706,[]), (7,67,0x80000000000a697146706,[]), (7,68,0x10c65112840366a9023a46,[]), (7,69,0x10c6511284036ea9023a46,[]), (7,70,0x8000000000093aba46706,[(8,0x80000000000ab88009b38)]), (7,71,0x10c651158c047cd3aaba46,[]), (7,72,0x10c6511284f5d284023a46,[]), (7,73,0x10c65024cde400d7aaba46,[]), (7,74,0x10c6502004b158d9aaba46,[]), (7,75,0x10c6502004b158dbaaba46,[]), (7,76,0x10c650200d712eacf23a46,[]), (7,77,0x80000000000d594246706,[(6,0x80000000000b3e6912338)]), (7,78,0x10c651158c013eacf23a46,[]), (7,79,0x10c6502004b15eacf23a46,[]), (7,80,0x10c65112840366acf23a46,[]), (7,81,0x10c6511284036eacf23a46,[]), (7,82,0x10c650200d712eaf023a46,[]), (7,83,0x10c651158c024cde485f46,[(6,0x80000000000bb06b8a338)]), (7,84,0x10c651158c013eaf023a46,[]), (7,85,0x10c651abb0601266f23a46,[(8,0x80000000000bc08e91b38)]), (7,86,0x10c651158c024eaf023a46,[]), (7,87,0x10c651158c0256af023a46,[])]),
    (8, 0xfffffdf7d1ffe5dfe5ba00, [(8,9,0x80000000000d6d424e706,[(6,0x10ca66f23a460962812b58)]), (8,11,0x10c6533790024456366f46,[(6,0x80000000000d306012738)]), (8,12,0x10c653379002445636ef46,[(6,0x80000000000d346012738)]), (8,13,0x80000000000d6df34e706,[(6,0x80000000000d3c8012738)]), (8,15,0x10c6533790035c51bd1c26,[]), (8,16,0x8000000000009f5b4e706,[(9,0x10c9a4e23e691222509f58)]), (8,18,0x10c65224457bd1c2023a46,[]), (8,21,0x10c652200d71284fadba46,[]), (8,22,0x10c6522444a13eb6f23a46,[]), (8,23,0x10c6522444a13eb7023a46,[]), (8,24,0x10c65337900366f4889426,[]), (8,25,0x10c6533790036ef4889426,[]), (8,26,0x10c6533790035c51adba46,[]), (8,27,0x10c652200d7146b6f23a46,[]), (8,28,0x10c652200d7146b7023a46,[]), (8,30,0x10c653adb06b8a04023a46,[(9,0x80000000000d306009b38)]), (8,31,0x10c653adb46b8a04023a46,[(9,0x80000000000d346009b38)]), (8,32,0x8000000000093b7a4e706,[(9,0x80000000000d388009b38)]), (8,34,0x10c652256b6b8942023a46,[]), (8,37,0x10c652256b6e2006b89426,[]), (8,38,0x10c652256b6f2006b89426,[]), (8,39,0x10c652256b702006b89426,[]), (8,40,0x10c6533790024457adba46,[]), (8,41,0x10c6522004b15eb6f23a46,[]), (8,42,0x10c6522004b15eb7023a46,[]), (8,43,0x10c6522004b158d9adba46,[]), (8,44,0x10c65224456366b6f23a46,[]), (8,45,0x10c65224456366b7023a46,[]), (8,46,0x10c6522004b158dbadba46,[]), (8,47,0x10c6522445636eb6f23a46,[]), (8,48,0x10c6522445636eb7023a46,[]), (8,52,0x80000000000969024e706,[]), (8,54,0x80000000000969424e706,[]), (8,55,0x10c6533791d2d2e2810026,[]), (8,56,0x10c6533790024456366a46,[]), (8,57,0x10c653379002445636ea46,[]), (8,58,0x80000000000097534e706,[]), (8,60,0x8000000000009f534e706,[]), (8,61,0x10c6522004b15ea6f23a46,[]), (8,62,0x10c65224456366a6f23a46,[]), (8,63,0x10c6522445636ea6f23a46,[]), (8,64,0x80000000000a69024e706,[]), (8,66,0x80000000000a69424e706,[]), (8,67,0x10c6522004b15ea9023a46,[]), (8,68,0x10c6533790024456366a86,[]), (8,69,0x10c653379002445636ea86,[]), (8,70,0x10c6533790035c51aaba46,[]), (8,71,0x8000000000093aba4e706,[(9,0x80000000000ab88009b38)]), (8,72,0x10c652256aae2006b89426,[]), (8,73,0x10c6533790024457aaba46,[]), (8,74,0x10c6522004b158d9aaba46,[]), (8,75,0x10c6522004b158dbaaba46,[]), (8,76,0x10c652200d712eacf23a46,[]), (8,77,0x80000000000d59f34e706,[(6,0x80000000000b3c8012738)]), (8,78,0x10c6522444a13eacf23a46,[]), (8,79,0x10c6522004b15eacf23a46,[]), (8,80,0x10c65224456366acf23a46,[]), (8,81,0x10c6522445636eacf23a46,[]), (8,82,0x10c652200d712eaf023a46,[]), (8,83,0x10c6533790024456365f46,[(6,0x80000000000bc08f9a738)]), (8,84,0x10c6522444a13eaf023a46,[]), (8,85,0x10c652200d7146af023a46,[]), (8,86,0x10c653abb06b8a04023a46,[(9,0x80000000000bc08e91b38)]), (8,87,0x10c652256af02006b89426,[])]),
    (9, 0xf7dffffffffffffcff0400, [(9,10,0x10c65424cde4004b15ef46,[(6,0x80000000000d2e2812b38)]), (9,16,0x10c6542004fada66f23a46,[]), (9,17,0x8000000000009f5b56706,[(10,0x10c9a4e23e691222509f58)]), (9,18,0x10c65424457bd1c2023a46,[]), (9,19,0x10c65424cde400d9bd1c26,[]), (9,20,0x10c65424cde400dbbd1c26,[]), (9,21,0x10c654200d71284fadba46,[]), (9,22,0x10c6542444a13eb6f23a46,[]), (9,23,0x10c6542444a13eb7023a46,[]), (9,26,0x10c654246b6e2006b89426,[]), (9,27,0x10c654200d7146b6f23a46,[]), (9,28,0x10c654200d7146b7023a46,[]), (9,29,0x10c65424457bd266f23a46,[]), (9,30,0x10c654200d9bd266f23a46,[]), (9,31,0x10c654200dbbd266f23a46,[]), (9,32,0x10c65424eb6e2006b89426,[]), (9,33,0x10c65424eb702006b89426,[]), (9,34,0x10c655adae281266f23a46,[(10,0x80000000000d2e2509b38)]), (9,35,0x10c655adb0601266f23a46,[(10,0x80000000000d306009b38)]), (9,36,0x10c655adb4601266f23a46,[(10,0x80000000000d346009b38)]), (9,37,0x8000000000093b7a56706,[(10,0x80000000000d388009b38)]), (9,38,0x10c655adbe691006b89426,[(10,0x80000000000d3c8e91b38)]), (9,39,0x10c655adc08f9a44889426,[(10,0x80000000000d408e91b38)]), (9,40,0x10c65424cde400d7adba46,[]), (9,41,0x10c6542004b15eb6f23a46,[]), (9,42,0x10c6542004b15eb7023a46,[]), (9,43,0x10c6542004b158d9adba46,[]), (9,44,0x10c65424456366b6f23a46,[]), (9,45,0x10c65424456366b7023a46,[]), (9,46,0x10c6542004b158dbadba46,[]), (9,47,0x10c6542445636eb6f23a46,[]), (9,48,0x10c6542445636eb7023a46,[]), (9,49,0x10c65424cde400d71d3a46,[]), (9,50,0x10c65424cdfa8ac6023a46,[]), (9,51,0x10c65424cde486a2b18026,[]), (9,52,0x800000000009690256706,[]), (9,53,0x800000000009692256706,[]), (9,54,0x10c655a9388f9a44889426,[(10,0x400000000000000091b38)]), (9,55,0x10c65424cde4004b15ea46,[]), (9,56,0x10c6542011d2d306b89426,[]), (9,57,0x10c6542011d2d346b89426,[]), (9,58,0x10c654200d712ea6f23a46,[]), (9,59,0x80000000000d4d2256706,[(6,0x800000000009bc8012b38)]), (9,60,0x10c6542444a13ea6f23a46,[]), (9,61,0x10c6542004b15ea6f23a46,[]), (9,62,0x10c65424456366a6f23a46,[]), (9,63,0x10c6542445636ea6f23a46,[]), (9,64,0x80000000000a690256706,[]), (9,65,0x80000000000a692256706,[]), (9,66,0x10c655aa408f9a44889426,[(10,0x4000000000000000a1b38)]), (9,67,0x10c65424cde4004b15ea86,[]), (9,68,0x10c65424456366a9023a46,[]), (9,69,0x10c6542445636ea9023a46,[]), (9,70,0x10c654246aae2006b89426,[]), (9,71,0x10c6542004f5d266f23a46,[]), (9,72,0x8000000000093aba56706,[(10,0x80000000000ab88009b38)]), (9,73,0x10c65424cde400d7aaba46,[]), (9,74,0x10c6542004b158d9aaba46,[]), (9,75,0x10c6542004b158dbaaba46,[]), (9,76,0x800000000000975656706,[]), (9,78,0x8000000000009f5656706,[]), (9,79,0x10c6542004b15eacf23a46,[]), (9,80,0x10c65424456366acf23a46,[]), (9,81,0x10c6542445636eacf23a46,[]), (9,82,0x10c654200d712eaf023a46,[]), (9,84,0x10c6542444a13eaf023a46,[]), (9,85,0x10c654200d7146af023a46,[]), (9,86,0x10c654200d97d266f23a46,[]), (9,87,0x10c655abb0601266f23a46,[(10,0x80000000000bc08e91b38)])])
  ]
  exact b1_chunk_extract 5 10 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_2 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 10 => 0xfffffff7fbfdffffffe000 | 11 => 0xfffffff7efffff7eebe000 | 12 => 0xfffffff7efffffbdf3e000 | 13 => 0xffdffff7fdfdfff7fbc000 | 14 => 0xfffffffffbffffefbf0000 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 10 ≤ i → i < 15 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (10, 0xfffffff7fbfdffffffe000, [(10,13,0x10c6563004b1409337ef46,[(6,0x80000000000d3c801af38)]), (10,14,0x10c6571284024cde486f46,[(6,0x80000000000d40801af38)]), (10,15,0x10c6571284fada04023a46,[]), (10,16,0x10c6571284fada66f23a46,[]), (10,17,0x10c6571284fada84023a46,[]), (10,18,0x8000000000009f5b5e706,[(11,0x10c9a4e23e691222509f58)]), (10,19,0x10c6571284fadb06023a46,[]), (10,20,0x10c6571284fadb46023a46,[]), (10,21,0x10c656300911284fadba46,[]), (10,22,0x10c6571408013eb6f23a46,[]), (10,23,0x10c6571408013eb7023a46,[]), (10,24,0x10c656366f481266f23a46,[]), (10,25,0x10c65636ef481266f23a46,[]), (10,26,0x10c6563011f34891adba46,[]), (10,27,0x10c6563004b146b6f23a46,[]), (10,28,0x10c6563004b146b7023a46,[]), (10,29,0x10c657bd24488942023a46,[(11,0x80000000000d244009b38)]), (10,30,0x10c65714093adb06023a46,[]), (10,31,0x10c65714093adb46023a46,[]), (10,32,0x10c6571408047cd3adba46,[]), (10,33,0x10c6571284024eb7023a46,[]), (10,34,0x10c657bd28488942023a46,[(11,0x80000000000d284009b38)]), (10,35,0x10c656366f4a1266f23a46,[]), (10,36,0x10c65636ef4a1266f23a46,[]), (10,37,0x10c6563011f34895adba46,[]), (10,38,0x10c65712840256b6f23a46,[]), (10,39,0x10c65712840256b7023a46,[]), (10,40,0x8000000000093b7a5e706,[(11,0x80000000000d388009b38)]), (10,42,0x10c657adc08f9a44889426,[(11,0x80000000000d408e91b38)]), (10,43,0x10c656366b6e2004889426,[]), (10,44,0x10c65714080366b6f23a46,[]), (10,45,0x10c65714080366b7023a46,[]), (10,46,0x10c65636eb6e2004889426,[]), (10,47,0x10c6571408036eb6f23a46,[]), (10,48,0x10c6571408036eb7023a46,[]), (10,49,0x8000000000093b515e706,[]), (10,51,0x10c6563009337921a89426,[]), (10,52,0x80000000000969115e706,[]), (10,53,0x10c6563011d2d244889426,[]), (10,54,0x10c6571284047cd2256a46,[]), (10,55,0x10c657a9388f9a44889426,[(11,0x400000000000000091b38)]), (10,56,0x80000000000969835e706,[]), (10,57,0x80000000000969a35e706,[]), (10,58,0x10c6563009112ea6f23a46,[]), (10,60,0x10c6571408013ea6f23a46,[]), (10,61,0x10c657a9a4488942023a46,[(11,0x800000000009bc8e91b38)]), (10,62,0x10c65714080366a6f23a46,[]), (10,63,0x10c6571408036ea6f23a46,[]), (10,64,0x80000000000a69115e706,[]), (10,65,0x10c6571284024ea9023a46,[]), (10,66,0x10c6571284047cd2256a86,[]), (10,67,0x10c657aa408f9a44889426,[(11,0x4000000000000000a1b38)]), (10,68,0x80000000000a69835e706,[]), (10,69,0x80000000000a69a35e706,[]), (10,70,0x10c6563011f34891aaba46,[]), (10,71,0x10c6571408047cd3aaba46,[]), (10,72,0x10c6563011f34895aaba46,[]), (10,73,0x8000000000093aba5e706,[(11,0x80000000000ab88009b38)]), (10,74,0x10c6571284f5d306023a46,[]), (10,75,0x10c6571284f5d346023a46,[]), (10,76,0x10c6563009112eacf23a46,[]), (10,77,0x10c6563004b1409337db46,[(6,0x80000000000b28488af38)]), (10,78,0x10c6571408013eacf23a46,[]), (10,79,0x10c657ab28488942023a46,[(11,0x80000000000b3c8e91b38)]), (10,80,0x10c65714080366acf23a46,[]), (10,81,0x10c6571408036eacf23a46,[]), (10,82,0x10c6563009112eaf023a46,[]), (10,83,0x80000000000d5d835e706,[(6,0x80000000000bc0801af38)]), (10,84,0x10c6571408013eaf023a46,[]), (10,85,0x10c6563004b146af023a46,[]), (10,86,0x10c6571284024eaf023a46,[]), (10,87,0x10c65712840256af023a46,[])]),
    (11, 0xfffffff7efffff7eebe000, [(11,13,0x10c6583004b1409337ef46,[(6,0x80000000000d3c801b338)]), (11,14,0x10c65835c5024cde486f46,[(6,0x80000000000d40801b338)]), (11,15,0x10c65835c51bd1c2023a46,[]), (11,16,0x10c6583004fada66f23a46,[]), (11,17,0x10c6583011f34895bd1c26,[]), (11,19,0x8000000000009f5b66706,[(12,0x10c9a4e23e691222509f58)]), (11,21,0x10c658300911284fadba46,[]), (11,22,0x10c65835c4a13eb6f23a46,[]), (11,23,0x10c65835c4a13eb7023a46,[]), (11,25,0x10c65836ef481266f23a46,[]), (11,26,0x10c6583011f34891adba46,[]), (11,27,0x10c6583004b146b6f23a46,[]), (11,28,0x10c6583004b146b7023a46,[]), (11,29,0x10c6583011f34eb6b89426,[]), (11,30,0x10c659bd24488ac6023a46,[(12,0x80000000000d244009b38)]), (11,32,0x10c6583004b14093adba46,[]), (11,33,0x10c65835c5024eb7023a46,[]), (11,34,0x10c65835ef4a1266f23a46,[]), (11,35,0x10c659bd28488ac6023a46,[(12,0x80000000000d284009b38)]), (11,36,0x10c65836ef4a1266f23a46,[]), (11,37,0x10c6583011f34895adba46,[]), (11,38,0x10c65835c50256b6f23a46,[]), (11,39,0x10c65835c50256b7023a46,[]), (11,40,0x10c65835eb6e2004889426,[]), (11,41,0x10c6583009115eb6f23a46,[]), (11,42,0x10c6583009115eb7023a46,[]), (11,43,0x8000000000093b7a66706,[(12,0x80000000000d388009b38)]), (11,44,0x10c659adbe691006b89426,[(12,0x80000000000d3c8e91b38)]), (11,45,0x10c659adc08f9a44889426,[(12,0x80000000000d408e91b38)]), (11,46,0x10c65836eb6e2004889426,[]), (11,47,0x10c65836eb6f9a44023a46,[]), (11,48,0x10c65836eb702004889426,[]), (11,49,0x10c6583011f348911d3a46,[]), (11,50,0x10c65835c74f9a44023a46,[]), (11,51,0x10c6583009337921a89426,[]), (11,53,0x10c65835c502011f34ea46,[]), (11,54,0x10c6583011d2d284889426,[]), (11,55,0x800000000009696366706,[]), (11,56,0x10c659a9388f9a44889426,[(12,0x400000000000000091b38)]), (11,57,0x80000000000969a366706,[]), (11,58,0x10c6583009112ea6f23a46,[]), (11,60,0x10c65835c4a13ea6f23a46,[]), (11,61,0x10c6583009115ea6f23a46,[]), (11,62,0x10c659a9a4488ac6023a46,[(12,0x800000000009bc8e91b38)]), (11,63,0x10c65836ea6f2004889426,[]), (11,64,0x10c6583004b146a9023a46,[]), (11,65,0x10c65835c502011f34ea86,[]), (11,66,0x10c65835c50256a9023a46,[]), (11,67,0x80000000000a696366706,[]), (11,68,0x10c659aa408f9a44889426,[(12,0x4000000000000000a1b38)]), (11,69,0x80000000000a69a366706,[]), (11,70,0x10c6583011f34891aaba46,[]), (11,71,0x10c6583004b14093aaba46,[]), (11,72,0x10c6583011f34895aaba46,[]), (11,73,0x10c65835eaae2004889426,[]), (11,74,0x8000000000093aba66706,[(12,0x80000000000ab88009b38)]), (11,75,0x10c65836eaae2004889426,[]), (11,76,0x10c6583009112eacf23a46,[]), (11,77,0x10c6583004b1409337db46,[(6,0x80000000000b3c801b338)]), (11,78,0x10c65835c4a13eacf23a46,[]), (11,79,0x10c6583009115eacf23a46,[]), (11,80,0x10c659ab28488ac6023a46,[(12,0x80000000000b3c8e91b38)]), (11,81,0x10c65836eaca1266f23a46,[]), (11,82,0x800000000000975766706,[]), (11,83,0x10c65835c5024cde485f46,[(6,0x4000000000000000bb338)]), (11,84,0x8000000000009f5766706,[]), (11,85,0x10c6583004b146af023a46,[]), (11,86,0x10c65835c5024eaf023a46,[]), (11,87,0x10c65835c50256af023a46,[])]),
    (12, 0xfffffff7efffffbdf3e000, [(12,13,0x10c65a3004b1409337ef46,[(6,0x80000000000d3c801b738)]), (12,14,0x10c65a35c5024cde486f46,[(6,0x80000000000d40801b738)]), (12,15,0x10c65a35c51bd1c2023a46,[]), (12,16,0x10c65a3004fada66f23a46,[]), (12,17,0x10c65a3011f34895bd1c26,[]), (12,20,0x8000000000009f5b6e706,[(13,0x10c9a4e23e691222509f58)]), (12,21,0x10c65a300911284fadba46,[]), (12,22,0x10c65a35c4a13eb6f23a46,[]), (12,23,0x10c65a35c4a13eb7023a46,[]), (12,24,0x10c65a366f481266f23a46,[]), (12,26,0x10c65a3011f34891adba46,[]), (12,27,0x10c65a3004b146b6f23a46,[]), (12,28,0x10c65a3004b146b7023a46,[]), (12,29,0x10c65a3011f34eb6b89426,[]), (12,31,0x10c65bbd24488ac6023a46,[(13,0x80000000000d244009b38)]), (12,32,0x10c65a3004b14093adba46,[]), (12,33,0x10c65a35c5024eb7023a46,[]), (12,34,0x10c65a35ef4a1266f23a46,[]), (12,35,0x10c65a366f4a1266f23a46,[]), (12,36,0x10c65bbd28488ac6023a46,[(13,0x80000000000d284009b38)]), (12,37,0x10c65a3011f34895adba46,[]), (12,38,0x10c65a35c50256b6f23a46,[]), (12,39,0x10c65a35c50256b7023a46,[]), (12,40,0x10c65a35eb6e2004889426,[]), (12,41,0x10c65a3009115eb6f23a46,[]), (12,42,0x10c65a3009115eb7023a46,[]), (12,43,0x10c65a366b6e2004889426,[]), (12,44,0x10c65a366b6f9a44023a46,[]), (12,45,0x10c65a366b702004889426,[]), (12,46,0x8000000000093b7a6e706,[(13,0x80000000000d388009b38)]), (12,47,0x10c65badbe691006b89426,[(13,0x80000000000d3c8e91b38)]), (12,48,0x10c65badc08f9a44889426,[(13,0x80000000000d408e91b38)]), (12,49,0x10c65a3011f348911d3a46,[]), (12,50,0x10c65a35c74f9a44023a46,[]), (12,51,0x10c65a3009337921a89426,[]), (12,53,0x10c65a35c502011f34ea46,[]), (12,54,0x10c65a3011d2d284889426,[]), (12,55,0x80000000000969636e706,[]), (12,56,0x80000000000969836e706,[]), (12,57,0x10c65ba9388f9a44889426,[(13,0x400000000000000091b38)]), (12,58,0x10c65a3009112ea6f23a46,[]), (12,60,0x10c65a35c4a13ea6f23a46,[]), (12,61,0x10c65a3009115ea6f23a46,[]), (12,62,0x10c65a366a6f2004889426,[]), (12,63,0x10c65ba9a4488ac6023a46,[(13,0x800000000009bc8e91b38)]), (12,64,0x10c65a3004b146a9023a46,[]), (12,65,0x10c65a35c502011f34ea86,[]), (12,66,0x10c65a35c50256a9023a46,[]), (12,67,0x80000000000a69636e706,[]), (12,68,0x80000000000a69836e706,[]), (12,69,0x10c65baa408f9a44889426,[(13,0x4000000000000000a1b38)]), (12,70,0x10c65a3011f34891aaba46,[]), (12,71,0x10c65a3004b14093aaba46,[]), (12,72,0x10c65a3011f34895aaba46,[]), (12,73,0x10c65a35eaae2004889426,[]), (12,74,0x10c65a366aae2004889426,[]), (12,75,0x8000000000093aba6e706,[(13,0x80000000000ab88009b38)]), (12,76,0x10c65a3009112eacf23a46,[]), (12,77,0x10c65a3004b1409337db46,[(6,0x80000000000b3c801b738)]), (12,78,0x10c65a35c4a13eacf23a46,[]), (12,79,0x10c65a3009115eacf23a46,[]), (12,80,0x10c65a366aca1266f23a46,[]), (12,81,0x10c65bab28488ac6023a46,[(13,0x80000000000b3c8e91b38)]), (12,82,0x10c65a3009112eaf023a46,[]), (12,83,0x80000000000d5d836e706,[(6,0x80000000000bc0801b738)]), (12,84,0x10c65a35c4a13eaf023a46,[]), (12,85,0x10c65a3004b146af023a46,[]), (12,86,0x10c65a35c5024eaf023a46,[]), (12,87,0x10c65a35c50256af023a46,[])]),
    (13, 0xffdffff7fdfdfff7fbc000, [(13,14,0x80000000000d6e047e706,[(6,0x10cbe691222509a4e24358)]), (13,15,0x10c65f34891bd1c2023a46,[]), (13,16,0x10c65e400d714093bd1c26,[]), (13,17,0x10c65f34895bd1c2023a46,[]), (13,19,0x10c65f34891158d9bd1c26,[]), (13,20,0x10c65f34891158dbbd1c26,[]), (13,21,0x10c65f348911284fadba46,[]), (13,22,0x8000000000009f5b7e706,[(15,0x10c9a4e23e691222509f58)]), (13,23,0x10c65f3488013eb7023a46,[]), (13,24,0x10c65f34891adb06023a46,[]), (13,25,0x10c65f34891adb46023a46,[]), (13,26,0x10c65f3488035c51adba46,[]), (13,28,0x10c65e486f481006b89426,[]), (13,29,0x10c65f34eb6b8a04023a46,[]), (13,30,0x10c65e40093adb06b89426,[]), (13,31,0x10c65e40093adb46b89426,[]), (13,32,0x10c65e400d714093adba46,[]), (13,33,0x10c65f34eb702006b89426,[]), (13,34,0x10c65f34895adac6023a46,[]), (13,35,0x10c65f34895adb06023a46,[]), (13,36,0x10c65f34895adb46023a46,[]), (13,37,0x10c65e400d714095adba46,[]), (13,38,0x10c65fbd28488ac6023a46,[(15,0x80000000000d284009b38)]), (13,39,0x10c65e486f4a1006b89426,[]), (13,40,0x10c65f3488012c57adba46,[]), (13,42,0x10c65f3489115eb7023a46,[]), (13,43,0x10c65f34891158d9adba46,[]), (13,44,0x10c65fbd306b8a04023a46,[(15,0x80000000000d306009b38)]), (13,45,0x10c65f34880366b7023a46,[]), (13,46,0x10c65f34891158dbadba46,[]), (13,47,0x10c65fbd346b8a04023a46,[(15,0x80000000000d346009b38)]), (13,48,0x10c65f3488036eb7023a46,[]), (13,50,0x800000000000963a7e706,[(15,0x800000000008ac6009b38)]), (13,51,0x10c65f3488035c75023a46,[]), (13,52,0x10c65e474b481006b89426,[]), (13,53,0x80000000000969337e706,[]), (13,54,0x10c65e474b4a1006b89426,[]), (13,55,0x10c65f348911284035ea46,[]), (13,56,0x10c65f3488012c56366a46,[]), (13,57,0x10c65f3488012c5636ea46,[]), (13,58,0x80000000000097537e706,[]), (13,60,0x8000000000009f537e706,[]), (13,61,0x10c65e400d7a9a44889426,[]), (13,62,0x10c65f3d306b8a04023a46,[]), (13,63,0x10c65f3d346b8a04023a46,[]), (13,64,0x10c65e4853481006b89426,[]), (13,65,0x80000000000a69337e706,[]), (13,66,0x10c65e48534a1006b89426,[]), (13,67,0x10c65f348911284035ea86,[]), (13,68,0x10c65f3488012c56366a86,[]), (13,69,0x10c65f3488012c5636ea86,[]), (13,70,0x10c65f3488035c51aaba46,[]), (13,71,0x10c65e400d714093aaba46,[]), (13,72,0x10c65e400d714095aaba46,[]), (13,73,0x10c65f3488012c57aaba46,[]), (13,74,0x10c65f34891158d9aaba46,[]), (13,75,0x10c65f34891158dbaaba46,[]), (13,76,0x80000000000097567e706,[]), (13,78,0x8000000000009f567e706,[]), (13,79,0x10c65f348956d2c6023a46,[]), (13,80,0x10c65f348956d306023a46,[]), (13,81,0x10c65f348956d346023a46,[]), (13,82,0x10c65f3489112eaf023a46,[]), (13,83,0x80000000000d5e047e706,[(6,0x80000000000bb06023f38)]), (13,84,0x10c65f3488013eaf023a46,[]), (13,85,0x10c65f34891abb06023a46,[]), (13,86,0x10c65e40093abb06b89426,[]), (13,87,0x10c65f34895abb06023a46,[])]),
    (14, 0xfffffffffbffffefbf0000, [(14,16,0x10c660400d714093bd1c26,[]), (14,17,0x10c660400d714095bd1c26,[]), (14,18,0x10c66047cd224457bd1c26,[]), (14,19,0x10c66040091158d9bd1c26,[]), (14,20,0x10c66040091158dbbd1c26,[]), (14,21,0x10c660400d71284fadba46,[]), (14,23,0x8000000000009f5b86706,[(16,0x10c9a4e23e691222509f58)]), (14,24,0x10c66040091adb06b89426,[]), (14,25,0x10c66040091adb46b89426,[]), (14,26,0x10c660476f481006b89426,[]), (14,27,0x10c66047ef481006b89426,[]), (14,29,0x10c660400d7bd244889426,[]), (14,30,0x10c66047cd3adb06b89426,[]), (14,31,0x10c66047cd3adb46b89426,[]), (14,32,0x10c660400d714093adba46,[]), (14,33,0x10c661bd24488ac6023a46,[(16,0x80000000000d244009b38)]), (14,34,0x10c66047cd2256b6b89426,[]), (14,35,0x10c66040095adb06b89426,[]), (14,36,0x10c66040095adb46b89426,[]), (14,37,0x10c660400d714095adba46,[]), (14,38,0x10c66047ef4a1006b89426,[]), (14,39,0x10c661bd28488ac6023a46,[(16,0x80000000000d284009b38)]), (14,40,0x10c66047cd224457adba46,[]), (14,41,0x10c6604009337ef4b89426,[]), (14,42,0x10c661bd2e281266f23a46,[(16,0x80000000000d2e2509b38)]), (14,43,0x10c66040091158d9adba46,[]), (14,44,0x10c66047ef4c1804889426,[]), (14,45,0x10c661bd30601266f23a46,[(16,0x80000000000d306009b38)]), (14,46,0x10c66040091158dbadba46,[]), (14,47,0x10c66047ef4d1804889426,[]), (14,48,0x10c661bd34601266f23a46,[(16,0x80000000000d346009b38)]), (14,49,0x10c66047cd2200d71d3a46,[]), (14,51,0x800000000000963a86706,[(16,0x800000000008ac6009b38)]), (14,52,0x10c66047cd2200d7146a46,[]), (14,53,0x10c660474b491006b89426,[]), (14,54,0x10c660474b4a1006b89426,[]), (14,55,0x10c66047cd22004b15ea46,[]), (14,56,0x10c66047cd224456366a46,[]), (14,57,0x10c66047cd22445636ea46,[]), (14,58,0x10c660400d7140933d1426,[]), (14,59,0x80000000000d4de486706,[(6,0x800000000009a44024338)]), (14,60,0x10c660400d7140933d1c26,[]), (14,61,0x10c660400d7a9a44889426,[]), (14,62,0x10c660400933d306b89426,[]), (14,63,0x10c660400933d346b89426,[]), (14,64,0x500000000000001486706,[]), (14,65,0x500000000000001486706,[]), (14,66,0x500000000000001486706,[]), (14,67,0x500000000000001486706,[]), (14,68,0x500000000000001486706,[]), (14,69,0x500000000000001486706,[]), (14,70,0x10c6604757481006b89426,[]), (14,71,0x10c660400d714093aaba46,[]), (14,72,0x10c660400d714095aaba46,[]), (14,73,0x10c66047cd224457aaba46,[]), (14,74,0x10c66040091158d9aaba46,[]), (14,75,0x10c66040091158dbaaba46,[]), (14,76,0x10c660400d7140956d1426,[]), (14,77,0x80000000000d59e486706,[(6,0x80000000000b284024338)]), (14,78,0x10c660400d7140956d1c26,[]), (14,79,0x10c6604009337db4b89426,[]), (14,80,0x10c660400956d306b89426,[]), (14,81,0x10c660400956d346b89426,[]), (14,82,0x800000000000975786706,[]), (14,83,0x10c66047cd224456365f46,[(6,0x4000000000000000bc338)]), (14,84,0x8000000000009f5786706,[]), (14,85,0x10c66040091abb06b89426,[]), (14,86,0x10c6617d24488ac6023a46,[]), (14,87,0x10c6617d28488ac6023a46,[])])
  ]
  exact b1_chunk_extract 10 15 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_3 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 15 => 0xdfffbff7ffffffe8ff0000 | 16 => 0xbfff7ffffffffc3ffe0000 | 17 => 0xffffffffffffe7ffe40000 | 18 => 0xffffffdfffffffffe00000 | 19 => 0xffffffbffffffffbe00000 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 15 ≤ i → i < 20 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (15, 0xdfffbff7ffffffe8ff0000, [(15,16,0x80000000000d6d2246707,[(7,0x10ca22b180269388f9a758)]), (15,17,0x80000000000d6d4246707,[(7,0x10ca22509a4e23e6912b58)]), (15,18,0x80000000000d6d7146707,[(7,0x80000000000d2c6012338)]), (15,19,0x10c6511284d27100366f47,[(7,0x80000000000d306b8a338)]), (15,20,0x10c6511284d2710036ef47,[(7,0x80000000000d346b8a338)]), (15,21,0x10c650200d71284d276f47,[(7,0x80000000000d388012338)]), (15,22,0x10c651158c01349c47ef47,[(7,0x80000000000d3e6912338)]), (15,23,0x10c651158c024cde486f47,[(7,0x80000000000d408012338)]), (15,27,0x10c651adbe691008e91827,[(8,0x80000000000d3c8009f38)]), (15,29,0x10c65115ef499bc8e91827,[]), (15,30,0x10c65024eb6c1808e91827,[]), (15,31,0x10c65024eb6d1808e91827,[]), (15,32,0x10c6502011f34eb6e91827,[]), (15,33,0x10c65024eb702006b89427,[]), (15,34,0x10c650256b6b1808e91827,[]), (15,35,0x10c650256b6c1808e91827,[]), (15,36,0x10c650256b6d1808e91827,[]), (15,37,0x10c651158c0256b6e91827,[]), (15,38,0x10c650256b6f2006b89427,[]), (15,39,0x10c650256b702006b89427,[]), (15,40,0x10c65024cde476f4b89427,[]), (15,41,0x10c650200d7adbc8e91827,[]), (15,42,0x10c650200d7adc08e91827,[]), (15,43,0x10c6502011dbd306b89427,[]), (15,44,0x10c651158d9adbc8e91827,[]), (15,45,0x10c651158d9adc08e91827,[]), (15,46,0x10c6502011dbd346b89427,[]), (15,47,0x10c651158dbadbc8e91827,[]), (15,48,0x10c651158dbadc08e91827,[]), (15,49,0x10c65024cde476a2b18027,[]), (15,50,0x10c650200d71d3c8e91827,[]), (15,51,0x10c650200d71d408e91827,[]), (15,52,0x8000000000009a5a46707,[(8,0x800000000009388009f38)]), (15,53,0x10c651158c047cd3a91827,[]), (15,54,0x10c650256a4e2006b89427,[]), (15,55,0x10c65024cde400d7a91827,[]), (15,56,0x10c65024cde400d9a91827,[]), (15,57,0x10c65024cde400dba91827,[]), (15,58,0x10c65112ea691008e91827,[]), (15,60,0x80000000000d4d2246707,[(7,0x800000000009bc8012338)]), (15,61,0x10c650200d7a9bc8e91827,[]), (15,62,0x10c651158d9a9bc8e91827,[]), (15,63,0x10c651158dba9bc8e91827,[]), (15,64,0x8000000000009a9a46707,[(8,0x80000000000a408009f38)]), (15,65,0x10c651158c047cd3aa1827,[]), (15,66,0x10c650256a902006b89427,[]), (15,67,0x10c65024cde400d7aa1827,[]), (15,68,0x10c65024cde400d9aa1827,[]), (15,69,0x10c65024cde400dbaa1827,[]), (15,71,0x80000000000ae92246707,[]), (15,72,0x80000000000ae94246707,[]), (15,73,0x80000000000ae97146707,[]), (15,74,0x10c6511284d27100366aa7,[]), (15,75,0x10c6511284d2710036eaa7,[]), (15,76,0x10c65112eaca1008e91827,[]), (15,77,0x10c651158c024cdf6d1827,[]), (15,78,0x80000000000d594246707,[(7,0x80000000000b3e6912338)]), (15,79,0x10c650200d7ab3c8e91827,[]), (15,80,0x10c651158d9ab3c8e91827,[]), (15,81,0x10c651158dbab3c8e91827,[]), (15,82,0x10c65112eaec1808e91827,[]), (15,83,0x10c65024cde400d97d1827,[]), (15,84,0x10c651158c024cde485f47,[(7,0x80000000000bb06b8a338)]), (15,86,0x10c65024eaec1808e91827,[]), (15,87,0x10c650256aec1808e91827,[])]),
    (16, 0xbfff7ffffffffc3ffe0000, [(16,17,0x80000000000d6d424e707,[(7,0x10ca66f23a460962812b58)]), (16,18,0x10c6533791d2304b15ef47,[(7,0x80000000000d2e2812738)]), (16,19,0x10c6533790024456366f47,[(7,0x80000000000d306012738)]), (16,20,0x10c653379002445636ef47,[(7,0x80000000000d346012738)]), (16,21,0x10c652200d71284d276f47,[(7,0x80000000000d388f9a738)]), (16,22,0x80000000000d6df34e707,[(7,0x80000000000d3c8012738)]), (16,23,0x10c6522444a1349c486f47,[(7,0x80000000000d408f9a738)]), (16,24,0x10c652246b6c1808e91827,[]), (16,25,0x10c652246b6d1808e91827,[]), (16,26,0x10c652200d7146b6e91827,[]), (16,27,0x10c65337ef481008e91827,[]), (16,28,0x10c652246b702006b89427,[]), (16,29,0x10c653adae281008e91827,[(9,0x80000000000d2e2509f38)]), (16,34,0x10c652256b6b1808e91827,[]), (16,35,0x10c652256b6c1808e91827,[]), (16,36,0x10c652256b6d1808e91827,[]), (16,37,0x10c65337900256b6e91827,[]), (16,38,0x10c65337ef4a1008e91827,[]), (16,39,0x10c652256b702006b89427,[]), (16,40,0x10c6533790035eb6e91827,[]), (16,41,0x10c65224457adbc8e91827,[]), (16,42,0x10c65224457adc08e91827,[]), (16,43,0x10c65337900366b6e91827,[]), (16,44,0x10c652200d9adbc8e91827,[]), (16,45,0x10c652200d9adc08e91827,[]), (16,46,0x10c6533790036eb6e91827,[]), (16,47,0x10c652200dbadbc8e91827,[]), (16,48,0x10c652200dbadc08e91827,[]), (16,49,0x10c6533790035c74e91827,[]), (16,50,0x10c652200d71d3c8e91827,[]), (16,51,0x10c652200d71d408e91827,[]), (16,52,0x10c6533790035c51a91827,[]), (16,53,0x8000000000009a5a4e707,[(9,0x800000000009388009f38)]), (16,54,0x10c652256a4e2006b89427,[]), (16,55,0x10c6533790024457a91827,[]), (16,56,0x10c6533791d2d306b89427,[]), (16,57,0x10c6533791d2d346b89427,[]), (16,58,0x80000000000097534e707,[]), (16,59,0x8000000000009b534e707,[]), (16,60,0x10c6522444a1349c47cf47,[(7,0x40000000000000009a738)]), (16,61,0x10c65224457a9bc8e91827,[]), (16,62,0x10c652200d9a9bc8e91827,[]), (16,63,0x10c652200dba9bc8e91827,[]), (16,64,0x10c6533790035c51aa1827,[]), (16,65,0x8000000000009a9a4e707,[(9,0x80000000000a408009f38)]), (16,66,0x10c652256a902006b89427,[]), (16,67,0x10c6533790024457aa1827,[]), (16,68,0x10c652200d9aa408e91827,[]), (16,69,0x10c652200dbaa408e91827,[]), (16,70,0x80000000000ae9024e707,[]), (16,72,0x80000000000ae9424e707,[]), (16,73,0x10c6533791d2304b15eaa7,[]), (16,74,0x10c6533790024456366aa7,[]), (16,75,0x10c653379002445636eaa7,[]), (16,76,0x10c6522444bab3c8e91827,[]), (16,77,0x10c652244563011f6d1827,[]), (16,78,0x80000000000d59f34e707,[(7,0x80000000000b3c8012738)]), (16,79,0x10c65224457ab3c8e91827,[]), (16,80,0x10c652200d9ab3c8e91827,[]), (16,81,0x10c652200dbab3c8e91827,[]), (16,82,0x10c6522444babc08e91827,[]), (16,83,0x10c65224456301217d1827,[]), (16,84,0x10c6522444a1349c485f47,[(7,0x80000000000bc08f9a738)]), (16,85,0x10c652246aec1808e91827,[]), (16,87,0x10c652256aec1808e91827,[])]),
    (17, 0xffffffffffffe7ffe40000, [(17,18,0x10c6542011d2304b15ef47,[(7,0x80000000000d2e2812b38)]), (17,21,0x10c654200d71284d276f47,[(7,0x80000000000d388012b38)]), (17,22,0x10c6542444a1349c47ef47,[(7,0x80000000000d3e6912b38)]), (17,23,0x10c6542444a1349c486f47,[(7,0x80000000000d408012b38)]), (17,24,0x10c654246b6c1808e91827,[]), (17,25,0x10c654246b6d1808e91827,[]), (17,26,0x10c654200d7146b6e91827,[]), (17,27,0x10c654246b6f2006b89427,[]), (17,28,0x10c654246b702006b89427,[]), (17,29,0x10c65424eb6b1808e91827,[]), (17,30,0x10c65424eb6c1808e91827,[]), (17,31,0x10c65424eb6d1808e91827,[]), (17,32,0x10c6542011f34eb6e91827,[]), (17,33,0x10c65424eb702006b89427,[]), (17,34,0x10c655adae281008e91827,[(10,0x80000000000d2e2509f38)]), (17,37,0x10c655adb88f9a44889427,[(10,0x80000000000d3a4609f38)]), (17,38,0x10c655adbe691008e91827,[(10,0x80000000000d3c8009f38)]), (17,39,0x10c655adc08f9a44889427,[(10,0x80000000000d408009f38)]), (17,40,0x10c65424cde476f4b89427,[]), (17,41,0x10c65424457adbc8e91827,[]), (17,42,0x10c65424457adc08e91827,[]), (17,43,0x10c65424456366b6e91827,[]), (17,44,0x10c654200d9adbc8e91827,[]), (17,45,0x10c654200d9adc08e91827,[]), (17,46,0x10c6542445636eb6e91827,[]), (17,47,0x10c654200dbadbc8e91827,[]), (17,48,0x10c654200dbadc08e91827,[]), (17,49,0x10c65424cde476a2b18027,[]), (17,50,0x10c654200d71d3c8e91827,[]), (17,51,0x10c654200d71d408e91827,[]), (17,52,0x10c654246a4e2006b89427,[]), (17,53,0x10c65424ea4e2006b89427,[]), (17,54,0x8000000000009a5a56707,[(10,0x800000000009388009f38)]), (17,55,0x10c65424cde400d7a91827,[]), (17,56,0x10c65424cde400d9a91827,[]), (17,57,0x10c65424cde400dba91827,[]), (17,58,0x10c6542444ba9bc8e91827,[]), (17,59,0x10c654244563011f3d1827,[]), (17,60,0x80000000000d4d2256707,[(7,0x800000000009bc8012b38)]), (17,61,0x10c65424457a9bc8e91827,[]), (17,62,0x10c654200d9a9bc8e91827,[]), (17,63,0x10c654200dba9bc8e91827,[]), (17,64,0x10c654246a902006b89427,[]), (17,65,0x10c65424ea902006b89427,[]), (17,66,0x8000000000009a9a56707,[(10,0x80000000000a408009f38)]), (17,67,0x10c65424cde400d7aa1827,[]), (17,68,0x10c65424cde400d9aa1827,[]), (17,69,0x10c65424cde400dbaa1827,[]), (17,70,0x80000000000ae90256707,[]), (17,71,0x80000000000ae92256707,[]), (17,72,0x10c655aab88f9a44889427,[(10,0x4000000000000000a9f38)]), (17,73,0x10c6542011d2304b15eaa7,[]), (17,74,0x10c65424456366aae91827,[]), (17,75,0x10c6542445636eaae91827,[]), (17,76,0x800000000000975656707,[]), (17,77,0x8000000000009b5656707,[]), (17,78,0x10c6542444a1349c47db47,[(7,0x4000000000000000b2b38)]), (17,79,0x10c65424457ab3c8e91827,[]), (17,80,0x10c654200d9ab3c8e91827,[]), (17,81,0x10c654200dbab3c8e91827,[]), (17,82,0x10c6542444babc08e91827,[]), (17,83,0x10c65424456301217d1827,[]), (17,84,0x10c6542444a1349c485f47,[(7,0x80000000000bc08012b38)]), (17,85,0x10c654246aec1808e91827,[]), (17,86,0x10c65424eaec1808e91827,[]), (17,87,0x10c655abc08f9a44889427,[(10,0x80000000000bc08009f38)])]),
    (18, 0xffffffdfffffffffe00000, [(18,21,0x10c656300911284d276f47,[(7,0x80000000000d38801af38)]), (18,22,0x10c6563004b1409337ef47,[(7,0x80000000000d3c801af38)]), (18,23,0x10c6571284024cde486f47,[(7,0x80000000000d40801af38)]), (18,24,0x10c657146b6c1808e91827,[]), (18,25,0x10c657146b6d1808e91827,[]), (18,26,0x10c657146b6e23e6910027,[]), (18,27,0x10c65630091adbc8e91827,[]), (18,28,0x10c65630091adc08e91827,[]), (18,29,0x10c657bd266f2004889427,[(11,0x80000000000d244009f38)]), (18,30,0x10c656366f499bc8e91827,[]), (18,31,0x10c65636ef499bc8e91827,[]), (18,32,0x10c6563011f34eb6e91827,[]), (18,33,0x10c65714093adc08e91827,[]), (18,34,0x10c657bd28499bc8e91827,[(11,0x80000000000d284009f38)]), (18,35,0x10c656366f4a1008e91827,[]), (18,36,0x10c65636ef4a1008e91827,[]), (18,37,0x10c6563011dbd284889427,[]), (18,38,0x10c65714095adbc8e91827,[]), (18,39,0x10c65714095adc08e91827,[]), (18,40,0x10c657adb88f9a44889427,[(11,0x80000000000d3a4609f38)]), (18,41,0x10c657adbe691008e91827,[(11,0x80000000000d3c8009f38)]), (18,42,0x10c657adc08f9a44889427,[(11,0x80000000000d408009f38)]), (18,43,0x10c65714080366b6e91827,[]), (18,44,0x10c656366b6f9a44889427,[]), (18,45,0x10c656366b702004889427,[]), (18,46,0x10c6571408036eb6e91827,[]), (18,47,0x10c65636eb6f9a44889427,[]), (18,48,0x10c65636eb702004889427,[]), (18,49,0x10c656300933791da89427,[]), (18,50,0x10c656300911d3c8e91827,[]), (18,51,0x10c656300911d408e91827,[]), (18,52,0x10c6563011f34891a91827,[]), (18,53,0x10c6571408047cd3a91827,[]), (18,54,0x10c6563011f34895a91827,[]), (18,55,0x8000000000009a5a5e707,[(11,0x800000000009388009f38)]), (18,56,0x10c656366a4e2004889427,[]), (18,57,0x10c65636ea4e2004889427,[]), (18,58,0x10c65712ea691008e91827,[]), (18,59,0x10c657140933d1a4e20027,[]), (18,60,0x10c657140801349c47cf47,[(7,0x800000000009a4488af38)]), (18,62,0x10c656366a691008e91827,[]), (18,63,0x10c65636ea691008e91827,[]), (18,64,0x10c6563011f34891aa1827,[]), (18,65,0x10c6571408047cd3aa1827,[]), (18,66,0x10c6563011f34895aa1827,[]), (18,67,0x8000000000009a9a5e707,[(11,0x80000000000a408009f38)]), (18,68,0x10c656366a902004889427,[]), (18,69,0x10c65636ea902004889427,[]), (18,70,0x80000000000ae9115e707,[]), (18,71,0x10c6571284d2711f34eaa7,[]), (18,72,0x10c6571284047cd2256aa7,[]), (18,73,0x10c657aab88f9a44889427,[(11,0x4000000000000000a9f38)]), (18,74,0x80000000000ae9835e707,[]), (18,75,0x80000000000ae9a35e707,[]), (18,76,0x10c65712eaca1008e91827,[]), (18,77,0x10c6563011f348956d1827,[]), (18,78,0x10c6563004b1409337db47,[(7,0x80000000000b28488af38)]), (18,79,0x10c657ab28499bc8e91827,[(11,0x80000000000b3c8009f38)]), (18,80,0x10c656366aca1008e91827,[]), (18,81,0x10c65636eaca1008e91827,[]), (18,82,0x10c65712eaec1808e91827,[]), (18,83,0x10c65714093379217d1827,[]), (18,84,0x80000000000d5d835e707,[(7,0x80000000000bc0801af38)]), (18,85,0x10c65630091abc08e91827,[]), (18,86,0x10c65714093abc08e91827,[]), (18,87,0x10c65714095abc08e91827,[])]),
    (19, 0xffffffbffffffffbe00000, [(19,21,0x10c658300911284d276f47,[(7,0x80000000000d38801b338)]), (19,22,0x10c6583004b1409337ef47,[(7,0x80000000000d3c801b338)]), (19,23,0x10c65835c5024cde486f47,[(7,0x80000000000d40801b338)]), (19,24,0x10c659bd20499bc8e91827,[(12,0x80000000000d222509f38)]), (19,25,0x10c65836ef481008e91827,[]), (19,27,0x10c65835c51adbc8e91827,[]), (19,28,0x10c65835c51adc08e91827,[]), (19,29,0x10c65835ef499bc8e91827,[]), (19,30,0x10c659bd266f2006b89427,[(12,0x80000000000d244009f38)]), (19,31,0x10c65836ef499bc8e91827,[]), (19,32,0x10c6583011f34eb6e91827,[]), (19,33,0x10c65830093adc08e91827,[]), (19,34,0x10c65835ef4a1008e91827,[]), (19,35,0x10c659bd28499bc8e91827,[(12,0x80000000000d284009f38)]), (19,36,0x10c65836ef4a1008e91827,[]), (19,37,0x10c65835c50256b6e91827,[]), (19,38,0x10c65830095adbc8e91827,[]), (19,39,0x10c65830095adc08e91827,[]), (19,40,0x10c6583009115eb6e91827,[]), (19,41,0x10c6583009337ef4b89427,[]), (19,42,0x10c65835eb702004889427,[]), (19,43,0x10c659adb88f9a44889427,[(12,0x80000000000d3a4609f38)]), (19,44,0x10c659adbe691008e91827,[(12,0x80000000000d3c8009f38)]), (19,45,0x10c659adc08f9a44889427,[(12,0x80000000000d408009f38)]), (19,46,0x10c65836eb6e2004889427,[]), (19,47,0x10c65836eb6f9a44889427,[]), (19,48,0x10c65836eb702004889427,[]), (19,49,0x10c658300933791da89427,[]), (19,50,0x10c658300911d3c8e91827,[]), (19,51,0x10c658300911d408e91827,[]), (19,52,0x10c6583011f34891a91827,[]), (19,53,0x10c6583011d2d244889427,[]), (19,54,0x10c6583011f34895a91827,[]), (19,55,0x10c65835ea4e2004889427,[]), (19,56,0x8000000000009a5a66707,[(12,0x800000000009388009f38)]), (19,57,0x10c65836ea4e2004889427,[]), (19,58,0x10c65835c4ba9bc8e91827,[]), (19,59,0x10c65835c502011f3d1827,[]), (19,60,0x10c65835c4a1349c47cf47,[(7,0x800000000009bc801b338)]), (19,61,0x10c65835ea691008e91827,[]), (19,63,0x10c65836ea691008e91827,[]), (19,64,0x10c6583011f34891aa1827,[]), (19,65,0x10c65830093aa408e91827,[]), (19,66,0x10c6583011f34895aa1827,[]), (19,67,0x10c6583011d23534b89427,[]), (19,68,0x8000000000009a9a66707,[(12,0x80000000000a408009f38)]), (19,69,0x10c65836ea902004889427,[]), (19,70,0x10c6583011d2304b146aa7,[]), (19,71,0x10c6583004d2711f34eaa7,[]), (19,72,0x10c65835c50256aae91827,[]), (19,73,0x80000000000ae96366707,[]), (19,74,0x10c659aab88f9a44889427,[(12,0x4000000000000000a9f38)]), (19,75,0x80000000000ae9a366707,[]), (19,76,0x10c65835c4bab3c8e91827,[]), (19,77,0x10c65835c5024cdf6d1827,[]), (19,78,0x10c6583004b1409337db47,[(7,0x80000000000b3c801b338)]), (19,79,0x10c65835eaca1008e91827,[]), (19,80,0x10c659ab28499bc8e91827,[(12,0x80000000000b3c8009f38)]), (19,81,0x10c65836eaca1008e91827,[]), (19,82,0x800000000000975766707,[]), (19,83,0x8000000000009b5766707,[]), (19,84,0x10c65835c5024cde485f47,[(7,0x4000000000000000bb338)]), (19,85,0x10c65835c51abc08e91827,[]), (19,86,0x10c65830093abc08e91827,[]), (19,87,0x10c65830095abc08e91827,[])])
  ]
  exact b1_chunk_extract 15 20 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_4 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 20 => 0xffffff7ffffffffbe00000 | 21 => 0xffffffffe3b7dffbc00000 | 22 => 0xffffffffff6fbfff800000 | 23 => 0xfffffffffadfffff000000 | 24 => 0xffffbfffefbfeff8000000 | 25 => 0xffffbfffeff7f7f8000000 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 20 ≤ i → i < 26 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (20, 0xffffff7ffffffffbe00000, [(20,21,0x10c65a300911284d276f47,[(7,0x80000000000d38801b738)]), (20,22,0x10c65a3004b1409337ef47,[(7,0x80000000000d3c801b738)]), (20,23,0x10c65a35c5024cde486f47,[(7,0x80000000000d40801b738)]), (20,24,0x10c65a366f481008e91827,[]), (20,25,0x10c65bbd20499bc8e91827,[(13,0x80000000000d222509f38)]), (20,27,0x10c65a35c51adbc8e91827,[]), (20,28,0x10c65a35c51adc08e91827,[]), (20,29,0x10c65a35ef499bc8e91827,[]), (20,30,0x10c65a366f499bc8e91827,[]), (20,31,0x10c65bbd266f2006b89427,[(13,0x80000000000d244009f38)]), (20,32,0x10c65a3011f34eb6e91827,[]), (20,33,0x10c65a30093adc08e91827,[]), (20,34,0x10c65a35ef4a1008e91827,[]), (20,35,0x10c65a366f4a1008e91827,[]), (20,36,0x10c65bbd28499bc8e91827,[(13,0x80000000000d284009f38)]), (20,37,0x10c65a35c50256b6e91827,[]), (20,38,0x10c65a30095adbc8e91827,[]), (20,39,0x10c65a30095adc08e91827,[]), (20,40,0x10c65a3009115eb6e91827,[]), (20,41,0x10c65a3009337ef4b89427,[]), (20,42,0x10c65a35eb702004889427,[]), (20,43,0x10c65a366b6e2004889427,[]), (20,44,0x10c65a366b6f9a44889427,[]), (20,45,0x10c65a366b702004889427,[]), (20,46,0x10c65badb88f9a44889427,[(13,0x80000000000d3a4609f38)]), (20,47,0x10c65badbe691008e91827,[(13,0x80000000000d3c8009f38)]), (20,48,0x10c65badc08f9a44889427,[(13,0x80000000000d408009f38)]), (20,49,0x10c65a300933791da89427,[]), (20,50,0x10c65a300911d3c8e91827,[]), (20,51,0x10c65a300911d408e91827,[]), (20,52,0x10c65a3011f34891a91827,[]), (20,53,0x10c65a3011d2d244889427,[]), (20,54,0x10c65a3011f34895a91827,[]), (20,55,0x10c65a35ea4e2004889427,[]), (20,56,0x10c65a366a4e2004889427,[]), (20,57,0x8000000000009a5a6e707,[(13,0x800000000009388009f38)]), (20,58,0x10c65a35c4ba9bc8e91827,[]), (20,59,0x10c65a35c502011f3d1827,[]), (20,60,0x10c65a35c4a1349c47cf47,[(7,0x800000000009bc801b738)]), (20,61,0x10c65a35ea691008e91827,[]), (20,62,0x10c65a366a691008e91827,[]), (20,64,0x10c65a3011f34891aa1827,[]), (20,65,0x10c65a30093aa408e91827,[]), (20,66,0x10c65a3011f34895aa1827,[]), (20,67,0x10c65a3011d23534b89427,[]), (20,68,0x10c65a366a902004889427,[]), (20,69,0x8000000000009a9a6e707,[(13,0x80000000000a408009f38)]), (20,70,0x10c65a3011d2304b146aa7,[]), (20,71,0x10c65a3004d2711f34eaa7,[]), (20,72,0x10c65a35c50256aae91827,[]), (20,73,0x80000000000ae9636e707,[]), (20,74,0x80000000000ae9836e707,[]), (20,75,0x10c65baab88f9a44889427,[(13,0x4000000000000000a9f38)]), (20,76,0x10c65a35c4bab3c8e91827,[]), (20,77,0x10c65a35c5024cdf6d1827,[]), (20,78,0x10c65a3004b1409337db47,[(7,0x80000000000b3c801b738)]), (20,79,0x10c65a35eaca1008e91827,[]), (20,80,0x10c65a366aca1008e91827,[]), (20,81,0x10c65bab28499bc8e91827,[(13,0x80000000000b3c8009f38)]), (20,82,0x10c65a35c4babc08e91827,[]), (20,83,0x10c65a30093379217d1827,[]), (20,84,0x80000000000d5d836e707,[(7,0x80000000000bc0801b738)]), (20,85,0x10c65a35c51abc08e91827,[]), (20,86,0x10c65a30093abc08e91827,[]), (20,87,0x10c65a30095abc08e91827,[])]),
    (21, 0xffffffffe3b7dffbc00000, [(21,22,0x80000000000d6de476707,[(7,0x10cba460806b8a0499bf58)]), (21,23,0x80000000000d6e0476707,[(7,0x10cba46096281266f24358)]), (21,24,0x10c65c40091adb06b89427,[]), (21,25,0x10c65c40091adb46b89427,[]), (21,27,0x10c65c47ef481006b89427,[]), (21,28,0x10c65c486f481006b89427,[]), (21,29,0x10c65c400d7bd244889427,[]), (21,30,0x10c65c47cd3adb06b89427,[]), (21,31,0x10c65c47cd3adb46b89427,[]), (21,32,0x10c65dbd266f2006b89427,[(14,0x80000000000d244009f38)]), (21,33,0x10c65c486f491006b89427,[]), (21,34,0x10c65c47cd2256b6b89427,[]), (21,35,0x10c65c40095adb06b89427,[]), (21,36,0x10c65c40095adb46b89427,[]), (21,38,0x10c65c47ef4a1006b89427,[]), (21,39,0x10c65c486f4a1006b89427,[]), (21,40,0x10c65dbd2e281266f20027,[(14,0x80000000000d2e2509f38)]), (21,41,0x10c65c4009337ef4b89427,[]), (21,42,0x10c65c486f4b1804889427,[]), (21,44,0x10c65c47ef4c1804889427,[]), (21,45,0x10c65c486f4c1804889427,[]), (21,47,0x10c65c47ef4d1804889427,[]), (21,48,0x10c65c486f4d1804889427,[]), (21,49,0x800000000000963a76707,[(14,0x800000000008ac6009f38)]), (21,53,0x10c65c400d714093a91827,[]), (21,54,0x10c65c400d714095a91827,[]), (21,55,0x10c65c47cd224457a91827,[]), (21,56,0x10c65c40091158d9a91827,[]), (21,57,0x10c65c40091158dba91827,[]), (21,58,0x10c65c400d7140933d1427,[]), (21,59,0x10c65c400d7140933d1827,[]), (21,60,0x80000000000d4de476707,[(7,0x800000000009a44023b38)]), (21,61,0x10c65c400d7a9a44889427,[]), (21,62,0x10c65c400933d306b89427,[]), (21,63,0x10c65c400933d346b89427,[]), (21,64,0x10c65d2353481006b89427,[]), (21,65,0x10c65c400d714093aa1827,[]), (21,66,0x10c65c400d714095aa1827,[]), (21,67,0x10c65c47cd224457aa1827,[]), (21,68,0x10c65c40091158d9aa1827,[]), (21,69,0x10c65c40091158dbaa1827,[]), (21,70,0x500000000000001576707,[]), (21,71,0x500000000000001576707,[]), (21,72,0x500000000000001576707,[]), (21,73,0x500000000000001576707,[]), (21,74,0x500000000000001576707,[]), (21,75,0x500000000000001576707,[]), (21,76,0x10c65c400d7140956d1427,[]), (21,77,0x10c65c400d7140956d1827,[]), (21,78,0x80000000000d59e476707,[(7,0x80000000000b284023b38)]), (21,79,0x10c65c4009337db4b89427,[]), (21,80,0x10c65c400956d306b89427,[]), (21,81,0x10c65c400956d346b89427,[]), (21,82,0x10c65c40091158d97d1427,[]), (21,83,0x10c65c40091158d97d1827,[]), (21,84,0x80000000000d5e0476707,[(7,0x80000000000bb06023b38)]), (21,85,0x10c65c40091abb06b89427,[]), (21,86,0x10c65c47cd3abb06b89427,[]), (21,87,0x10c65c40095abb06b89427,[])]),
    (22, 0xffffffffff6fbfff800000, [(22,23,0x80000000000d6e047e707,[(7,0x10cbe691222509a4e24358)]), (22,24,0x10c65f34891adb06b89427,[]), (22,25,0x10c65f34891adb46b89427,[]), (22,26,0x10c65e400d7146b6e91827,[]), (22,27,0x10c65fbd222b1808e91827,[(15,0x80000000000d222509f38)]), (22,28,0x10c65f34891adc08e91827,[]), (22,29,0x10c65f34eb6b1808e91827,[]), (22,30,0x10c65f34eb6c1808e91827,[]), (22,31,0x10c65f34eb6d1808e91827,[]), (22,32,0x10c65f34eb6e2006b89427,[]), (22,33,0x10c65f34eb702006b89427,[]), (22,34,0x10c65e400d7bd284889427,[]), (22,35,0x10c65f34895adb06b89427,[]), (22,36,0x10c65f34895adb46b89427,[]), (22,37,0x10c65e476f4a1006b89427,[]), (22,39,0x10c65f34895adc08e91827,[]), (22,40,0x10c65f3489115eb6e91827,[]), (22,41,0x10c65fbd2e281008e91827,[(15,0x80000000000d2e2509f38)]), (22,42,0x10c65f34880486f4b89427,[]), (22,43,0x10c65f34880366b6e91827,[]), (22,45,0x10c65e486f4c1804889427,[]), (22,46,0x10c65f3488036eb6e91827,[]), (22,48,0x10c65e486f4d1804889427,[]), (22,49,0x10c65f3488035c74e91827,[]), (22,50,0x800000000000963a7e707,[(15,0x800000000008ac6009f38)]), (22,51,0x10c65f348911d408e91827,[]), (22,52,0x10c65f3488035c51a91827,[]), (22,53,0x10c65e400d714093a91827,[]), (22,54,0x10c65e400d714095a91827,[]), (22,55,0x10c65f34880474b4b89427,[]), (22,56,0x10c65f34891158d9a91827,[]), (22,57,0x10c65f34891158dba91827,[]), (22,58,0x80000000000097537e707,[]), (22,59,0x8000000000009b537e707,[]), (22,60,0x10c65e4748c12c5024cf47,[(7,0x40000000000000009bf38)]), (22,61,0x10c65f3d2e281008e91827,[]), (22,62,0x10c65e400933d306b89427,[]), (22,63,0x10c65e400933d346b89427,[]), (22,64,0x10c65f3488035c51aa1827,[]), (22,65,0x10c65e400d714093aa1827,[]), (22,66,0x10c65e400d714095aa1827,[]), (22,67,0x10c65f3488048534b89427,[]), (22,68,0x10c65f34891158d9aa1827,[]), (22,69,0x10c65f34891158dbaa1827,[]), (22,70,0x10c65e4748c100d7146aa7,[]), (22,71,0x80000000000ae9337e707,[]), (22,72,0x10c65e4748c12c50256aa7,[]), (22,73,0x10c65e4748c1009115eaa7,[]), (22,74,0x10c65f3488012c56366aa7,[]), (22,75,0x10c65f3488012c5636eaa7,[]), (22,76,0x80000000000097567e707,[]), (22,77,0x8000000000009b567e707,[]), (22,78,0x10c65e4748c12c50255b47,[(7,0x4000000000000000b3f38)]), (22,79,0x10c65f6d2e281008e91827,[]), (22,80,0x10c65f348956d306b89427,[]), (22,81,0x10c65f348956d346b89427,[]), (22,82,0x10c65f34891158d97d1427,[]), (22,83,0x10c65f34891158d97d1827,[]), (22,84,0x80000000000d5e047e707,[(7,0x80000000000bb06023f38)]), (22,85,0x10c65f34891abc08e91827,[]), (22,86,0x10c65f34eaec1808e91827,[]), (22,87,0x10c65f34895abc08e91827,[])]),
    (23, 0xfffffffffadfffff000000, [(23,24,0x10c66040091adb06b89427,[]), (23,25,0x10c66040091adb46b89427,[]), (23,26,0x10c660400d7146b6e91827,[]), (23,27,0x10c66047ef481006b89427,[]), (23,28,0x10c661bd20499bc8e91827,[(16,0x80000000000d222509f38)]), (23,29,0x10c660400d7bd244889427,[]), (23,30,0x10c66047cd3adb06b89427,[]), (23,31,0x10c66047cd3adb46b89427,[]), (23,32,0x10c660476f491006b89427,[]), (23,33,0x10c661bd266f2006b89427,[(16,0x80000000000d244009f38)]), (23,34,0x10c66047cd2256b6b89427,[]), (23,35,0x10c66040095adb06b89427,[]), (23,36,0x10c66040095adb46b89427,[]), (23,37,0x10c66047cd2256b6e91827,[]), (23,38,0x10c66047ef4a1006b89427,[]), (23,39,0x10c661bd28499bc8e91827,[(16,0x80000000000d284009f38)]), (23,40,0x10c6604009115eb6e91827,[]), (23,41,0x10c6604009337ef4b89427,[]), (23,42,0x10c661bd2e281008e91827,[(16,0x80000000000d2e2509f38)]), (23,43,0x10c660476f4c1804889427,[]), (23,44,0x10c66047ef4c1804889427,[]), (23,46,0x10c660476f4d1804889427,[]), (23,47,0x10c66047ef4d1804889427,[]), (23,49,0x10c66047cd224474e91827,[]), (23,51,0x800000000000963a86707,[(16,0x800000000008ac6009f38)]), (23,52,0x10c660474b481006b89427,[]), (23,53,0x10c660400d714093a91827,[]), (23,54,0x10c660400d714095a91827,[]), (23,55,0x10c66047cd224457a91827,[]), (23,56,0x10c66040091158d9a91827,[]), (23,57,0x10c66040091158dba91827,[]), (23,58,0x10c660400d7140933d1427,[]), (23,59,0x10c660400d7140933d1827,[]), (23,60,0x80000000000d4de486707,[(7,0x800000000009a44024338)]), (23,61,0x10c660400d7a9a44889427,[]), (23,62,0x10c660400933d306b89427,[]), (23,63,0x10c660400933d346b89427,[]), (23,64,0x10c6614d20499bc8e91827,[]), (23,65,0x10c660400d714093aa1827,[]), (23,66,0x10c660400d714095aa1827,[]), (23,67,0x10c66047cd224457aa1827,[]), (23,68,0x10c66040091158d9aa1827,[]), (23,69,0x10c66040091158dbaa1827,[]), (23,70,0x10c66047cd2200d7146aa7,[]), (23,71,0x10c6604748c12c5024eaa7,[]), (23,72,0x10c6604748c12c50256aa7,[]), (23,73,0x10c6604748c1009115eaa7,[]), (23,74,0x10c66047cd224456366aa7,[]), (23,75,0x10c66047cd22445636eaa7,[]), (23,76,0x10c660400d7140956d1427,[]), (23,77,0x10c660400d7140956d1827,[]), (23,78,0x80000000000d59e486707,[(7,0x80000000000b284024338)]), (23,79,0x10c6604009337db4b89427,[]), (23,80,0x10c660400956d306b89427,[]), (23,81,0x10c660400956d346b89427,[]), (23,82,0x800000000000975786707,[]), (23,83,0x8000000000009b5786707,[]), (23,84,0x10c66047cd224456365f47,[(7,0x4000000000000000bc338)]), (23,85,0x10c6617d20499bc8e91827,[]), (23,86,0x10c66047cd3abb06b89427,[]), (23,87,0x10c6617d28499bc8e91827,[])]),
    (24, 0xffffbfffefbfeff8000000, [(24,27,0x10c65835c4a1009337ef48,[(8,0x80000000000d3c801b338)]), (24,28,0x10c65835c4a1349c486f48,[(8,0x80000000000d40801b338)]), (24,29,0x10c65835ef499bc8009628,[]), (24,30,0x800000000001275b66708,[(12,0x10ca22b180269388f9a758)]), (24,31,0x10c65836ef499bc8009628,[]), (24,32,0x10c65830093adba4609628,[]), (24,33,0x10c6583004d27121bd2448,[]), (24,34,0x10c6583011f34895adae28,[]), (24,35,0x8000000000012b5b66708,[(12,0x10ca22509a4e23e6912b58)]), (24,37,0x10c65830095adba4609628,[]), (24,38,0x10c6583004d2711fbd2848,[]), (24,39,0x10c6583004d27121bd2848,[]), (24,40,0x10c658300933791dbd2e28,[]), (24,41,0x10c6583004d2711fbd2e28,[]), (24,42,0x10c6583009337921bd2e28,[]), (24,43,0x10c659adb88f9a4401ae28,[(12,0x80000000000d388012338)]), (24,44,0x10c659adbc8e918201ae28,[(12,0x80000000000d3e6912338)]), (24,45,0x10c659adc08f9a4401ae28,[(12,0x80000000000d408012338)]), (24,47,0x10c65836eb6f23a4609628,[]), (24,48,0x10c65836eb7023a4609628,[]), (24,49,0x10c6583004b1d388f9a448,[]), (24,50,0x10c65835c74f23a4608048,[]), (24,51,0x10c6583004b1d408f9a448,[]), (24,53,0x10c6583011f34ea4609628,[]), (24,54,0x10c65835c4a1011d2d2848,[]), (24,55,0x10c658300933791d2d2e28,[]), (24,56,0x10c659a9388f9a4401ae28,[(12,0x80000000000918258a338)]), (24,57,0x10c65836ea460808f9a448,[]), (24,58,0x10c6583004d2711f3d1628,[]), (24,59,0x10c65835c4a136a6f20048,[]), (24,60,0x10c6583011d2304fa9a448,[]), (24,61,0x10c6583004d2711f3d2e28,[]), (24,62,0x800000000001267a66708,[(12,0x800000000009bc8012338)]), (24,63,0x10c65836ea6f23a4609628,[]), (24,64,0x10c65835c4a1349c485348,[(8,0x80000000000a40801b338)]), (24,65,0x10c6583011f34ea8609628,[]), (24,66,0x10c6583004d271214d2848,[]), (24,67,0x10c65830093379214d2e28,[]), (24,68,0x10c659aa408f9a4401ae28,[(12,0x80000000000a18258a338)]), (24,69,0x10c65836ea9023a4609628,[]), (24,71,0x10c6583011f34eaa709628,[]), (24,72,0x10c65830095aaba4609628,[]), (24,73,0x10c658300933791d5d2e28,[]), (24,74,0x10c659aa9c26938801ae28,[(12,0x80000000000a9c258a338)]), (24,75,0x10c65836eaa70808f9a448,[]), (24,76,0x10c6583004d2711f6d1628,[]), (24,77,0x10c6583009337db4609628,[]), (24,78,0x10c6583009337db4709628,[]), (24,79,0x10c6583004d2711f6d2e28,[]), (24,80,0x8000000000012ada66708,[(12,0x80000000000b3e6912338)]), (24,81,0x10c65836eacf23a4609628,[]), (24,82,0x800000000008975766708,[]), (24,83,0x10c6583004dabc08f9a448,[]), (24,84,0x10c6597d1c26938801ae28,[]), (24,85,0x10c65835c4a1349c485f48,[(8,0x4000000000000000bb338)]), (24,86,0x800000000001275766708,[]), (24,87,0x8000000000012b5766708,[])]),
    (25, 0xffffbfffeff7f7f8000000, [(25,27,0x10c65a35c4a1009337ef48,[(8,0x80000000000d3c801b738)]), (25,28,0x10c65a35c4a1349c486f48,[(8,0x80000000000d40801b738)]), (25,29,0x10c65a35ef499bc8009628,[]), (25,30,0x10c65a366f499bc8009628,[]), (25,31,0x800000000001275b6e708,[(13,0x10ca22b180269388f9a758)]), (25,32,0x10c65a30093adba4609628,[]), (25,33,0x10c65a3004d27121bd2448,[]), (25,34,0x10c65a3011f34895adae28,[]), (25,36,0x8000000000012b5b6e708,[(13,0x10ca22509a4e23e6912b58)]), (25,37,0x10c65a30095adba4609628,[]), (25,38,0x10c65a3004d2711fbd2848,[]), (25,39,0x10c65a3004d27121bd2848,[]), (25,40,0x10c65a300933791dbd2e28,[]), (25,41,0x10c65a3004d2711fbd2e28,[]), (25,42,0x10c65a3009337921bd2e28,[]), (25,44,0x10c65a366b6f23a4609628,[]), (25,45,0x10c65a366b7023a4609628,[]), (25,46,0x10c65badb88f9a4401ae28,[(13,0x80000000000d388012338)]), (25,47,0x10c65badbc8e918201ae28,[(13,0x80000000000d3e6912338)]), (25,48,0x10c65badc08f9a4401ae28,[(13,0x80000000000d408012338)]), (25,49,0x10c65a3004b1d388f9a448,[]), (25,50,0x10c65a35c74f23a4608048,[]), (25,51,0x10c65a3004b1d408f9a448,[]), (25,53,0x10c65a3011f34ea4609628,[]), (25,54,0x10c65a35c4a1011d2d2848,[]), (25,55,0x10c65a300933791d2d2e28,[]), (25,56,0x10c65a366a460808f9a448,[]), (25,57,0x10c65ba9388f9a4401ae28,[(13,0x80000000000918258a338)]), (25,58,0x10c65a3004d2711f3d1628,[]), (25,59,0x10c65a35c4a136a6f20048,[]), (25,60,0x10c65a3011d2304fa9a448,[]), (25,61,0x10c65a3004d2711f3d2e28,[]), (25,62,0x10c65a366a6f23a4609628,[]), (25,63,0x800000000001267a6e708,[(13,0x800000000009bc8012338)]), (25,64,0x10c65a35c4a1349c485348,[(8,0x80000000000a40801b738)]), (25,65,0x10c65a3011f34ea8609628,[]), (25,66,0x10c65a3004d271214d2848,[]), (25,67,0x10c65a30093379214d2e28,[]), (25,68,0x10c65a366a9023a4609628,[]), (25,69,0x10c65baa408f9a4401ae28,[(13,0x80000000000a18258a338)]), (25,71,0x10c65a3011f34eaa709628,[]), (25,72,0x10c65a30095aaba4609628,[]), (25,73,0x10c65a300933791d5d2e28,[]), (25,74,0x10c65a366aa70808f9a448,[]), (25,75,0x10c65baa9c26938801ae28,[(13,0x80000000000a9c258a338)]), (25,76,0x10c65a3004d2711f6d1628,[]), (25,77,0x10c65a3009337db4609628,[]), (25,78,0x10c65a3009337db4709628,[]), (25,79,0x10c65a3004d2711f6d2e28,[]), (25,80,0x10c65a366acf23a4609628,[]), (25,81,0x8000000000012ada6e708,[(13,0x80000000000b3e6912338)]), (25,82,0x10c65a30093379217d1628,[]), (25,83,0x10c65a365f469388009628,[]), (25,84,0x10c65a3004fabc08f9a448,[]), (25,85,0x80000000000d5d836e708,[(8,0x80000000000bc0801b738)]), (25,86,0x10c65a365f499bc8009628,[]), (25,87,0x10c65a3004d271217d2848,[])])
  ]
  exact b1_chunk_extract 20 26 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_5 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 26 => 0xfff3bffcedb739f8000000 | 27 => 0xfffffffffbfbfff0000000 | 28 => 0xfffffeffffffbfe0000000 | 29 => 0xffffffffddfeff00000000 | 30 => 0xfffffffbdfffeb00000000 | 31 => 0xfffffffbdffff300000000 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 26 ≤ i → i < 32 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (26, 0xfff3bffcedb739f8000000, [(26,27,0x80000000000d6de476708,[(8,0x10cba460806b8a0499bf58)]), (26,28,0x80000000000d6e0476708,[(8,0x10cba46096281266f24358)]), (26,29,0x10c65d2304047cd3adae28,[]), (26,30,0x10c65d2304024eb6c1ae28,[]), (26,31,0x10c65d2304024eb6d1ae28,[]), (26,32,0x800000000001275b76708,[(14,0x10ca22b180269388f9a758)]), (26,35,0x10c65d23040256b6c1ae28,[]), (26,36,0x10c65d23040256b6d1ae28,[]), (26,37,0x8000000000012b5b76708,[(14,0x10ca22509a4e23e6912b58)]), (26,40,0x800000000008af5b76708,[(14,0x80000000000d2c6012338)]), (26,41,0x10c65d2304024cdfbd2e28,[]), (26,42,0x10c65d2304b15eb7020048,[]), (26,44,0x10c65c4009337ef4c1ae28,[]), (26,45,0x10c65d23040486f4c1ae28,[]), (26,47,0x10c65c4009337ef4d1ae28,[]), (26,48,0x10c65d23040486f4d1ae28,[]), (26,50,0x800000000008e9e476708,[]), (26,51,0x800000000008ea0476708,[]), (26,53,0x800000000001275276708,[]), (26,54,0x8000000000012b5276708,[]), (26,55,0x800000000008af5276708,[]), (26,58,0x10c65d2304ba9bc801ae28,[]), (26,59,0x10c65c400d71284da9a448,[]), (26,60,0x10c65d2304fa9bc801ae28,[]), (26,61,0x10c65d2304b15ea6f20048,[]), (26,62,0x10c65d2304047cf4c1ae28,[]), (26,63,0x10c65d2304047cf4d1ae28,[]), (26,64,0x80000000000d50d276708,[(8,0x80000000000a182023b38)]), (26,65,0x10c65d2353499bc801ae28,[]), (26,66,0x10c65c47cd2256a8609628,[]), (26,67,0x10c65c47cd22004d4d2e28,[]), (26,68,0x10c65d2304048534c1ae28,[]), (26,69,0x10c65d2304048534d1ae28,[]), (26,71,0x800000000001275576708,[]), (26,72,0x8000000000012b5576708,[]), (26,73,0x800000000008af5576708,[]), (26,76,0x10c65d2304bab3c801ae28,[]), (26,77,0x10c65d236acf9a4401ae28,[]), (26,78,0x10c65d2304fab3c801ae28,[]), (26,79,0x10c65d2304024cdf6d2e28,[]), (26,80,0x10c65c4009337db4c1ae28,[]), (26,81,0x10c65c4009337db4d1ae28,[]), (26,82,0x10c65d2304babc0801ae28,[]), (26,83,0x10c65d236aec1808f9a448,[]), (26,84,0x10c65d2304fabc0801ae28,[]), (26,85,0x80000000000d5e0476708,[(8,0x80000000000bb06023b38)]), (26,86,0x10c65d2304024eaec1ae28,[]), (26,87,0x10c65d23040256aec1ae28,[])]),
    (27, 0xfffffffffbfbfff0000000, [(27,28,0x80000000000d6e047e708,[(8,0x10cbe691222509a4e24358)]), (27,29,0x10c65e4748c10093adae28,[]), (27,30,0x10c65e4004b158d9bd2448,[]), (27,31,0x10c65e4004b158dbbd2448,[]), (27,32,0x10c65f34eb6e918201ae28,[]), (27,33,0x10c65f34eb7023a4609628,[]), (27,34,0x10c65e4748c10095adae28,[]), (27,35,0x10c65f34895adb06009628,[]), (27,36,0x10c65f34895adb46009628,[]), (27,37,0x10c65f34895adb8801ae28,[]), (27,38,0x8000000000012b5b7e708,[(15,0x10ca22509a4e23e6912b58)]), (27,39,0x10c65f34895adc0801ae28,[]), (27,40,0x10c65f348801349dbd2e28,[]), (27,41,0x800000000008af5b7e708,[(15,0x80000000000d2c6012338)]), (27,43,0x10c65e4004d276f4c1ae28,[]), (27,44,0x10c65fbd306023a4609628,[(15,0x80000000000d306b8a338)]), (27,45,0x10c65f34880486f4c1ae28,[]), (27,46,0x10c65e4004d276f4d1ae28,[]), (27,47,0x10c65fbd346023a4609628,[(15,0x80000000000d346b8a338)]), (27,48,0x10c65f34880486f4d1ae28,[]), (27,49,0x800000000008e9c47e708,[]), (27,51,0x800000000008ea047e708,[]), (27,52,0x80000000000d49c47e708,[(8,0x800000000009182023f38)]), (27,53,0x10c65e400d71284d2d2448,[]), (27,54,0x10c65f34895a938801ae28,[]), (27,55,0x10c65f3488035ea4609628,[]), (27,56,0x10c65f34880474b4c1ae28,[]), (27,57,0x10c65f34880474b4d1ae28,[]), (27,58,0x80000000000897537e708,[]), (27,59,0x10c65e4748da9a4401ae28,[]), (27,60,0x10c65f3d1c26938801ae28,[]), (27,61,0x800000000008af537e708,[]), (27,62,0x10c65f3d306023a4609628,[]), (27,63,0x10c65f3d346023a4609628,[]), (27,64,0x80000000000d52047e708,[(8,0x80000000000a1a4e23f38)]), (27,65,0x10c65f34ea86938801ae28,[]), (27,66,0x10c65f34895aa40801ae28,[]), (27,67,0x10c65f348804748d4d2e28,[]), (27,68,0x10c65f3488048534c1ae28,[]), (27,69,0x10c65f3488048534d1ae28,[]), (27,70,0x80000000000d55c47e708,[(8,0x80000000000a9c2023f38)]), (27,71,0x10c65f34eaae918201ae28,[]), (27,72,0x10c65f34895aab8801ae28,[]), (27,73,0x10c65f348801349d5d2e28,[]), (27,74,0x10c65e4004d27574c1ae28,[]), (27,75,0x10c65e4004d27574d1ae28,[]), (27,76,0x80000000000897567e708,[]), (27,77,0x10c65e4748dab28401ae28,[]), (27,78,0x10c65f6d1c26938801ae28,[]), (27,79,0x800000000008af567e708,[]), (27,80,0x10c65f6d306023a4609628,[]), (27,81,0x10c65f6d346023a4609628,[]), (27,82,0x10c65f3488012eaec1ae28,[]), (27,83,0x10c65f34880136aec1ae28,[]), (27,84,0x10c65f3488013eaec1ae28,[]), (27,85,0x80000000000d5e047e708,[(8,0x80000000000bb06023f38)]), (27,86,0x10c65f34eaf023a4609628,[]), (27,87,0x10c65f34895abc0801ae28,[])]),
    (28, 0xfffffeffffffbfe0000000, [(28,29,0x10c6604748c10093adae28,[]), (28,30,0x10c66047cd3adb06009628,[]), (28,31,0x10c66047cd3adb46009628,[]), (28,32,0x10c66047cd3adba4609628,[]), (28,33,0x800000000001275b86708,[(16,0x10ca22b180269388f9a758)]), (28,34,0x10c6604748c10095adae28,[]), (28,35,0x10c66047cd2256b6c1ae28,[]), (28,36,0x10c66047cd2256b6d1ae28,[]), (28,37,0x10c66040095adba4609628,[]), (28,39,0x8000000000012b5b86708,[(16,0x10ca22509a4e23e6912b58)]), (28,40,0x10c660400d7adba4609628,[]), (28,41,0x10c6604004b15eb6f9a448,[]), (28,42,0x800000000008af5b86708,[(16,0x80000000000d2c6012338)]), (28,43,0x10c6604004d276f4c1ae28,[]), (28,44,0x10c6604009337ef4c1ae28,[]), (28,45,0x10c661bd306023a4609628,[(16,0x80000000000d306b8a338)]), (28,46,0x10c6604004d276f4d1ae28,[]), (28,47,0x10c6604009337ef4d1ae28,[]), (28,48,0x10c661bd346023a4609628,[(16,0x80000000000d346b8a338)]), (28,49,0x800000000008e9c486708,[]), (28,50,0x800000000008e9e486708,[]), (28,51,0x10c661a894269388f9a448,[(16,0x40000000000000008a338)]), (28,52,0x80000000000d49c486708,[(8,0x800000000009182024338)]), (28,53,0x10c66047cd3a918201ae28,[]), (28,54,0x10c66047cd2256a4609628,[]), (28,55,0x10c66047cd22004d2d2e28,[]), (28,56,0x10c660474b4c1ae2508048,[]), (28,57,0x10c660474b4d1ae2508048,[]), (28,58,0x10c6604748c100933d1628,[]), (28,59,0x10c6604748da9a4401ae28,[]), (28,60,0x10c660400d71284fa9a448,[]), (28,61,0x10c6604748c100933d2e28,[]), (28,62,0x10c6604004b158d9a9a448,[]), (28,63,0x10c6604004b158dba9a448,[]), (28,65,0x800000000001275486708,[]), (28,66,0x8000000000012b5486708,[]), (28,67,0x800000000008af5486708,[]), (28,68,0x10c6614d306023a4609628,[]), (28,69,0x10c6614d346023a4609628,[]), (28,70,0x80000000000d55c486708,[(8,0x80000000000a9c2024338)]), (28,71,0x10c66047cd3aa9c201ae28,[]), (28,72,0x10c66047cd2256aa709628,[]), (28,73,0x10c66047cd22004f5d2e28,[]), (28,74,0x10c6604004d27574c1ae28,[]), (28,75,0x10c6604004d27574d1ae28,[]), (28,76,0x10c6604748c100956d1628,[]), (28,77,0x10c6604748dab28401ae28,[]), (28,78,0x10c6604009337db4709628,[]), (28,79,0x10c6604748c100956d2e28,[]), (28,80,0x10c6604009337db4c1ae28,[]), (28,81,0x10c6604009337db4d1ae28,[]), (28,82,0x800000000008975786708,[]), (28,83,0x10c6604748dabb06009628,[]), (28,84,0x10c6604748c13eaec1ae28,[]), (28,85,0x10c6604748c12c56365f48,[(8,0x4000000000000000bc338)]), (28,86,0x800000000001275786708,[]), (28,87,0x8000000000012b5786708,[])]),
    (29, 0xffffffffddfeff00000000, [(29,32,0x10c656300911284d276f49,[(9,0x80000000000d38801af38)]), (29,33,0x10c657140801349c486f49,[(9,0x80000000000d40801af38)]), (29,34,0x8000000000012b5b5e709,[(11,0x10ca66f23a460962812b58)]), (29,35,0x10c65714095adb06023e69,[]), (29,36,0x10c65714095adb46023e69,[]), (29,37,0x10c65712840256b6e23e69,[]), (29,38,0x10c6563004b14095adbe69,[]), (29,39,0x10c65712840256b7023e69,[]), (29,41,0x800000000009bf7a5e709,[(11,0x80000000000d3c8012738)]), (29,42,0x10c657adc08e918258a049,[(11,0x80000000000d408f9a738)]), (29,43,0x10c65714080366b6e23e69,[]), (29,44,0x10c656366b6f200258a049,[]), (29,45,0x10c65714080366b7023e69,[]), (29,46,0x10c6571408036eb6e23e69,[]), (29,47,0x10c65636eb6f200258a049,[]), (29,48,0x10c6571408036eb7023e69,[]), (29,50,0x800000000009bf515e709,[]), (29,51,0x10c6563004d27121a8a049,[]), (29,52,0x10c6563004b146a4e23e69,[]), (29,54,0x10c65712840256a4e23e69,[]), (29,55,0x10c657a918258a04023e69,[(11,0x800000000009388f9a738)]), (29,56,0x10c65714080366a4e23e69,[]), (29,57,0x10c6571408036ea4e23e69,[]), (29,58,0x800000000009e8b15e709,[]), (29,59,0x10c6563011f3d18258a049,[]), (29,60,0x10c657140804748c13ea69,[]), (29,61,0x10c657a9bc8e918258a049,[(11,0x40000000000000009a738)]), (29,62,0x800000000009e9835e709,[]), (29,63,0x800000000009e9a35e709,[]), (29,64,0x10c6563004b146a9023e69,[]), (29,65,0x10c657140801349c485349,[(9,0x80000000000a18258af38)]), (29,66,0x10c65712840256a9023e69,[]), (29,67,0x10c657aa18258a04023e69,[(11,0x80000000000a408f9a738)]), (29,68,0x10c65714080366a9023e69,[]), (29,69,0x10c6571408036ea9023e69,[]), (29,70,0x10c6563004b146aae23e69,[]), (29,71,0x10c656300911284d275749,[(9,0x80000000000a9c258af38)]), (29,72,0x10c65712840256aae23e69,[]), (29,73,0x10c657aa9c258a04023e69,[(11,0x80000000000ab88f9a738)]), (29,74,0x10c65714080366aae23e69,[]), (29,75,0x10c6571408036eaae23e69,[]), (29,76,0x10c6563011d2304bab3e69,[]), (29,77,0x10c657140804748dab3e69,[]), (29,78,0x10c6563011d2304fab3e69,[]), (29,79,0x800000000009beda5e709,[(11,0x80000000000b3c8012738)]), (29,80,0x10c657140956d306023e69,[]), (29,81,0x10c657140956d346023e69,[]), (29,82,0x10c6563009112eaf023e69,[]), (29,83,0x10c65714080136af023e69,[]), (29,84,0x10c6571408013eaf023e69,[]), (29,85,0x10c6563004b146af023e69,[]), (29,86,0x80000000000d5d835e709,[(9,0x80000000000bc0801af38)]), (29,87,0x10c65712840256af023e69,[])]),
    (30, 0xfffffffbdfffeb00000000, [(30,32,0x10c658300911284d276f49,[(9,0x80000000000d38801b338)]), (30,33,0x10c65835c4a1349c486f49,[(9,0x80000000000d40801b338)]), (30,35,0x8000000000012b5b66709,[(12,0x10ca66f23a460962812b58)]), (30,37,0x10c65835c50256b6e23e69,[]), (30,38,0x10c6583004b14095adbe69,[]), (30,39,0x10c65835c50256b7023e69,[]), (30,40,0x10c6583009115eb6e23e69,[]), (30,41,0x10c65835eb6f200258a049,[]), (30,42,0x10c6583009115eb7023e69,[]), (30,43,0x10c659adba460806b8a049,[(12,0x80000000000d388f9a738)]), (30,44,0x800000000009bf7a66709,[(12,0x80000000000d3c8012738)]), (30,45,0x10c659adc08e918258a049,[(12,0x80000000000d408f9a738)]), (30,46,0x10c65836eb6e9182023e69,[]), (30,47,0x10c65836eb6f200258a049,[]), (30,48,0x10c65836eb70200258a049,[]), (30,49,0x10c65835c74e9182023e69,[]), (30,50,0x10c6583011d2304b1d3e69,[]), (30,51,0x10c6583004d27121a8a049,[]), (30,52,0x10c6583004b146a4e23e69,[]), (30,54,0x10c65835c50256a4e23e69,[]), (30,55,0x10c6583009115ea4e23e69,[]), (30,56,0x10c659a918258ac6023e69,[(12,0x800000000009388f9a738)]), (30,57,0x10c65836ea4e200258a049,[]), (30,59,0x10c65835c502011d236a69,[]), (30,60,0x10c6583011f3d1c258a049,[]), (30,61,0x800000000009e96366709,[]), (30,62,0x10c659a9bc8e918258a049,[(12,0x40000000000000009a738)]), (30,63,0x800000000009e9a366709,[]), (30,64,0x10c6583004b146a9023e69,[]), (30,65,0x10c65835c4a1349c485349,[(9,0x80000000000a40801b338)]), (30,66,0x10c65835c50256a9023e69,[]), (30,67,0x10c6583009115ea9023e69,[]), (30,68,0x10c659aa18258ac6023e69,[(12,0x80000000000a408f9a738)]), (30,69,0x10c65836ea90200258a049,[]), (30,70,0x10c6583004b146aae23e69,[]), (30,71,0x10c658300911284d275749,[(9,0x80000000000ab8801b338)]), (30,72,0x10c65835c50256aae23e69,[]), (30,73,0x10c6583009115eaae23e69,[]), (30,74,0x10c659aa9c258ac6023e69,[(12,0x80000000000ab88f9a738)]), (30,75,0x10c65836eaa709a4e23e69,[]), (30,76,0x10c6583011d2304bab3e69,[]), (30,77,0x10c658300911284dab3e69,[]), (30,78,0x10c6583011d2304fab3e69,[]), (30,79,0x10c65835eacf200258a049,[]), (30,80,0x800000000009beda66709,[(12,0x80000000000b3c8012738)]), (30,81,0x10c65836eacf200258a049,[]), (30,82,0x10c6583009112eaf023e69,[]), (30,83,0x10c65835c4a136af023e69,[]), (30,84,0x10c65835c4a13eaf023e69,[]), (30,85,0x800000000001235766709,[]), (30,86,0x10c65835c4a1349c485f49,[(9,0x4000000000000000bb338)]), (30,87,0x8000000000012b5766709,[])]),
    (31, 0xfffffffbdffff300000000, [(31,32,0x10c65a300911284d276f49,[(9,0x80000000000d38801b738)]), (31,33,0x10c65a35c4a1349c486f49,[(9,0x80000000000d40801b738)]), (31,36,0x8000000000012b5b6e709,[(13,0x10ca66f23a460962812b58)]), (31,37,0x10c65a35c50256b6e23e69,[]), (31,38,0x10c65a3004b14095adbe69,[]), (31,39,0x10c65a35c50256b7023e69,[]), (31,40,0x10c65a3009115eb6e23e69,[]), (31,41,0x10c65a35eb6f200258a049,[]), (31,42,0x10c65a3009115eb7023e69,[]), (31,43,0x10c65a366b6e9182023e69,[]), (31,44,0x10c65a366b6f200258a049,[]), (31,45,0x10c65a366b70200258a049,[]), (31,46,0x10c65badba460806b8a049,[(13,0x80000000000d388f9a738)]), (31,47,0x800000000009bf7a6e709,[(13,0x80000000000d3c8012738)]), (31,48,0x10c65badc08e918258a049,[(13,0x80000000000d408f9a738)]), (31,49,0x10c65a35c74e9182023e69,[]), (31,50,0x10c65a3011d2304b1d3e69,[]), (31,51,0x10c65a3004d27121a8a049,[]), (31,52,0x10c65a3004b146a4e23e69,[]), (31,54,0x10c65a35c50256a4e23e69,[]), (31,55,0x10c65a3009115ea4e23e69,[]), (31,56,0x10c65a366a4e200258a049,[]), (31,57,0x10c65ba918258ac6023e69,[(13,0x800000000009388f9a738)]), (31,59,0x10c65a35c502011d236a69,[]), (31,60,0x10c65a3011f3d1c258a049,[]), (31,61,0x800000000009e9636e709,[]), (31,62,0x800000000009e9836e709,[]), (31,63,0x10c65ba9bc8e918258a049,[(13,0x40000000000000009a738)]), (31,64,0x10c65a3004b146a9023e69,[]), (31,65,0x10c65a35c4a1349c485349,[(9,0x80000000000a40801b738)]), (31,66,0x10c65a35c50256a9023e69,[]), (31,67,0x10c65a3009115ea9023e69,[]), (31,68,0x10c65a366a90200258a049,[]), (31,69,0x10c65baa18258ac6023e69,[(13,0x80000000000a408f9a738)]), (31,70,0x10c65a3004b146aae23e69,[]), (31,71,0x10c65a300911284d275749,[(9,0x80000000000ab8801b738)]), (31,72,0x10c65a35c50256aae23e69,[]), (31,73,0x10c65a3009115eaae23e69,[]), (31,74,0x10c65a366aa709a4e23e69,[]), (31,75,0x10c65baa9c258ac6023e69,[(13,0x80000000000ab88f9a738)]), (31,76,0x10c65a3011d2304bab3e69,[]), (31,77,0x10c65a300911284dab3e69,[]), (31,78,0x10c65a3011d2304fab3e69,[]), (31,79,0x10c65a35eacf200258a049,[]), (31,80,0x10c65a366acf200258a049,[]), (31,81,0x800000000009beda6e709,[(13,0x80000000000b3c8012738)]), (31,82,0x10c65a3009112eaf023e69,[]), (31,83,0x10c65a35c4a136af023e69,[]), (31,84,0x10c65a35c4a13eaf023e69,[]), (31,85,0x10c65a3004b146af023e69,[]), (31,86,0x80000000000d5d836e709,[(9,0x80000000000bc0801b738)]), (31,87,0x10c65a35c50256af023e69,[])])
  ]
  exact b1_chunk_extract 26 32 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_6 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 32 => 0xffff7fffdbfefa00000000 | 33 => 0xfffffdfffdffdc00000000 | 34 => 0xffffffff7fffe000000000 | 35 => 0xfffffffeffffe000000000 | 36 => 0xfffffffdffffe000000000 | 37 => 0xffffffffffb7c000000000 | 38 => 0xfffffffbf56f8000000000 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 32 ≤ i → i < 39 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (32, 0xffff7fffdbfefa00000000, [(32,33,0x80000000000d6e0476709,[(9,0x10cba46096281266f24358)]), (32,35,0x10c65d2304b158d9bd2849,[]), (32,36,0x10c65d2304b158dbbd2849,[]), (32,37,0x8000000000012b5b76709,[(14,0x10ca66f23a460962812b58)]), (32,38,0x10c65d2304b14095adbe69,[]), (32,39,0x10c65d23040256b7023e69,[]), (32,41,0x10c65d2304024457adbe69,[]), (32,42,0x10c65d2304b15eb7023e69,[]), (32,43,0x10c65dbd306b8a04023e69,[(14,0x80000000000d306012738)]), (32,44,0x10c65d2304b158d9adbe69,[]), (32,45,0x10c65d23040366b7023e69,[]), (32,46,0x10c65dbd346b8a04023e69,[(14,0x80000000000d346012738)]), (32,47,0x10c65d2304b158dbadbe69,[]), (32,48,0x10c65d2304036eb7023e69,[]), (32,49,0x800000000001223a76709,[(14,0x800000000008ac6012738)]), (32,51,0x10c65d2304035c75023e69,[]), (32,52,0x800000000001235276709,[]), (32,54,0x8000000000012b5276709,[]), (32,55,0x10c65c400d7a918258a049,[]), (32,56,0x10c65d2d306b8a04023e69,[]), (32,57,0x10c65d2d346b8a04023e69,[]), (32,58,0x10c65c47cf450806b8a049,[]), (32,59,0x800000000009e8d276709,[]), (32,60,0x10c65c47cf470806b8a049,[]), (32,61,0x10c65d2304b1408035ea69,[]), (32,62,0x10c65d2304024456366a69,[]), (32,63,0x10c65d230402445636ea69,[]), (32,64,0x10c65d2304b146a9023e69,[]), (32,65,0x80000000000d50d276709,[(9,0x80000000000a182023b38)]), (32,66,0x10c65d23040256a9023e69,[]), (32,67,0x10c65d2304b15ea9023e69,[]), (32,68,0x10c65d23040366a9023e69,[]), (32,69,0x10c65d2304036ea9023e69,[]), (32,70,0x800000000001235576709,[]), (32,72,0x8000000000012b5576709,[]), (32,73,0x10c65d2304f5d2c6023e69,[]), (32,74,0x10c65d2304f5d306023e69,[]), (32,75,0x10c65d2304f5d346023e69,[]), (32,76,0x10c65d2304035c4bab3e69,[]), (32,77,0x10c65c400d71284dab3e69,[]), (32,78,0x10c65c400d71284fab3e69,[]), (32,79,0x10c65d2304024457ab3e69,[]), (32,80,0x10c65d2304b158d9ab3e69,[]), (32,81,0x10c65d2304b158dbab3e69,[]), (32,82,0x10c65d2304babb06023e69,[]), (32,83,0x10c65c4004dabb06b8a049,[]), (32,84,0x10c65d2304fabb06023e69,[]), (32,85,0x10c65d2304b146af023e69,[]), (32,86,0x80000000000d5e0476709,[(9,0x80000000000bb06023b38)]), (32,87,0x10c65d23040256af023e69,[])]),
    (33, 0xfffffdfffdffdc00000000, [(33,34,0x10c6604748c12c57bd2849,[]), (33,35,0x10c6604004b158d9bd2849,[]), (33,36,0x10c6604004b158dbbd2849,[]), (33,38,0x10c660400d714095adbe69,[]), (33,39,0x8000000000012b5b86709,[(16,0x10ca66f23a460962812b58)]), (33,40,0x10c6604004d276f4b8a049,[]), (33,41,0x10c6604748c12c57adbe69,[]), (33,42,0x10c661bd2e2509a4e23e69,[(16,0x80000000000d2e2812738)]), (33,43,0x10c660476f4c180258a049,[]), (33,44,0x10c66040091158d9adbe69,[]), (33,45,0x10c661bd306009a4e23e69,[(16,0x80000000000d306012738)]), (33,46,0x10c660476f4d180258a049,[]), (33,47,0x10c66040091158dbadbe69,[]), (33,48,0x10c661bd346009a4e23e69,[(16,0x80000000000d346012738)]), (33,50,0x10c6604748c100d71d3e69,[]), (33,51,0x800000000001223a86709,[(16,0x800000000008ac6012738)]), (33,52,0x10c660400d71284d2d2049,[]), (33,53,0x80000000000d49c486709,[(9,0x800000000009182024338)]), (33,54,0x10c660400d71284d2d2849,[]), (33,55,0x10c660400d7a918258a049,[]), (33,56,0x10c6604004d2d306b8a049,[]), (33,57,0x10c6604004d2d346b8a049,[]), (33,58,0x10c6604748c100d712ea69,[]), (33,59,0x10c66047cf460806b8a049,[]), (33,60,0x10c66047cf470806b8a049,[]), (33,61,0x10c6604748c1009115ea69,[]), (33,62,0x10c6604748c12c56366a69,[]), (33,63,0x10c6604748c12c5636ea69,[]), (33,64,0x800000000001235486709,[]), (33,66,0x8000000000012b5486709,[]), (33,67,0x10c6614d2e2509a4e23e69,[]), (33,68,0x10c6614d306009a4e23e69,[]), (33,69,0x10c6614d346009a4e23e69,[]), (33,70,0x10c660400d71284f5d2049,[]), (33,71,0x80000000000d55c486709,[(9,0x80000000000a9c2024338)]), (33,72,0x10c660400d71284f5d2849,[]), (33,73,0x10c6604004d27574b8a049,[]), (33,74,0x10c6604004f5d306b8a049,[]), (33,75,0x10c6604004f5d346b8a049,[]), (33,76,0x10c66047db450806b8a049,[]), (33,77,0x10c660400d71284dab3e69,[]), (33,78,0x10c660400d71284fab3e69,[]), (33,79,0x10c6604748c12c57ab3e69,[]), (33,80,0x10c66040091158d9ab3e69,[]), (33,81,0x10c66040091158dbab3e69,[]), (33,82,0x10c6604004babb06b8a049,[]), (33,83,0x10c6617d18258ac6023e69,[]), (33,84,0x10c6617d1c258ac6023e69,[]), (33,85,0x800000000001235786709,[]), (33,86,0x10c6604748c12c56365f49,[(9,0x4000000000000000bc338)]), (33,87,0x8000000000012b5786709,[])]),
    (34, 0xffffffff7fffe000000000, [(34,37,0x10c656300911284d276f4a,[(10,0x80000000000d38801af38)]), (34,38,0x10c6563004b1409337ef4a,[(10,0x80000000000d3c801af38)]), (34,39,0x10c6571284024cde486f4a,[(10,0x80000000000d40801af38)]), (34,40,0x10c657adba460808f9a44a,[(11,0x80000000000d388012b38)]), (34,41,0x10c657adbc8e918258a04a,[(11,0x80000000000d3e6912b38)]), (34,42,0x10c657adc08e918258a04a,[(11,0x80000000000d408012b38)]), (34,43,0x10c656366b6e918258a04a,[]), (34,44,0x10c65712840366b6f9a44a,[]), (34,45,0x10c656366b70200258a04a,[]), (34,46,0x10c65636eb6e918258a04a,[]), (34,47,0x10c6571284036eb6f9a44a,[]), (34,48,0x10c65636eb70200258a04a,[]), (34,49,0x10c6563004b1d388f9a44a,[]), (34,50,0x10c6563004d2711fa8a04a,[]), (34,51,0x10c6563004b1d408f9a44a,[]), (34,52,0x10c657146a460808f9a44a,[]), (34,53,0x10c6571284d2d266f2004a,[]), (34,54,0x10c6571284024cde474b4a,[(10,0x80000000000918258af38)]), (34,56,0x10c656366a460808f9a44a,[]), (34,57,0x10c65636ea460808f9a44a,[]), (34,58,0x10c6563011d2304ba9a44a,[]), (34,59,0x10c657128404748da9a44a,[]), (34,60,0x10c6563011d2304fa9a44a,[]), (34,61,0x800000000001267a5e70a,[(11,0x800000000009bc8012b38)]), (34,62,0x10c656366a6f200258a04a,[]), (34,63,0x10c65636ea6f200258a04a,[]), (34,64,0x10c657146a869388f9a44a,[]), (34,65,0x10c6571284d271214d244a,[]), (34,66,0x10c6571284024cde48534a,[(10,0x80000000000a18258af38)]), (34,67,0x10c657aa408e918258a04a,[(11,0x80000000000a408012b38)]), (34,68,0x10c656366a869388f9a44a,[]), (34,69,0x10c65636ea869388f9a44a,[]), (34,70,0x10c657146aa70808f9a44a,[]), (34,71,0x10c6563011d2304f5d244a,[]), (34,72,0x10c656300911284d27574a,[(10,0x80000000000a9c258af38)]), (34,73,0x10c657aa9c269388f9a44a,[(11,0x80000000000ab88012b38)]), (34,74,0x10c656366aa70808f9a44a,[]), (34,75,0x10c65636eaa70808f9a44a,[]), (34,76,0x80000000000b68b15e70a,[]), (34,77,0x10c657140933791d236aca,[]), (34,78,0x10c657140804748c13eaca,[]), (34,79,0x10c657ab3c8e918258a04a,[(11,0x4000000000000000b2b38)]), (34,80,0x80000000000b69835e70a,[]), (34,81,0x80000000000b69a35e70a,[]), (34,82,0x10c6563004babc08f9a44a,[]), (34,83,0x10c6571284dabc08f9a44a,[]), (34,84,0x10c6571284fabc08f9a44a,[]), (34,85,0x10c657146aec1808f9a44a,[]), (34,86,0x10c6571284d271217d244a,[]), (34,87,0x80000000000d5d835e70a,[(10,0x80000000000bc0801af38)])]),
    (35, 0xfffffffeffffe000000000, [(35,37,0x10c658300911284d276f4a,[(10,0x80000000000d38801b338)]), (35,38,0x10c6583004b1409337ef4a,[(10,0x80000000000d3c801b338)]), (35,39,0x10c65835c5024cde486f4a,[(10,0x80000000000d40801b338)]), (35,40,0x10c6583004d276f4b8a04a,[]), (35,41,0x10c6583004b15eb6f9a44a,[]), (35,42,0x10c65835eb70200258a04a,[]), (35,43,0x10c659adba460808f9a44a,[(12,0x80000000000d388012b38)]), (35,44,0x10c659adbc8e918258a04a,[(12,0x80000000000d3e6912b38)]), (35,45,0x10c659adc08e918258a04a,[(12,0x80000000000d408012b38)]), (35,46,0x10c65836eb6e918258a04a,[]), (35,47,0x10c65836eb6f200258a04a,[]), (35,48,0x10c65836eb70200258a04a,[]), (35,49,0x10c6583004b1d388f9a44a,[]), (35,50,0x10c6583004d2711fa8a04a,[]), (35,51,0x10c6583004b1d408f9a44a,[]), (35,52,0x10c65835c51a9388f9a44a,[]), (35,53,0x10c65835c4a1011d2d244a,[]), (35,54,0x10c65835c5024cde474b4a,[(10,0x80000000000938801b338)]), (35,55,0x10c65835ea460808f9a44a,[]), (35,57,0x10c65836ea460808f9a44a,[]), (35,58,0x10c6583011d2304ba9a44a,[]), (35,59,0x10c6583011f3d18258a04a,[]), (35,60,0x10c6583011d2304fa9a44a,[]), (35,61,0x10c65835ea6f200258a04a,[]), (35,62,0x800000000001267a6670a,[(12,0x800000000009bc8012b38)]), (35,63,0x10c65836ea6f200258a04a,[]), (35,64,0x10c65835c51aa408f9a44a,[]), (35,65,0x10c6583004d271214d244a,[]), (35,66,0x10c65835c5024cde48534a,[(10,0x80000000000a40801b338)]), (35,67,0x10c65835ea869388f9a44a,[]), (35,68,0x10c659aa1a4e2006b8a04a,[(12,0x80000000000a408012b38)]), (35,69,0x10c65836ea869388f9a44a,[]), (35,70,0x10c65835c51aab88f9a44a,[]), (35,71,0x10c65835c4a1349d5d244a,[]), (35,72,0x10c658300911284d27574a,[(10,0x80000000000ab8801b338)]), (35,73,0x10c65835eaa70808f9a44a,[]), (35,74,0x10c659aa9c269388f9a44a,[(12,0x80000000000ab88012b38)]), (35,75,0x10c65836eaa70808f9a44a,[]), (35,76,0x10c6583011f3489112eaca,[]), (35,77,0x10c658300933791d236aca,[]), (35,78,0x10c65835c4a13eacf9a44a,[]), (35,79,0x80000000000b69636670a,[]), (35,80,0x10c659ab3c8e918258a04a,[(12,0x4000000000000000b2b38)]), (35,81,0x80000000000b69a36670a,[]), (35,82,0x10c65835c4babc08f9a44a,[]), (35,83,0x10c6583004dabc08f9a44a,[]), (35,84,0x10c6583004fabc08f9a44a,[]), (35,85,0x80000000000123576670a,[]), (35,86,0x80000000000127576670a,[]), (35,87,0x10c65835c5024cde485f4a,[(10,0x4000000000000000bb338)])]),
    (36, 0xfffffffdffffe000000000, [(36,37,0x10c65a300911284d276f4a,[(10,0x80000000000d38801b738)]), (36,38,0x10c65a3004b1409337ef4a,[(10,0x80000000000d3c801b738)]), (36,39,0x10c65a35c5024cde486f4a,[(10,0x80000000000d40801b738)]), (36,40,0x10c65a3004d276f4b8a04a,[]), (36,41,0x10c65a3004b15eb6f9a44a,[]), (36,42,0x10c65a35eb70200258a04a,[]), (36,43,0x10c65a366b6e918258a04a,[]), (36,44,0x10c65a366b6f200258a04a,[]), (36,45,0x10c65a366b70200258a04a,[]), (36,46,0x10c65badba460808f9a44a,[(13,0x80000000000d388012b38)]), (36,47,0x10c65badbc8e918258a04a,[(13,0x80000000000d3e6912b38)]), (36,48,0x10c65badc08e918258a04a,[(13,0x80000000000d408012b38)]), (36,49,0x10c65a3004b1d388f9a44a,[]), (36,50,0x10c65a3004d2711fa8a04a,[]), (36,51,0x10c65a3004b1d408f9a44a,[]), (36,52,0x10c65a35c51a9388f9a44a,[]), (36,53,0x10c65a35c4a1011d2d244a,[]), (36,54,0x10c65a35c5024cde474b4a,[(10,0x80000000000938801b738)]), (36,55,0x10c65a35ea460808f9a44a,[]), (36,56,0x10c65a366a460808f9a44a,[]), (36,58,0x10c65a3011d2304ba9a44a,[]), (36,59,0x10c65a3011f3d18258a04a,[]), (36,60,0x10c65a3011d2304fa9a44a,[]), (36,61,0x10c65a35ea6f200258a04a,[]), (36,62,0x10c65a366a6f200258a04a,[]), (36,63,0x800000000001267a6e70a,[(13,0x800000000009bc8012b38)]), (36,64,0x10c65a35c51aa408f9a44a,[]), (36,65,0x10c65a3004d271214d244a,[]), (36,66,0x10c65a35c5024cde48534a,[(10,0x80000000000a40801b738)]), (36,67,0x10c65a35ea869388f9a44a,[]), (36,68,0x10c65a366a869388f9a44a,[]), (36,69,0x10c65baa1a4e2006b8a04a,[(13,0x80000000000a408012b38)]), (36,70,0x10c65a35c51aab88f9a44a,[]), (36,71,0x10c65a35c4a1349d5d244a,[]), (36,72,0x10c65a300911284d27574a,[(10,0x80000000000ab8801b738)]), (36,73,0x10c65a35eaa70808f9a44a,[]), (36,74,0x10c65a366aa70808f9a44a,[]), (36,75,0x10c65baa9c269388f9a44a,[(13,0x80000000000ab88012b38)]), (36,76,0x10c65a3011f3489112eaca,[]), (36,77,0x10c65a300933791d236aca,[]), (36,78,0x10c65a35c4a13eacf9a44a,[]), (36,79,0x80000000000b69636e70a,[]), (36,80,0x80000000000b69836e70a,[]), (36,81,0x10c65bab3c8e918258a04a,[(13,0x4000000000000000b2b38)]), (36,82,0x10c65a35c4babc08f9a44a,[]), (36,83,0x10c65a3004dabc08f9a44a,[]), (36,84,0x10c65a3004fabc08f9a44a,[]), (36,85,0x10c65a35c51abc08f9a44a,[]), (36,86,0x10c65a3004d271217d244a,[]), (36,87,0x80000000000d5d836e70a,[(10,0x80000000000bc0801b738)])]),
    (37, 0xffffffffffb7c000000000, [(37,38,0x80000000000d6de47670a,[(10,0x10cba460806b8a0499bf58)]), (37,39,0x80000000000d6e047670a,[(10,0x10cba46096281266f24358)]), (37,40,0x10c65dbd2e250808f9a44a,[(14,0x80000000000d2e2812b38)]), (37,41,0x10c65d2304b15eb6f9a44a,[]), (37,42,0x10c65d23040486f4b8a04a,[]), (37,44,0x10c65d23040366b6f9a44a,[]), (37,45,0x10c65c486f4c180258a04a,[]), (37,47,0x10c65d2304036eb6f9a44a,[]), (37,48,0x10c65c486f4d180258a04a,[]), (37,49,0x800000000001223a7670a,[(14,0x800000000008ac6012b38)]), (37,50,0x10c65d2304035c74f9a44a,[]), (37,51,0x10c65d2304b1d408f9a44a,[]), (37,52,0x80000000000123527670a,[]), (37,53,0x80000000000127527670a,[]), (37,54,0x10c65c47cd22444a134b4a,[(10,0x400000000000000093b38)]), (37,55,0x10c65d2d2e250808f9a44a,[]), (37,56,0x10c65c4004d2d306b8a04a,[]), (37,57,0x10c65c4004d2d346b8a04a,[]), (37,58,0x10c65d2304035c4ba9a44a,[]), (37,59,0x10c65c400d71284da9a44a,[]), (37,60,0x10c65c400d71284fa9a44a,[]), (37,61,0x10c65d2304047cf4b8a04a,[]), (37,62,0x10c65d2304b158d9a9a44a,[]), (37,63,0x10c65d2304b158dba9a44a,[]), (37,64,0x10c65c400d71284d4d204a,[]), (37,65,0x10c65c400d71284d4d244a,[]), (37,66,0x80000000000d50d27670a,[(10,0x80000000000a182023b38)]), (37,67,0x10c65d23534b1808f9a44a,[]), (37,68,0x10c65d23534c1808f9a44a,[]), (37,69,0x10c65d23534d1808f9a44a,[]), (37,70,0x80000000000123557670a,[]), (37,71,0x80000000000127557670a,[]), (37,72,0x10c65c47cd22444a13d74a,[(10,0x4000000000000000abb38)]), (37,73,0x10c65d5d2e250808f9a44a,[]), (37,74,0x10c65d2304f5d306b8a04a,[]), (37,75,0x10c65d2304f5d346b8a04a,[]), (37,76,0x10c65c47cd2200d712eaca,[]), (37,77,0x80000000000b68d27670a,[]), (37,78,0x10c65c47cd22444a13eaca,[]), (37,79,0x10c65c47cd22004b15eaca,[]), (37,80,0x10c65d2304024456366aca,[]), (37,81,0x10c65d230402445636eaca,[]), (37,82,0x10c65d2304babc08f9a44a,[]), (37,83,0x10c65d236aec1808f9a44a,[]), (37,84,0x10c65d2304fabc08f9a44a,[]), (37,85,0x10c65d2304b158d97d204a,[]), (37,86,0x10c65d2304b158d97d244a,[]), (37,87,0x80000000000d5e047670a,[(10,0x80000000000bb06023b38)])]),
    (38, 0xfffffffbf56f8000000000, [(38,39,0x80000000000d6e047e70a,[(10,0x10cbe691222509a4e24358)]), (38,40,0x10c65e4004d276f4b8a04a,[]), (38,41,0x10c65fbd2e2509a4e2004a,[(15,0x80000000000d2e2812b38)]), (38,42,0x10c65e486f4b180258a04a,[]), (38,43,0x10c65e476f4c180258a04a,[]), (38,45,0x10c65e486f4c180258a04a,[]), (38,46,0x10c65e476f4d180258a04a,[]), (38,48,0x10c65e486f4d180258a04a,[]), (38,50,0x800000000001223a7e70a,[(15,0x800000000008ac6012b38)]), (38,52,0x10c65e400d71284d2d204a,[]), (38,53,0x10c65e400d71284d2d244a,[]), (38,54,0x80000000000d49c47e70a,[(10,0x800000000009182023f38)]), (38,55,0x10c65e400d7a918258a04a,[]), (38,56,0x10c65e4004d2d306b8a04a,[]), (38,57,0x10c65e4004d2d346b8a04a,[]), (38,59,0x10c65e400d71284da9a44a,[]), (38,60,0x10c65e400d71284fa9a44a,[]), (38,61,0x10c65e4748c12c57a9a44a,[]), (38,62,0x10c65e4004b158d9a9a44a,[]), (38,63,0x10c65e4004b158dba9a44a,[]), (38,64,0x10c65e400d71284d4d204a,[]), (38,65,0x10c65e400d71284d4d244a,[]), (38,66,0x80000000000d52047e70a,[(10,0x80000000000a1a4e23f38)]), (38,67,0x10c65e400d7aa18258a04a,[]), (38,68,0x10c65e4748d4d306b8a04a,[]), (38,69,0x10c65e4748d4d346b8a04a,[]), (38,70,0x10c65e400d71284f5d204a,[]), (38,71,0x10c65e400d71284f5d244a,[]), (38,72,0x80000000000d55c47e70a,[(10,0x80000000000a9c2023f38)]), (38,73,0x10c65e4004d27574b8a04a,[]), (38,74,0x10c65e4004f5d306b8a04a,[]), (38,75,0x10c65e4004f5d346b8a04a,[]), (38,76,0x50000000000000167e70a,[]), (38,77,0x50000000000000167e70a,[]), (38,78,0x50000000000000167e70a,[]), (38,79,0x50000000000000167e70a,[]), (38,80,0x50000000000000167e70a,[]), (38,81,0x50000000000000167e70a,[]), (38,82,0x10c65e4004babb06b8a04a,[]), (38,83,0x10c65e4748dabb06b8a04a,[]), (38,84,0x10c65e4004fabb06b8a04a,[]), (38,85,0x10c65e4004b158d97d204a,[]), (38,86,0x10c65e4004b158d97d244a,[]), (38,87,0x80000000000d5e047e70a,[(10,0x80000000000bb06023f38)])])
  ]
  exact b1_chunk_extract 32 39 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_7 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 39 => 0xfffffffffcdf0000000000 | 40 => 0xfffffffffc960000000000 | 41 => 0xfffffffffa4c0000000000 | 42 => 0xfffffffff6d80000000000 | 43 => 0xfffffffff6b00000000000 | 44 => 0xfffffffff6600000000000 | 45 => 0xfffffffff8000000000000 | 46 => 0xfffffffff7800000000000 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 39 ≤ i → i < 47 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (39, 0xfffffffffcdf0000000000, [(39,40,0x10c6604004d276f4b8a04a,[]), (39,41,0x10c6604004b15eb6f9a44a,[]), (39,42,0x10c661bd2e250808f9a44a,[(16,0x80000000000d2e2812b38)]), (39,43,0x10c660476f4c180258a04a,[]), (39,44,0x10c66047ef4c180258a04a,[]), (39,46,0x10c660476f4d180258a04a,[]), (39,47,0x10c66047ef4d180258a04a,[]), (39,50,0x10c6604748c12c74f9a44a,[]), (39,51,0x800000000001223a8670a,[(16,0x800000000008ac6012b38)]), (39,52,0x10c660400d71284d2d204a,[]), (39,53,0x10c660400d71284d2d244a,[]), (39,54,0x80000000000d49c48670a,[(10,0x800000000009182024338)]), (39,55,0x10c660400d7a918258a04a,[]), (39,56,0x10c6604004d2d306b8a04a,[]), (39,57,0x10c6604004d2d346b8a04a,[]), (39,58,0x10c66047cf450806b8a04a,[]), (39,59,0x10c660400d71284da9a44a,[]), (39,60,0x10c660400d71284fa9a44a,[]), (39,61,0x10c6604748c12c57a9a44a,[]), (39,62,0x10c6604004b158d9a9a44a,[]), (39,63,0x10c6604004b158dba9a44a,[]), (39,64,0x80000000000123548670a,[]), (39,65,0x80000000000127548670a,[]), (39,66,0x10c66047cd22444a13534a,[(10,0x4000000000000000a4338)]), (39,67,0x10c6614d2e250808f9a44a,[]), (39,68,0x10c6604748d4d306b8a04a,[]), (39,69,0x10c6604748d4d346b8a04a,[]), (39,70,0x10c660400d71284f5d204a,[]), (39,71,0x10c660400d71284f5d244a,[]), (39,72,0x80000000000d55c48670a,[(10,0x80000000000a9c2024338)]), (39,73,0x10c6604004d27574b8a04a,[]), (39,74,0x10c6604004f5d306b8a04a,[]), (39,75,0x10c6604004f5d346b8a04a,[]), (39,76,0x10c66047cd2200d712eaca,[]), (39,77,0x10c66047cd22444a136aca,[]), (39,78,0x10c66047cd22444a13eaca,[]), (39,79,0x10c6604748c1009115eaca,[]), (39,80,0x10c66047cd224456366aca,[]), (39,81,0x10c66047cd22445636eaca,[]), (39,82,0x10c6617d14269388f9a44a,[]), (39,83,0x10c6604748dabb06b8a04a,[]), (39,84,0x10c6617d1c269388f9a44a,[]), (39,85,0x80000000000123578670a,[]), (39,86,0x80000000000127578670a,[]), (39,87,0x10c66047cd224456365f4a,[(10,0x4000000000000000bc338)])]),
    (40, 0xfffffffffc960000000000, [(40,41,0x80000000000d6de47670b,[(11,0x10cba460806b8a0499bf58)]), (40,42,0x80000000000d6e047670b,[(11,0x10cba46096281266f24358)]), (40,44,0x10c65c400d9adbe691222b,[]), (40,47,0x10c65c400dbadbe691222b,[]), (40,50,0x800000000008e9e47670b,[]), (40,51,0x800000000008ea047670b,[]), (40,52,0x800000000008a3527670b,[]), (40,53,0x10c65c47cd3a918201222b,[]), (40,54,0x10c65c47cd2256a460962b,[]), (40,55,0x10c65c47cd22444a134b4b,[(11,0x400000000000000093b38)]), (40,56,0x800000000001b3527670b,[]), (40,57,0x800000000001b7527670b,[]), (40,58,0x10c65d2304ba9bc801222b,[]), (40,59,0x10c65c47cf46096281006b,[]), (40,60,0x10c65d2304fa9bc801222b,[]), (40,61,0x80000000000d4de47670b,[(11,0x800000000009a44023b38)]), (40,62,0x10c65d23040366a691222b,[]), (40,63,0x10c65d2304036ea691222b,[]), (40,64,0x10c65c47cd22004d4d222b,[]), (40,65,0x10c65d230404853491222b,[]), (40,66,0x10c65d2304048534a1222b,[]), (40,67,0x80000000000d50d27670b,[(11,0x80000000000a182023b38)]), (40,68,0x10c65c400911284d4d306b,[]), (40,69,0x10c65c400911284d4d346b,[]), (40,70,0x800000000008a3557670b,[]), (40,71,0x10c65c47cd3aa9c201222b,[]), (40,72,0x10c65c47cd2256aa70962b,[]), (40,73,0x10c65c47cd22444a13d74b,[(11,0x4000000000000000abb38)]), (40,74,0x800000000001b3557670b,[]), (40,75,0x800000000001b7557670b,[]), (40,76,0x10c65d2304bab3e691222b,[]), (40,77,0x10c65c4004dab3e691222b,[]), (40,78,0x10c65d2304fab3e691222b,[]), (40,79,0x80000000000d59e47670b,[(11,0x80000000000b284023b38)]), (40,80,0x10c65d23040366aca1222b,[]), (40,81,0x10c65d2304036eaca1222b,[]), (40,82,0x10c65d2304babc0801222b,[]), (40,83,0x10c65d236af023e691222b,[]), (40,84,0x10c65d2304fabc0801222b,[]), (40,85,0x10c65c47cd2200d97d222b,[]), (40,86,0x10c65d23040485f491222b,[]), (40,87,0x10c65d23040485f4a1222b,[])]),
    (41, 0xfffffffffa4c0000000000, [(41,42,0x80000000000d6e047e70b,[(11,0x10cbe691222509a4e24358)]), (41,43,0x10c65e400d9adba460962b,[]), (41,46,0x10c65e400dbadba460962b,[]), (41,49,0x800000000008e9c47e70b,[]), (41,51,0x800000000008ea047e70b,[]), (41,52,0x10c65f34891a938800962b,[]), (41,53,0x10c65f34ea46096281006b,[]), (41,54,0x10c65f34895a938800962b,[]), (41,55,0x80000000000d49c47e70b,[(11,0x800000000009182023f38)]), (41,56,0x10c65f34880366a460962b,[]), (41,57,0x10c65f3488036ea460962b,[]), (41,58,0x80000000000897537e70b,[]), (41,59,0x10c65e4748da9a4400962b,[]), (41,60,0x10c65e4748c13ea691222b,[]), (41,61,0x10c65e4748c12c5024cf4b,[(11,0x40000000000000009bf38)]), (41,62,0x800000000001b3537e70b,[]), (41,63,0x800000000001b7537e70b,[]), (41,64,0x10c65f348804748d4d222b,[]), (41,65,0x10c65f34ea86938801222b,[]), (41,66,0x10c65f34895aa40800962b,[]), (41,67,0x80000000000d52047e70b,[(11,0x80000000000a1a4e23f38)]), (41,68,0x10c65e4748d4d30601222b,[]), (41,69,0x10c65e4748d4d34601222b,[]), (41,70,0x10c65f348801349d5d222b,[]), (41,71,0x10c65e4004d2757491222b,[]), (41,72,0x10c65e4004d27574a1222b,[]), (41,73,0x80000000000d55c47e70b,[(11,0x80000000000a9c2023f38)]), (41,74,0x10c65f34880366aa70962b,[]), (41,75,0x10c65f3488036eaa70962b,[]), (41,76,0x80000000000897567e70b,[]), (41,77,0x10c65e4748dab28400962b,[]), (41,78,0x10c65e4748c13eaca1222b,[]), (41,79,0x10c65e4748c12c50255b4b,[(11,0x4000000000000000b3f38)]), (41,80,0x800000000001b3567e70b,[]), (41,81,0x800000000001b7567e70b,[]), (41,82,0x10c65e4748c100d97d162b,[]), (41,83,0x10c65e4748dabb0601222b,[]), (41,84,0x10c65f34880485f470962b,[]), (41,85,0x10c65e4748c100d97d222b,[]), (41,86,0x10c65f34eaf023a460962b,[]), (41,87,0x10c65f34895abc0800962b,[])]),
    (42, 0xfffffffff6d80000000000, [(42,43,0x10c660400d9adba460962b,[]), (42,44,0x10c660400d9adbe691222b,[]), (42,46,0x10c660400dbadba460962b,[]), (42,47,0x10c660400dbadbe691222b,[]), (42,49,0x800000000008e9c48670b,[]), (42,50,0x800000000008e9e48670b,[]), (42,52,0x10c66047cd22004d2d222b,[]), (42,53,0x10c66047cd3a918201222b,[]), (42,54,0x10c66047cd2256a460962b,[]), (42,55,0x80000000000d49c48670b,[(11,0x800000000009182024338)]), (42,56,0x10c660400911284d2d306b,[]), (42,57,0x10c660400911284d2d346b,[]), (42,58,0x10c6604748c12ea691222b,[]), (42,59,0x10c6604748da9a4400962b,[]), (42,60,0x10c6604748c13ea691222b,[]), (42,61,0x80000000000d4de48670b,[(11,0x800000000009a44024338)]), (42,62,0x10c6604004b140933d306b,[]), (42,63,0x10c6604004b140933d346b,[]), (42,64,0x800000000008a3548670b,[]), (42,65,0x10c66047cd3aa18201222b,[]), (42,66,0x10c66047cd2256a860962b,[]), (42,67,0x10c66047cd22444a13534b,[(11,0x4000000000000000a4338)]), (42,68,0x800000000001b3548670b,[]), (42,69,0x800000000001b7548670b,[]), (42,70,0x10c66047cd22004f5d222b,[]), (42,71,0x10c6604004d2757491222b,[]), (42,72,0x10c6604004d27574a1222b,[]), (42,73,0x80000000000d55c48670b,[(11,0x80000000000a9c2024338)]), (42,74,0x10c660400d9aaba460962b,[]), (42,75,0x10c660400dbaaba460962b,[]), (42,76,0x10c6604748c12eaca1222b,[]), (42,77,0x10c6604748dab3e691222b,[]), (42,78,0x10c6604748c13eaca1222b,[]), (42,79,0x80000000000d59e48670b,[(11,0x80000000000b284024338)]), (42,80,0x10c660400d9ab3e691222b,[]), (42,81,0x10c660400dbab3e691222b,[]), (42,82,0x80000000000897578670b,[]), (42,83,0x10c6617d1a4e23e691222b,[]), (42,84,0x10c6617d1c2023e691222b,[]), (42,85,0x800000000008a3578670b,[]), (42,86,0x10c66047cd3abb0601222b,[]), (42,87,0x10c6617d284023a460962b,[])]),
    (43, 0xfffffffff6b00000000000, [(43,44,0x80000000000d6de47670c,[(12,0x10cba460806b8a0499bf58)]), (43,45,0x80000000000d6e047670c,[(12,0x10cba46096281266f24358)]), (43,47,0x10c65d2304024cdfbd346c,[]), (43,49,0x800000000001ae3a7670c,[(14,0x800000000008a0401b338)]), (43,50,0x10c65d2304024cdfa8ac6c,[]), (43,52,0x10c65c40091a918258ac6c,[]), (43,53,0x10c65c4004d2d24488ac6c,[]), (43,54,0x10c65c4004d2d28488ac6c,[]), (43,55,0x800000000001af527670c,[]), (43,56,0x10c65c47cd22444a134b4c,[(12,0x400000000000000093b38)]), (43,57,0x800000000001b7527670c,[]), (43,58,0x10c65d2304ba9a4488ac6c,[]), (43,59,0x10c65c4004da9a4488ac6c,[]), (43,60,0x10c65d2304fa9a4488ac6c,[]), (43,61,0x10c65d2304b140933d2c6c,[]), (43,62,0x80000000000d4de47670c,[(12,0x800000000009a44023b38)]), (43,63,0x10c65d2304b140933d346c,[]), (43,64,0x10c65d230404853488ac6c,[]), (43,65,0x10c65c4004d4d24488ac6c,[]), (43,66,0x10c65c4004d4d28488ac6c,[]), (43,67,0x10c65c400911284d4d2c6c,[]), (43,68,0x80000000000d50d27670c,[(12,0x80000000000a182023b38)]), (43,69,0x10c65c400911284d4d346c,[]), (43,70,0x10c65c40091aa9c258ac6c,[]), (43,71,0x10c65d2304f5d24488ac6c,[]), (43,72,0x10c65d2304f5d28488ac6c,[]), (43,73,0x800000000001af557670c,[]), (43,74,0x10c65c47cd22444a13d74c,[(12,0x4000000000000000abb38)]), (43,75,0x800000000001b7557670c,[]), (43,76,0x10c65d2304bab28488ac6c,[]), (43,77,0x10c65c4004dab28488ac6c,[]), (43,78,0x10c65d2304fab28488ac6c,[]), (43,79,0x10c65d2304024cdf6d2c6c,[]), (43,80,0x80000000000d59e47670c,[(12,0x80000000000b284023b38)]), (43,81,0x10c65d2304024cdf6d346c,[]), (43,82,0x10c65c47cd2200d712eaec,[]), (43,83,0x80000000000be8d27670c,[]), (43,84,0x10c65c47cd22444a13eaec,[]), (43,85,0x10c65c47cd2200d7146aec,[]), (43,86,0x10c65d2304035c5024eaec,[]), (43,87,0x10c65d2304047cd2256aec,[])]),
    (44, 0xfffffffff6600000000000, [(44,45,0x80000000000d6e047e70c,[(12,0x10cbe691222509a4e24358)]), (44,46,0x10c65f348801349dbd346c,[]), (44,49,0x10c65f348801349da8ac6c,[]), (44,50,0x800000000001ae3a7e70c,[(15,0x800000000008a0401b338)]), (44,52,0x10c65f34880474b488ac6c,[]), (44,53,0x10c65e4004d2d24488ac6c,[]), (44,54,0x10c65e4004d2d28488ac6c,[]), (44,55,0x10c65f348911284d2d2c6c,[]), (44,56,0x80000000000d49c47e70c,[(12,0x800000000009182023f38)]), (44,57,0x10c65f348911284d2d346c,[]), (44,58,0x10c65e4004ba9a4488ac6c,[]), (44,59,0x10c65e4748da9a4488ac6c,[]), (44,60,0x10c65e4004fa9a4488ac6c,[]), (44,61,0x800000000001af537e70c,[]), (44,62,0x10c65e4748c12c5024cf4c,[(12,0x40000000000000009bf38)]), (44,63,0x800000000001b7537e70c,[]), (44,64,0x10c65f348804853488ac6c,[]), (44,65,0x10c65e4748d4d24488ac6c,[]), (44,66,0x10c65e4748d4d28488ac6c,[]), (44,67,0x10c65f348804748d4d2c6c,[]), (44,68,0x80000000000d52047e70c,[(12,0x80000000000a1a4e23f38)]), (44,69,0x10c65f348804748d4d346c,[]), (44,70,0x10c65e4004d2757488ac6c,[]), (44,71,0x10c65e4004f5d24488ac6c,[]), (44,72,0x10c65e4004f5d28488ac6c,[]), (44,73,0x10c65f348801349d5d2c6c,[]), (44,74,0x80000000000d55c47e70c,[(12,0x80000000000a9c2023f38)]), (44,75,0x10c65f348801349d5d346c,[]), (44,76,0x10c65e4004bab28488ac6c,[]), (44,77,0x10c65e4748dab28488ac6c,[]), (44,78,0x10c65e4004fab28488ac6c,[]), (44,79,0x800000000001af567e70c,[]), (44,80,0x10c65e4748c12c50255b4c,[(12,0x4000000000000000b3f38)]), (44,81,0x800000000001b7567e70c,[]), (44,82,0x10c65e4748c100d712eaec,[]), (44,83,0x10c65f3488035c4a136aec,[]), (44,84,0x10c65f348804748c13eaec,[]), (44,85,0x10c65e4748c100d7146aec,[]), (44,86,0x80000000000be9337e70c,[]), (44,87,0x10c65e4748c12c50256aec,[])]),
    (45, 0xfffffffff8000000000000, [(45,51,0x800000000001ae3a8670c,[(16,0x800000000008a0401b338)]), (45,52,0x10c66040091a918258ac6c,[]), (45,53,0x10c6604004d2d24488ac6c,[]), (45,54,0x10c6604004d2d28488ac6c,[]), (45,55,0x10c660400911284d2d2c6c,[]), (45,56,0x80000000000d49c48670c,[(12,0x800000000009182024338)]), (45,57,0x10c660400911284d2d346c,[]), (45,58,0x10c6604004ba9a4488ac6c,[]), (45,59,0x10c6604748da9a4488ac6c,[]), (45,60,0x10c6604004fa9a4488ac6c,[]), (45,61,0x10c6604004b140933d2c6c,[]), (45,62,0x80000000000d4de48670c,[(12,0x800000000009a44024338)]), (45,63,0x10c6604004b140933d346c,[]), (45,64,0x10c66040091aa18258ac6c,[]), (45,65,0x10c6604748d4d24488ac6c,[]), (45,66,0x10c6604748d4d28488ac6c,[]), (45,67,0x800000000001af548670c,[]), (45,68,0x10c66047cd22444a13534c,[(12,0x4000000000000000a4338)]), (45,69,0x800000000001b7548670c,[]), (45,70,0x10c6604004d2757488ac6c,[]), (45,71,0x10c6604004f5d24488ac6c,[]), (45,72,0x10c6604004f5d28488ac6c,[]), (45,73,0x10c660400911284f5d2c6c,[]), (45,74,0x80000000000d55c48670c,[(12,0x80000000000a9c2024338)]), (45,75,0x10c660400911284f5d346c,[]), (45,76,0x10c6604004bab28488ac6c,[]), (45,77,0x10c6604748dab28488ac6c,[]), (45,78,0x10c6604004fab28488ac6c,[]), (45,79,0x10c6604004b140956d2c6c,[]), (45,80,0x80000000000d59e48670c,[(12,0x80000000000b284024338)]), (45,81,0x10c6604004b140956d346c,[]), (45,82,0x50000000000000178670c,[]), (45,83,0x50000000000000178670c,[]), (45,84,0x50000000000000178670c,[]), (45,85,0x50000000000000178670c,[]), (45,86,0x50000000000000178670c,[]), (45,87,0x50000000000000178670c,[])]),
    (46, 0xfffffffff7800000000000, [(46,47,0x80000000000d6de47670d,[(13,0x10cba460806b8a0499bf58)]), (46,48,0x80000000000d6e047670d,[(13,0x10cba46096281266f24358)]), (46,49,0x800000000001ae3a7670d,[(14,0x800000000008a0401b738)]), (46,50,0x10c65d2304024cdfa8ac6d,[]), (46,52,0x10c65c40091a918258ac6d,[]), (46,53,0x10c65c4004d2d24488ac6d,[]), (46,54,0x10c65c4004d2d28488ac6d,[]), (46,55,0x800000000001af527670d,[]), (46,56,0x800000000001b3527670d,[]), (46,57,0x10c65c47cd22444a134b4d,[(13,0x400000000000000093b38)]), (46,58,0x10c65d2304ba9a4488ac6d,[]), (46,59,0x10c65c4004da9a4488ac6d,[]), (46,60,0x10c65d2304fa9a4488ac6d,[]), (46,61,0x10c65d2304b140933d2c6d,[]), (46,62,0x10c65d2304b140933d306d,[]), (46,63,0x80000000000d4de47670d,[(13,0x800000000009a44023b38)]), (46,64,0x10c65d230404853488ac6d,[]), (46,65,0x10c65c4004d4d24488ac6d,[]), (46,66,0x10c65c4004d4d28488ac6d,[]), (46,67,0x10c65c400911284d4d2c6d,[]), (46,68,0x10c65c400911284d4d306d,[]), (46,69,0x80000000000d50d27670d,[(13,0x80000000000a182023b38)]), (46,70,0x10c65c40091aa9c258ac6d,[]), (46,71,0x10c65d2304f5d24488ac6d,[]), (46,72,0x10c65d2304f5d28488ac6d,[]), (46,73,0x800000000001af557670d,[]), (46,74,0x800000000001b3557670d,[]), (46,75,0x10c65c47cd22444a13d74d,[(13,0x4000000000000000abb38)]), (46,76,0x10c65d2304bab28488ac6d,[]), (46,77,0x10c65c4004dab28488ac6d,[]), (46,78,0x10c65d2304fab28488ac6d,[]), (46,79,0x10c65d2304024cdf6d2c6d,[]), (46,80,0x10c65d2304024cdf6d306d,[]), (46,81,0x80000000000d59e47670d,[(13,0x80000000000b284023b38)]), (46,82,0x10c65d230402444babb06d,[]), (46,83,0x10c65c400911284dabb06d,[]), (46,84,0x10c65c400911284fabb06d,[]), (46,85,0x10c65d23040485f488ac6d,[]), (46,86,0x10c65d2304047cd3abb06d,[]), (46,87,0x10c65d2304b14095abb06d,[])])
  ]
  exact b1_chunk_extract 39 47 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_8 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 47 => 0xfffffffff7000000000000 | 48 => 0xfffffffff8000000000000 | 49 => 0xfdfffd0310000000000000 | 50 => 0xffffffc400000000000000 | 51 => 0xfdffff0000000000000000 | 52 => 0xfdffff0000000000000000 | 53 => 0xfdffff0000000000000000 | 54 => 0xfdffff0000000000000000 | 55 => 0xfdffff0000000000000000 | 56 => 0xfdffff0000000000000000 | 57 => 0xfdffff0000000000000000 | 58 => 0xfdffff0000000000000000 | 59 => 0xfdffff0000000000000000 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 47 ≤ i → i < 60 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (47, 0xfffffffff7000000000000, [(47,48,0x80000000000d6e047e70d,[(13,0x10cbe691222509a4e24358)]), (47,49,0x10c65f348801349da8ac6d,[]), (47,50,0x800000000001ae3a7e70d,[(15,0x800000000008a0401b738)]), (47,52,0x10c65f34880474b488ac6d,[]), (47,53,0x10c65e4004d2d24488ac6d,[]), (47,54,0x10c65e4004d2d28488ac6d,[]), (47,55,0x10c65f348911284d2d2c6d,[]), (47,56,0x10c65f348911284d2d306d,[]), (47,57,0x80000000000d49c47e70d,[(13,0x800000000009182023f38)]), (47,58,0x10c65e4004ba9a4488ac6d,[]), (47,59,0x10c65e4748da9a4488ac6d,[]), (47,60,0x10c65e4004fa9a4488ac6d,[]), (47,61,0x800000000001af537e70d,[]), (47,62,0x800000000001b3537e70d,[]), (47,63,0x10c65e4748c12c5024cf4d,[(13,0x40000000000000009bf38)]), (47,64,0x10c65f348804853488ac6d,[]), (47,65,0x10c65e4748d4d24488ac6d,[]), (47,66,0x10c65e4748d4d28488ac6d,[]), (47,67,0x10c65f348804748d4d2c6d,[]), (47,68,0x10c65f348804748d4d306d,[]), (47,69,0x80000000000d52047e70d,[(13,0x80000000000a1a4e23f38)]), (47,70,0x10c65e4004d2757488ac6d,[]), (47,71,0x10c65e4004f5d24488ac6d,[]), (47,72,0x10c65e4004f5d28488ac6d,[]), (47,73,0x10c65f348801349d5d2c6d,[]), (47,74,0x10c65f348801349d5d306d,[]), (47,75,0x80000000000d55c47e70d,[(13,0x80000000000a9c2023f38)]), (47,76,0x10c65e4004bab28488ac6d,[]), (47,77,0x10c65e4748dab28488ac6d,[]), (47,78,0x10c65e4004fab28488ac6d,[]), (47,79,0x800000000001af567e70d,[]), (47,80,0x800000000001b3567e70d,[]), (47,81,0x10c65e4748c12c50255b4d,[(13,0x4000000000000000b3f38)]), (47,82,0x10c65e485f45080488ac6d,[]), (47,83,0x10c65f348804748dabb06d,[]), (47,84,0x10c65f348911284fabb06d,[]), (47,85,0x10c65f3488012c51abb06d,[]), (47,86,0x10c65e4004b14093abb06d,[]), (47,87,0x10c65e4004b14095abb06d,[])]),
    (48, 0xfffffffff8000000000000, [(48,51,0x800000000001ae3a8670d,[(16,0x800000000008a0401b738)]), (48,52,0x10c66040091a918258ac6d,[]), (48,53,0x10c6604004d2d24488ac6d,[]), (48,54,0x10c6604004d2d28488ac6d,[]), (48,55,0x10c660400911284d2d2c6d,[]), (48,56,0x10c660400911284d2d306d,[]), (48,57,0x80000000000d49c48670d,[(13,0x800000000009182024338)]), (48,58,0x10c6604004ba9a4488ac6d,[]), (48,59,0x10c6604748da9a4488ac6d,[]), (48,60,0x10c6604004fa9a4488ac6d,[]), (48,61,0x10c6604004b140933d2c6d,[]), (48,62,0x10c6604004b140933d306d,[]), (48,63,0x80000000000d4de48670d,[(13,0x800000000009a44024338)]), (48,64,0x10c66040091aa18258ac6d,[]), (48,65,0x10c6604748d4d24488ac6d,[]), (48,66,0x10c6604748d4d28488ac6d,[]), (48,67,0x800000000001af548670d,[]), (48,68,0x800000000001b3548670d,[]), (48,69,0x10c66047cd22444a13534d,[(13,0x4000000000000000a4338)]), (48,70,0x10c6604004d2757488ac6d,[]), (48,71,0x10c6604004f5d24488ac6d,[]), (48,72,0x10c6604004f5d28488ac6d,[]), (48,73,0x10c660400911284f5d2c6d,[]), (48,74,0x10c660400911284f5d306d,[]), (48,75,0x80000000000d55c48670d,[(13,0x80000000000a9c2024338)]), (48,76,0x10c6604004bab28488ac6d,[]), (48,77,0x10c6604748dab28488ac6d,[]), (48,78,0x10c6604004fab28488ac6d,[]), (48,79,0x10c6604004b140956d2c6d,[]), (48,80,0x10c6604004b140956d306d,[]), (48,81,0x80000000000d59e48670d,[(13,0x80000000000b284024338)]), (48,82,0x10c66047cd22444babb06d,[]), (48,83,0x10c660400911284dabb06d,[]), (48,84,0x10c660400911284fabb06d,[]), (48,85,0x10c6604748c12c51abb06d,[]), (48,86,0x10c6604004b14093abb06d,[]), (48,87,0x10c6604004b14095abb06d,[])]),
    (49, 0xfdfffd0310000000000000, [(49,52,0x10c388f9a448d48c100d71,[]), (49,56,0x8000000000058d9a93b11,[]), (49,57,0x8000000000058dba93b11,[]), (49,64,0x8000000000046a8693b11,[]), (49,66,0x10c3a46a69424cde400d71,[]), (49,67,0x800000000005ea8693b11,[]), (49,68,0x10c388f9a44009a9a60d71,[]), (49,69,0x10c388f9a44009a9a68d71,[]), (49,70,0x10c388f9a448d54e100d71,[]), (49,71,0x800000000004093aabb11,[]), (49,72,0x800000000004095aabb11,[]), (49,73,0x10c388f9a4401af55384b1,[]), (49,74,0x8000000000058d9aabb11,[]), (49,75,0x8000000000058dbaabb11,[]), (49,76,0x800000000002eacf23b11,[]), (49,77,0x10c3a46d59424cde400d71,[]), (49,78,0x10c3a4609f567cd2200d71,[]), (49,79,0x800000000005eacf23b11,[]), (49,80,0x10c3a46080499beda60d71,[]), (49,82,0x800000000002eaf023b11,[]), (49,83,0x10c388f9a44009b5760d71,[]), (49,84,0x10c388f9a44009f5760d71,[]), (49,85,0x8000000000046af023b11,[]), (49,86,0x10c3a460808f9a75760d71,[]), (49,87,0x10c388f9a44ad5d83004b1,[])]),
    (50, 0xffffffc400000000000000, [(50,58,0x10c3c8e91825d4d2200d71,[]), (50,62,0x8000000000058d9a9bf11,[]), (50,63,0x8000000000058dba9bf11,[]), (50,64,0x8000000000046a9023f11,[]), (50,65,0x10c3e69d5204748c100d71,[]), (50,66,0x10c3e6912b54349c400d71,[]), (50,67,0x800000000005ea9023f11,[]), (50,68,0x10c3e691008e91a9a60d71,[]), (50,69,0x10c3e691008e91a9a68d71,[]), (50,70,0x8000000000046aae23f11,[]), (50,71,0x10c3e69d54e1349c400d71,[]), (50,72,0x10c3c8e91827ae94200d71,[]), (50,73,0x800000000005eaae23f11,[]), (50,74,0x10c3e691002693aba60d71,[]), (50,75,0x10c3e691002693aba68d71,[]), (50,76,0x10c3c8e91825d594200d71,[]), (50,77,0x80000000000284dab3f11,[]), (50,78,0x80000000000284fab3f11,[]), (50,79,0x10c3c8e918201af5650911,[]), (50,80,0x8000000000058d9ab3f11,[]), (50,81,0x8000000000058dbab3f11,[]), (50,82,0x800000000002eaf023f11,[]), (50,83,0x10c3e691008e91b5760d71,[]), (50,84,0x10c3c8e91827d5d8300911,[]), (50,85,0x8000000000046af023f11,[]), (50,86,0x10c3c8e918201275760d71,[]), (50,87,0x10c3c8e9182012b5760d71,[])]),
    (51, 0xfdffff0000000000000000, [(51,64,0x10c408f9a448d50c100d71,[]), (51,65,0x800000000004093aa4311,[]), (51,66,0x800000000004095aa4311,[]), (51,67,0x10c408f9a4401af54304b1,[]), (51,68,0x8000000000058d9aa4311,[]), (51,69,0x8000000000058dbaa4311,[]), (51,70,0x8000000000046aae24311,[]), (51,71,0x10c408e91827ae92200d71,[]), (51,72,0x10c408e91827ae94200d71,[]), (51,73,0x800000000005eaae24311,[]), (51,74,0x10c408f9a44009eba60d71,[]), (51,75,0x10c408f9a44009eba68d71,[]), (51,76,0x800000000002eacf24311,[]), (51,77,0x10c408e91b567cd2200d71,[]), (51,78,0x10c408e91827d594200d71,[]), (51,79,0x800000000005eacf24311,[]), (51,80,0x10c408e9182012ada60d71,[]), (51,82,0x10c408f9a4400975760d71,[]), (51,83,0x80000000000284dabc311,[]), (51,84,0x80000000000284fabc311,[]), (51,85,0x10c408e918201235760d71,[]), (51,86,0x800000000004093abc311,[]), (51,87,0x800000000004095abc311,[])]),
    (52, 0xfdffff0000000000000000, [(52,64,0x8000000000071214d2312,[(8,0x400000000000000035312)]), (52,65,0x800000000003534912312,[]), (52,66,0x800000000003534a12312,[]), (52,67,0x800000000003534b8a312,[]), (52,68,0x10c20400962b1b354811d2,[]), (52,69,0x10c20400962b1b754811d2,[]), (52,70,0x80000000000304f5d2312,[(8,0x400000000000000075712)]), (52,71,0x800000000007574912312,[]), (52,72,0x800000000007574a12312,[]), (52,73,0x800000000007574b8a312,[]), (52,74,0x10c20499bc801b355384d2,[]), (52,75,0x10c20499bc801b755384d2,[]), (52,76,0x10c20499beda2c563011d2,[]), (52,77,0x8000000000036aca12312,[]), (52,78,0x10c20401ae2509f56791d2,[]), (52,79,0x10c20499beda5c4a1011d2,[]), (52,80,0x10c20400962b1b356791d2,[]), (52,82,0x10c2225d5d8300933791d2,[]), (52,83,0x10c20401ae2509b57811d2,[]), (52,84,0x10c20401ae2509f57811d2,[]), (52,85,0x8000000000071217d2312,[(8,0x800000000003040485f12)]), (52,86,0x10c22250806cbe933791d2,[]), (52,87,0x10c222b1b2fa50933791d2,[])]),
    (53, 0xfdffff0000000000000000, [(53,64,0x800000000003534812712,[]), (53,65,0x8000000000071214d2712,[(9,0x400000000000000035312)]), (53,66,0x800000000003534a12712,[]), (53,67,0x10c2448894201af54811d2,[]), (53,68,0x10c24400962b1b354811d2,[]), (53,69,0x10c24400962b1b754811d2,[]), (53,70,0x800000000007574812712,[]), (53,71,0x80000000000304f5d2712,[(9,0x400000000000000075712)]), (53,72,0x800000000007574a12712,[]), (53,73,0x10c244889427ae963011d2,[]), (53,74,0x10c266f200488ac6cd55d2,[]), (53,75,0x10c266f200488ac6dd55d2,[]), (53,76,0x10c24488ac6009756791d2,[]), (53,77,0x8000000000036acf9a712,[]), (53,78,0x10c24401ae2509f56791d2,[]), (53,79,0x10c2448894201af56791d2,[]), (53,80,0x10c24400962b1b356791d2,[]), (53,82,0x10c24488ac6009757811d2,[]), (53,83,0x10c24401ae2509b57811d2,[]), (53,84,0x10c24401ae2509f57811d2,[]), (53,85,0x10c2448d5d835c4a1011d2,[]), (53,86,0x8000000000071217d2712,[(9,0x800000000003040485f12)]), (53,87,0x10c244ad5d835c4a1011d2,[])]),
    (54, 0xfdffff0000000000000000, [(54,64,0x800000000003534812b12,[]), (54,65,0x800000000003534912b12,[]), (54,66,0x8000000000071214d2b12,[(10,0x400000000000000035312)]), (54,67,0x10c2848894201af54811d2,[]), (54,68,0x10c28400962b1b354811d2,[]), (54,69,0x10c28400962b1b754811d2,[]), (54,70,0x800000000007574812b12,[]), (54,71,0x800000000007574912b12,[]), (54,72,0x80000000000304f5d2b12,[(10,0x400000000000000075712)]), (54,73,0x10c28499bc800962bd55d2,[]), (54,74,0x10c284889427ae983011d2,[]), (54,75,0x10c284889427ae9a3011d2,[]), (54,76,0x80000000000304bab2b12,[]), (54,77,0x10c28401ae2509b56791d2,[]), (54,78,0x80000000000304fab2b12,[]), (54,79,0x10c2848894201af56791d2,[]), (54,80,0x10c28400962b1b356791d2,[]), (54,82,0x10c28488ac6009757811d2,[]), (54,83,0x10c28401ae2509b57811d2,[]), (54,84,0x10c28401ae2509f57811d2,[]), (54,85,0x10c2848d5d835c4a1011d2,[]), (54,86,0x10c28488ac6cbe933791d2,[]), (54,87,0x8000000000071217d2b12,[(10,0x800000000003040485f12)])]),
    (55, 0xfdffff0000000000000000, [(55,64,0x80000000000353488af12,[]), (55,65,0x10c2c600962812754811d2,[]), (55,66,0x10c2c600962812b54811d2,[]), (55,67,0x8000000000071214d2f12,[(11,0x400000000000000035312)]), (55,68,0x800000000003534c1af12,[]), (55,69,0x800000000003534d1af12,[]), (55,70,0x80000000000757488af12,[]), (55,71,0x10c2e2810027ae933791d2,[]), (55,72,0x10c2e250808f9a44ad55d2,[]), (55,73,0x80000000000304f5d2f12,[(11,0x400000000000000075712)]), (55,74,0x800000000007574c1af12,[]), (55,75,0x800000000007574d1af12,[]), (55,76,0x10c2c600975650933791d2,[]), (55,77,0x10c2c601222509b56791d2,[]), (55,78,0x10c2c601222509f56791d2,[]), (55,79,0x80000000000711f6d2f12,[(11,0x80000000000304047db12)]), (55,80,0x10c2e281266fb6983011d2,[]), (55,82,0x10c2c6cbe8b140933791d2,[]), (55,83,0x8000000000036aec1af12,[]), (55,84,0x10c2c601222509f57811d2,[]), (55,85,0x10c2e28d5d8300933791d2,[]), (55,86,0x10c2c600962812757811d2,[]), (55,87,0x10c2c600962812b57811d2,[])]),
    (56, 0xfdffff0000000000000000, [(56,64,0x10c306b8942012354811d2,[]), (56,65,0x10c30600962812754811d2,[]), (56,66,0x10c30600962812b54811d2,[]), (56,67,0x800000000003534b1b312,[]), (56,68,0x8000000000071214d3312,[(12,0x400000000000000035312)]), (56,69,0x800000000003534d1b312,[]), (56,70,0x10c306009eba40933791d2,[]), (56,71,0x10c306b8a04023e69d55d2,[]), (56,72,0x10c306009eba50933791d2,[]), (56,73,0x800000000007574b1b312,[]), (56,74,0x80000000000304f5d3312,[(12,0x400000000000000075712)]), (56,75,0x800000000007574d1b312,[]), (56,76,0x10c306b8a04009756791d2,[]), (56,77,0x10c30601222509b56791d2,[]), (56,78,0x10c30601222509f56791d2,[]), (56,79,0x10c306bd5942444a1011d2,[]), (56,80,0x80000000000711f6d3312,[(12,0x80000000000304047db12)]), (56,82,0x80000000000304babb312,[]), (56,83,0x10c30601222509b57811d2,[]), (56,84,0x80000000000304fabb312,[]), (56,85,0x10c306b8942012357811d2,[]), (56,86,0x10c30600962812757811d2,[]), (56,87,0x10c30600962812b57811d2,[])]),
    (57, 0xfdffff0000000000000000, [(57,64,0x10c346b8942012354811d2,[]), (57,65,0x10c34600962812754811d2,[]), (57,66,0x10c34600962812b54811d2,[]), (57,67,0x800000000003534b1b712,[]), (57,68,0x800000000003534c1b712,[]), (57,69,0x8000000000071214d3712,[(13,0x400000000000000035312)]), (57,70,0x10c346009eba40933791d2,[]), (57,71,0x10c346b8a04023e69d55d2,[]), (57,72,0x10c346009eba50933791d2,[]), (57,73,0x800000000007574b1b712,[]), (57,74,0x800000000007574c1b712,[]), (57,75,0x80000000000304f5d3712,[(13,0x400000000000000075712)]), (57,76,0x10c346b8a04009756791d2,[]), (57,77,0x10c34601222509b56791d2,[]), (57,78,0x10c34601222509f56791d2,[]), (57,79,0x10c346bd5942444a1011d2,[]), (57,80,0x10c346cd5942444a1011d2,[]), (57,82,0x10c346b8a04009757811d2,[]), (57,83,0x8000000000036aec1b712,[]), (57,84,0x10c34601222509f57811d2,[]), (57,85,0x10c346b8942012357811d2,[]), (57,86,0x10c34600962812757811d2,[]), (57,87,0x10c34600962812b57811d2,[])]),
    (58, 0xfdffff0000000000000000, [(58,64,0x10c162b18048d50d2711f3,[]), (58,65,0x800000000004ea8609713,[]), (58,66,0x10c14201ae2812b54811f3,[]), (58,67,0x10c16281006bd50d2711f3,[]), (58,68,0x10c14201222b1b354811f3,[]), (58,69,0x10c14201222b1b754811f3,[]), (58,70,0x10c142693aba44563011f3,[]), (58,71,0x800000000004eaa709713,[]), (58,72,0x10c14201ae2812b55711f3,[]), (58,73,0x10c142693aba5c502011f3,[]), (58,74,0x10c14201222b1b355711f3,[]), (58,75,0x10c14201222b1b755711f3,[]), (58,76,0x8000000000048956d1713,[(5,0x40000000000000007db13)]), (58,77,0x800000000007db4609713,[]), (58,78,0x800000000007db4709713,[]), (58,79,0x800000000007db4b89713,[]), (58,80,0x10c1426938801b35650933,[]), (58,82,0x8000000000079217d1713,[(5,0x800000000004880485f13)]), (58,83,0x10c16281006cbe8d2711f3,[]), (58,84,0x10c162b1b2fa384d2711f3,[]), (58,85,0x10c1628d5d83004d2711f3,[]), (58,86,0x10c14201ae2812757811f3,[]), (58,87,0x10c14201ae2812b57811f3,[])]),
    (59, 0xfdffff0000000000000000, [(59,64,0x800000000004891aa1b13,[]), (59,65,0x10c18201ae2812754811f3,[]), (59,66,0x800000000004895aa1b13,[]), (59,67,0x10c18258a0401af54811f3,[]), (59,68,0x10c18201222b1b354811f3,[]), (59,69,0x10c18201222b1b754811f3,[]), (59,70,0x10c18258ac6012355711f3,[]), (59,71,0x800000000004eaae91b13,[]), (59,72,0x10c18201ae2812b55711f3,[]), (59,73,0x10c18258a0401af55711f3,[]), (59,74,0x10c18201222b1b355711f3,[]), (59,75,0x10c18201222b1b755711f3,[]), (59,76,0x800000000007db4509b13,[]), (59,77,0x8000000000048956d1b13,[(6,0x40000000000000007db13)]), (59,78,0x800000000007db4709b13,[]), (59,79,0x10c18258a04ab6963011f3,[]), (59,80,0x10c1a4e200488ac6cd59f3,[]), (59,82,0x10c1825d5d835c502011f3,[]), (59,83,0x8000000000079217d1b13,[(6,0x800000000004880485f13)]), (59,84,0x10c1827d5d835c502011f3,[]), (59,85,0x10c18258ac6012357811f3,[]), (59,86,0x10c18201ae2812757811f3,[]), (59,87,0x10c18201ae2812b57811f3,[])])
  ]
  exact b1_chunk_extract 47 60 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_9 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 60 => 0xfdffff0000000000000000 | 61 => 0xfdffff0000000000000000 | 62 => 0xfdffff0000000000000000 | 63 => 0xfdffff0000000000000000 | 64 => 0xfffffe0000000000000000 | 65 => 0xfffffc0000000000000000 | 66 => 0xfffff80000000000000000 | 67 => 0xffffc00000000000000000 | 68 => 0xffffc00000000000000000 | 69 => 0xffffc00000000000000000 | 70 => 0xffff800000000000000000 | 71 => 0xffff000000000000000000 | 72 => 0xfffe000000000000000000 | 73 => 0xfff0000000000000000000 | 74 => 0xfff0000000000000000000 | 75 => 0xfff0000000000000000000 | 76 => 0xffe0000000000000000000 | 77 => 0xffc0000000000000000000 | 78 => 0xff80000000000000000000 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 60 ≤ i → i < 79 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (60, 0xfdffff0000000000000000, [(60,64,0x10c1c258ac6012354811f3,[]), (60,65,0x800000000004ea8609f13,[]), (60,66,0x10c1c201ae2812b54811f3,[]), (60,67,0x10c1c258a0401af54811f3,[]), (60,68,0x10c1c201222b1b354811f3,[]), (60,69,0x10c1c201222b1b754811f3,[]), (60,70,0x800000000004891aa9f13,[]), (60,71,0x10c1c201ae2812755711f3,[]), (60,72,0x800000000004895aa9f13,[]), (60,73,0x10c1c258a0401af55711f3,[]), (60,74,0x10c1c201222b1b355711f3,[]), (60,75,0x10c1c201222b1b755711f3,[]), (60,76,0x800000000007db4509f13,[]), (60,77,0x800000000007db4609f13,[]), (60,78,0x8000000000048956d1f13,[(7,0x40000000000000007db13)]), (60,79,0x10c1c26938801222bd59f3,[]), (60,80,0x10c1c258a04ab6983011f3,[]), (60,82,0x10c1c25d5d835c502011f3,[]), (60,83,0x10c1c258ac6cbe8d2711f3,[]), (60,84,0x8000000000079217d1f13,[(7,0x800000000004880485f13)]), (60,85,0x10c1c258ac6012357811f3,[]), (60,86,0x10c1c201ae2812757811f3,[]), (60,87,0x10c1c201ae2812b57811f3,[])]),
    (61, 0xfdffff0000000000000000, [(61,64,0x10c2e2508048d50d2711f3,[]), (61,65,0x10c2c600962812754811f3,[]), (61,66,0x10c2c600962812b54811f3,[]), (61,67,0x8000000000079214d2f13,[(11,0x800000000004880485313)]), (61,68,0x10c2e281006cd50d2711f3,[]), (61,69,0x10c2e281006dd50d2711f3,[]), (61,70,0x10c2c6012355384d2711f3,[]), (61,71,0x10c2c600962812755711f3,[]), (61,72,0x10c2c600962812b55711f3,[]), (61,73,0x80000000000791d5d2f13,[(11,0x800000000004880475713)]), (61,74,0x10c2e2509a4eae983011f3,[]), (61,75,0x10c2e2509a4eae9a3011f3,[]), (61,76,0x800000000007db458af13,[]), (61,77,0x10c2e250804ab68d2711f3,[]), (61,78,0x10c2e281008e91827d59f3,[]), (61,79,0x8000000000048956d2f13,[(11,0x40000000000000007db13)]), (61,80,0x800000000007db4c1af13,[]), (61,82,0x10c2e25d5d83004d2711f3,[]), (61,83,0x10c2c601222509b57811f3,[]), (61,84,0x10c2c601222509f57811f3,[]), (61,85,0x10c2c6cbe911284d2711f3,[]), (61,86,0x800000000004eaec1af13,[]), (61,87,0x10c2c600962812b57811f3,[])]),
    (62, 0xfdffff0000000000000000, [(62,64,0x10c306b8942012354811f3,[]), (62,65,0x10c30600962812754811f3,[]), (62,66,0x10c30600962812b54811f3,[]), (62,67,0x10c30601222bd50d2711f3,[]), (62,68,0x8000000000079214d3313,[(12,0x800000000004880485313)]), (62,69,0x10c306dd50c12c502011f3,[]), (62,70,0x10c306b8942012355711f3,[]), (62,71,0x10c30600962812755711f3,[]), (62,72,0x10c30600962812b55711f3,[]), (62,73,0x10c306bd54e12c502011f3,[]), (62,74,0x80000000000791d5d3313,[(12,0x800000000004880475713)]), (62,75,0x10c306dd54e12c502011f3,[]), (62,76,0x10c306012ada284d2711f3,[]), (62,77,0x10c306b8a04023a46d59f3,[]), (62,78,0x10c306012ada384d2711f3,[]), (62,79,0x800000000007db4b1b313,[]), (62,80,0x8000000000048956d3313,[(12,0x40000000000000007db13)]), (62,82,0x10c306b8a04009757811f3,[]), (62,83,0x10c30601222509b57811f3,[]), (62,84,0x10c30601222509f57811f3,[]), (62,85,0x800000000004891abb313,[]), (62,86,0x10c30600962812757811f3,[]), (62,87,0x800000000004895abb313,[])]),
    (63, 0xfdffff0000000000000000, [(63,64,0x10c346b8942012354811f3,[]), (63,65,0x10c34600962812754811f3,[]), (63,66,0x10c34600962812b54811f3,[]), (63,67,0x10c34601222bd50d2711f3,[]), (63,68,0x10c346cd50c12c502011f3,[]), (63,69,0x8000000000079214d3713,[(13,0x800000000004880485313)]), (63,70,0x10c346b8942012355711f3,[]), (63,71,0x10c34600962812755711f3,[]), (63,72,0x10c34600962812b55711f3,[]), (63,73,0x10c346bd54e12c502011f3,[]), (63,74,0x10c346cd54e12c502011f3,[]), (63,75,0x80000000000791d5d3713,[(13,0x800000000004880475713)]), (63,76,0x10c346012ada284d2711f3,[]), (63,77,0x10c346b8a04023a46d59f3,[]), (63,78,0x10c346012ada384d2711f3,[]), (63,79,0x800000000007db4b1b713,[]), (63,80,0x800000000007db4c1b713,[]), (63,82,0x10c346b8a04009757811f3,[]), (63,83,0x10c34601222509b57811f3,[]), (63,84,0x10c34601222509f57811f3,[]), (63,85,0x10c346b8942012357811f3,[]), (63,86,0x800000000004eaec1b713,[]), (63,87,0x10c34600962812b57811f3,[])]),
    (64, 0xfffffe0000000000000000, [(64,65,0x10c222b180269388f9a754,[]), (64,66,0x10c222509a4e23e6912b54,[]), (64,67,0x80000000000d2c6012314,[]), (64,68,0x80000000000d306b8a314,[]), (64,69,0x80000000000d346b8a314,[]), (64,70,0,[]), (64,71,0,[]), (64,72,0,[]), (64,73,0,[]), (64,74,0,[]), (64,75,0,[]), (64,76,0x10c20499beda284d271214,[]), (64,77,0x8000000000036aca12314,[]), (64,78,0x10c20401ae2509f5679214,[]), (64,79,0x10c204ab6971284d271214,[]), (64,80,0x10c20400962b1b35679214,[]), (64,81,0x10c20400962b1b75679214,[]), (64,82,0,[]), (64,83,0,[]), (64,84,0,[]), (64,85,0,[]), (64,86,0,[]), (64,87,0,[])]),
    (65, 0xfffffc0000000000000000, [(65,66,0x10c266f23a460962812b54,[]), (65,67,0x80000000000d2e2812714,[]), (65,68,0x80000000000d306012714,[]), (65,69,0x80000000000d346012714,[]), (65,70,0,[]), (65,71,0,[]), (65,72,0,[]), (65,73,0,[]), (65,74,0,[]), (65,75,0,[]), (65,76,0x10c24488ac600975679214,[]), (65,77,0x8000000000036acf9a714,[]), (65,78,0x10c24401ae2509f5679214,[]), (65,79,0x10c2448894201af5679214,[]), (65,80,0x10c24400962b1b35679214,[]), (65,81,0x10c24400962b1b75679214,[]), (65,82,0,[]), (65,83,0,[]), (65,84,0,[]), (65,85,0,[]), (65,86,0,[]), (65,87,0,[])]),
    (66, 0xfffff80000000000000000, [(66,67,0x80000000000d2e2812b14,[]), (66,68,0x80000000000d306012b14,[]), (66,69,0x80000000000d346012b14,[]), (66,70,0,[]), (66,71,0,[]), (66,72,0,[]), (66,73,0,[]), (66,74,0,[]), (66,75,0,[]), (66,76,0x80000000000304bab2b14,[]), (66,77,0x10c28401ae2509b5679214,[]), (66,78,0x80000000000304fab2b14,[]), (66,79,0x10c2848894201af5679214,[]), (66,80,0x10c28400962b1b35679214,[]), (66,81,0x10c28400962b1b75679214,[]), (66,82,0,[]), (66,83,0,[]), (66,84,0,[]), (66,85,0,[]), (66,86,0,[]), (66,87,0,[])]),
    (67, 0xffffc00000000000000000, [(67,70,0,[]), (67,71,0,[]), (67,72,0,[]), (67,73,0,[]), (67,74,0,[]), (67,75,0,[]), (67,76,0x10c2c60097565093379214,[]), (67,77,0x10c2c601222509b5679214,[]), (67,78,0x10c2c601222509f5679214,[]), (67,79,0x80000000000811f6d2f14,[(11,0x80000000000349c47db14)]), (67,80,0x10c2c6cd5942004d271214,[]), (67,81,0x10c2c6dd5942004d271214,[]), (67,82,0,[]), (67,83,0,[]), (67,84,0,[]), (67,85,0,[]), (67,86,0,[]), (67,87,0,[])]),
    (68, 0xffffc00000000000000000, [(68,70,0,[]), (68,71,0,[]), (68,72,0,[]), (68,73,0,[]), (68,74,0,[]), (68,75,0,[]), (68,76,0x10c306b8a0400975679214,[]), (68,77,0x10c30601222509b5679214,[]), (68,78,0x10c30601222509f5679214,[]), (68,79,0x10c306bd5942004d271214,[]), (68,80,0x80000000000811f6d3314,[(12,0x80000000000349c47db14)]), (68,81,0x10c306dd5942004d271214,[]), (68,82,0,[]), (68,83,0,[]), (68,84,0,[]), (68,85,0,[]), (68,86,0,[]), (68,87,0,[])]),
    (69, 0xffffc00000000000000000, [(69,70,0,[]), (69,71,0,[]), (69,72,0,[]), (69,73,0,[]), (69,74,0,[]), (69,75,0,[]), (69,76,0x10c346b8a0400975679214,[]), (69,77,0x10c34601222509b5679214,[]), (69,78,0x10c34601222509f5679214,[]), (69,79,0x10c346bd5942004d271214,[]), (69,80,0x10c346cd5942004d271214,[]), (69,81,0x80000000000811f6d3714,[(13,0x80000000000349c47db14)]), (69,82,0,[]), (69,83,0,[]), (69,84,0,[]), (69,85,0,[]), (69,86,0,[]), (69,87,0,[])]),
    (70, 0xffff800000000000000000, [(70,71,0x10c222b180269388f9a755,[]), (70,72,0x10c222509a4e23e6912b55,[]), (70,73,0x80000000000d2c6012315,[]), (70,74,0x80000000000d306b8a315,[]), (70,75,0x80000000000d346b8a315,[]), (70,76,0x10c222b1808fb68a1349d5,[]), (70,77,0x10c222b180499beda349d5,[]), (70,78,0x800000000003eaca12315,[]), (70,79,0x10c20499beda5c4a1349d5,[]), (70,80,0x10c204ab69835c4a1349d5,[]), (70,81,0x10c204ab69a35c4a1349d5,[]), (70,82,0x10c222b18090be8a1349d5,[]), (70,83,0x10c20400962b1b2fa349d5,[]), (70,84,0x10c222b18090be8e1349d5,[]), (70,85,0x8000000000071217d2315,[(8,0x800000000003840485f15)]), (70,86,0x10c2049d5d835c4a1349d5,[]), (70,87,0x10c204ad5d835c4a1349d5,[])]),
    (71, 0xffff000000000000000000, [(71,72,0x10c266f23a460962812b55,[]), (71,73,0x80000000000d2e2812715,[]), (71,74,0x80000000000d306012715,[]), (71,75,0x80000000000d346012715,[]), (71,76,0x10c266f2004ab68a1349d5,[]), (71,77,0x10c24488ac6023eda349d5,[]), (71,78,0x800000000003eacf9a715,[]), (71,79,0x10c244023eda5c4a1349d5,[]), (71,80,0x10c266fb69835c4a1349d5,[]), (71,81,0x10c266fb69a35c4a1349d5,[]), (71,82,0x10c266f2006cbe8a1349d5,[]), (71,83,0x10c24488ac60242fa349d5,[]), (71,84,0x10c266f2006cbe8e1349d5,[]), (71,85,0x10c2448d5d835c4a1349d5,[]), (71,86,0x8000000000071217d2715,[(9,0x800000000003840485f15)]), (71,87,0x10c244ad5d835c4a1349d5,[])]),
    (72, 0xfffe000000000000000000, [(72,73,0x80000000000d2e2812b15,[]), (72,74,0x80000000000d306012b15,[]), (72,75,0x80000000000d346012b15,[]), (72,76,0x80000000000384bab2b15,[]), (72,77,0x80000000000748dab2b15,[]), (72,78,0x10c28401ae2509f56791d5,[]), (72,79,0x10c28499beda5c4a1349d5,[]), (72,80,0x10c2ada60c02444a1349d5,[]), (72,81,0x10c2ada68c02444a1349d5,[]), (72,82,0x10c28499bc90be8a1349d5,[]), (72,83,0x10c28488ac60242fa349d5,[]), (72,84,0x10c28499bc90be8e1349d5,[]), (72,85,0x10c2848d5d835c4a1349d5,[]), (72,86,0x10c2849d5d835c4a1349d5,[]), (72,87,0x8000000000071217d2b15,[(10,0x800000000003840485f15)])]),
    (73, 0xfff0000000000000000000, [(73,76,0x10c2e281266fb68a1349d5,[]), (73,77,0x10c2e25080499beda349d5,[]), (73,78,0x10c2e281266fb68e1349d5,[]), (73,79,0x80000000000711f6d2f15,[(11,0x80000000000384047db15)]), (73,80,0x10c2c6cd5942444a1349d5,[]), (73,81,0x10c2c6dd5942444a1349d5,[]), (73,82,0x10c2e2810090be8a1349d5,[]), (73,83,0x10c2e281266f242fa349d5,[]), (73,84,0x800000000003eaec1af15,[]), (73,85,0x10c2c60242fa444a1349d5,[]), (73,86,0x10c2c6cbe922444a1349d5,[]), (73,87,0x10c2c6cbe942444a1349d5,[])]),
    (74, 0xfff0000000000000000000, [(74,76,0x10c30601266fb68a1349d5,[]), (74,77,0x10c306b8a0499beda349d5,[]), (74,78,0x10c30601266fb68e1349d5,[]), (74,79,0x10c306023eda5c4a1349d5,[]), (74,80,0x80000000000711f6d3315,[(12,0x80000000000384047db15)]), (74,81,0x10c306dd5942444a1349d5,[]), (74,82,0x80000000000384babb315,[]), (74,83,0x80000000000748dabb315,[]), (74,84,0x10c30601222509f57811d5,[]), (74,85,0x10c32fa408035c4a1349d5,[]), (74,86,0x10c32fa488035c4a1349d5,[]), (74,87,0x10c32fa508035c4a1349d5,[])]),
    (75, 0xfff0000000000000000000, [(75,76,0x10c34601266fb68a1349d5,[]), (75,77,0x10c346b8a0499beda349d5,[]), (75,78,0x10c34601266fb68e1349d5,[]), (75,79,0x10c346023eda5c4a1349d5,[]), (75,80,0x10c346cd5942444a1349d5,[]), (75,81,0x80000000000711f6d3715,[(13,0x80000000000384047db15)]), (75,82,0x10c346b8975781001349d5,[]), (75,83,0x10c34601266f242fa349d5,[]), (75,84,0x800000000003eaec1b715,[]), (75,85,0x10c3460242fa444a1349d5,[]), (75,86,0x10c346cbe922444a1349d5,[]), (75,87,0x10c346cbe942444a1349d5,[])]),
    (76, 0xffe0000000000000000000, [(76,77,0x10c162b180499bc8e91b56,[]), (76,78,0x10c16281266f23a4609f56,[]), (76,79,0x80000000000d2c6009716,[]), (76,80,0x80000000000d306b89716,[]), (76,81,0x80000000000d346b89716,[]), (76,82,0x8000000000079217d1716,[(5,0x800000000005080485f16)]), (76,83,0x10c1426d5d835c5024cdf6,[]), (76,84,0x10c1427d5d835c5024cdf6,[]), (76,85,0x10c162b18090be9024cdf6,[]), (76,86,0x10c14201222b1b2fa4cdf6,[]), (76,87,0x10c162b18090be9424cdf6,[])]),
    (77, 0xffc0000000000000000000, [(77,78,0x10c1a4e23e691222509f56,[]), (77,79,0x80000000000d2e2509b16,[]), (77,80,0x80000000000d306009b16,[]), (77,81,0x80000000000d346009b16,[]), (77,82,0x10c1825d5d835c5024cdf6,[]), (77,83,0x8000000000079217d1b16,[(6,0x800000000005080485f16)]), (77,84,0x10c1827d5d835c5024cdf6,[]), (77,85,0x10c1a4e2006cbe9024cdf6,[]), (77,86,0x10c18258ac60242fa4cdf6,[]), (77,87,0x10c1a4e2006cbe9424cdf6,[])]),
    (78, 0xff80000000000000000000, [(78,79,0x80000000000d2e2509f16,[]), (78,80,0x80000000000d306009f16,[]), (78,81,0x80000000000d346009f16,[]), (78,82,0x10c1c25d5d835c5024cdf6,[]), (78,83,0x10c1c26d5d835c5024cdf6,[]), (78,84,0x8000000000079217d1f16,[(7,0x800000000005080485f16)]), (78,85,0x10c1c2693890be9024cdf6,[]), (78,86,0x10c1c258ac60242fa4cdf6,[]), (78,87,0x10c1c2693890be9424cdf6,[])])
  ]
  exact b1_chunk_extract 60 79 umask checkPair P hP rows (by decide) (by decide)


set_option maxRecDepth 20000 in
private lemma b1_cert_chunk_10 (P : Nat → Nat → Prop) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 79 => 0xfc00000000000000000000 | 80 => 0xfc00000000000000000000 | 81 => 0xfc00000000000000000000 | 82 => 0xf800000000000000000000 | 83 => 0xf000000000000000000000 | 84 => 0xe000000000000000000000 | 85 => 0xc000000000000000000000 | 86 => 0x8000000000000000000000 | 87 => 0x0 | _ => 0
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, 79 ≤ i → i < 88 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask hP
  let rows : List (Nat × Nat × List (Nat × Nat × Nat × List (Nat × Nat))) := [
    (79, 0xfc00000000000000000000, [(79,82,0x10c2c60242fa2c5024cdf6,[]), (79,83,0x10c2c6cbe8c12c5024cdf6,[]), (79,84,0x10c2c6cbe8e12c5024cdf6,[]), (79,85,0x10c2e2508090be9024cdf6,[]), (79,86,0x10c2e2509a4e242fa4cdf6,[]), (79,87,0x8000000000056aec1af16,[])]),
    (80, 0xfc00000000000000000000, [(80,82,0x10c32fa284035c5024cdf6,[]), (80,83,0x10c32fa304035c5024cdf6,[]), (80,84,0x10c32fa384035c5024cdf6,[]), (80,85,0x800000000005091abb316,[]), (80,86,0x800000000007cd3abb316,[]), (80,87,0x10c30600962812b57811f6,[])]),
    (81, 0xfc00000000000000000000, [(81,82,0x10c3460242fa2c5024cdf6,[]), (81,83,0x10c346cbe8c12c5024cdf6,[]), (81,84,0x10c346cbe8e12c5024cdf6,[]), (81,85,0x10c346b8a357810024cdf6,[]), (81,86,0x10c346009a4e242fa4cdf6,[]), (81,87,0x8000000000056aec1b716,[])]),
    (82, 0xf800000000000000000000, [(82,83,0x10c162b180499bc8e91b57,[]), (82,84,0x10c16281266f23a4609f57,[]), (82,85,0x80000000000d204009717,[]), (82,86,0x80000000000d244889717,[]), (82,87,0x80000000000d284889717,[])]),
    (83, 0xf000000000000000000000, [(83,84,0x10c1a4e23e691222509f57,[]), (83,85,0x80000000000d222509b17,[]), (83,86,0x80000000000d244009b17,[]), (83,87,0x80000000000d284009b17,[])]),
    (84, 0xe000000000000000000000, [(84,85,0x80000000000d222509f17,[]), (84,86,0x80000000000d244009f17,[]), (84,87,0x80000000000d284009f17,[])]),
    (85, 0xc000000000000000000000, [(85,86,0x10c222b180269388f9a757,[]), (85,87,0x10c222509a4e23e6912b57,[])]),
    (86, 0x8000000000000000000000, [(86,87,0x10c266f23a460962812b57,[])]),
    (87, 0x0, [])
  ]
  exact b1_chunk_extract 79 88 umask checkPair P hP rows (by decide) (by decide)


private lemma b1_cert_all (P : Nat → Nat → Prop) (hPsym : ∀ a b, P a b → P b a) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    let umask (i : Nat) : Nat := match i with | 0 => 0xfffffffbfffffe3fffffbe | 1 => 0xfbefffffdffffdfffeff90 | 2 => 0xffeffffbff7fffbfeeffd0 | 3 => 0xffeffffbffefff7ff6ffd0 | 4 => 0xfffffffffdfbfeefffffe0 | 5 => 0xfcefff3bfb6fa7ff5bbfc0 | 6 => 0xfffffffffffffdf7dfff80 | 7 => 0xfffffeffefffffefffc700 | 8 => 0xfffffdf7d1ffe5dfe5ba00 | 9 => 0xf7dffffffffffffcff0400 | 10 => 0xfffffff7fbfdffffffe000 | 11 => 0xfffffff7efffff7eebe000 | 12 => 0xfffffff7efffffbdf3e000 | 13 => 0xffdffff7fdfdfff7fbc000 | 14 => 0xfffffffffbffffefbf0000 | 15 => 0xdfffbff7ffffffe8ff0000 | 16 => 0xbfff7ffffffffc3ffe0000 | 17 => 0xffffffffffffe7ffe40000 | 18 => 0xffffffdfffffffffe00000 | 19 => 0xffffffbffffffffbe00000 | 20 => 0xffffff7ffffffffbe00000 | 21 => 0xffffffffe3b7dffbc00000 | 22 => 0xffffffffff6fbfff800000 | 23 => 0xfffffffffadfffff000000 | 24 => 0xffffbfffefbfeff8000000 | 25 => 0xffffbfffeff7f7f8000000 | 26 => 0xfff3bffcedb739f8000000 | 27 => 0xfffffffffbfbfff0000000 | 28 => 0xfffffeffffffbfe0000000 | 29 => 0xffffffffddfeff00000000 | 30 => 0xfffffffbdfffeb00000000 | 31 => 0xfffffffbdffff300000000 | 32 => 0xffff7fffdbfefa00000000 | 33 => 0xfffffdfffdffdc00000000 | 34 => 0xffffffff7fffe000000000 | 35 => 0xfffffffeffffe000000000 | 36 => 0xfffffffdffffe000000000 | 37 => 0xffffffffffb7c000000000 | 38 => 0xfffffffbf56f8000000000 | 39 => 0xfffffffffcdf0000000000 | 40 => 0xfffffffffc960000000000 | 41 => 0xfffffffffa4c0000000000 | 42 => 0xfffffffff6d80000000000 | 43 => 0xfffffffff6b00000000000 | 44 => 0xfffffffff6600000000000 | 45 => 0xfffffffff8000000000000 | 46 => 0xfffffffff7800000000000 | 47 => 0xfffffffff7000000000000 | 48 => 0xfffffffff8000000000000 | 49 => 0xfdfffd0310000000000000 | 50 => 0xffffffc400000000000000 | 51 => 0xfdffff0000000000000000 | 52 => 0xfdffff0000000000000000 | 53 => 0xfdffff0000000000000000 | 54 => 0xfdffff0000000000000000 | 55 => 0xfdffff0000000000000000 | 56 => 0xfdffff0000000000000000 | 57 => 0xfdffff0000000000000000 | 58 => 0xfdffff0000000000000000 | 59 => 0xfdffff0000000000000000 | 60 => 0xfdffff0000000000000000 | 61 => 0xfdffff0000000000000000 | 62 => 0xfdffff0000000000000000 | 63 => 0xfdffff0000000000000000 | 64 => 0xfffffe0000000000000000 | 65 => 0xfffffc0000000000000000 | 66 => 0xfffff80000000000000000 | 67 => 0xffffc00000000000000000 | 68 => 0xffffc00000000000000000 | 69 => 0xffffc00000000000000000 | 70 => 0xffff800000000000000000 | 71 => 0xffff000000000000000000 | 72 => 0xfffe000000000000000000 | 73 => 0xfff0000000000000000000 | 74 => 0xfff0000000000000000000 | 75 => 0xfff0000000000000000000 | 76 => 0xffe0000000000000000000 | 77 => 0xffc0000000000000000000 | 78 => 0xff80000000000000000000 | 79 => 0xfc00000000000000000000 | 80 => 0xfc00000000000000000000 | 81 => 0xfc00000000000000000000 | 82 => 0xf800000000000000000000 | 83 => 0xf000000000000000000000 | 84 => 0xe000000000000000000000 | 85 => 0xc000000000000000000000 | 86 => 0x8000000000000000000000 | 87 => 0x0 | _ => 0
    let conf (i j : Nat) : Bool := if i < j then bit (umask i) j else if j < i then bit (umask j) i else false
    (∀ e, checkPair e = true → P e.1 e.2.1) →
    ∀ i j, i < 88 → j < 88 → conf i j = true → P i j := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair umask conf hP i j hi hj hcf
  have hrun : ∀ i j, i < 88 → j < 88 → (umask i / 2 ^ j) % 2 = 1 → P i j := by
    intro i j hi hj hbit
    exact if h0 : i < 5 then b1_cert_chunk_0 P hP i j (by omega) h0 hj (by interval_cases i <;> exact hbit) else
    if h1 : i < 10 then b1_cert_chunk_1 P hP i j (by omega) h1 hj (by interval_cases i <;> exact hbit) else
    if h2 : i < 15 then b1_cert_chunk_2 P hP i j (by omega) h2 hj (by interval_cases i <;> exact hbit) else
    if h3 : i < 20 then b1_cert_chunk_3 P hP i j (by omega) h3 hj (by interval_cases i <;> exact hbit) else
    if h4 : i < 26 then b1_cert_chunk_4 P hP i j (by omega) h4 hj (by interval_cases i <;> exact hbit) else
    if h5 : i < 32 then b1_cert_chunk_5 P hP i j (by omega) h5 hj (by interval_cases i <;> exact hbit) else
    if h6 : i < 39 then b1_cert_chunk_6 P hP i j (by omega) h6 hj (by interval_cases i <;> exact hbit) else
    if h7 : i < 47 then b1_cert_chunk_7 P hP i j (by omega) h7 hj (by interval_cases i <;> exact hbit) else
    if h8 : i < 60 then b1_cert_chunk_8 P hP i j (by omega) h8 hj (by interval_cases i <;> exact hbit) else
    if h9 : i < 79 then b1_cert_chunk_9 P hP i j (by omega) h9 hj (by interval_cases i <;> exact hbit) else
    if h10 : i < 88 then b1_cert_chunk_10 P hP i j (by omega) h10 hj (by interval_cases i <;> exact hbit) else
    by omega
  dsimp only [conf, bit] at hcf
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte, beq_iff_eq] at hcf; exact hrun i j hi hj hcf
  · by_cases hji : j < i
    · simp only [hij, hji, ↓reduceIte, beq_iff_eq] at hcf; exact hPsym j i (hrun j i hj hi hcf)
    · simp [hij, hji] at hcf


set_option maxRecDepth 20000 in
private lemma b1_rpn_step_0 :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let br (y : Nat) : Nat := if y ≤ 7 then 1 else if y ≤ 10 then 2 else if y ≤ 13 then 3 else 4
    let c3cap (y : Nat) : Nat :=
      if y == 5 || y == 6 || y == 8 || y == 9 || y == 11 || y == 14 || y == 15 then 2 else 3
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let umask (i : Nat) : Nat := match i with | 0 => 0xfffffffbfffffe3fffffbe | 1 => 0xfbefffffdffffdfffeff90 | 2 => 0xffeffffbff7fffbfeeffd0 | 3 => 0xffeffffbffefff7ff6ffd0 | 4 => 0xfffffffffdfbfeefffffe0 | 5 => 0xfcefff3bfb6fa7ff5bbfc0 | 6 => 0xfffffffffffffdf7dfff80 | 7 => 0xfffffeffefffffefffc700 | 8 => 0xfffffdf7d1ffe5dfe5ba00 | 9 => 0xf7dffffffffffffcff0400 | 10 => 0xfffffff7fbfdffffffe000 | 11 => 0xfffffff7efffff7eebe000 | 12 => 0xfffffff7efffffbdf3e000 | 13 => 0xffdffff7fdfdfff7fbc000 | 14 => 0xfffffffffbffffefbf0000 | 15 => 0xdfffbff7ffffffe8ff0000 | 16 => 0xbfff7ffffffffc3ffe0000 | 17 => 0xffffffffffffe7ffe40000 | 18 => 0xffffffdfffffffffe00000 | 19 => 0xffffffbffffffffbe00000 | 20 => 0xffffff7ffffffffbe00000 | 21 => 0xffffffffe3b7dffbc00000 | 22 => 0xffffffffff6fbfff800000 | 23 => 0xfffffffffadfffff000000 | 24 => 0xffffbfffefbfeff8000000 | 25 => 0xffffbfffeff7f7f8000000 | 26 => 0xfff3bffcedb739f8000000 | 27 => 0xfffffffffbfbfff0000000 | 28 => 0xfffffeffffffbfe0000000 | 29 => 0xffffffffddfeff00000000 | 30 => 0xfffffffbdfffeb00000000 | 31 => 0xfffffffbdffff300000000 | 32 => 0xffff7fffdbfefa00000000 | 33 => 0xfffffdfffdffdc00000000 | 34 => 0xffffffff7fffe000000000 | 35 => 0xfffffffeffffe000000000 | 36 => 0xfffffffdffffe000000000 | 37 => 0xffffffffffb7c000000000 | 38 => 0xfffffffbf56f8000000000 | 39 => 0xfffffffffcdf0000000000 | 40 => 0xfffffffffc960000000000 | 41 => 0xfffffffffa4c0000000000 | 42 => 0xfffffffff6d80000000000 | 43 => 0xfffffffff6b00000000000 | 44 => 0xfffffffff6600000000000 | 45 => 0xfffffffff8000000000000 | 46 => 0xfffffffff7800000000000 | 47 => 0xfffffffff7000000000000 | 48 => 0xfffffffff8000000000000 | 49 => 0xfdfffd0310000000000000 | 50 => 0xffffffc400000000000000 | 51 => 0xfdffff0000000000000000 | 52 => 0xfdffff0000000000000000 | 53 => 0xfdffff0000000000000000 | 54 => 0xfdffff0000000000000000 | 55 => 0xfdffff0000000000000000 | 56 => 0xfdffff0000000000000000 | 57 => 0xfdffff0000000000000000 | 58 => 0xfdffff0000000000000000 | 59 => 0xfdffff0000000000000000 | 60 => 0xfdffff0000000000000000 | 61 => 0xfdffff0000000000000000 | 62 => 0xfdffff0000000000000000 | 63 => 0xfdffff0000000000000000 | 64 => 0xfffffe0000000000000000 | 65 => 0xfffffc0000000000000000 | 66 => 0xfffff80000000000000000 | 67 => 0xffffc00000000000000000 | 68 => 0xffffc00000000000000000 | 69 => 0xffffc00000000000000000 | 70 => 0xffff800000000000000000 | 71 => 0xffff000000000000000000 | 72 => 0xfffe000000000000000000 | 73 => 0xfff0000000000000000000 | 74 => 0xfff0000000000000000000 | 75 => 0xfff0000000000000000000 | 76 => 0xffe0000000000000000000 | 77 => 0xffc0000000000000000000 | 78 => 0xff80000000000000000000 | 79 => 0xfc00000000000000000000 | 80 => 0xfc00000000000000000000 | 81 => 0xfc00000000000000000000 | 82 => 0xf800000000000000000000 | 83 => 0xf000000000000000000000 | 84 => 0xe000000000000000000000 | 85 => 0xc000000000000000000000 | 86 => 0x8000000000000000000000 | 87 => 0x0 | _ => 0
    let conf (i j : Nat) : Bool :=
      if i < j then bit (umask i) j else if j < i then bit (umask j) i else false
    let covers (dc : Nat × Nat × Nat) (i : Nat) : Bool :=
      let t := etype i
      if dc.1 == 0 then i == dc.2.1
      else if dc.1 == 1 then t.1 == 1
      else if dc.1 == 2 then t.1 == 2 && t.2.1 == dc.2.1
      else if dc.1 == 3 then t.1 == 0 && ((t.2.1 == dc.2.1 && br t.2.2 == dc.2.2) || (t.2.2 == dc.2.1 && br t.2.1 == dc.2.2))
      else if dc.1 == 4 then t.1 == 0 && (t.2.1 == dc.2.1 || t.2.2 == dc.2.1)
      else false
    let countYQ (m y q : Nat) : Nat :=
      ((List.range 88).filter (fun i => bit m i && covers (3, y, q) i)).length
    let rhs (m : Nat) (dc : Nat × Nat × Nat) : Nat :=
      if dc.1 == 0 then
        let t := etype dc.2.1
        if t.1 == 0 then min (c3cap t.2.1) (c3cap t.2.2) else 1
      else if dc.1 == 1 then 1
      else if dc.1 == 2 then 2
      else if dc.1 == 3 then max (c3cap dc.2.1) (countYQ m dc.2.1 dc.2.2)
      else if dc.1 == 4 then
        c3cap dc.2.1 +
          ([1, 2, 3, 4].filter (fun q => q != br dc.2.1)).foldl (fun acc q => acc + (countYQ m dc.2.1 q - 1)) 0
      else 99
    let dualOk (m : Nat) (ds : List (Nat × Nat × Nat)) : Bool :=
      (List.range 88).all (fun i => !bit m i || ds.any (fun dc => covers dc i)) &&
      ((ds.map (rhs m)).foldl (· + ·) 0 ≤ 6)
    let clearBit (m i : Nat) : Nat := if (m / 2 ^ i) % 2 == 1 then m - 2 ^ i else m
    let step (stk : List Nat) (op : Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))) : List Nat :=
      match op with
      | Sum.inr (m, ds) => if dualOk m ds then m :: stk else []
      | Sum.inl (m, v, killed) =>
        match stk with
        | m_out :: m_in :: rest =>
          if v < 88 && m_out == clearBit m v && m_in == killed.foldl clearBit m &&
             killed.all (fun j => j < 88 && conf v j) then m :: rest
          else []
        | _ => []
    ∃ ops : List (Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))),
      ops.foldl step [] = [0x3010000000000, 0x1090000000000, 0x1040000000000, 0x7e70000000000, 0x200001441000120, 0x100001c82000120, 0x8000000004140904, 0x40000000041c1108, 0x18001a0100, 0x3208004000000, 0x5200000800020] :=
  ⟨[Sum.inr (0x4000000800020, [(0,5,0),(0,23,0),(0,50,0)]), Sum.inr (0x5200000800000, [(0,50,0),(4,16,0)]), Sum.inl (0x5200000800020, 5, [45,48]), Sum.inr (0x2008004000000, [(0,26,0),(0,39,0),(0,49,0)]), Sum.inr (0x3208000000000, [(0,49,0),(4,16,0)]), Sum.inl (0x3208004000000, 26, [45,48]), Sum.inr (0x1800020100, [(0,8,0),(4,10,0)]), Sum.inr (0x1000020100, [(0,8,0),(4,10,0)]), Sum.inr (0x1a0100, [(0,8,0),(4,7,0)]), Sum.inl (0x10001a0100, 36, [19,20]), Sum.inl (0x18001a0100, 35, [19,20]), Sum.inr (0x80008, [(0,3,0),(0,19,0)]), Sum.inr (0x180100, [(0,8,0),(3,7,3)]), Sum.inr (0xc1000, [(0,12,0),(3,7,3)]), Sum.inr (0x40000000041c0000, [(0,26,0),(0,62,0),(3,7,3)]), Sum.inl (0x40000000041c1000, 12, [20,26,62]), Sum.inl (0x40000000041c1100, 8, [12,18,26,62]), Sum.inl (0x40000000041c1108, 3, [8,12,18,20,26,62]), Sum.inr (0x100004, [(0,2,0),(0,20,0)]), Sum.inr (0x100100, [(0,8,0),(0,20,0)]), Sum.inr (0x4100000, [(0,20,0),(0,26,0)]), Sum.inr (0x8000000000140800, [(0,11,0),(0,63,0),(3,7,3)]), Sum.inl (0x8000000004140800, 26, [11,18,63]), Sum.inl (0x8000000004140900, 8, [11,18,26,63]), Sum.inl (0x8000000004140904, 2, [8,11,18,26,63]), Sum.inr (0x802000000, [(0,25,0),(0,35,0)]), Sum.inr (0x1800000020, [(0,5,0),(3,10,3)]), Sum.inr (0x100001c80000100, [(0,56,0),(4,9,0),(3,10,3)]), Sum.inl (0x100001c80000120, 5, [8,31,34,56]), Sum.inl (0x100001c82000120, 25, [5,8,31,34,36,56]), Sum.inr (0x1000000020, [(0,5,0),(0,36,0)]), Sum.inr (0x1000000100, [(0,8,0),(0,36,0)]), Sum.inr (0x1001000000, [(0,24,0),(0,36,0)]), Sum.inr (0x200001440000000, [(0,30,0),(0,57,0),(3,10,3)]), Sum.inl (0x200001441000000, 24, [30,34,57]), Sum.inl (0x200001441000100, 8, [24,30,34,57]), Sum.inl (0x200001441000120, 5, [8,24,30,34,57]), Sum.inr (0x1240000000000, [(3,16,3)]), Sum.inr (0x610000000000, [(0,45,0),(3,14,3)]), Sum.inr (0xa20000000000, [(0,45,0),(3,15,3)]), Sum.inr (0x7230000000000, [(1,0,0),(3,11,4),(3,16,3)]), Sum.inl (0x7a30000000000, 47, [40,48,49,50]), Sum.inl (0x7e30000000000, 46, [41,47,48,49,50]), Sum.inl (0x7e70000000000, 42, [40,41,46,47,49,50]), Sum.inr (0x1040000000000, [(3,16,3)]), Sum.inr (0x1090000000000, [(0,48,0),(3,14,3)]), Sum.inr (0x3010000000000, [(0,40,0),(0,48,0),(0,49,0)])], rfl⟩


set_option maxRecDepth 20000 in
private lemma b1_rpn_step_1 :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let br (y : Nat) : Nat := if y ≤ 7 then 1 else if y ≤ 10 then 2 else if y ≤ 13 then 3 else 4
    let c3cap (y : Nat) : Nat :=
      if y == 5 || y == 6 || y == 8 || y == 9 || y == 11 || y == 14 || y == 15 then 2 else 3
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let umask (i : Nat) : Nat := match i with | 0 => 0xfffffffbfffffe3fffffbe | 1 => 0xfbefffffdffffdfffeff90 | 2 => 0xffeffffbff7fffbfeeffd0 | 3 => 0xffeffffbffefff7ff6ffd0 | 4 => 0xfffffffffdfbfeefffffe0 | 5 => 0xfcefff3bfb6fa7ff5bbfc0 | 6 => 0xfffffffffffffdf7dfff80 | 7 => 0xfffffeffefffffefffc700 | 8 => 0xfffffdf7d1ffe5dfe5ba00 | 9 => 0xf7dffffffffffffcff0400 | 10 => 0xfffffff7fbfdffffffe000 | 11 => 0xfffffff7efffff7eebe000 | 12 => 0xfffffff7efffffbdf3e000 | 13 => 0xffdffff7fdfdfff7fbc000 | 14 => 0xfffffffffbffffefbf0000 | 15 => 0xdfffbff7ffffffe8ff0000 | 16 => 0xbfff7ffffffffc3ffe0000 | 17 => 0xffffffffffffe7ffe40000 | 18 => 0xffffffdfffffffffe00000 | 19 => 0xffffffbffffffffbe00000 | 20 => 0xffffff7ffffffffbe00000 | 21 => 0xffffffffe3b7dffbc00000 | 22 => 0xffffffffff6fbfff800000 | 23 => 0xfffffffffadfffff000000 | 24 => 0xffffbfffefbfeff8000000 | 25 => 0xffffbfffeff7f7f8000000 | 26 => 0xfff3bffcedb739f8000000 | 27 => 0xfffffffffbfbfff0000000 | 28 => 0xfffffeffffffbfe0000000 | 29 => 0xffffffffddfeff00000000 | 30 => 0xfffffffbdfffeb00000000 | 31 => 0xfffffffbdffff300000000 | 32 => 0xffff7fffdbfefa00000000 | 33 => 0xfffffdfffdffdc00000000 | 34 => 0xffffffff7fffe000000000 | 35 => 0xfffffffeffffe000000000 | 36 => 0xfffffffdffffe000000000 | 37 => 0xffffffffffb7c000000000 | 38 => 0xfffffffbf56f8000000000 | 39 => 0xfffffffffcdf0000000000 | 40 => 0xfffffffffc960000000000 | 41 => 0xfffffffffa4c0000000000 | 42 => 0xfffffffff6d80000000000 | 43 => 0xfffffffff6b00000000000 | 44 => 0xfffffffff6600000000000 | 45 => 0xfffffffff8000000000000 | 46 => 0xfffffffff7800000000000 | 47 => 0xfffffffff7000000000000 | 48 => 0xfffffffff8000000000000 | 49 => 0xfdfffd0310000000000000 | 50 => 0xffffffc400000000000000 | 51 => 0xfdffff0000000000000000 | 52 => 0xfdffff0000000000000000 | 53 => 0xfdffff0000000000000000 | 54 => 0xfdffff0000000000000000 | 55 => 0xfdffff0000000000000000 | 56 => 0xfdffff0000000000000000 | 57 => 0xfdffff0000000000000000 | 58 => 0xfdffff0000000000000000 | 59 => 0xfdffff0000000000000000 | 60 => 0xfdffff0000000000000000 | 61 => 0xfdffff0000000000000000 | 62 => 0xfdffff0000000000000000 | 63 => 0xfdffff0000000000000000 | 64 => 0xfffffe0000000000000000 | 65 => 0xfffffc0000000000000000 | 66 => 0xfffff80000000000000000 | 67 => 0xffffc00000000000000000 | 68 => 0xffffc00000000000000000 | 69 => 0xffffc00000000000000000 | 70 => 0xffff800000000000000000 | 71 => 0xffff000000000000000000 | 72 => 0xfffe000000000000000000 | 73 => 0xfff0000000000000000000 | 74 => 0xfff0000000000000000000 | 75 => 0xfff0000000000000000000 | 76 => 0xffe0000000000000000000 | 77 => 0xffc0000000000000000000 | 78 => 0xff80000000000000000000 | 79 => 0xfc00000000000000000000 | 80 => 0xfc00000000000000000000 | 81 => 0xfc00000000000000000000 | 82 => 0xf800000000000000000000 | 83 => 0xf000000000000000000000 | 84 => 0xe000000000000000000000 | 85 => 0xc000000000000000000000 | 86 => 0x8000000000000000000000 | 87 => 0x0 | _ => 0
    let conf (i j : Nat) : Bool :=
      if i < j then bit (umask i) j else if j < i then bit (umask j) i else false
    let covers (dc : Nat × Nat × Nat) (i : Nat) : Bool :=
      let t := etype i
      if dc.1 == 0 then i == dc.2.1
      else if dc.1 == 1 then t.1 == 1
      else if dc.1 == 2 then t.1 == 2 && t.2.1 == dc.2.1
      else if dc.1 == 3 then t.1 == 0 && ((t.2.1 == dc.2.1 && br t.2.2 == dc.2.2) || (t.2.2 == dc.2.1 && br t.2.1 == dc.2.2))
      else if dc.1 == 4 then t.1 == 0 && (t.2.1 == dc.2.1 || t.2.2 == dc.2.1)
      else false
    let countYQ (m y q : Nat) : Nat :=
      ((List.range 88).filter (fun i => bit m i && covers (3, y, q) i)).length
    let rhs (m : Nat) (dc : Nat × Nat × Nat) : Nat :=
      if dc.1 == 0 then
        let t := etype dc.2.1
        if t.1 == 0 then min (c3cap t.2.1) (c3cap t.2.2) else 1
      else if dc.1 == 1 then 1
      else if dc.1 == 2 then 2
      else if dc.1 == 3 then max (c3cap dc.2.1) (countYQ m dc.2.1 dc.2.2)
      else if dc.1 == 4 then
        c3cap dc.2.1 +
          ([1, 2, 3, 4].filter (fun q => q != br dc.2.1)).foldl (fun acc q => acc + (countYQ m dc.2.1 q - 1)) 0
      else 99
    let dualOk (m : Nat) (ds : List (Nat × Nat × Nat)) : Bool :=
      (List.range 88).all (fun i => !bit m i || ds.any (fun dc => covers dc i)) &&
      ((ds.map (rhs m)).foldl (· + ·) 0 ≤ 6)
    let clearBit (m i : Nat) : Nat := if (m / 2 ^ i) % 2 == 1 then m - 2 ^ i else m
    let step (stk : List Nat) (op : Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))) : List Nat :=
      match op with
      | Sum.inr (m, ds) => if dualOk m ds then m :: stk else []
      | Sum.inl (m, v, killed) =>
        match stk with
        | m_out :: m_in :: rest =>
          if v < 88 && m_out == clearBit m v && m_in == killed.foldl clearBit m &&
             killed.all (fun j => j < 88 && conf v j) then m :: rest
          else []
        | _ => []
    ∃ ops : List (Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))),
      ops.foldl step [0x3010000000000, 0x1090000000000, 0x1040000000000, 0x7e70000000000, 0x200001441000120, 0x100001c82000120, 0x8000000004140904, 0x40000000041c1108, 0x18001a0100, 0x3208004000000, 0x5200000800020] = [0x8804000000024, 0x8904000000028, 0x1c000004200020, 0x8400005200000, 0x8480006200000, 0x220000e0000100, 0x2490020000000, 0x800024010100010000, 0x800005c4000000, 0x400000000c320, 0x804000000001d00, 0x4920000000400, 0x20000802020000002200, 0x10010000000003880, 0x1000000401000c080, 0x2000000000043820, 0x482200200000, 0x904000404000, 0x4000001c0000001, 0x200200043, 0x4000008002040, 0x2000110000010, 0x8040008000010, 0x71f0000000000, 0x7e70000000000, 0x200001441000120, 0x100001c82000120, 0x8000000004140904, 0x40000000041c1108, 0x18001a0100, 0x3208004000000, 0x5200000800020] :=
  ⟨[Sum.inr (0x1120000000000, [(0,48,0),(3,15,3)]), Sum.inr (0x7020000000000, [(0,41,0),(0,48,0),(1,0,0)]), Sum.inl (0x7120000000000, 44, [49,50]), Sum.inl (0x7130000000000, 40, [41,44,50]), Sum.inl (0x71b0000000000, 43, [41,44,49,50]), Sum.inl (0x71f0000000000, 42, [40,41,43,44,49,50]), Sum.inr (0x40008000000, [(0,27,0),(0,42,0)]), Sum.inr (0x8040000000010, [(0,4,0),(0,42,0),(0,51,0)]), Sum.inl (0x8040008000010, 27, [4,51]), Sum.inr (0x2000110000010, [(0,28,0),(0,49,0),(4,14,0)]), Sum.inr (0x4000008002040, [(0,6,0),(0,50,0),(4,15,0)]), Sum.inr (0x41, [(4,5,0)]), Sum.inr (0x200200042, [(0,21,0),(0,33,0),(4,5,0)]), Sum.inl (0x200200043, 0, [1,21,33]), Sum.inr (0x4000001c0000001, [(0,58,0),(4,9,0)]), Sum.inr (0x904000404000, [(0,14,0),(4,15,0)]), Sum.inr (0x482200200000, [(0,33,0),(4,14,0)]), Sum.inr (0x40020, [(0,5,0),(0,18,0)]), Sum.inr (0x2000000000043800, [(0,18,0),(0,61,0),(4,6,0)]), Sum.inl (0x2000000000043820, 5, [11,12,13,61]), Sum.inr (0x4010000000, [(0,28,0),(0,38,0)]), Sum.inr (0x1000000001000c080, [(0,64,0),(4,6,0),(4,8,0)]), Sum.inl (0x1000000401000c080, 38, [7,14,15,64]), Sum.inr (0x10010000000003880, [(0,52,0),(0,64,0),(4,6,0)]), Sum.inr (0x20000002000, [(4,15,0)]), Sum.inr (0x20000802000000002200, [(0,49,0),(0,59,0),(0,77,0),(4,6,0)]), Sum.inl (0x20000802020000002200, 41, [9,49,59,77]), Sum.inr (0x4920000000400, [(0,10,0),(0,50,0),(3,15,3)]), Sum.inr (0x804000000001d00, [(0,50,0),(0,59,0),(4,6,0)]), Sum.inr (0x4000000004020, [(0,5,0),(0,14,0),(0,50,0)]), Sum.inr (0x400000000c300, [(0,15,0),(0,50,0),(4,6,0)]), Sum.inl (0x400000000c320, 5, [8,9,15]), Sum.inr (0x500000000, [(0,32,0),(0,34,0)]), Sum.inr (0x404000000, [(0,26,0),(0,34,0)]), Sum.inr (0x800004c0000000, [(0,34,0),(0,55,0),(3,9,3)]), Sum.inl (0x800004c4000000, 26, [30,31,55]), Sum.inl (0x800005c4000000, 32, [26,30,31,55]), Sum.inr (0x10100000000, [(4,14,0)]), Sum.inr (0x800024000100010000, [(0,50,0),(0,53,0),(0,71,0),(4,9,0)]), Sum.inl (0x800024010100010000, 40, [16,50,53,71]), Sum.inr (0x2490020000000, [(0,29,0),(0,49,0),(3,14,3)]), Sum.inr (0x220000e0000100, [(0,49,0),(0,53,0),(4,9,0)]), Sum.inr (0x8480006200000, [(0,25,0),(0,51,0),(4,14,0)]), Sum.inr (0x8400005200000, [(0,51,0),(4,8,0),(4,14,0)]), Sum.inr (0x1c000004200020, [(0,5,0),(0,52,0),(1,0,0),(4,14,0)]), Sum.inr (0x8904000000028, [(0,51,0),(4,5,0),(4,15,0)]), Sum.inr (0x8804000000024, [(0,2,0),(0,51,0),(4,15,0)])], rfl⟩


set_option maxRecDepth 20000 in
private lemma b1_rpn_step_2 :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let br (y : Nat) : Nat := if y ≤ 7 then 1 else if y ≤ 10 then 2 else if y ≤ 13 then 3 else 4
    let c3cap (y : Nat) : Nat :=
      if y == 5 || y == 6 || y == 8 || y == 9 || y == 11 || y == 14 || y == 15 then 2 else 3
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let umask (i : Nat) : Nat := match i with | 0 => 0xfffffffbfffffe3fffffbe | 1 => 0xfbefffffdffffdfffeff90 | 2 => 0xffeffffbff7fffbfeeffd0 | 3 => 0xffeffffbffefff7ff6ffd0 | 4 => 0xfffffffffdfbfeefffffe0 | 5 => 0xfcefff3bfb6fa7ff5bbfc0 | 6 => 0xfffffffffffffdf7dfff80 | 7 => 0xfffffeffefffffefffc700 | 8 => 0xfffffdf7d1ffe5dfe5ba00 | 9 => 0xf7dffffffffffffcff0400 | 10 => 0xfffffff7fbfdffffffe000 | 11 => 0xfffffff7efffff7eebe000 | 12 => 0xfffffff7efffffbdf3e000 | 13 => 0xffdffff7fdfdfff7fbc000 | 14 => 0xfffffffffbffffefbf0000 | 15 => 0xdfffbff7ffffffe8ff0000 | 16 => 0xbfff7ffffffffc3ffe0000 | 17 => 0xffffffffffffe7ffe40000 | 18 => 0xffffffdfffffffffe00000 | 19 => 0xffffffbffffffffbe00000 | 20 => 0xffffff7ffffffffbe00000 | 21 => 0xffffffffe3b7dffbc00000 | 22 => 0xffffffffff6fbfff800000 | 23 => 0xfffffffffadfffff000000 | 24 => 0xffffbfffefbfeff8000000 | 25 => 0xffffbfffeff7f7f8000000 | 26 => 0xfff3bffcedb739f8000000 | 27 => 0xfffffffffbfbfff0000000 | 28 => 0xfffffeffffffbfe0000000 | 29 => 0xffffffffddfeff00000000 | 30 => 0xfffffffbdfffeb00000000 | 31 => 0xfffffffbdffff300000000 | 32 => 0xffff7fffdbfefa00000000 | 33 => 0xfffffdfffdffdc00000000 | 34 => 0xffffffff7fffe000000000 | 35 => 0xfffffffeffffe000000000 | 36 => 0xfffffffdffffe000000000 | 37 => 0xffffffffffb7c000000000 | 38 => 0xfffffffbf56f8000000000 | 39 => 0xfffffffffcdf0000000000 | 40 => 0xfffffffffc960000000000 | 41 => 0xfffffffffa4c0000000000 | 42 => 0xfffffffff6d80000000000 | 43 => 0xfffffffff6b00000000000 | 44 => 0xfffffffff6600000000000 | 45 => 0xfffffffff8000000000000 | 46 => 0xfffffffff7800000000000 | 47 => 0xfffffffff7000000000000 | 48 => 0xfffffffff8000000000000 | 49 => 0xfdfffd0310000000000000 | 50 => 0xffffffc400000000000000 | 51 => 0xfdffff0000000000000000 | 52 => 0xfdffff0000000000000000 | 53 => 0xfdffff0000000000000000 | 54 => 0xfdffff0000000000000000 | 55 => 0xfdffff0000000000000000 | 56 => 0xfdffff0000000000000000 | 57 => 0xfdffff0000000000000000 | 58 => 0xfdffff0000000000000000 | 59 => 0xfdffff0000000000000000 | 60 => 0xfdffff0000000000000000 | 61 => 0xfdffff0000000000000000 | 62 => 0xfdffff0000000000000000 | 63 => 0xfdffff0000000000000000 | 64 => 0xfffffe0000000000000000 | 65 => 0xfffffc0000000000000000 | 66 => 0xfffff80000000000000000 | 67 => 0xffffc00000000000000000 | 68 => 0xffffc00000000000000000 | 69 => 0xffffc00000000000000000 | 70 => 0xffff800000000000000000 | 71 => 0xffff000000000000000000 | 72 => 0xfffe000000000000000000 | 73 => 0xfff0000000000000000000 | 74 => 0xfff0000000000000000000 | 75 => 0xfff0000000000000000000 | 76 => 0xffe0000000000000000000 | 77 => 0xffc0000000000000000000 | 78 => 0xff80000000000000000000 | 79 => 0xfc00000000000000000000 | 80 => 0xfc00000000000000000000 | 81 => 0xfc00000000000000000000 | 82 => 0xf800000000000000000000 | 83 => 0xf000000000000000000000 | 84 => 0xe000000000000000000000 | 85 => 0xc000000000000000000000 | 86 => 0x8000000000000000000000 | 87 => 0x0 | _ => 0
    let conf (i j : Nat) : Bool :=
      if i < j then bit (umask i) j else if j < i then bit (umask j) i else false
    let covers (dc : Nat × Nat × Nat) (i : Nat) : Bool :=
      let t := etype i
      if dc.1 == 0 then i == dc.2.1
      else if dc.1 == 1 then t.1 == 1
      else if dc.1 == 2 then t.1 == 2 && t.2.1 == dc.2.1
      else if dc.1 == 3 then t.1 == 0 && ((t.2.1 == dc.2.1 && br t.2.2 == dc.2.2) || (t.2.2 == dc.2.1 && br t.2.1 == dc.2.2))
      else if dc.1 == 4 then t.1 == 0 && (t.2.1 == dc.2.1 || t.2.2 == dc.2.1)
      else false
    let countYQ (m y q : Nat) : Nat :=
      ((List.range 88).filter (fun i => bit m i && covers (3, y, q) i)).length
    let rhs (m : Nat) (dc : Nat × Nat × Nat) : Nat :=
      if dc.1 == 0 then
        let t := etype dc.2.1
        if t.1 == 0 then min (c3cap t.2.1) (c3cap t.2.2) else 1
      else if dc.1 == 1 then 1
      else if dc.1 == 2 then 2
      else if dc.1 == 3 then max (c3cap dc.2.1) (countYQ m dc.2.1 dc.2.2)
      else if dc.1 == 4 then
        c3cap dc.2.1 +
          ([1, 2, 3, 4].filter (fun q => q != br dc.2.1)).foldl (fun acc q => acc + (countYQ m dc.2.1 q - 1)) 0
      else 99
    let dualOk (m : Nat) (ds : List (Nat × Nat × Nat)) : Bool :=
      (List.range 88).all (fun i => !bit m i || ds.any (fun dc => covers dc i)) &&
      ((ds.map (rhs m)).foldl (· + ·) 0 ≤ 6)
    let clearBit (m i : Nat) : Nat := if (m / 2 ^ i) % 2 == 1 then m - 2 ^ i else m
    let step (stk : List Nat) (op : Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))) : List Nat :=
      match op with
      | Sum.inr (m, ds) => if dualOk m ds then m :: stk else []
      | Sum.inl (m, v, killed) =>
        match stk with
        | m_out :: m_in :: rest =>
          if v < 88 && m_out == clearBit m v && m_in == killed.foldl clearBit m &&
             killed.all (fun j => j < 88 && conf v j) then m :: rest
          else []
        | _ => []
    ∃ ops : List (Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))),
      ops.foldl step [0x8804000000024, 0x8904000000028, 0x1c000004200020, 0x8400005200000, 0x8480006200000, 0x220000e0000100, 0x2490020000000, 0x800024010100010000, 0x800005c4000000, 0x400000000c320, 0x804000000001d00, 0x4920000000400, 0x20000802020000002200, 0x10010000000003880, 0x1000000401000c080, 0x2000000000043820, 0x482200200000, 0x904000404000, 0x4000001c0000001, 0x200200043, 0x4000008002040, 0x2000110000010, 0x8040008000010, 0x71f0000000000, 0x7e70000000000, 0x200001441000120, 0x100001c82000120, 0x8000000004140904, 0x40000000041c1108, 0x18001a0100, 0x3208004000000, 0x5200000800020] = [0x10000000000000000000, 0x1000000000000000000, 0x800000000000000000, 0x400000000000000000, 0x40000000000000000, 0x10000000000000000, 0xc400312000004000000, 0x31000c404000000000020, 0x2082e000000000100, 0x20002000204000100, 0x410000020000200000022, 0x4000800000000200010002, 0x1000040000000001002a, 0x1000040000000001002e, 0x420000080010008, 0x4200000c0010004, 0x2000400800000004008000, 0x400010000006008000, 0x400010000007008000, 0x820000000000003008200, 0x810000042001200, 0x810000081001a00, 0x40a004004000020, 0x8804000000024, 0x8904000000028, 0x1c000004200020, 0x8400005200000, 0x8480006200000, 0x220000e0000100, 0x2490020000000, 0x800024010100010000, 0x800005c4000000, 0x400000000c320, 0x804000000001d00, 0x4920000000400, 0x20000802020000002200, 0x10010000000003880, 0x1000000401000c080, 0x2000000000043820, 0x482200200000, 0x904000404000, 0x4000001c0000001, 0x200200043, 0x4000008002040, 0x2000110000010, 0x8040008000010, 0x71f0000000000, 0x7e70000000000, 0x200001441000120, 0x100001c82000120, 0x8000000004140904, 0x40000000041c1108, 0x18001a0100, 0x3208004000000, 0x5200000800020] :=
  ⟨[Sum.inr (0x40a004004000020, [(0,26,0),(0,58,0),(1,0,0),(4,15,0)]), Sum.inr (0x80000800, [(0,11,0),(0,31,0)]), Sum.inr (0x1001a00, [(0,24,0),(4,6,0)]), Sum.inr (0x10000001000800, [(0,52,0),(4,12,0)]), Sum.inr (0x810000000001800, [(0,52,0),(0,59,0),(3,6,3)]), Sum.inl (0x810000001001800, 24, [12,59]), Sum.inl (0x810000001001a00, 9, [52,59]), Sum.inl (0x810000081001a00, 31, [9,12,24,52,59]), Sum.inr (0x40001000, [(0,12,0),(0,30,0)]), Sum.inr (0x810000002001200, [(0,25,0),(0,52,0),(0,59,0),(4,6,0)]), Sum.inl (0x810000042001200, 30, [9,25,52,59]), Sum.inr (0x20000000000000000200, [(0,9,0),(0,77,0)]), Sum.inr (0x800000000000003008200, [(0,9,0),(0,83,0),(4,8,0)]), Sum.inl (0x820000000000003008200, 77, [15,24,25,83]), Sum.inr (0x400010000007008000, [(0,52,0),(0,70,0),(4,8,0)]), Sum.inr (0x400010000006008000, [(0,52,0),(0,70,0),(4,8,0)]), Sum.inr (0x2000400800000004008000, [(0,59,0),(0,70,0),(0,85,0),(4,8,0)]), Sum.inr (0x400000040010004, [(0,2,0),(0,58,0),(4,9,0)]), Sum.inr (0x4200000c0010000, [(0,53,0),(0,58,0),(4,9,0)]), Sum.inl (0x4200000c0010004, 2, [31,53]), Sum.inr (0x420000080010008, [(0,3,0),(0,53,0),(0,58,0),(4,9,0)]), Sum.inr (0x1000e, [(0,16,0),(4,5,0)]), Sum.inr (0x1000040000000000002e, [(0,58,0),(0,76,0),(4,5,0)]), Sum.inl (0x1000040000000001002e, 16, [5,58,76]), Sum.inr (0x1000040000000001002a, [(0,16,0),(0,58,0),(0,76,0),(4,5,0)]), Sum.inr (0x4000800000000200010002, [(0,1,0),(0,71,0),(0,86,0),(4,9,0)]), Sum.inr (0x200000002, [(0,1,0),(0,33,0)]), Sum.inr (0x410000020000000000022, [(0,53,0),(0,76,0),(0,82,0),(4,5,0)]), Sum.inl (0x410000020000200000022, 33, [5,53,76,82]), Sum.inr (0x20002000204000100, [(0,26,0),(0,49,0),(0,65,0),(4,9,0)]), Sum.inr (0x2082e000000000100, [(0,8,0),(0,53,0),(0,59,0),(0,65,0),(1,0,0)]), Sum.inr (0x10000000000000000020, [(0,5,0),(0,76,0)]), Sum.inr (0x4000000000020, [(0,5,0),(0,50,0)]), Sum.inr (0x30000c400000000000020, [(0,5,0),(0,80,0),(0,81,0),(2,19,0)]), Sum.inl (0x30000c404000000000020, 50, [58,62,63,80,81]), Sum.inl (0x31000c404000000000020, 76, [50,58,62,63,80,81]), Sum.inr (0x400000000004000000, [(0,26,0),(0,70,0)]), Sum.inr (0x2000004000000, [(0,26,0),(0,49,0)]), Sum.inr (0xc000310000004000000, [(0,26,0),(0,74,0),(0,75,0),(2,18,0)]), Sum.inl (0xc000312000004000000, 49, [52,56,57,74,75]), Sum.inl (0xc400312000004000000, 70, [49,52,56,57,74,75]), Sum.inr (0x10000000000000000, [(0,64,0)]), Sum.inr (0x40000000000000000, [(0,66,0)]), Sum.inr (0x400000000000000000, [(0,70,0)]), Sum.inr (0x800000000000000000, [(0,71,0)]), Sum.inr (0x1000000000000000000, [(0,72,0)]), Sum.inr (0x10000000000000000000, [(0,76,0)])], rfl⟩


set_option maxRecDepth 20000 in
private lemma b1_rpn_step_3 :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let br (y : Nat) : Nat := if y ≤ 7 then 1 else if y ≤ 10 then 2 else if y ≤ 13 then 3 else 4
    let c3cap (y : Nat) : Nat :=
      if y == 5 || y == 6 || y == 8 || y == 9 || y == 11 || y == 14 || y == 15 then 2 else 3
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let umask (i : Nat) : Nat := match i with | 0 => 0xfffffffbfffffe3fffffbe | 1 => 0xfbefffffdffffdfffeff90 | 2 => 0xffeffffbff7fffbfeeffd0 | 3 => 0xffeffffbffefff7ff6ffd0 | 4 => 0xfffffffffdfbfeefffffe0 | 5 => 0xfcefff3bfb6fa7ff5bbfc0 | 6 => 0xfffffffffffffdf7dfff80 | 7 => 0xfffffeffefffffefffc700 | 8 => 0xfffffdf7d1ffe5dfe5ba00 | 9 => 0xf7dffffffffffffcff0400 | 10 => 0xfffffff7fbfdffffffe000 | 11 => 0xfffffff7efffff7eebe000 | 12 => 0xfffffff7efffffbdf3e000 | 13 => 0xffdffff7fdfdfff7fbc000 | 14 => 0xfffffffffbffffefbf0000 | 15 => 0xdfffbff7ffffffe8ff0000 | 16 => 0xbfff7ffffffffc3ffe0000 | 17 => 0xffffffffffffe7ffe40000 | 18 => 0xffffffdfffffffffe00000 | 19 => 0xffffffbffffffffbe00000 | 20 => 0xffffff7ffffffffbe00000 | 21 => 0xffffffffe3b7dffbc00000 | 22 => 0xffffffffff6fbfff800000 | 23 => 0xfffffffffadfffff000000 | 24 => 0xffffbfffefbfeff8000000 | 25 => 0xffffbfffeff7f7f8000000 | 26 => 0xfff3bffcedb739f8000000 | 27 => 0xfffffffffbfbfff0000000 | 28 => 0xfffffeffffffbfe0000000 | 29 => 0xffffffffddfeff00000000 | 30 => 0xfffffffbdfffeb00000000 | 31 => 0xfffffffbdffff300000000 | 32 => 0xffff7fffdbfefa00000000 | 33 => 0xfffffdfffdffdc00000000 | 34 => 0xffffffff7fffe000000000 | 35 => 0xfffffffeffffe000000000 | 36 => 0xfffffffdffffe000000000 | 37 => 0xffffffffffb7c000000000 | 38 => 0xfffffffbf56f8000000000 | 39 => 0xfffffffffcdf0000000000 | 40 => 0xfffffffffc960000000000 | 41 => 0xfffffffffa4c0000000000 | 42 => 0xfffffffff6d80000000000 | 43 => 0xfffffffff6b00000000000 | 44 => 0xfffffffff6600000000000 | 45 => 0xfffffffff8000000000000 | 46 => 0xfffffffff7800000000000 | 47 => 0xfffffffff7000000000000 | 48 => 0xfffffffff8000000000000 | 49 => 0xfdfffd0310000000000000 | 50 => 0xffffffc400000000000000 | 51 => 0xfdffff0000000000000000 | 52 => 0xfdffff0000000000000000 | 53 => 0xfdffff0000000000000000 | 54 => 0xfdffff0000000000000000 | 55 => 0xfdffff0000000000000000 | 56 => 0xfdffff0000000000000000 | 57 => 0xfdffff0000000000000000 | 58 => 0xfdffff0000000000000000 | 59 => 0xfdffff0000000000000000 | 60 => 0xfdffff0000000000000000 | 61 => 0xfdffff0000000000000000 | 62 => 0xfdffff0000000000000000 | 63 => 0xfdffff0000000000000000 | 64 => 0xfffffe0000000000000000 | 65 => 0xfffffc0000000000000000 | 66 => 0xfffff80000000000000000 | 67 => 0xffffc00000000000000000 | 68 => 0xffffc00000000000000000 | 69 => 0xffffc00000000000000000 | 70 => 0xffff800000000000000000 | 71 => 0xffff000000000000000000 | 72 => 0xfffe000000000000000000 | 73 => 0xfff0000000000000000000 | 74 => 0xfff0000000000000000000 | 75 => 0xfff0000000000000000000 | 76 => 0xffe0000000000000000000 | 77 => 0xffc0000000000000000000 | 78 => 0xff80000000000000000000 | 79 => 0xfc00000000000000000000 | 80 => 0xfc00000000000000000000 | 81 => 0xfc00000000000000000000 | 82 => 0xf800000000000000000000 | 83 => 0xf000000000000000000000 | 84 => 0xe000000000000000000000 | 85 => 0xc000000000000000000000 | 86 => 0x8000000000000000000000 | 87 => 0x0 | _ => 0
    let conf (i j : Nat) : Bool :=
      if i < j then bit (umask i) j else if j < i then bit (umask j) i else false
    let covers (dc : Nat × Nat × Nat) (i : Nat) : Bool :=
      let t := etype i
      if dc.1 == 0 then i == dc.2.1
      else if dc.1 == 1 then t.1 == 1
      else if dc.1 == 2 then t.1 == 2 && t.2.1 == dc.2.1
      else if dc.1 == 3 then t.1 == 0 && ((t.2.1 == dc.2.1 && br t.2.2 == dc.2.2) || (t.2.2 == dc.2.1 && br t.2.1 == dc.2.2))
      else if dc.1 == 4 then t.1 == 0 && (t.2.1 == dc.2.1 || t.2.2 == dc.2.1)
      else false
    let countYQ (m y q : Nat) : Nat :=
      ((List.range 88).filter (fun i => bit m i && covers (3, y, q) i)).length
    let rhs (m : Nat) (dc : Nat × Nat × Nat) : Nat :=
      if dc.1 == 0 then
        let t := etype dc.2.1
        if t.1 == 0 then min (c3cap t.2.1) (c3cap t.2.2) else 1
      else if dc.1 == 1 then 1
      else if dc.1 == 2 then 2
      else if dc.1 == 3 then max (c3cap dc.2.1) (countYQ m dc.2.1 dc.2.2)
      else if dc.1 == 4 then
        c3cap dc.2.1 +
          ([1, 2, 3, 4].filter (fun q => q != br dc.2.1)).foldl (fun acc q => acc + (countYQ m dc.2.1 q - 1)) 0
      else 99
    let dualOk (m : Nat) (ds : List (Nat × Nat × Nat)) : Bool :=
      (List.range 88).all (fun i => !bit m i || ds.any (fun dc => covers dc i)) &&
      ((ds.map (rhs m)).foldl (· + ·) 0 ≤ 6)
    let clearBit (m i : Nat) : Nat := if (m / 2 ^ i) % 2 == 1 then m - 2 ^ i else m
    let step (stk : List Nat) (op : Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))) : List Nat :=
      match op with
      | Sum.inr (m, ds) => if dualOk m ds then m :: stk else []
      | Sum.inl (m, v, killed) =>
        match stk with
        | m_out :: m_in :: rest =>
          if v < 88 && m_out == clearBit m v && m_in == killed.foldl clearBit m &&
             killed.all (fun j => j < 88 && conf v j) then m :: rest
          else []
        | _ => []
    ∃ ops : List (Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))),
      ops.foldl step [0x10000000000000000000, 0x1000000000000000000, 0x800000000000000000, 0x400000000000000000, 0x40000000000000000, 0x10000000000000000, 0xc400312000004000000, 0x31000c404000000000020, 0x2082e000000000100, 0x20002000204000100, 0x410000020000200000022, 0x4000800000000200010002, 0x1000040000000001002a, 0x1000040000000001002e, 0x420000080010008, 0x4200000c0010004, 0x2000400800000004008000, 0x400010000006008000, 0x400010000007008000, 0x820000000000003008200, 0x810000042001200, 0x810000081001a00, 0x40a004004000020, 0x8804000000024, 0x8904000000028, 0x1c000004200020, 0x8400005200000, 0x8480006200000, 0x220000e0000100, 0x2490020000000, 0x800024010100010000, 0x800005c4000000, 0x400000000c320, 0x804000000001d00, 0x4920000000400, 0x20000802020000002200, 0x10010000000003880, 0x1000000401000c080, 0x2000000000043820, 0x482200200000, 0x904000404000, 0x4000001c0000001, 0x200200043, 0x4000008002040, 0x2000110000010, 0x8040008000010, 0x71f0000000000, 0x7e70000000000, 0x200001441000120, 0x100001c82000120, 0x8000000004140904, 0x40000000041c1108, 0x18001a0100, 0x3208004000000, 0x5200000800020] = [0xfffffffffe000204010122, 0x1000040000000001002a, 0x1000040000000001002e, 0x420000080010008, 0x4200000c0010004, 0x2000400800000004008000, 0x400010000006008000, 0x400010000007008000, 0x820000000000003008200, 0x810000042001200, 0x810000081001a00, 0x40a004004000020, 0x8804000000024, 0x8904000000028, 0x1c000004200020, 0x8400005200000, 0x8480006200000, 0x220000e0000100, 0x2490020000000, 0x800024010100010000, 0x800005c4000000, 0x400000000c320, 0x804000000001d00, 0x4920000000400, 0x20000802020000002200, 0x10010000000003880, 0x1000000401000c080, 0x2000000000043820, 0x482200200000, 0x904000404000, 0x4000001c0000001, 0x200200043, 0x4000008002040, 0x2000110000010, 0x8040008000010, 0x71f0000000000, 0x7e70000000000, 0x200001441000120, 0x100001c82000120, 0x8000000004140904, 0x40000000041c1108, 0x18001a0100, 0x3208004000000, 0x5200000800020] :=
  ⟨[Sum.inr (0x20000000000000000000, [(0,77,0)]), Sum.inr (0x40000000000000000000, [(0,78,0)]), Sum.inr (0x400000000000000000000, [(0,82,0)]), Sum.inr (0x800000000000000000000, [(0,83,0)]), Sum.inr (0x1000000000000000000000, [(0,84,0)]), Sum.inr (0x2000000000000000000000, [(0,85,0)]), Sum.inr (0x4000000000000000000000, [(0,86,0)]), Sum.inr (0x8000000000000000000000, [(0,87,0)]), Sum.inr (0x20002000000000000, [(0,49,0),(0,65,0)]), Sum.inr (0x380000000000000000, [(2,20,0)]), Sum.inr (0x300000000000000000, [(0,68,0),(0,69,0)]), Sum.inr (0x200000000000000000, [(0,69,0)]), Sum.inr (0xe000000000000000000, [(2,21,0)]), Sum.inr (0xc000000000000000000, [(0,74,0),(0,75,0)]), Sum.inr (0x8000000000000000000, [(0,75,0)]), Sum.inr (0x380000000000000000000, [(2,22,0)]), Sum.inr (0x300000000000000000000, [(0,80,0),(0,81,0)]), Sum.inr (0x20000fffe000000000000, [(0,81,0),(1,0,0),(2,18,0),(2,19,0)]), Sum.inl (0x30000fffe000000000000, 80, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]), Sum.inl (0x38000fffe000000000000, 79, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63]), Sum.inl (0x38800fffe000000000000, 75, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,79,80,81]), Sum.inl (0x38c00fffe000000000000, 74, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,79,80,81]), Sum.inl (0x38e00fffe000000000000, 73, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,79,80,81]), Sum.inl (0x38e20fffe000000000000, 69, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,73,74,75,79,80,81]), Sum.inl (0x38e30fffe000000000000, 68, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,73,74,75,79,80,81]), Sum.inl (0x38e38fffe000000000000, 67, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,73,74,75,79,80,81]), Sum.inl (0x38e3afffe000000000000, 65, [50,51,52,53,54,55,56,57,58,59,60,61,62,63,67,68,69,73,74,75,79,80,81]), Sum.inl (0x838e3afffe000000000000, 87, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,79,80,81]), Sum.inl (0xc38e3afffe000000000000, 86, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,79,80,81,87]), Sum.inl (0xe38e3afffe000000000000, 85, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,79,80,81,86,87]), Sum.inl (0xf38e3afffe000000000000, 84, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,79,80,81,85,86,87]), Sum.inl (0xfb8e3afffe000000000000, 83, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,79,80,81,84,85,86,87]), Sum.inl (0xff8e3afffe000000000000, 82, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,79,80,81,83,84,85,86,87]), Sum.inl (0xffce3afffe000000000000, 78, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffee3afffe000000000000, 77, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffe3afffe000000000000, 76, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffff3afffe000000000000, 72, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffbafffe000000000000, 71, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffafffe000000000000, 70, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffefffe000000000000, 66, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe000000000000, 64, [49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe000004000000, 26, [50,51,53,54,55,58,59,60,61,62,63,64,65,66,67,68,69,71,72,73,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe000004000020, 5, [26,49,51,52,53,54,55,56,57,59,60,61,64,65,66,67,68,69,70,71,72,73,74,75,77,78,79,82,83,84,85,86,87]), Sum.inl (0xfffffffffe000004000120, 8, [5,26,52,54,55,56,57,58,60,61,62,63,64,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe000204000120, 33, [5,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe000204000122, 1, [8,26,49,50,51,52,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,77,78,79,80,81,83,84,85,86,87]), Sum.inl (0xfffffffffe000204010122, 16, [5,8,26,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,72,73,74,75,76,77,78,79,80,81,82,83,84,85,87])], rfl⟩


set_option maxRecDepth 20000 in
private lemma b1_rpn_step_4 :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let br (y : Nat) : Nat := if y ≤ 7 then 1 else if y ≤ 10 then 2 else if y ≤ 13 then 3 else 4
    let c3cap (y : Nat) : Nat :=
      if y == 5 || y == 6 || y == 8 || y == 9 || y == 11 || y == 14 || y == 15 then 2 else 3
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let umask (i : Nat) : Nat := match i with | 0 => 0xfffffffbfffffe3fffffbe | 1 => 0xfbefffffdffffdfffeff90 | 2 => 0xffeffffbff7fffbfeeffd0 | 3 => 0xffeffffbffefff7ff6ffd0 | 4 => 0xfffffffffdfbfeefffffe0 | 5 => 0xfcefff3bfb6fa7ff5bbfc0 | 6 => 0xfffffffffffffdf7dfff80 | 7 => 0xfffffeffefffffefffc700 | 8 => 0xfffffdf7d1ffe5dfe5ba00 | 9 => 0xf7dffffffffffffcff0400 | 10 => 0xfffffff7fbfdffffffe000 | 11 => 0xfffffff7efffff7eebe000 | 12 => 0xfffffff7efffffbdf3e000 | 13 => 0xffdffff7fdfdfff7fbc000 | 14 => 0xfffffffffbffffefbf0000 | 15 => 0xdfffbff7ffffffe8ff0000 | 16 => 0xbfff7ffffffffc3ffe0000 | 17 => 0xffffffffffffe7ffe40000 | 18 => 0xffffffdfffffffffe00000 | 19 => 0xffffffbffffffffbe00000 | 20 => 0xffffff7ffffffffbe00000 | 21 => 0xffffffffe3b7dffbc00000 | 22 => 0xffffffffff6fbfff800000 | 23 => 0xfffffffffadfffff000000 | 24 => 0xffffbfffefbfeff8000000 | 25 => 0xffffbfffeff7f7f8000000 | 26 => 0xfff3bffcedb739f8000000 | 27 => 0xfffffffffbfbfff0000000 | 28 => 0xfffffeffffffbfe0000000 | 29 => 0xffffffffddfeff00000000 | 30 => 0xfffffffbdfffeb00000000 | 31 => 0xfffffffbdffff300000000 | 32 => 0xffff7fffdbfefa00000000 | 33 => 0xfffffdfffdffdc00000000 | 34 => 0xffffffff7fffe000000000 | 35 => 0xfffffffeffffe000000000 | 36 => 0xfffffffdffffe000000000 | 37 => 0xffffffffffb7c000000000 | 38 => 0xfffffffbf56f8000000000 | 39 => 0xfffffffffcdf0000000000 | 40 => 0xfffffffffc960000000000 | 41 => 0xfffffffffa4c0000000000 | 42 => 0xfffffffff6d80000000000 | 43 => 0xfffffffff6b00000000000 | 44 => 0xfffffffff6600000000000 | 45 => 0xfffffffff8000000000000 | 46 => 0xfffffffff7800000000000 | 47 => 0xfffffffff7000000000000 | 48 => 0xfffffffff8000000000000 | 49 => 0xfdfffd0310000000000000 | 50 => 0xffffffc400000000000000 | 51 => 0xfdffff0000000000000000 | 52 => 0xfdffff0000000000000000 | 53 => 0xfdffff0000000000000000 | 54 => 0xfdffff0000000000000000 | 55 => 0xfdffff0000000000000000 | 56 => 0xfdffff0000000000000000 | 57 => 0xfdffff0000000000000000 | 58 => 0xfdffff0000000000000000 | 59 => 0xfdffff0000000000000000 | 60 => 0xfdffff0000000000000000 | 61 => 0xfdffff0000000000000000 | 62 => 0xfdffff0000000000000000 | 63 => 0xfdffff0000000000000000 | 64 => 0xfffffe0000000000000000 | 65 => 0xfffffc0000000000000000 | 66 => 0xfffff80000000000000000 | 67 => 0xffffc00000000000000000 | 68 => 0xffffc00000000000000000 | 69 => 0xffffc00000000000000000 | 70 => 0xffff800000000000000000 | 71 => 0xffff000000000000000000 | 72 => 0xfffe000000000000000000 | 73 => 0xfff0000000000000000000 | 74 => 0xfff0000000000000000000 | 75 => 0xfff0000000000000000000 | 76 => 0xffe0000000000000000000 | 77 => 0xffc0000000000000000000 | 78 => 0xff80000000000000000000 | 79 => 0xfc00000000000000000000 | 80 => 0xfc00000000000000000000 | 81 => 0xfc00000000000000000000 | 82 => 0xf800000000000000000000 | 83 => 0xf000000000000000000000 | 84 => 0xe000000000000000000000 | 85 => 0xc000000000000000000000 | 86 => 0x8000000000000000000000 | 87 => 0x0 | _ => 0
    let conf (i j : Nat) : Bool :=
      if i < j then bit (umask i) j else if j < i then bit (umask j) i else false
    let covers (dc : Nat × Nat × Nat) (i : Nat) : Bool :=
      let t := etype i
      if dc.1 == 0 then i == dc.2.1
      else if dc.1 == 1 then t.1 == 1
      else if dc.1 == 2 then t.1 == 2 && t.2.1 == dc.2.1
      else if dc.1 == 3 then t.1 == 0 && ((t.2.1 == dc.2.1 && br t.2.2 == dc.2.2) || (t.2.2 == dc.2.1 && br t.2.1 == dc.2.2))
      else if dc.1 == 4 then t.1 == 0 && (t.2.1 == dc.2.1 || t.2.2 == dc.2.1)
      else false
    let countYQ (m y q : Nat) : Nat :=
      ((List.range 88).filter (fun i => bit m i && covers (3, y, q) i)).length
    let rhs (m : Nat) (dc : Nat × Nat × Nat) : Nat :=
      if dc.1 == 0 then
        let t := etype dc.2.1
        if t.1 == 0 then min (c3cap t.2.1) (c3cap t.2.2) else 1
      else if dc.1 == 1 then 1
      else if dc.1 == 2 then 2
      else if dc.1 == 3 then max (c3cap dc.2.1) (countYQ m dc.2.1 dc.2.2)
      else if dc.1 == 4 then
        c3cap dc.2.1 +
          ([1, 2, 3, 4].filter (fun q => q != br dc.2.1)).foldl (fun acc q => acc + (countYQ m dc.2.1 q - 1)) 0
      else 99
    let dualOk (m : Nat) (ds : List (Nat × Nat × Nat)) : Bool :=
      (List.range 88).all (fun i => !bit m i || ds.any (fun dc => covers dc i)) &&
      ((ds.map (rhs m)).foldl (· + ·) 0 ≤ 6)
    let clearBit (m i : Nat) : Nat := if (m / 2 ^ i) % 2 == 1 then m - 2 ^ i else m
    let step (stk : List Nat) (op : Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))) : List Nat :=
      match op with
      | Sum.inr (m, ds) => if dualOk m ds then m :: stk else []
      | Sum.inl (m, v, killed) =>
        match stk with
        | m_out :: m_in :: rest =>
          if v < 88 && m_out == clearBit m v && m_in == killed.foldl clearBit m &&
             killed.all (fun j => j < 88 && conf v j) then m :: rest
          else []
        | _ => []
    ∃ ops : List (Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))),
      ops.foldl step [0xfffffffffe000204010122, 0x1000040000000001002a, 0x1000040000000001002e, 0x420000080010008, 0x4200000c0010004, 0x2000400800000004008000, 0x400010000006008000, 0x400010000007008000, 0x820000000000003008200, 0x810000042001200, 0x810000081001a00, 0x40a004004000020, 0x8804000000024, 0x8904000000028, 0x1c000004200020, 0x8400005200000, 0x8480006200000, 0x220000e0000100, 0x2490020000000, 0x800024010100010000, 0x800005c4000000, 0x400000000c320, 0x804000000001d00, 0x4920000000400, 0x20000802020000002200, 0x10010000000003880, 0x1000000401000c080, 0x2000000000043820, 0x482200200000, 0x904000404000, 0x4000001c0000001, 0x200200043, 0x4000008002040, 0x2000110000010, 0x8040008000010, 0x71f0000000000, 0x7e70000000000, 0x200001441000120, 0x100001c82000120, 0x8000000004140904, 0x40000000041c1108, 0x18001a0100, 0x3208004000000, 0x5200000800020] = [0xffffffffffffffffffffff] :=
  ⟨[Sum.inl (0xfffffffffe00020401012a, 3, [8,26,33,49,50,51,52,53,54,55,56,57,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe00020401012e, 2, [8,26,33,49,50,51,52,53,54,55,56,57,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe00028401012e, 31, [1,2,5,8,26,33,49,50,51,52,54,55,56,57,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe0002c401012e, 30, [1,3,5,8,26,33,49,50,51,52,54,55,56,57,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe0002c401812e, 15, [1,2,3,5,8,16,30,31,33,49,50,51,52,53,54,55,56,57,58,60,61,62,63,64,65,66,67,68,69,71,72,73,74,75,76,77,78,79,80,81,82,83,84,86,87]), Sum.inl (0xfffffffffe0002c601812e, 25, [1,2,3,5,8,16,30,31,33,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe0002c701812e, 24, [1,2,3,5,8,16,30,31,33,49,50,51,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe0002c701832e, 9, [1,2,3,5,8,16,26,30,31,33,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,78,79,80,81,82,84,85,86,87]), Sum.inl (0xfffffffffe0002c701932e, 12, [1,2,3,5,8,15,16,24,26,31,33,49,50,51,53,54,55,56,57,58,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe0002c7019b2e, 11, [1,2,3,5,8,15,16,25,26,30,33,49,50,51,53,54,55,56,57,58,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe0042c7019b2e, 38, [1,2,3,8,9,11,12,15,16,24,25,30,31,33,50,52,53,54,55,56,57,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe8042c7019b2e, 47, [1,3,8,9,11,12,15,16,24,25,26,30,31,33,49,50,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe9042c7019b2e, 44, [1,2,8,9,11,12,15,16,24,25,26,30,31,33,49,50,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffe9042c7219b2e, 21, [1,2,3,8,9,11,12,15,16,24,25,30,31,33,38,44,47,49,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffed042c7219b2e, 46, [1,2,3,5,8,9,11,12,15,16,25,30,31,33,38,44,47,49,50,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffed842c7219b2e, 43, [1,2,3,5,8,9,11,12,15,16,24,30,31,33,38,44,47,49,50,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffed842e7219b2e, 29, [1,2,3,5,9,11,12,15,16,21,24,25,26,33,38,43,44,46,47,50,51,52,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffed942e7219b2e, 40, [1,2,3,5,8,9,11,12,15,16,21,24,25,26,30,31,33,38,44,47,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffed943e7219b2e, 32, [1,2,3,5,8,9,11,12,15,21,24,25,26,29,30,31,33,38,43,44,46,47,49,51,52,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffed947e7219b2e, 34, [1,2,3,5,8,9,11,12,15,16,21,24,25,29,33,38,40,43,44,46,47,49,50,51,52,53,54,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffed947e721db2e, 14, [1,2,3,11,12,16,21,24,25,26,29,30,31,32,33,34,38,40,43,44,46,47,49,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffed947e721df2e, 10, [1,2,3,5,9,14,15,16,21,24,25,26,29,30,31,32,33,34,38,40,43,44,46,47,49,51,52,53,54,55,56,57,58,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb47e721df2e, 41, [1,2,3,5,8,9,11,12,14,15,16,21,24,25,26,29,30,31,32,33,34,38,40,43,46,49,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb47e721ff2e, 13, [1,2,3,5,8,10,11,12,14,15,16,21,24,25,26,29,30,31,32,33,34,38,40,43,44,46,47,50,51,52,53,54,55,56,57,58,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb47e721ffae, 7, [1,2,3,5,8,9,10,14,15,16,21,24,25,26,29,30,31,32,33,34,38,40,41,43,44,46,47,49,50,51,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb47f721ffae, 28, [1,2,3,5,8,9,10,11,12,13,16,21,24,25,26,29,30,31,32,33,34,40,41,43,44,46,47,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb47f725ffae, 18, [1,2,3,7,8,9,10,14,15,16,21,24,25,26,28,29,30,31,32,33,34,38,40,41,43,44,46,47,49,50,51,52,53,54,55,56,57,58,59,60,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb67f725ffae, 37, [1,2,3,5,7,8,9,10,11,12,13,14,15,16,18,24,25,26,28,29,30,31,32,34,38,40,41,44,47,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb67f765ffae, 22, [1,2,3,5,7,8,9,10,11,12,13,15,16,18,21,24,25,26,28,29,30,31,32,33,34,37,40,41,43,46,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb67f765ffaf, 0, [1,2,3,5,7,8,9,10,11,12,13,14,15,16,18,21,22,24,25,26,28,29,33,34,37,38,40,41,43,44,46,47,49,50,51,52,53,54,55,56,57,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb67f765ffef, 6, [2,3,5,7,8,9,10,11,12,13,14,15,16,18,22,24,25,26,28,29,30,31,32,34,37,38,40,41,43,44,46,47,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb67ff65ffef, 27, [0,1,2,3,5,7,8,9,10,11,12,14,15,16,18,21,22,24,25,26,28,29,30,31,32,33,34,37,38,40,41,43,44,46,47,49,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedb67ff65ffff, 4, [0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,18,21,22,24,25,26,27,29,30,31,33,34,37,38,40,41,43,44,46,47,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xfffffffffedf67ff65ffff, 42, [0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,18,21,22,24,25,26,28,29,30,31,32,33,34,37,38,40,41,43,44,46,47,49,50,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffffffffdf67ff65ffff, 48, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,21,22,24,25,26,27,28,29,30,31,32,33,34,37,38,46,47,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffffffffff67ff65ffff, 45, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,21,22,24,25,26,27,28,29,30,31,32,33,34,37,38,43,44,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffffffffff77ff65ffff, 36, [0,1,2,3,4,6,7,9,10,11,12,13,14,15,16,18,21,22,25,26,27,28,29,31,32,33,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffffffffff7fff65ffff, 35, [0,1,2,3,4,6,7,9,10,11,12,13,14,15,16,18,21,22,24,26,27,28,29,30,32,33,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffffffffff7fff75ffff, 20, [0,1,3,4,5,6,7,9,10,12,13,14,15,16,21,22,24,25,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffffffffff7fff7dffff, 19, [0,1,2,4,5,6,7,9,10,11,13,14,15,16,21,22,24,25,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffffffffff7fff7fffff, 17, [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,18,21,22,24,25,26,27,28,29,30,31,32,33,34,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffffffffffffff7fffff, 39, [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,27,28,29,30,31,32,33,34,35,36,37,38,40,41,42,43,44,46,47,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]), Sum.inl (0xffffffffffffffffffffff, 23, [0,1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46,47,49,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87])], rfl⟩


private lemma b1_rpn_eval (val : Nat → Nat) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let br (y : Nat) : Nat := if y ≤ 7 then 1 else if y ≤ 10 then 2 else if y ≤ 13 then 3 else 4
    let c3cap (y : Nat) : Nat :=
      if y == 5 || y == 6 || y == 8 || y == 9 || y == 11 || y == 14 || y == 15 then 2 else 3
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let umask (i : Nat) : Nat := match i with | 0 => 0xfffffffbfffffe3fffffbe | 1 => 0xfbefffffdffffdfffeff90 | 2 => 0xffeffffbff7fffbfeeffd0 | 3 => 0xffeffffbffefff7ff6ffd0 | 4 => 0xfffffffffdfbfeefffffe0 | 5 => 0xfcefff3bfb6fa7ff5bbfc0 | 6 => 0xfffffffffffffdf7dfff80 | 7 => 0xfffffeffefffffefffc700 | 8 => 0xfffffdf7d1ffe5dfe5ba00 | 9 => 0xf7dffffffffffffcff0400 | 10 => 0xfffffff7fbfdffffffe000 | 11 => 0xfffffff7efffff7eebe000 | 12 => 0xfffffff7efffffbdf3e000 | 13 => 0xffdffff7fdfdfff7fbc000 | 14 => 0xfffffffffbffffefbf0000 | 15 => 0xdfffbff7ffffffe8ff0000 | 16 => 0xbfff7ffffffffc3ffe0000 | 17 => 0xffffffffffffe7ffe40000 | 18 => 0xffffffdfffffffffe00000 | 19 => 0xffffffbffffffffbe00000 | 20 => 0xffffff7ffffffffbe00000 | 21 => 0xffffffffe3b7dffbc00000 | 22 => 0xffffffffff6fbfff800000 | 23 => 0xfffffffffadfffff000000 | 24 => 0xffffbfffefbfeff8000000 | 25 => 0xffffbfffeff7f7f8000000 | 26 => 0xfff3bffcedb739f8000000 | 27 => 0xfffffffffbfbfff0000000 | 28 => 0xfffffeffffffbfe0000000 | 29 => 0xffffffffddfeff00000000 | 30 => 0xfffffffbdfffeb00000000 | 31 => 0xfffffffbdffff300000000 | 32 => 0xffff7fffdbfefa00000000 | 33 => 0xfffffdfffdffdc00000000 | 34 => 0xffffffff7fffe000000000 | 35 => 0xfffffffeffffe000000000 | 36 => 0xfffffffdffffe000000000 | 37 => 0xffffffffffb7c000000000 | 38 => 0xfffffffbf56f8000000000 | 39 => 0xfffffffffcdf0000000000 | 40 => 0xfffffffffc960000000000 | 41 => 0xfffffffffa4c0000000000 | 42 => 0xfffffffff6d80000000000 | 43 => 0xfffffffff6b00000000000 | 44 => 0xfffffffff6600000000000 | 45 => 0xfffffffff8000000000000 | 46 => 0xfffffffff7800000000000 | 47 => 0xfffffffff7000000000000 | 48 => 0xfffffffff8000000000000 | 49 => 0xfdfffd0310000000000000 | 50 => 0xffffffc400000000000000 | 51 => 0xfdffff0000000000000000 | 52 => 0xfdffff0000000000000000 | 53 => 0xfdffff0000000000000000 | 54 => 0xfdffff0000000000000000 | 55 => 0xfdffff0000000000000000 | 56 => 0xfdffff0000000000000000 | 57 => 0xfdffff0000000000000000 | 58 => 0xfdffff0000000000000000 | 59 => 0xfdffff0000000000000000 | 60 => 0xfdffff0000000000000000 | 61 => 0xfdffff0000000000000000 | 62 => 0xfdffff0000000000000000 | 63 => 0xfdffff0000000000000000 | 64 => 0xfffffe0000000000000000 | 65 => 0xfffffc0000000000000000 | 66 => 0xfffff80000000000000000 | 67 => 0xffffc00000000000000000 | 68 => 0xffffc00000000000000000 | 69 => 0xffffc00000000000000000 | 70 => 0xffff800000000000000000 | 71 => 0xffff000000000000000000 | 72 => 0xfffe000000000000000000 | 73 => 0xfff0000000000000000000 | 74 => 0xfff0000000000000000000 | 75 => 0xfff0000000000000000000 | 76 => 0xffe0000000000000000000 | 77 => 0xffc0000000000000000000 | 78 => 0xff80000000000000000000 | 79 => 0xfc00000000000000000000 | 80 => 0xfc00000000000000000000 | 81 => 0xfc00000000000000000000 | 82 => 0xf800000000000000000000 | 83 => 0xf000000000000000000000 | 84 => 0xe000000000000000000000 | 85 => 0xc000000000000000000000 | 86 => 0x8000000000000000000000 | 87 => 0x0 | _ => 0
    let conf (i j : Nat) : Bool :=
      if i < j then bit (umask i) j else if j < i then bit (umask j) i else false
    let covers (dc : Nat × Nat × Nat) (i : Nat) : Bool :=
      let t := etype i
      if dc.1 == 0 then i == dc.2.1
      else if dc.1 == 1 then t.1 == 1
      else if dc.1 == 2 then t.1 == 2 && t.2.1 == dc.2.1
      else if dc.1 == 3 then t.1 == 0 && ((t.2.1 == dc.2.1 && br t.2.2 == dc.2.2) || (t.2.2 == dc.2.1 && br t.2.1 == dc.2.2))
      else if dc.1 == 4 then t.1 == 0 && (t.2.1 == dc.2.1 || t.2.2 == dc.2.1)
      else false
    let countYQ (m y q : Nat) : Nat :=
      ((List.range 88).filter (fun i => bit m i && covers (3, y, q) i)).length
    let rhs (m : Nat) (dc : Nat × Nat × Nat) : Nat :=
      if dc.1 == 0 then
        let t := etype dc.2.1
        if t.1 == 0 then min (c3cap t.2.1) (c3cap t.2.2) else 1
      else if dc.1 == 1 then 1
      else if dc.1 == 2 then 2
      else if dc.1 == 3 then max (c3cap dc.2.1) (countYQ m dc.2.1 dc.2.2)
      else if dc.1 == 4 then
        c3cap dc.2.1 +
          ([1, 2, 3, 4].filter (fun q => q != br dc.2.1)).foldl (fun acc q => acc + (countYQ m dc.2.1 q - 1)) 0
      else 99
    let dualOk (m : Nat) (ds : List (Nat × Nat × Nat)) : Bool :=
      (List.range 88).all (fun i => !bit m i || ds.any (fun dc => covers dc i)) &&
      ((ds.map (rhs m)).foldl (· + ·) 0 ≤ 6)
    let clearBit (m i : Nat) : Nat := if (m / 2 ^ i) % 2 == 1 then m - 2 ^ i else m
    let step (stk : List Nat) (op : Sum (Nat × Nat × List Nat) (Nat × List (Nat × Nat × Nat))) : List Nat :=
      match op with
      | Sum.inr (m, ds) => if dualOk m ds then m :: stk else []
      | Sum.inl (m, v, killed) =>
        match stk with
        | m_out :: m_in :: rest =>
          if v < 88 && m_out == clearBit m v && m_in == killed.foldl clearBit m &&
             killed.all (fun j => j < 88 && conf v j) then m :: rest
          else []
        | _ => []
    (∀ i j, i < 88 → j < 88 → conf i j = true → val i = 0 ∨ val j = 0) →
    (∀ m ds, dualOk m ds = true →
      (∀ i < 88, (m / 2 ^ i) % 2 = 0 → val i = 0) →
      ∑ i ∈ Finset.range 88, val i ≤ 6) →
    ∑ i ∈ Finset.range 88, val i ≤ 6 := by
  intro etype br c3cap bit umask conf covers countYQ rhs dualOk clearBit step hconf hdual
  obtain ⟨o0, h0⟩ := b1_rpn_step_0
  obtain ⟨o1, h1⟩ := b1_rpn_step_1
  obtain ⟨o2, h2⟩ := b1_rpn_step_2
  obtain ⟨o3, h3⟩ := b1_rpn_step_3
  obtain ⟨o4, h4⟩ := b1_rpn_step_4
  have hev : (o0 ++ o1 ++ o2 ++ o3 ++ o4).foldl step [] = [2 ^ 88 - 1] := by
    rw [List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append]
    rw [h0, h1, h2, h3, h4]; rfl
  exact b1_rpn_sound 88 val conf hconf dualOk hdual (o0 ++ o1 ++ o2 ++ o3 ++ o4) hev



private lemma b1_opt_u_L3_sum
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 u : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hu : u ∈ E_br_coll M x w p1) :
    (M.neighborFinset u ∩ L3 M x).card =
      ∑ y ∈ B2 M x p2, (M.neighborFinset u ∩ C3 M x y).card +
      ∑ y ∈ B2 M x p3, (M.neighborFinset u ∩ C3 M x y).card := by
  have ⟨hw_not_u, hu_not_u, _, _, hu_rules⟩ :=
    theta3_coll_adj_rules reg tri no4 no5 no8 hw hdw hp1 hp2 hp3 hp4
      h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  have huE : u ∈ E_coll M x w := (mem_filter.mp hu).1
  have ⟨hu_no_p1, hu_no_p4⟩ := hu_rules p1 (by simp) u hu
  have hsub : M.neighborFinset u ∩ L3 M x =
      (M.neighborFinset u ∩ B3 M x p2) ∪ (M.neighborFinset u ∩ B3 M x p3) := by
    ext r; simp only [mem_inter, mem_union, M.mem_neighborFinset]
    constructor
    · rintro ⟨hur, hr3⟩
      by_cases hrw : r = w
      · subst hrw; exact (hw_not_u u huE hur.symm).elim
      · have hd_pos : 1 ≤ d2 M x r := by
          obtain ⟨y, hy, hyr⟩ := (mem_L3_iff.mp hr3).1
          exact card_pos.mpr ⟨y, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr hyr.symm, hy⟩⟩
        by_cases h2 : 2 ≤ d2 M x r
        · exact (hu_not_u u huE r (mem_filter.mpr ⟨mem_erase.mpr ⟨hrw, hr3⟩, h2⟩) hur).elim
        · have hd1 : d2 M x r = 1 := by omega
          obtain ⟨y, hy⟩ := card_pos.mp (by dsimp [d2] at hd1; omega : 0 < (M.neighborFinset r ∩ L2 M x).card)
          obtain ⟨q, hq, hyq⟩ := mem_biUnion.mp (mem_inter.mp hy).2
          have hrB3 : r ∈ B3 M x q := mem_biUnion.mpr ⟨y, hyq,
            mem_filter.mpr ⟨hr3, ((M.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm, hd1⟩⟩
          rw [hL1, mem_insert, mem_insert, mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact (hu_no_p1 r hrB3 hur).elim
          · exact Or.inl ⟨hur, hrB3⟩
          · exact Or.inr ⟨hur, hrB3⟩
          · exact (hu_no_p4 r hrB3 hur).elim
    · rintro (⟨hur, hrB⟩ | ⟨hur, hrB⟩)
      · obtain ⟨_, _, hrC⟩ := mem_biUnion.mp hrB; exact ⟨hur, (mem_filter.mp hrC).1⟩
      · obtain ⟨_, _, hrC⟩ := mem_biUnion.mp hrB; exact ⟨hur, (mem_filter.mp hrC).1⟩
  have hdisj23 : Disjoint (M.neighborFinset u ∩ B3 M x p2) (M.neighborFinset u ∩ B3 M x p3) :=
    Disjoint.mono inter_subset_right inter_subset_right (B3_pairwiseDisjoint no4 x hp2 hp3 h23)
  rw [hsub, card_union_of_disjoint hdisj23]
  have hB3_sum : ∀ p ∈ L1 M x, (M.neighborFinset u ∩ B3 M x p).card =
      ∑ y ∈ B2 M x p, (M.neighborFinset u ∩ C3 M x y).card := by
    intro p hp
    have heq : M.neighborFinset u ∩ B3 M x p = (B2 M x p).biUnion (fun y => M.neighborFinset u ∩ C3 M x y) := by
      ext r; simp only [mem_inter, mem_biUnion, B3]; exact ⟨fun ⟨h1, y, h2, h3⟩ => ⟨y, h2, h1, h3⟩, fun ⟨y, h2, h1, h3⟩ => ⟨h1, y, h2, h3⟩⟩
    rw [heq, card_biUnion]
    intro y1 hy1 y2 hy2 hne
    exact Disjoint.mono inter_subset_right inter_subset_right
      (C3_pairwiseDisjoint x (mem_biUnion.mpr ⟨p, hp, hy1⟩) (mem_biUnion.mpr ⟨p, hp, hy2⟩) hne)
  rw [hB3_sum p2 hp2, hB3_sum p3 hp3]

private lemma b1_foldl_add_le_of_dual {α : Type*} (ds : List α) (f : α → ℕ) (g : α → ℕ)
    (h : ∀ d ∈ ds, f d ≤ g d) :
    (ds.map f).foldl (· + ·) 0 ≤ (ds.map g).foldl (· + ·) 0 := by
  have aux : ∀ (l : List α) (a b : ℕ), a ≤ b → (∀ d ∈ l, f d ≤ g d) →
      (l.map f).foldl (· + ·) a ≤ (l.map g).foldl (· + ·) b := by
    intro l
    induction l with
    | nil => intro a b hab _; exact hab
    | cons d t ih =>
      intro a b hab hd
      exact ih (a + f d) (b + g d) (Nat.add_le_add hab (hd d (List.mem_cons_self ..)))
        (fun x hx => hd x (List.mem_cons_of_mem _ hx))
  exact aux ds 0 0 (le_refl 0) h

private lemma b1_sum_any_le_foldl {α : Type*} (S : Finset ℕ) (ds : List α)
    (cov : α → ℕ → Bool) (val : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ S, (if ((m / 2 ^ i) % 2 == 1) && ds.any (fun dc => cov dc i) then val i else 0) ≤
    (ds.map (fun dc => ∑ i ∈ S, (if ((m / 2 ^ i) % 2 == 1) && cov dc i then val i else 0))).foldl (· + ·) 0 := by
  have aux : ∀ (l : List α) (acc : ℕ),
      acc + ∑ i ∈ S, (if ((m / 2 ^ i) % 2 == 1) && l.any (fun dc => cov dc i) then val i else 0) ≤
      (l.map (fun dc => ∑ i ∈ S, (if ((m / 2 ^ i) % 2 == 1) && cov dc i then val i else 0))).foldl (· + ·) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons d t ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.any_cons]
      have hstep : ∑ i ∈ S, (if ((m / 2 ^ i) % 2 == 1) && (cov d i || t.any (fun dc => cov dc i)) then val i else 0) ≤
          ∑ i ∈ S, (if ((m / 2 ^ i) % 2 == 1) && cov d i then val i else 0) +
          ∑ i ∈ S, (if ((m / 2 ^ i) % 2 == 1) && t.any (fun dc => cov dc i) then val i else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro i _
        cases ((m / 2 ^ i) % 2 == 1) <;> cases (cov d i) <;> cases (t.any (fun dc => cov dc i)) <;> simp
      have hih := ih (acc + ∑ i ∈ S, (if ((m / 2 ^ i) % 2 == 1) && cov d i then val i else 0))
      exact le_trans (Nat.add_le_add_left hstep acc) (by rw [← Nat.add_assoc]; exact hih)
  simpa using aux ds 0

private lemma b1_card_three_decompose {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (hcard : s.card = 3) (ha : a ∈ s) :
    ∃ b c, s = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h2 : (s.erase a).card = 2 := by rw [card_erase_of_mem ha, hcard]
  obtain ⟨b, c, hbc, hs2⟩ := Finset.card_eq_two.mp h2
  have hb : b ∈ s.erase a := by rw [hs2]; simp
  have hc : c ∈ s.erase a := by rw [hs2]; simp
  refine ⟨b, c, ?_, (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm, hbc⟩
  rw [← Finset.insert_erase ha, hs2]

private lemma b1_card_three_decompose2 {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (hcard : s.card = 3) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c, s = {a, b, c} ∧ a ≠ c ∧ b ≠ c := by
  have h1 : ((s.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hcard]
  obtain ⟨c, hs1⟩ := Finset.card_eq_one.mp h1
  have hc : c ∈ (s.erase a).erase b := by rw [hs1]; simp
  have hcb : c ≠ b := (mem_erase.mp hc).1
  have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
  refine ⟨c, ?_, hca.symm, hcb.symm⟩
  rw [← Finset.insert_erase ha, ← Finset.insert_erase (mem_erase.mpr ⟨hab.symm, hb⟩), hs1]

private lemma b1_unique_coll_pair (no4 : ¬ cycleGraph 4 ⊑ M)
    {u1 u2 y1 y2 : V} (hy12 : y1 ≠ y2)
    (h11 : M.Adj u1 y1) (h12 : M.Adj u1 y2) (h21 : M.Adj u2 y1) (h22 : M.Adj u2 y2) :
    u1 = u2 := by
  by_contra hne
  exact no4 (shortSquare h11 h21.symm h22 h12.symm hne hy12)

private lemma b1_etype_props :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    ∀ k : Fin 88,
      ((etype k.val).1 = 0 → 5 ≤ (etype k.val).2.1 ∧ (etype k.val).2.1 ≤ 16 ∧ 5 ≤ (etype k.val).2.2 ∧ (etype k.val).2.2 ≤ 16 ∧ (etype k.val).2.1 < (etype k.val).2.2) ∧
      ((etype k.val).1 = 1 → (etype k.val).2.1 = 17 ∧ 14 ≤ (etype k.val).2.2 ∧ (etype k.val).2.2 ≤ 16) ∧
      ((etype k.val).1 = 2 → 18 ≤ (etype k.val).2.1 ∧ (etype k.val).2.1 ≤ 23 ∧ 5 ≤ (etype k.val).2.2 ∧ (etype k.val).2.2 ≤ 13) ∧
      (etype k.val).1 ≤ 2 := by
  decide


private lemma b1_base_adj_mem :
    ∀ a b : Fin 20,
      (((match a.val with
        | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
        | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
        | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
        | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0) / 2 ^ b.val) % 2 == 1) = true →
      (a.val, b.val) ∈ ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 5), (1, 6), (1, 7), (2, 0), (2, 8), (2, 9), (2, 10), (3, 0), (3, 11), (3, 12), (3, 13), (4, 0), (4, 14), (4, 15), (4, 16), (5, 1), (5, 17), (6, 1), (6, 18), (7, 1), (8, 2), (8, 17), (9, 2), (9, 19), (10, 2), (11, 3), (11, 17), (12, 3), (13, 3), (14, 4), (14, 18), (15, 4), (15, 19), (16, 4), (17, 5), (17, 8), (17, 11), (18, 6), (18, 14), (19, 9), (19, 15)] : List (Nat × Nat)) := by
  decide

private lemma b1_checkPair_unpack (i0 j0 dp : Nat) (ms : List (Nat × Nat)) :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    let checkPair (entry : Nat × Nat × Nat × List (Nat × Nat)) : Bool :=
      let (i, j, dp, ms) := entry
      if !(i < 88 && j < 88 && i < j) then false else
      let t1 := etype i; let t2 := etype j
      if dp == 0 then
        t1.1 == 2 && t2.1 == 2 &&
        ((t1.2.1 == 20 && (t2.2.1 == 21 || t2.2.1 == 23)) || (t2.2.1 == 20 && (t1.2.1 == 21 || t1.2.1 == 23)))
      else
        let adjD (a b : Nat) : Bool := if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
        if !checkCyc adjD dp then false else
        let chkCy (cy : Nat) : Bool :=
          if hasL2 t2 cy then
            match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false
          else true
        if t1.1 == 0 then chkCy t1.2.1 && chkCy t1.2.2 else chkCy t1.2.2
    checkPair (i0, j0, dp, ms) = true →
    i0 < 88 ∧ j0 < 88 ∧ i0 < j0 ∧
    (dp = 0 → (etype i0).1 = 2 ∧ (etype j0).1 = 2 ∧
      (((etype i0).2.1 = 20 ∧ ((etype j0).2.1 = 21 ∨ (etype j0).2.1 = 23)) ∨
       ((etype j0).2.1 = 20 ∧ ((etype i0).2.1 = 21 ∨ (etype i0).2.1 = 23)))) ∧
    (dp ≠ 0 →
      checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj (etype i0) a b || optAdj (etype j0) a b || e1Adj (etype i0) a b || e2Adj (etype j0) a b) dp = true ∧
      (∀ cy, (((etype i0).1 = 0 ∧ ((etype i0).2.1 = cy ∨ (etype i0).2.2 = cy)) ∨ ((etype i0).1 ≠ 0 ∧ (etype i0).2.2 = cy)) →
        hasL2 (etype j0) cy = true →
        (match ms.find? (fun p => p.1 == cy) with
         | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj (etype i0) a b || optAdj (etype j0) a b || mAdj (etype i0) (etype j0) cy a b) mp
         | none => false) = true)) := by
  intro etype bit baseMask ep optAdj e1Adj e2Adj mAdj checkCyc hasL2 checkPair hcp
  have hif_f : ∀ (c b : Bool), (if c = true then false else b) = true → c = false ∧ b = true :=
    fun c b h => match c, h with | false, h => ⟨rfl, h⟩
  obtain ⟨hneg, hcp⟩ := hif_f _ _ hcp
  have hbounds : i0 < 88 ∧ j0 < 88 ∧ i0 < j0 := by
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hneg
    exact ⟨hneg.1.1, hneg.1.2, hneg.2⟩
  refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2, ?_, ?_⟩
  · intro hdp0
    simp only [hdp0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcp
    exact ⟨hcp.1.1, hcp.1.2, hcp.2⟩
  · intro hdp0
    have hdpf : (dp == 0) = false := beq_false_of_ne hdp0
    simp only [hdpf, Bool.false_eq_true, ↓reduceIte] at hcp
    obtain ⟨hdp_neg, hcp⟩ := hif_f _ _ hcp
    have hnot : ∀ b : Bool, (!b) = false → b = true := fun b h => match b, h with | true, _ => rfl
    have hdp_ok : checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj (etype i0) a b || optAdj (etype j0) a b || e1Adj (etype i0) a b || e2Adj (etype j0) a b) dp = true :=
      hnot _ hdp_neg
    refine ⟨hdp_ok, fun cy h1cy hhas2 => ?_⟩
    rcases h1cy with ⟨h0, h | h⟩ | ⟨h0, h⟩
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hcp
      have h1 := hcp.1; rw [h, hhas2] at h1; simpa using h1
    · simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hcp
      have h2 := hcp.2; rw [h, hhas2] at h2; simpa using h2
    · have h0f : ((etype i0).1 == 0) = false := beq_false_of_ne h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcp
      rw [h, hhas2] at hcp; simpa using hcp

private lemma b1_covers1_iff :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    ∀ i : Fin 88, ((etype i.val).1 == 1) = decide (49 ≤ i.val ∧ i.val < 52) := by
  decide

private lemma b1_covers2_iff :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    ∀ (a : Fin 6) (i : Fin 88), ((etype i.val).1 == 2 && (etype i.val).2.1 == 18 + a.val) = decide (52 + 6 * a.val ≤ i.val ∧ i.val < 52 + 6 * a.val + 6) := by
  decide

private lemma b1_filter_49 : (Finset.range 88).filter (fun i => 49 ≤ i ∧ i < 52) = {49, 50, 51} := by decide
private lemma b1_filter_52 : (Finset.range 88).filter (fun i => 52 + 6 * (18 - 18) ≤ i ∧ i < 52 + 6 * (18 - 18) + 6) = {52, 53, 54, 55, 56, 57} := by decide
private lemma b1_filter_58 : (Finset.range 88).filter (fun i => 52 + 6 * (19 - 18) ≤ i ∧ i < 52 + 6 * (19 - 18) + 6) = {58, 59, 60, 61, 62, 63} := by decide
private lemma b1_filter_64 : (Finset.range 88).filter (fun i => 52 + 6 * (20 - 18) ≤ i ∧ i < 52 + 6 * (20 - 18) + 6) = {64, 65, 66, 67, 68, 69} := by decide
private lemma b1_filter_70 : (Finset.range 88).filter (fun i => 52 + 6 * (21 - 18) ≤ i ∧ i < 52 + 6 * (21 - 18) + 6) = {70, 71, 72, 73, 74, 75} := by decide
private lemma b1_filter_76 : (Finset.range 88).filter (fun i => 52 + 6 * (22 - 18) ≤ i ∧ i < 52 + 6 * (22 - 18) + 6) = {76, 77, 78, 79, 80, 81} := by decide
private lemma b1_filter_82 : (Finset.range 88).filter (fun i => 52 + 6 * (23 - 18) ≤ i ∧ i < 52 + 6 * (23 - 18) + 6) = {82, 83, 84, 85, 86, 87} := by decide

private lemma b1_etype_inj :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    ∀ u v : Fin 88, etype u.val = etype v.val → u = v := by
  intro etype u v h
  let key (t : Nat × Nat × Nat) : Nat := t.1 * 1024 + t.2.1 * 32 + t.2.2
  have hstep : ∀ k : Fin 87, key (etype k.val) < key (etype (k.val + 1)) := by decide
  have hmono : ∀ a b, a < b → b < 88 → key (etype a) < key (etype b) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
      · exact Nat.lt_trans (ih hlt (by omega)) (hstep ⟨b, by omega⟩)
      · exact hstep ⟨a, by omega⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt | hgt
  · exact Nat.ne_of_lt (hmono u.val v.val hlt v.isLt) (congrArg key h)
  · exact Nat.ne_of_gt (hmono v.val u.val hgt u.isLt) (congrArg key h)

private lemma b1_etype_br_ne :
    let etype (i : Nat) : Nat × Nat × Nat := match i with | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16) | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16) | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16) | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16) | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16) | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16) | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16) | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16) | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16) | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16) | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13) | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13) | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13) | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13) | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13) | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10) | _ => (0,0,0)
    let br (y : Nat) : Nat := if y ≤ 7 then 1 else if y ≤ 10 then 2 else if y ≤ 13 then 3 else 4
    ∀ k : Fin 88, (etype k.val).1 = 0 → br (etype k.val).2.1 ≠ br (etype k.val).2.2 := by
  decide

private lemma b1_card_filter_range (n : Nat) (p : Nat → Bool) :
    ((Finset.range n).filter (fun i => p i = true)).card = ((List.range n).filter p).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter p)]
  congr 1; ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter, Finset.mem_range]


set_option maxHeartbeats 4000000 in
private lemma b1_canon_bound
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 a1 b1 z2 a2 b2 z3 a3 b3 c1 c2 c3 u0 u1 : V}
    (u2 u3 u4 u5 : Option V)
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hB1 : B2 M x p1 = {z1, a1, b1}) (hz1a1 : z1 ≠ a1) (hz1b1 : z1 ≠ b1) (ha1b1 : a1 ≠ b1)
    (hB2 : B2 M x p2 = {z2, a2, b2}) (hz2a2 : z2 ≠ a2) (hz2b2 : z2 ≠ b2) (ha2b2 : a2 ≠ b2)
    (hB3 : B2 M x p3 = {z3, a3, b3}) (hz3a3 : z3 ≠ a3) (hz3b3 : z3 ≠ b3) (ha3b3 : a3 ≠ b3)
    (hB4 : B2 M x p4 = {c1, c2, c3}) (hc1c2 : c1 ≠ c2) (hc1c3 : c1 ≠ c3) (hc2c3 : c2 ≠ c3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hu0 : u0 ∈ E_coll M x w) (hu0a1 : M.Adj u0 a1) (hu0c1 : M.Adj u0 c1)
    (hu1 : u1 ∈ E_coll M x w) (hu1a2 : M.Adj u1 a2) (hu1c2 : M.Adj u1 c2)
    (hu2 : ∀ u, u2 = some u → u ∈ E_coll M x w ∧ M.Adj u a1 ∧ M.Adj u c3)
    (hu3 : ∀ u, u3 = some u → u ∈ E_coll M x w ∧ M.Adj u b1 ∧ M.Adj u c1)
    (hu4 : ∀ u, u4 = some u → u ∈ E_coll M x w ∧ M.Adj u b2 ∧ M.Adj u c2)
    (hu5 : ∀ u, u5 = some u → u ∈ E_coll M x w ∧ M.Adj u a3 ∧ M.Adj u c3)
    (hno23 : ¬ (u2.isSome ∧ u3.isSome))
    (hno25 : ¬ (u2.isSome ∧ u5.isSome))
    (hEcov : ∀ u ∈ E_coll M x w, u = u0 ∨ u = u1 ∨ u2 = some u ∨ u3 = some u ∨ u4 = some u ∨ u5 = some u) :
    E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
    E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
    e3_w M x w p4 + e3_extra M x w ≤ 6 := by
  have hz1 : z1 ∈ B2 M x p1 := by rw [hB1]; simp
  have ha1 : a1 ∈ B2 M x p1 := by rw [hB1]; simp
  have hb1 : b1 ∈ B2 M x p1 := by rw [hB1]; simp
  have hz2 : z2 ∈ B2 M x p2 := by rw [hB2]; simp
  have ha2 : a2 ∈ B2 M x p2 := by rw [hB2]; simp
  have hb2 : b2 ∈ B2 M x p2 := by rw [hB2]; simp
  have hz3 : z3 ∈ B2 M x p3 := by rw [hB3]; simp
  have ha3 : a3 ∈ B2 M x p3 := by rw [hB3]; simp
  have hb3 : b3 ∈ B2 M x p3 := by rw [hB3]; simp
  have hc1 : c1 ∈ B2 M x p4 := by rw [hB4]; simp
  have hc2 : c2 ∈ B2 M x p4 := by rw [hB4]; simp
  have hc3 : c3 ∈ B2 M x p4 := by rw [hB4]; simp
  have hstruct := theta3_extra_structure reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4
    h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  have hrules := theta3_coll_adj_rules reg tri no4 no5 no8 hw hdw hp1 hp2 hp3 hp4
    h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  let E_uv (y1 y2 : V) : ℕ := ∑ r ∈ C3 M x y1, (M.neighborFinset r ∩ C3 M x y2).card
  let pNode (q : Nat) : V := match q with | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4
  let yNode (k : Nat) : V := match k with
    | 5 => z1 | 6 => a1 | 7 => b1
    | 8 => z2 | 9 => a2 | 10 => b2
    | 11 => z3 | 12 => a3 | 13 => b3
    | 14 => c1 | 15 => c2 | _ => c3
  let uOpt (k : Nat) : Option V := match k with
    | 18 => some u0 | 19 => some u1
    | 20 => u2 | 21 => u3 | 22 => u4 | 23 => u5 | _ => none
  let baseV (k : Nat) : V := match k with
    | 0 => x | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4
    | 5 => z1 | 6 => a1 | 7 => b1 | 8 => z2 | 9 => a2 | 10 => b2
    | 11 => z3 | 12 => a3 | 13 => b3 | 14 => c1 | 15 => c2 | 16 => c3
    | 17 => w | 18 => u0 | 19 => u1
    | 20 => u2.getD x | 21 => u3.getD x | 22 => u4.getD x | _ => u5.getD x
  let etype (i : Nat) : Nat × Nat × Nat := match i with
    | 0 => (0,5,9) | 1 => (0,5,10) | 2 => (0,5,12) | 3 => (0,5,13) | 4 => (0,5,14) | 5 => (0,5,15) | 6 => (0,5,16)
    | 7 => (0,6,8) | 8 => (0,6,9) | 9 => (0,6,10) | 10 => (0,6,11) | 11 => (0,6,12) | 12 => (0,6,13) | 13 => (0,6,15) | 14 => (0,6,16)
    | 15 => (0,7,8) | 16 => (0,7,9) | 17 => (0,7,10) | 18 => (0,7,11) | 19 => (0,7,12) | 20 => (0,7,13) | 21 => (0,7,14) | 22 => (0,7,15) | 23 => (0,7,16)
    | 24 => (0,8,12) | 25 => (0,8,13) | 26 => (0,8,14) | 27 => (0,8,15) | 28 => (0,8,16)
    | 29 => (0,9,11) | 30 => (0,9,12) | 31 => (0,9,13) | 32 => (0,9,14) | 33 => (0,9,16)
    | 34 => (0,10,11) | 35 => (0,10,12) | 36 => (0,10,13) | 37 => (0,10,14) | 38 => (0,10,15) | 39 => (0,10,16)
    | 40 => (0,11,14) | 41 => (0,11,15) | 42 => (0,11,16)
    | 43 => (0,12,14) | 44 => (0,12,15) | 45 => (0,12,16)
    | 46 => (0,13,14) | 47 => (0,13,15) | 48 => (0,13,16)
    | 49 => (1,17,14) | 50 => (1,17,15) | 51 => (1,17,16)
    | 52 => (2,18,8) | 53 => (2,18,9) | 54 => (2,18,10) | 55 => (2,18,11) | 56 => (2,18,12) | 57 => (2,18,13)
    | 58 => (2,19,5) | 59 => (2,19,6) | 60 => (2,19,7) | 61 => (2,19,11) | 62 => (2,19,12) | 63 => (2,19,13)
    | 64 => (2,20,8) | 65 => (2,20,9) | 66 => (2,20,10) | 67 => (2,20,11) | 68 => (2,20,12) | 69 => (2,20,13)
    | 70 => (2,21,8) | 71 => (2,21,9) | 72 => (2,21,10) | 73 => (2,21,11) | 74 => (2,21,12) | 75 => (2,21,13)
    | 76 => (2,22,5) | 77 => (2,22,6) | 78 => (2,22,7) | 79 => (2,22,11) | 80 => (2,22,12) | 81 => (2,22,13)
    | 82 => (2,23,5) | 83 => (2,23,6) | 84 => (2,23,7) | 85 => (2,23,8) | 86 => (2,23,9) | 87 => (2,23,10)
    | _ => (0,0,0)
  let val (i : Nat) : ℕ :=
    let t := etype i
    if t.1 == 0 then E_uv (yNode t.2.1) (yNode t.2.2)
    else if t.1 == 1 then (M.neighborFinset w ∩ C3 M x (yNode t.2.2)).card
    else match uOpt t.2.1 with
         | some u => (M.neighborFinset u ∩ C3 M x (yNode t.2.2)).card
         | none => 0
  let slotSum (k : Nat) : ℕ :=
    match uOpt k with
    | some u => (M.neighborFinset u ∩ L3 M x).card
    | none => 0
  have hpNode_L1 : ∀ q, 1 ≤ q → q ≤ 4 → pNode q ∈ L1 M x := by
    intro q h1 h2; interval_cases q <;> assumption
  have hpNode_inj : ∀ q1 q2, 1 ≤ q1 → q1 ≤ 4 → 1 ≤ q2 → q2 ≤ 4 → q1 ≠ q2 → pNode q1 ≠ pNode q2 := by
    intro q1 q2 ha1 ha2 hb1 hb2 hne
    interval_cases q1 <;> interval_cases q2 <;> simp only [pNode] <;>
      first | exact (hne rfl).elim | assumption | exact h12.symm | exact h13.symm | exact h14.symm | exact h23.symm | exact h24.symm | exact h34.symm
  have hyNode_B2 : ∀ k, 5 ≤ k → k ≤ 16 → yNode k ∈ B2 M x (pNode (if k ≤ 7 then 1 else if k ≤ 10 then 2 else if k ≤ 13 then 3 else 4)) := by
    intro k h1 h2; interval_cases k <;> assumption
  have hyNode_L2 : ∀ k, 5 ≤ k → k ≤ 16 → yNode k ∈ L2 M x := fun k h1 h2 =>
    mem_biUnion.mpr ⟨_, hpNode_L1 _ (by split_ifs <;> omega) (by split_ifs <;> omega), hyNode_B2 k h1 h2⟩
  have hyNode_inj : ∀ k1 k2, 5 ≤ k1 → k1 ≤ 16 → 5 ≤ k2 → k2 ≤ 16 → k1 ≠ k2 → yNode k1 ≠ yNode k2 := by
    intro k1 k2 ha1 ha2 hb1 hb2 hne heq
    let q1 := if k1 ≤ 7 then 1 else if k1 ≤ 10 then 2 else if k1 ≤ 13 then 3 else 4
    let q2 := if k2 ≤ 7 then 1 else if k2 ≤ 10 then 2 else if k2 ≤ 13 then 3 else 4
    by_cases hq : q1 = q2
    · have hsame : (k1 ≤ 7 ∧ k2 ≤ 7) ∨ (8 ≤ k1 ∧ k1 ≤ 10 ∧ 8 ≤ k2 ∧ k2 ≤ 10) ∨
          (11 ≤ k1 ∧ k1 ≤ 13 ∧ 11 ≤ k2 ∧ k2 ≤ 13) ∨ (14 ≤ k1 ∧ 14 ≤ k2) := by
        dsimp [q1, q2] at hq; split_ifs at hq <;> omega
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · interval_cases k1 <;> interval_cases k2 <;> simp only [yNode] at heq <;>
          first | exact (hne rfl).elim | exact hz1a1 heq | exact hz1b1 heq | exact ha1b1 heq
                | exact hz1a1 heq.symm | exact hz1b1 heq.symm | exact ha1b1 heq.symm
      · interval_cases k1 <;> interval_cases k2 <;> simp only [yNode] at heq <;>
          first | exact (hne rfl).elim | exact hz2a2 heq | exact hz2b2 heq | exact ha2b2 heq
                | exact hz2a2 heq.symm | exact hz2b2 heq.symm | exact ha2b2 heq.symm
      · interval_cases k1 <;> interval_cases k2 <;> simp only [yNode] at heq <;>
          first | exact (hne rfl).elim | exact hz3a3 heq | exact hz3b3 heq | exact ha3b3 heq
                | exact hz3a3 heq.symm | exact hz3b3 heq.symm | exact ha3b3 heq.symm
      · interval_cases k1 <;> interval_cases k2 <;> simp only [yNode] at heq <;>
          first | exact (hne rfl).elim | exact hc1c2 heq | exact hc1c3 heq | exact hc2c3 heq
                | exact hc1c2 heq.symm | exact hc1c3 heq.symm | exact hc2c3 heq.symm
    · exact Finset.disjoint_left.mp
        (B2_pairwiseDisjoint no4 x (hpNode_L1 q1 (by dsimp [q1]; split_ifs <;> omega) (by dsimp [q1]; split_ifs <;> omega))
          (hpNode_L1 q2 (by dsimp [q2]; split_ifs <;> omega) (by dsimp [q2]; split_ifs <;> omega))
          (hpNode_inj q1 q2 (by dsimp [q1]; split_ifs <;> omega) (by dsimp [q1]; split_ifs <;> omega) (by dsimp [q2]; split_ifs <;> omega) (by dsimp [q2]; split_ifs <;> omega) hq))
        (hyNode_B2 k1 ha1 ha2) (heq ▸ hyNode_B2 k2 hb1 hb2)
  have hc3cap_le : ∀ k, 5 ≤ k → k ≤ 16 →
      (C3 M x (yNode k)).card ≤ (if k == 5 || k == 6 || k == 8 || k == 9 || k == 11 || k == 14 || k == 15 then 2 else 3) := by
    intro k h1 h2
    have hu0_3 : u0 ∈ L3 M x := (mem_erase.mp (mem_filter.mp hu0).1).2
    have hu0_d2 : 2 ≤ d2 M x u0 := (mem_filter.mp hu0).2
    have hu1_3 : u1 ∈ L3 M x := (mem_erase.mp (mem_filter.mp hu1).1).2
    have hu1_d2 : 2 ≤ d2 M x u1 := (mem_filter.mp hu1).2
    interval_cases k
    · exact C3_card_le_2_of_theta reg hp1 hz1 hw (by omega) hwz1
    · exact C3_card_le_2_of_theta reg hp1 ha1 hu0_3 hu0_d2 hu0a1
    · exact C3_card_le_3 reg hp1 hb1
    · exact C3_card_le_2_of_theta reg hp2 hz2 hw (by omega) hwz2
    · exact C3_card_le_2_of_theta reg hp2 ha2 hu1_3 hu1_d2 hu1a2
    · exact C3_card_le_3 reg hp2 hb2
    · exact C3_card_le_2_of_theta reg hp3 hz3 hw (by omega) hwz3
    · exact C3_card_le_3 reg hp3 ha3
    · exact C3_card_le_3 reg hp3 hb3
    · exact C3_card_le_2_of_theta reg hp4 hc1 hu0_3 hu0_d2 hu0c1
    · exact C3_card_le_2_of_theta reg hp4 hc2 hu1_3 hu1_d2 hu1c2
    · exact C3_card_le_3 reg hp4 hc3
  have hval0 : ∀ i a b, etype i = (0, a, b) → val i = E_uv (yNode a) (yNode b) := by
    intro i a b h; dsimp only [val]; rw [h]; simp
  have hval1 : ∀ i a b, etype i = (1, a, b) → val i = (M.neighborFinset w ∩ C3 M x (yNode b)).card := by
    intro i a b h; dsimp only [val]; rw [h]; simp
  have hval2 : ∀ i a b u, etype i = (2, a, b) → uOpt a = some u → val i = (M.neighborFinset u ∩ C3 M x (yNode b)).card := by
    intro i a b u h hu; dsimp only [val]; rw [h]; simp [hu]
  have hval2n : ∀ i a b, etype i = (2, a, b) → uOpt a = none → val i = 0 := by
    intro i a b h hu; dsimp only [val]; rw [h]; simp [hu]
  have hw_eq : e3_w M x w p4 = val 49 + val 50 + val 51 := by
    rw [hval1 49 17 14 rfl, hval1 50 17 15 rfl, hval1 51 17 16 rfl]; simp only [yNode]
    unfold e3_w B3
    rw [Finset.inter_biUnion, Finset.card_biUnion]
    · rw [hB4]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, hc1c2, hc1c3, hc2c3, or_self, not_false_eq_true, add_assoc]
    · intro y1 hy1 y2 hy2 hne
      exact Disjoint.mono inter_subset_right inter_subset_right
        (C3_pairwiseDisjoint x (mem_biUnion.mpr ⟨p4, hp4, hy1⟩) (mem_biUnion.mpr ⟨p4, hp4, hy2⟩) hne)
  have hs18 : slotSum 18 = val 52 + val 53 + val 54 + val 55 + val 56 + val 57 := by
    rw [hval2 52 18 8 u0 rfl rfl, hval2 53 18 9 u0 rfl rfl, hval2 54 18 10 u0 rfl rfl,
        hval2 55 18 11 u0 rfl rfl, hval2 56 18 12 u0 rfl rfl, hval2 57 18 13 u0 rfl rfl]; simp only [yNode]
    have h := b1_opt_u_L3_sum reg tri no4 no5 no8 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
      (mem_filter.mpr ⟨hu0, a1, ha1, hu0a1⟩)
    simp only [slotSum, uOpt]; rw [h, hB2, hB3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hz2a2, hz2b2, ha2b2, hz3a3, hz3b3, ha3b3, or_self, not_false_eq_true]; omega
  have hs19 : slotSum 19 = val 58 + val 59 + val 60 + val 61 + val 62 + val 63 := by
    rw [hval2 58 19 5 u1 rfl rfl, hval2 59 19 6 u1 rfl rfl, hval2 60 19 7 u1 rfl rfl,
        hval2 61 19 11 u1 rfl rfl, hval2 62 19 12 u1 rfl rfl, hval2 63 19 13 u1 rfl rfl]; simp only [yNode]
    have hL1' : L1 M x = {p2, p1, p3, p4} := by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    have h := b1_opt_u_L3_sum reg tri no4 no5 no8 hw hdw hp2 hp1 hp3 hp4 h12.symm h23 h24 h13 h14 h34 hL1' hz2 hz1 hz3 hwz2 hwz1 hwz3
      (mem_filter.mpr ⟨hu1, a2, ha2, hu1a2⟩)
    simp only [slotSum, uOpt]; rw [h, hB1, hB3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hz1a1, hz1b1, ha1b1, hz3a3, hz3b3, ha3b3, or_self, not_false_eq_true]; omega
  have hs20 : slotSum 20 = val 64 + val 65 + val 66 + val 67 + val 68 + val 69 := by
    cases hu2_eq : u2 with
    | none =>
      rw [hval2n 64 20 8 rfl hu2_eq, hval2n 65 20 9 rfl hu2_eq, hval2n 66 20 10 rfl hu2_eq,
          hval2n 67 20 11 rfl hu2_eq, hval2n 68 20 12 rfl hu2_eq, hval2n 69 20 13 rfl hu2_eq]
      simp [slotSum, uOpt, hu2_eq]
    | some u =>
      rw [hval2 64 20 8 u rfl hu2_eq, hval2 65 20 9 u rfl hu2_eq, hval2 66 20 10 u rfl hu2_eq,
          hval2 67 20 11 u rfl hu2_eq, hval2 68 20 12 u rfl hu2_eq, hval2 69 20 13 u rfl hu2_eq]; simp only [yNode]
      have ⟨huE, hua, huc⟩ := hu2 u hu2_eq
      have h := b1_opt_u_L3_sum reg tri no4 no5 no8 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
        (mem_filter.mpr ⟨huE, a1, ha1, hua⟩)
      simp only [slotSum, uOpt, hu2_eq]; rw [h, hB2, hB3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hz2a2, hz2b2, ha2b2, hz3a3, hz3b3, ha3b3, or_self, not_false_eq_true]; omega
  have hs21 : slotSum 21 = val 70 + val 71 + val 72 + val 73 + val 74 + val 75 := by
    cases hu3_eq : u3 with
    | none =>
      rw [hval2n 70 21 8 rfl hu3_eq, hval2n 71 21 9 rfl hu3_eq, hval2n 72 21 10 rfl hu3_eq,
          hval2n 73 21 11 rfl hu3_eq, hval2n 74 21 12 rfl hu3_eq, hval2n 75 21 13 rfl hu3_eq]
      simp [slotSum, uOpt, hu3_eq]
    | some u =>
      rw [hval2 70 21 8 u rfl hu3_eq, hval2 71 21 9 u rfl hu3_eq, hval2 72 21 10 u rfl hu3_eq,
          hval2 73 21 11 u rfl hu3_eq, hval2 74 21 12 u rfl hu3_eq, hval2 75 21 13 u rfl hu3_eq]; simp only [yNode]
      have ⟨huE, hub, huc⟩ := hu3 u hu3_eq
      have h := b1_opt_u_L3_sum reg tri no4 no5 no8 hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
        (mem_filter.mpr ⟨huE, b1, hb1, hub⟩)
      simp only [slotSum, uOpt, hu3_eq]; rw [h, hB2, hB3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hz2a2, hz2b2, ha2b2, hz3a3, hz3b3, ha3b3, or_self, not_false_eq_true]; omega
  have hs22 : slotSum 22 = val 76 + val 77 + val 78 + val 79 + val 80 + val 81 := by
    cases hu4_eq : u4 with
    | none =>
      rw [hval2n 76 22 5 rfl hu4_eq, hval2n 77 22 6 rfl hu4_eq, hval2n 78 22 7 rfl hu4_eq,
          hval2n 79 22 11 rfl hu4_eq, hval2n 80 22 12 rfl hu4_eq, hval2n 81 22 13 rfl hu4_eq]
      simp [slotSum, uOpt, hu4_eq]
    | some u =>
      rw [hval2 76 22 5 u rfl hu4_eq, hval2 77 22 6 u rfl hu4_eq, hval2 78 22 7 u rfl hu4_eq,
          hval2 79 22 11 u rfl hu4_eq, hval2 80 22 12 u rfl hu4_eq, hval2 81 22 13 u rfl hu4_eq]; simp only [yNode]
      have ⟨huE, hub, huc⟩ := hu4 u hu4_eq
      have hL1' : L1 M x = {p2, p1, p3, p4} := by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      have h := b1_opt_u_L3_sum reg tri no4 no5 no8 hw hdw hp2 hp1 hp3 hp4 h12.symm h23 h24 h13 h14 h34 hL1' hz2 hz1 hz3 hwz2 hwz1 hwz3
        (mem_filter.mpr ⟨huE, b2, hb2, hub⟩)
      simp only [slotSum, uOpt, hu4_eq]; rw [h, hB1, hB3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hz1a1, hz1b1, ha1b1, hz3a3, hz3b3, ha3b3, or_self, not_false_eq_true]; omega
  have hs23 : slotSum 23 = val 82 + val 83 + val 84 + val 85 + val 86 + val 87 := by
    cases hu5_eq : u5 with
    | none =>
      rw [hval2n 82 23 5 rfl hu5_eq, hval2n 83 23 6 rfl hu5_eq, hval2n 84 23 7 rfl hu5_eq,
          hval2n 85 23 8 rfl hu5_eq, hval2n 86 23 9 rfl hu5_eq, hval2n 87 23 10 rfl hu5_eq]
      simp [slotSum, uOpt, hu5_eq]
    | some u =>
      rw [hval2 82 23 5 u rfl hu5_eq, hval2 83 23 6 u rfl hu5_eq, hval2 84 23 7 u rfl hu5_eq,
          hval2 85 23 8 u rfl hu5_eq, hval2 86 23 9 u rfl hu5_eq, hval2 87 23 10 u rfl hu5_eq]; simp only [yNode]
      have ⟨huE, hua, huc⟩ := hu5 u hu5_eq
      have hL1' : L1 M x = {p3, p1, p2, p4} := by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      have h := b1_opt_u_L3_sum reg tri no4 no5 no8 hw hdw hp3 hp1 hp2 hp4 h13.symm h23.symm h34 h12 h14 h24 hL1' hz3 hz1 hz2 hwz3 hwz1 hwz2
        (mem_filter.mpr ⟨huE, a3, ha3, hua⟩)
      simp only [slotSum, uOpt, hu5_eq]; rw [h, hB1, hB2]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hz1a1, hz1b1, ha1b1, hz2a2, hz2b2, ha2b2, or_self, not_false_eq_true]; omega
  have hslot_le_2 : ∀ k, 18 ≤ k → k ≤ 23 → slotSum k ≤ 2 := by
    intro k hk1 hk2
    have hE : ∀ u, uOpt k = some u → u ∈ E_coll M x w := by
      intro u hu
      interval_cases k
      · simp [uOpt] at hu; rw [← hu]; exact hu0
      · simp [uOpt] at hu; rw [← hu]; exact hu1
      · exact (hu2 u hu).1
      · exact (hu3 u hu).1
      · exact (hu4 u hu).1
      · exact (hu5 u hu).1
    cases hu : uOpt k with
    | none => simp [slotSum, hu]
    | some u =>
      simp only [slotSum, hu]
      have huE := hE u hu
      exact b1_u_deg_L3_le_2 reg (hstruct.1 u huE).1
  have hsum_le : E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
      E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
      e3_w M x w p4 + e3_extra M x w ≤ ∑ i ∈ Finset.range 88, val i := by
    have hzero_zz : ∀ {p q z y : V}, p ∈ L1 M x → q ∈ L1 M x → p ≠ q →
        z ∈ B2 M x p → y ∈ B2 M x q → M.Adj w z → M.Adj w y → E_uv z y = 0 := by
      intro p q z y hp hq hpq hz hy hwz hwy
      have hzy : z ≠ y := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp hq hpq) hz (h ▸ hy)
      refine Finset.sum_eq_zero fun r hr => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs => ?_)
      exact no_z_z_L3_adj tri no4 no5 hw (mem_biUnion.mpr ⟨p, hp, hz⟩) (mem_biUnion.mpr ⟨q, hq, hy⟩) hzy hwz hwy hr
        (mem_inter.mp hs).2 (by omega) ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1)
    have hEuv_z1z2 : E_uv z1 z2 = 0 := hzero_zz hp1 hp2 h12 hz1 hz2 hwz1 hwz2
    have hEuv_z1z3 : E_uv z1 z3 = 0 := hzero_zz hp1 hp3 h13 hz1 hz3 hwz1 hwz3
    have hEuv_z2z3 : E_uv z2 z3 = 0 := hzero_zz hp2 hp3 h23 hz2 hz3 hwz2 hwz3
    have ha1c1_ne : a1 ≠ c1 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp4 h14) ha1 (h ▸ hc1)
    have ha2c2_ne : a2 ≠ c2 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp4 h24) ha2 (h ▸ hc2)
    have hEuv_a1c1 : E_uv a1 c1 = 0 :=
      Finset.sum_eq_zero fun r hr => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs =>
        b1_no_c5_of_coll tri no5 (mem_erase.mp (mem_filter.mp hu0).1).2
          (mem_biUnion.mpr ⟨p1, hp1, ha1⟩) (mem_biUnion.mpr ⟨p4, hp4, hc1⟩) ha1c1_ne hu0a1 hu0c1
          hr (mem_inter.mp hs).2 (by have := (hstruct.1 u0 hu0).1; omega) ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1))
    have hEuv_a2c2 : E_uv a2 c2 = 0 :=
      Finset.sum_eq_zero fun r hr => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun s hs =>
        b1_no_c5_of_coll tri no5 (mem_erase.mp (mem_filter.mp hu1).1).2
          (mem_biUnion.mpr ⟨p2, hp2, ha2⟩) (mem_biUnion.mpr ⟨p4, hp4, hc2⟩) ha2c2_ne hu1a2 hu1c2
          hr (mem_inter.mp hs).2 (by have := (hstruct.1 u1 hu1).1; omega) ((M.mem_neighborFinset _ _).mp (mem_inter.mp hs).1))
    have hextra_le : e3_extra M x w ≤
        slotSum 18 + slotSum 19 + slotSum 20 + slotSum 21 + slotSum 22 + slotSum 23 := by
      unfold e3_extra
      let S : Finset V := {u0, u1} ∪ u2.toFinset ∪ u3.toFinset ∪ u4.toFinset ∪ u5.toFinset
      have hsub : E_coll M x w ⊆ S := by
        intro u hu
        rcases hEcov u hu with h | h | h | h | h | h <;> simp [S, h]
      calc ∑ u ∈ E_coll M x w, (M.neighborFinset u ∩ L3 M x).card
          ≤ ∑ u ∈ S, (M.neighborFinset u ∩ L3 M x).card := Finset.sum_le_sum_of_subset hsub
        _ ≤ ∑ u ∈ ({u0} : Finset V), (M.neighborFinset u ∩ L3 M x).card +
            ∑ u ∈ ({u1} : Finset V), (M.neighborFinset u ∩ L3 M x).card +
            ∑ u ∈ u2.toFinset, (M.neighborFinset u ∩ L3 M x).card +
            ∑ u ∈ u3.toFinset, (M.neighborFinset u ∩ L3 M x).card +
            ∑ u ∈ u4.toFinset, (M.neighborFinset u ∩ L3 M x).card +
            ∑ u ∈ u5.toFinset, (M.neighborFinset u ∩ L3 M x).card := by
              have hsu : ∀ A B : Finset V, ∑ u ∈ A ∪ B, (M.neighborFinset u ∩ L3 M x).card ≤
                  ∑ u ∈ A, (M.neighborFinset u ∩ L3 M x).card + ∑ u ∈ B, (M.neighborFinset u ∩ L3 M x).card :=
                fun A B => by have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun u => (M.neighborFinset u ∩ L3 M x).card); omega
              have h1 := hsu ({u0, u1} ∪ u2.toFinset ∪ u3.toFinset ∪ u4.toFinset) u5.toFinset
              have h2 := hsu ({u0, u1} ∪ u2.toFinset ∪ u3.toFinset) u4.toFinset
              have h3 := hsu ({u0, u1} ∪ u2.toFinset) u3.toFinset
              have h4 := hsu ({u0, u1} : Finset V) u2.toFinset
              have h5 := hsu ({u0} : Finset V) ({u1} : Finset V)
              have hu01 : ({u0, u1} : Finset V) = ({u0} : Finset V) ∪ ({u1} : Finset V) := by ext; simp
              rw [hu01] at h1 h2 h3 h4; dsimp only [S]; rw [hu01]; omega
        _ = slotSum 18 + slotSum 19 + slotSum 20 + slotSum 21 + slotSum 22 + slotSum 23 := by
              cases u2 <;> cases u3 <;> cases u4 <;> cases u5 <;> simp [slotSum, uOpt]
    have hrange49 : ∑ i ∈ Finset.range 49, val i =
        E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
        E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 := by
      dsimp only [E_uv] at hEuv_z1z2 hEuv_z1z3 hEuv_z2z3 hEuv_a1c1 hEuv_a2c2
      rw [b1_E_br_eq_sum_uv no4 hp1 hp2, b1_E_br_eq_sum_uv no4 hp1 hp3, b1_E_br_eq_sum_uv no4 hp1 hp4,
          b1_E_br_eq_sum_uv no4 hp2 hp3, b1_E_br_eq_sum_uv no4 hp2 hp4, b1_E_br_eq_sum_uv no4 hp3 hp4,
          hB1, hB2, hB3, hB4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hz1a1, hz1b1, ha1b1, hz2a2, hz2b2, ha2b2, hz3a3, hz3b3, ha3b3, hc1c2, hc1c3, hc2c3,
        or_self, not_false_eq_true, hEuv_z1z2, hEuv_z1z3, hEuv_z2z3, hEuv_a1c1, hEuv_a2c2]
      have hval_eq : ∀ k < 49, val k = E_uv (yNode (etype k).2.1) (yNode (etype k).2.2) := by
        intro k hk
        have h0 : (etype k).1 = 0 := by
          have hok : (List.range 49).all (fun i => (etype i).1 == 0) = true := by decide
          exact beq_iff_eq.mp (List.all_eq_true.mp hok k (List.mem_range.mpr hk))
        dsimp only [val]; simp [h0]
      rw [Finset.sum_congr rfl (fun k hk => hval_eq k (Finset.mem_range.mp hk))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]
      simp only [etype, yNode, E_uv]; omega
    have hrange88 : ∑ i ∈ Finset.range 88, val i =
        (E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
         E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4) +
        e3_w M x w p4 +
        (slotSum 18 + slotSum 19 + slotSum 20 + slotSum 21 + slotSum 22 + slotSum 23) := by
      have hsplit : ∑ i ∈ Finset.range 88, val i = (∑ i ∈ Finset.range 49, val i) +
          (val 49 + val 50 + val 51) +
          ((val 52 + val 53 + val 54 + val 55 + val 56 + val 57) +
           (val 58 + val 59 + val 60 + val 61 + val 62 + val 63) +
           (val 64 + val 65 + val 66 + val 67 + val 68 + val 69) +
           (val 70 + val 71 + val 72 + val 73 + val 74 + val 75) +
           (val 76 + val 77 + val 78 + val 79 + val 80 + val 81) +
           (val 82 + val 83 + val 84 + val 85 + val 86 + val 87)) := by
        have h1 : ∑ i ∈ Finset.range 88, val i = (∑ i ∈ Finset.range 49, val i) + ∑ i ∈ Finset.range 39, val (49 + i) := by
          simpa [Nat.add_comm] using Finset.sum_range_add val 49 39
        rw [h1]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.add_zero, Nat.reduceAdd]; omega
      rw [hsplit, hrange49, ← hw_eq, ← hs18, ← hs19, ← hs20, ← hs21, ← hs22, ← hs23]
    omega
  have ht_props : ∀ k < 88,
      ((etype k).1 = 0 → 5 ≤ (etype k).2.1 ∧ (etype k).2.1 ≤ 16 ∧ 5 ≤ (etype k).2.2 ∧ (etype k).2.2 ≤ 16 ∧ (etype k).2.1 < (etype k).2.2) ∧
      ((etype k).1 = 1 → (etype k).2.1 = 17 ∧ 14 ≤ (etype k).2.2 ∧ (etype k).2.2 ≤ 16) ∧
      ((etype k).1 = 2 → 18 ≤ (etype k).2.1 ∧ (etype k).2.1 ≤ 23 ∧ 5 ≤ (etype k).2.2 ∧ (etype k).2.2 ≤ 13) ∧
      (etype k).1 ≤ 2 := by
    exact fun k hk => b1_etype_props ⟨k, hk⟩
  suffices h88 : ∑ i ∈ Finset.range 88, val i ≤ 6 by omega
  apply b1_rpn_eval val
  · -- Subgoal A: Conflict soundness
    have hbase_adj : ∀ a b : Nat, a < 20 → b < 20 →
        (((match a with
          | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
          | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
          | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
          | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0) / 2 ^ b) % 2 == 1) = true →
        M.Adj (baseV a) (baseV b) := by
      have hp1z1 : M.Adj p1 z1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz1).2
      have hp1a1 : M.Adj p1 a1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha1).2
      have hp1b1 : M.Adj p1 b1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hb1).2
      have hp2z2 : M.Adj p2 z2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz2).2
      have hp2a2 : M.Adj p2 a2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha2).2
      have hp2b2 : M.Adj p2 b2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hb2).2
      have hp3z3 : M.Adj p3 z3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz3).2
      have hp3a3 : M.Adj p3 a3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp ha3).2
      have hp3b3 : M.Adj p3 b3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hb3).2
      have hp4c1 : M.Adj p4 c1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc1).2
      have hp4c2 : M.Adj p4 c2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc2).2
      have hp4c3 : M.Adj p4 c3 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hc3).2
      intro a b ha hb hbit
      have hmem := b1_base_adj_mem ⟨a, ha⟩ ⟨b, hb⟩ hbit
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mem_L1.mp hp1
      · exact mem_L1.mp hp2
      · exact mem_L1.mp hp3
      · exact mem_L1.mp hp4
      · exact (mem_L1.mp hp1).symm
      · exact hp1z1
      · exact hp1a1
      · exact hp1b1
      · exact (mem_L1.mp hp2).symm
      · exact hp2z2
      · exact hp2a2
      · exact hp2b2
      · exact (mem_L1.mp hp3).symm
      · exact hp3z3
      · exact hp3a3
      · exact hp3b3
      · exact (mem_L1.mp hp4).symm
      · exact hp4c1
      · exact hp4c2
      · exact hp4c3
      · exact hp1z1.symm
      · exact hwz1.symm
      · exact hp1a1.symm
      · exact hu0a1.symm
      · exact hp1b1.symm
      · exact hp2z2.symm
      · exact hwz2.symm
      · exact hp2a2.symm
      · exact hu1a2.symm
      · exact hp2b2.symm
      · exact hp3z3.symm
      · exact hwz3.symm
      · exact hp3a3.symm
      · exact hp3b3.symm
      · exact hp4c1.symm
      · exact hu0c1.symm
      · exact hp4c2.symm
      · exact hu1c2.symm
      · exact hp4c3.symm
      · exact hwz1
      · exact hwz2
      · exact hwz3
      · exact hu0a1
      · exact hu0c1
      · exact hu1a2
      · exact hu1c2
    let activeBase (k : Nat) : Prop := k < 20 ∨ (uOpt k).isSome = true
    have hbase_Ecoll : ∀ k, 18 ≤ k → k < 24 → activeBase k → baseV k ∈ E_coll M x w := by
      intro k hk1 hk2 hact
      interval_cases k
      · exact hu0
      · exact hu1
      · rcases hact with h | h; · omega
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        simp only [baseV, uOpt] at hu ⊢; rw [hu]; exact (hu2 u hu).1
      · rcases hact with h | h; · omega
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        simp only [baseV, uOpt] at hu ⊢; rw [hu]; exact (hu3 u hu).1
      · rcases hact with h | h; · omega
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        simp only [baseV, uOpt] at hu ⊢; rw [hu]; exact (hu4 u hu).1
      · rcases hact with h | h; · omega
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        simp only [baseV, uOpt] at hu ⊢; rw [hu]; exact (hu5 u hu).1
    have hbase_u_pair : ∀ k, 18 ≤ k → k < 24 → activeBase k →
        let pa := match k with | 18 => (6,14) | 19 => (9,15) | 20 => (6,16) | 21 => (7,14) | 22 => (10,15) | _ => (12,16)
        M.Adj (baseV k) (yNode pa.1) ∧ M.Adj (baseV k) (yNode pa.2) := by
      intro k hk1 hk2 hact
      interval_cases k
      · exact ⟨hu0a1, hu0c1⟩
      · exact ⟨hu1a2, hu1c2⟩
      · rcases hact with h | h; · omega
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        simp only [baseV, uOpt] at hu ⊢; rw [hu]; exact ⟨(hu2 u hu).2.1, (hu2 u hu).2.2⟩
      · rcases hact with h | h; · omega
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        simp only [baseV, uOpt] at hu ⊢; rw [hu]; exact ⟨(hu3 u hu).2.1, (hu3 u hu).2.2⟩
      · rcases hact with h | h; · omega
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        simp only [baseV, uOpt] at hu ⊢; rw [hu]; exact ⟨(hu4 u hu).2.1, (hu4 u hu).2.2⟩
      · rcases hact with h | h; · omega
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
        simp only [baseV, uOpt] at hu ⊢; rw [hu]; exact ⟨(hu5 u hu).2.1, (hu5 u hu).2.2⟩
    have hbase_layer : ∀ k, k < 24 → activeBase k →
        (k = 0 ∧ baseV k = x) ∨
        (1 ≤ k ∧ k ≤ 4 ∧ baseV k ∈ L1 M x) ∨
        (5 ≤ k ∧ k ≤ 16 ∧ baseV k ∈ L2 M x) ∨
        (k = 17 ∧ baseV k ∈ L3 M x ∧ d2 M x (baseV k) = 3) ∨
        (18 ≤ k ∧ k ≤ 23 ∧ baseV k ∈ L3 M x ∧ d2 M x (baseV k) = 2) := by
      intro k hk hact
      by_cases h0 : k = 0
      · exact Or.inl ⟨h0, by subst h0; rfl⟩
      · by_cases h14 : k ≤ 4
        · exact Or.inr (Or.inl ⟨by omega, h14, by rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;> first | exact hp1 | exact hp2 | exact hp3 | exact hp4⟩)
        · by_cases h516 : k ≤ 16
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, h516, by
              have : baseV k = yNode k := by interval_cases k <;> rfl
              rw [this]; exact hyNode_L2 k (by omega) h516⟩))
          · by_cases h17 : k = 17
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h17, by subst h17; exact hw, by subst h17; exact hdw⟩)))
            · have hE := hbase_Ecoll k (by omega) hk hact
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega,
                (mem_erase.mp (mem_filter.mp hE).1).2, (hstruct.1 _ hE).1⟩)))
    have hbase_ne_d1 : ∀ k, k < 24 → activeBase k → ∀ r ∈ L3 M x, d2 M x r = 1 → baseV k ≠ r := by
      intro k hk hact r hr3 hdr heq
      rcases hbase_layer k hk hact with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩
      · exact x_not_mem_L3 tri (heq ▸ h ▸ hr3)
      · exact (mem_L3_iff.mp hr3).2.1 (heq ▸ h)
      · exact (mem_L3_iff.mp hr3).2.2 (heq ▸ h)
      · rw [heq] at h; omega
      · rw [heq] at h; omega
    have hbase_inj : ∀ a b, a < 24 → b < 24 → activeBase a → activeBase b → a ≠ b → baseV a ≠ baseV b := by
      intro a b ha hb haa hab hne heq
      have hdisj_x_L1 : ∀ v, v = x → v ∈ L1 M x → False := fun v h1 h2 => x_not_mem_L1 (h1 ▸ h2)
      have hdisj_x_L2 : ∀ v, v = x → v ∈ L2 M x → False := fun v h1 h2 => x_not_mem_L2 (h1 ▸ h2)
      have hdisj_x_L3 : ∀ v, v = x → v ∈ L3 M x → False := fun v h1 h2 => x_not_mem_L3 tri (h1 ▸ h2)
      have hdisj_L1_L2 : ∀ v, v ∈ L1 M x → v ∈ L2 M x → False := fun v h1 h2 =>
        Finset.disjoint_left.mp (L1_disjoint_L2 tri x) h1 h2
      have hdisj_L1_L3 : ∀ v, v ∈ L1 M x → v ∈ L3 M x → False := fun v h1 h2 => (mem_L3_iff.mp h2).2.1 h1
      have hdisj_L2_L3 : ∀ v, v ∈ L2 M x → v ∈ L3 M x → False := fun v h1 h2 => (mem_L3_iff.mp h2).2.2 h1
      rcases hbase_layer a ha haa with ⟨ha0, hv0⟩ | ⟨ha1, ha4, hv1⟩ | ⟨ha5, ha16, hv2⟩ | ⟨ha17, hv3, hd3⟩ | ⟨ha18, ha23, hv4, hd4⟩ <;>
      rcases hbase_layer b hb hab with ⟨hb0, hw0⟩ | ⟨hb1, hb4, hw1⟩ | ⟨hb5, hb16, hw2⟩ | ⟨hb17, hw3, hd3'⟩ | ⟨hb18, hb23, hw4, hd4'⟩
      · exact hne (ha0.trans hb0.symm)
      · exact hdisj_x_L1 _ hv0 (heq ▸ hw1)
      · exact hdisj_x_L2 _ hv0 (heq ▸ hw2)
      · exact hdisj_x_L3 _ hv0 (heq ▸ hw3)
      · exact hdisj_x_L3 _ hv0 (heq ▸ hw4)
      · exact hdisj_x_L1 _ hw0 (heq.symm ▸ hv1)
      · exact hpNode_inj a b ha1 ha4 hb1 hb4 hne (by
          have ha' : baseV a = pNode a := by interval_cases a <;> rfl
          have hb' : baseV b = pNode b := by interval_cases b <;> rfl
          rw [← ha', ← hb']; exact heq)
      · exact hdisj_L1_L2 _ hv1 (heq ▸ hw2)
      · exact hdisj_L1_L3 _ hv1 (heq ▸ hw3)
      · exact hdisj_L1_L3 _ hv1 (heq ▸ hw4)
      · exact hdisj_x_L2 _ hw0 (heq.symm ▸ hv2)
      · exact hdisj_L1_L2 _ hw1 (heq.symm ▸ hv2)
      · exact hyNode_inj a b ha5 ha16 hb5 hb16 hne (by
          have ha' : baseV a = yNode a := by interval_cases a <;> rfl
          have hb' : baseV b = yNode b := by interval_cases b <;> rfl
          rw [← ha', ← hb']; exact heq)
      · exact hdisj_L2_L3 _ hv2 (heq ▸ hw3)
      · exact hdisj_L2_L3 _ hv2 (heq ▸ hw4)
      · exact hdisj_x_L3 _ hw0 (heq.symm ▸ hv3)
      · exact hdisj_L1_L3 _ hw1 (heq.symm ▸ hv3)
      · exact hdisj_L2_L3 _ hw2 (heq.symm ▸ hv3)
      · exact hne (ha17.trans hb17.symm)
      · rw [heq] at hd3; omega
      · exact hdisj_x_L3 _ hw0 (heq.symm ▸ hv4)
      · exact hdisj_L1_L3 _ hw1 (heq.symm ▸ hv4)
      · exact hdisj_L2_L3 _ hw2 (heq.symm ▸ hv4)
      · rw [heq] at hd4; omega
      · have hpa := hbase_u_pair a ha18 ha haa
        have hpb := hbase_u_pair b hb18 hb hab
        rw [← heq] at hpb
        have h3 : ∀ k1 k2 k3, 5 ≤ k1 → k1 ≤ 16 → 5 ≤ k2 → k2 ≤ 16 → 5 ≤ k3 → k3 ≤ 16 →
            k1 ≠ k2 → k1 ≠ k3 → k2 ≠ k3 →
            M.Adj (baseV a) (yNode k1) → M.Adj (baseV a) (yNode k2) → M.Adj (baseV a) (yNode k3) → False := by
          intro k1 k2 k3 l1 u1' l2 u2' l3 u3' n12 n13 n23 e1 e2 e3
          have hsub : ({yNode k1, yNode k2, yNode k3} : Finset V) ⊆ M.neighborFinset (baseV a) ∩ L2 M x := by
            intro y hy; simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr e1, hyNode_L2 k1 l1 u1'⟩
            · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr e2, hyNode_L2 k2 l2 u2'⟩
            · exact mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr e3, hyNode_L2 k3 l3 u3'⟩
          have hc : ({yNode k1, yNode k2, yNode k3} : Finset V).card = 3 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp [hyNode_inj k2 k3 l2 u2' l3 u3' n23]
            · simp [hyNode_inj k1 k2 l1 u1' l2 u2' n12, hyNode_inj k1 k3 l1 u1' l3 u3' n13]
          have hle := card_le_card hsub; dsimp [d2] at hd4; omega
        let pa (k : Nat) : Nat × Nat := match k with | 18 => (6,14) | 19 => (9,15) | 20 => (6,16) | 21 => (7,14) | 22 => (10,15) | _ => (12,16)
        have hpa_props : ∀ k, 18 ≤ k → k < 24 → 5 ≤ (pa k).1 ∧ (pa k).1 ≤ 13 ∧ 14 ≤ (pa k).2 ∧ (pa k).2 ≤ 16 := by
          intro k h1 h2; interval_cases k <;> simp only [pa] <;> omega
        have hpa_inj : ∀ i j, 18 ≤ i → i < 24 → 18 ≤ j → j < 24 → i ≠ j → (pa i).1 ≠ (pa j).1 ∨ (pa i).2 ≠ (pa j).2 := by
          intro i j hi1 hi2 hj1 hj2 hij
          by_contra h; push_neg at h
          have hfin : ∀ x : Fin 6, ∀ y : Fin 6, pa (18 + x.val) = pa (18 + y.val) → x = y := by decide
          have hxy := hfin ⟨i - 18, by omega⟩ ⟨j - 18, by omega⟩ (by
            have hi' : 18 + (i - 18) = i := by omega
            have hj' : 18 + (j - 18) = j := by omega
            rw [hi', hj']; exact Prod.ext h.1 h.2)
          have hv : i - 18 = j - 18 := congrArg Fin.val hxy; omega
        have ⟨a1l, a1u, a2l, a2u⟩ := hpa_props a ha18 ha
        have ⟨b1l, b1u, b2l, b2u⟩ := hpa_props b hb18 hb
        rcases hpa_inj a b ha18 ha hb18 hb hne with hne1 | hne2
        · exact h3 (pa a).1 (pa a).2 (pa b).1 a1l (by omega) (by omega) a2u b1l (by omega)
            (by omega) hne1 (by omega) hpa.1 hpa.2 hpb.1
        · exact h3 (pa a).1 (pa a).2 (pa b).2 a1l (by omega) (by omega) a2u (by omega) b2u
            (by omega) (by omega) hne2 hpa.1 hpa.2 hpb.2
    have htype_inj : ∀ i j, i < 88 → j < 88 → i ≠ j → etype i ≠ etype j := by
      intro i j hi hj hne heq
      exact hne (congrArg Fin.val (b1_etype_inj ⟨i, hi⟩ ⟨j, hj⟩ heq))
    have hwit : ∀ k < 88, 0 < val k →
        ∃ r1 r2 : V,
          r1 ∈ C3 M x (yNode (if (etype k).1 == 0 then (etype k).2.1 else (etype k).2.2)) ∧
          ((etype k).1 = 0 → r2 ∈ C3 M x (yNode (etype k).2.2) ∧ M.Adj r1 r2) ∧
          ((etype k).1 = 1 → M.Adj w r1) ∧
          ((etype k).1 = 2 → (uOpt (etype k).2.1).isSome = true ∧ M.Adj (baseV (etype k).2.1) r1) := by
      intro k hk hpos
      have ⟨_, _, hp2', _⟩ := ht_props k hk
      dsimp [val] at hpos
      by_cases h0 : (etype k).1 = 0
      · simp only [h0, beq_self_eq_true, ↓reduceIte] at hpos
        obtain ⟨r1, hr1, hcard⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : E_uv (yNode (etype k).2.1) (yNode (etype k).2.2) ≠ 0)
        obtain ⟨r2, hr2⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard)
        refine ⟨r1, r2, by simp [h0, hr1], fun _ => ⟨(mem_inter.mp hr2).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hr2).1⟩,
          fun h => by omega, fun h => by omega⟩
      · by_cases h1 : (etype k).1 = 1
        · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hpos
          obtain ⟨r1, hr1⟩ := Finset.card_pos.mp hpos
          refine ⟨r1, r1, by simp [h1, (mem_inter.mp hr1).2], fun h => by omega,
            fun _ => (M.mem_neighborFinset _ _).mp (mem_inter.mp hr1).1, fun h => by omega⟩
        · have h2 : (etype k).1 = 2 := by have := (ht_props k hk).2.2.2; omega
          simp only [h2, OfNat.ofNat_ne_zero, beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte] at hpos
          cases hu_eq : uOpt (etype k).2.1 with
          | none => rw [hu_eq] at hpos; simp only at hpos; omega
          | some u =>
            rw [hu_eq] at hpos
            obtain ⟨r1, hr1⟩ := Finset.card_pos.mp hpos
            have hbv : baseV (etype k).2.1 = u := by
              have ⟨h18, h23, _⟩ := hp2' h2
              revert hu_eq
              interval_cases (etype k).2.1 <;> intro hu_eq <;> simp only [uOpt, baseV] at hu_eq ⊢ <;>
                first | exact Option.some.inj hu_eq | (rw [hu_eq]; rfl)
            refine ⟨r1, r1, by simp [h2, (mem_inter.mp hr1).2], fun h => by omega, fun h => by omega,
              fun _ => ⟨by simp [hu_eq], hbv ▸ (M.mem_neighborFinset _ _).mp (mem_inter.mp hr1).1⟩⟩
    have hyNode_baseV : ∀ k, 5 ≤ k → k ≤ 16 → baseV k = yNode k := by
      intro k h1 h2; interval_cases k <;> rfl
    have hopt_ok : ∀ (t : Nat × Nat × Nat) (hact : t.1 = 2 → (uOpt t.2.1).isSome = true) (a b : Nat),
        (if t.1 == 2 then
          if t.2.1 == 20 then ((a == 20 && b == 6) || (a == 6 && b == 20)) || ((a == 20 && b == 16) || (a == 16 && b == 20))
          else if t.2.1 == 21 then ((a == 21 && b == 7) || (a == 7 && b == 21)) || ((a == 21 && b == 14) || (a == 14 && b == 21))
          else if t.2.1 == 22 then ((a == 22 && b == 10) || (a == 10 && b == 22)) || ((a == 22 && b == 15) || (a == 15 && b == 22))
          else if t.2.1 == 23 then ((a == 23 && b == 12) || (a == 12 && b == 23)) || ((a == 23 && b == 16) || (a == 16 && b == 23))
          else false else false) = true →
        a < 24 ∧ b < 24 ∧ activeBase a ∧ activeBase b ∧ M.Adj (baseV a) (baseV b) := by
      intro t hact a b ho
      by_cases ht2' : t.1 = 2
      · have his := hact ht2'
        simp only [ht2', beq_self_eq_true, ↓reduceIte] at ho
        by_cases h20 : t.2.1 = 20
        · simp only [h20, beq_self_eq_true, ↓reduceIte] at ho
          have hp := hbase_u_pair 20 (by omega) (by omega) (Or.inr (h20 ▸ his))
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
          rcases ho with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨by omega, by omega, Or.inr (h20 ▸ his), Or.inl (by omega), hp.1⟩
          · exact ⟨by omega, by omega, Or.inl (by omega), Or.inr (h20 ▸ his), hp.1.symm⟩
          · exact ⟨by omega, by omega, Or.inr (h20 ▸ his), Or.inl (by omega), hp.2⟩
          · exact ⟨by omega, by omega, Or.inl (by omega), Or.inr (h20 ▸ his), hp.2.symm⟩
        · simp only [h20, beq_iff_eq, ↓reduceIte] at ho
          by_cases h21 : t.2.1 = 21
          · simp only [h21, ↓reduceIte] at ho
            have hp := hbase_u_pair 21 (by omega) (by omega) (Or.inr (h21 ▸ his))
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
            rcases ho with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨by omega, by omega, Or.inr (h21 ▸ his), Or.inl (by omega), hp.1⟩
            · exact ⟨by omega, by omega, Or.inl (by omega), Or.inr (h21 ▸ his), hp.1.symm⟩
            · exact ⟨by omega, by omega, Or.inr (h21 ▸ his), Or.inl (by omega), hp.2⟩
            · exact ⟨by omega, by omega, Or.inl (by omega), Or.inr (h21 ▸ his), hp.2.symm⟩
          · simp only [h21, ↓reduceIte] at ho
            by_cases h22 : t.2.1 = 22
            · simp only [h22, ↓reduceIte] at ho
              have hp := hbase_u_pair 22 (by omega) (by omega) (Or.inr (h22 ▸ his))
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
              rcases ho with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨by omega, by omega, Or.inr (h22 ▸ his), Or.inl (by omega), hp.1⟩
              · exact ⟨by omega, by omega, Or.inl (by omega), Or.inr (h22 ▸ his), hp.1.symm⟩
              · exact ⟨by omega, by omega, Or.inr (h22 ▸ his), Or.inl (by omega), hp.2⟩
              · exact ⟨by omega, by omega, Or.inl (by omega), Or.inr (h22 ▸ his), hp.2.symm⟩
            · simp only [h22, ↓reduceIte] at ho
              by_cases h23 : t.2.1 = 23
              · simp only [h23, ↓reduceIte] at ho
                have hp := hbase_u_pair 23 (by omega) (by omega) (Or.inr (h23 ▸ his))
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
                rcases ho with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨by omega, by omega, Or.inr (h23 ▸ his), Or.inl (by omega), hp.1⟩
                · exact ⟨by omega, by omega, Or.inl (by omega), Or.inr (h23 ▸ his), hp.1.symm⟩
                · exact ⟨by omega, by omega, Or.inr (h23 ▸ his), Or.inl (by omega), hp.2⟩
                · exact ⟨by omega, by omega, Or.inl (by omega), Or.inr (h23 ▸ his), hp.2.symm⟩
              · simp [h23] at ho
      · simp [ht2'] at ho
    let bit (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1
    let baseMask (a : Nat) : Nat := match a with
      | 0 => 0x1e | 1 => 0xe1 | 2 => 0x701 | 3 => 0x3801 | 4 => 0x1c001
      | 5 => 0x20002 | 6 => 0x40002 | 7 => 0x2 | 8 => 0x20004 | 9 => 0x80004
      | 10 => 0x4 | 11 => 0x20008 | 12 => 0x8 | 13 => 0x8 | 14 => 0x40010
      | 15 => 0x80010 | 16 => 0x10 | 17 => 0x920 | 18 => 0x4040 | 19 => 0x8200 | _ => 0
    let ep (a b u v : Nat) : Bool := (a == u && b == v) || (a == v && b == u)
    let optAdj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 2 then
        if t.2.1 == 20 then ep a b 20 6 || ep a b 20 16
        else if t.2.1 == 21 then ep a b 21 7 || ep a b 21 14
        else if t.2.1 == 22 then ep a b 22 10 || ep a b 22 15
        else if t.2.1 == 23 then ep a b 23 12 || ep a b 23 16
        else false
      else false
    let e1Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 24 || ep a b 24 25 || ep a b 25 t.2.2
      else if t.1 == 1 then ep a b 17 24 || ep a b 24 t.2.2
      else ep a b t.2.1 24 || ep a b 24 t.2.2
    let e2Adj (t : Nat × Nat × Nat) (a b : Nat) : Bool :=
      if t.1 == 0 then ep a b t.2.1 26 || ep a b 26 27 || ep a b 27 t.2.2
      else if t.1 == 1 then ep a b 17 26 || ep a b 26 t.2.2
      else ep a b t.2.1 26 || ep a b 26 t.2.2
    let mAdj (t1 t2 : Nat × Nat × Nat) (cy a b : Nat) : Bool :=
      ep a b cy 24 ||
      (if t1.1 == 0 then let o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1; ep a b 24 25 || ep a b 25 o1 else ep a b t1.2.1 24) ||
      (if t2.1 == 0 then let o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1; ep a b 24 26 || ep a b 26 o2 else ep a b t2.2.1 24)
    let checkCyc (adj : Nat → Nat → Bool) (packed : Nat) : Bool :=
      let len := packed / (32 ^ 16)
      if !(len == 4 || len == 5 || len == 8 || len == 16) then false else
      let first := packed % 32
      if first ≥ 28 then false else
      let st := (List.range (len - 1)).foldl
        (fun (acc : Bool × Nat × Nat × Nat) _ =>
          let (ok, p, prev, seen) := acc
          if !ok then acc else
          let u := p % 32
          if u ≥ 28 || bit seen u || !adj prev u then (false, 0, 0, 0)
          else (true, p / 32, u, seen + 2 ^ u))
        (true, packed / 32, first, 2 ^ first)
      st.1 && adj st.2.2.1 first
    let hasL2 (t : Nat × Nat × Nat) (y : Nat) : Bool := if t.1 == 0 then t.2.1 == y || t.2.2 == y else t.2.2 == y
    intro i j hi hj hconf; refine b1_cert_all (fun a b => val a = 0 ∨ val b = 0) (fun _ _ h => h.symm) ?_ i j hi hj hconf
    intro ⟨i0, j0, dp, ms⟩ hcp
    by_contra hboth; push Not at hboth
    have hvi : 0 < val i0 := Nat.pos_of_ne_zero hboth.1
    have hvj : 0 < val j0 := Nat.pos_of_ne_zero hboth.2
    obtain ⟨hi0, hj0, hij0, hdp0_fn, hdp_ne_fn⟩ := b1_checkPair_unpack i0 j0 dp ms hcp
    set t1 := etype i0; set t2 := etype j0
    obtain ⟨r1, r2, hr1, hr2_fn, hw1_fn, hu1_fn⟩ := hwit i0 hi0 hvi
    obtain ⟨r3, r4, hr3, hr4_fn, hw2_fn, hu2_fn⟩ := hwit j0 hj0 hvj
    change r1 ∈ C3 M x (yNode (if t1.1 == 0 then t1.2.1 else t1.2.2)) at hr1
    change r3 ∈ C3 M x (yNode (if t2.1 == 0 then t2.2.1 else t2.2.2)) at hr3
    have ht1p :
        (t1.1 = 0 → 5 ≤ t1.2.1 ∧ t1.2.1 ≤ 16 ∧ 5 ≤ t1.2.2 ∧ t1.2.2 ≤ 16 ∧ t1.2.1 < t1.2.2) ∧
        (t1.1 = 1 → t1.2.1 = 17 ∧ 14 ≤ t1.2.2 ∧ t1.2.2 ≤ 16) ∧
        (t1.1 = 2 → 18 ≤ t1.2.1 ∧ t1.2.1 ≤ 23 ∧ 5 ≤ t1.2.2 ∧ t1.2.2 ≤ 13) ∧ t1.1 ≤ 2 := ht_props i0 hi0
    have ht2p :
        (t2.1 = 0 → 5 ≤ t2.2.1 ∧ t2.2.1 ≤ 16 ∧ 5 ≤ t2.2.2 ∧ t2.2.2 ≤ 16 ∧ t2.2.1 < t2.2.2) ∧
        (t2.1 = 1 → t2.2.1 = 17 ∧ 14 ≤ t2.2.2 ∧ t2.2.2 ≤ 16) ∧
        (t2.1 = 2 → 18 ≤ t2.2.1 ∧ t2.2.1 ≤ 23 ∧ 5 ≤ t2.2.2 ∧ t2.2.2 ≤ 13) ∧ t2.1 ≤ 2 := ht_props j0 hj0
    by_cases hdp0 : dp = 0
    · obtain ⟨ht12, ht22, hslot⟩ := hdp0_fn hdp0
      have his1 := (hu1_fn ht12).1
      have his2 := (hu2_fn ht22).1
      rcases hslot with ⟨ha, hb | hb⟩ | ⟨ha, hb | hb⟩
      · rw [ha] at his1; rw [hb] at his2; exact hno23 ⟨his1, his2⟩
      · rw [ha] at his1; rw [hb] at his2; exact hno25 ⟨his1, his2⟩
      · rw [ha] at his2; rw [hb] at his1; exact hno23 ⟨his2, his1⟩
      · rw [ha] at his2; rw [hb] at his1; exact hno25 ⟨his2, his1⟩
    · obtain ⟨hdp_ok, hchk_fn⟩ := hdp_ne_fn hdp0
      -- Helper for merged cycle contradiction
      have hmerge : ∀ (cy : Nat) (r_sh r_o1 r_o2 : V),
          5 ≤ cy → cy ≤ 16 →
          ((t1.1 = 0 ∧ (t1.2.1 = cy ∨ t1.2.2 = cy)) ∨ (t1.1 ≠ 0 ∧ t1.2.2 = cy)) →
          ((t2.1 = 0 ∧ (t2.2.1 = cy ∨ t2.2.2 = cy)) ∨ (t2.1 ≠ 0 ∧ t2.2.2 = cy)) →
          r_sh ∈ C3 M x (yNode cy) →
          (t1.1 = 0 → r_o1 ∈ C3 M x (yNode (if t1.2.1 == cy then t1.2.2 else t1.2.1)) ∧ M.Adj r_sh r_o1) →
          (t1.1 = 1 → M.Adj w r_sh) →
          (t1.1 = 2 → M.Adj (baseV t1.2.1) r_sh) →
          (t2.1 = 0 → r_o2 ∈ C3 M x (yNode (if t2.2.1 == cy then t2.2.2 else t2.2.1)) ∧ M.Adj r_sh r_o2) →
          (t2.1 = 1 → M.Adj w r_sh) →
          (t2.1 = 2 → M.Adj (baseV t2.2.1) r_sh) →
          False := by
        intro cy r_sh r_o1 r_o2 hcy1 hcy2 h1cy h2cy hrsh ho1_fn hw1_m hu1_m ho2_fn hw2_m hu2_m
        have hhas2 : (if t2.1 == 0 then t2.2.1 == cy || t2.2.2 == cy else t2.2.2 == cy) = true := by
          rcases h2cy with ⟨h0, h | h⟩ | ⟨h0, h⟩
          · simp [h0, h]
          · simp [h0, h]
          · simp [h0, h]
        have hchk_cy : (match ms.find? (fun p => p.1 == cy) with
            | some (_, mp) => checkCyc (fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b) mp
            | none => false) = true := hchk_fn cy h1cy hhas2
        cases hfind : ms.find? (fun p => p.1 == cy) with
        | none => rw [hfind] at hchk_cy; exact Bool.noConfusion hchk_cy
        | some pmp =>
          rw [hfind] at hchk_cy
          let f : Nat → V := fun k => if k < 24 then baseV k else if k == 24 then r_sh else if k == 25 then r_o1 else r_o2
          let adjM : Nat → Nat → Bool := fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || mAdj t1 t2 cy a b
          have hadj_props : ∀ a b, a < 28 → b < 28 → adjM a b = true →
              M.Adj (f a) (f b) ∧
              (a < 24 → activeBase a) ∧ (b < 24 → activeBase b) ∧
              (a = 25 ∨ b = 25 → t1.1 = 0) ∧ (a = 26 ∨ b = 26 → t2.1 = 0) ∧ a ≠ 27 ∧ b ≠ 27 := by
            intro a b ha hb hab
            dsimp only [adjM] at hab
            by_cases hlt20 : a < 20 ∧ b < 20
            · have ht : (decide (a < 20) && decide (b < 20)) = true := by simp [hlt20]
              rw [ht] at hab; simp only [↓reduceIte] at hab
              refine ⟨?_, fun _ => Or.inl hlt20.1, fun _ => Or.inl hlt20.2, fun h => by omega, fun h => by omega, by omega, by omega⟩
              have fa : f a = baseV a := by simp [f, show a < 24 by omega]
              have fb : f b = baseV b := by simp [f, show b < 24 by omega]
              rw [fa, fb]; exact hbase_adj a b hlt20.1 hlt20.2 hab
            · have hf : (decide (a < 20) && decide (b < 20)) = false := by simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact not_and_or.mp hlt20
              rw [hf] at hab; simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hab
              rcases hab with (ho1 | ho2) | hm
              · obtain ⟨ha24, hb24, haa, hab', hadj⟩ := hopt_ok t1 (fun h => (hu1_fn h).1) a b ho1
                exact ⟨by simp only [f, ha24, hb24, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hadj, fun _ => haa, fun _ => hab', fun h => by omega, fun h => by omega, by omega, by omega⟩
              · obtain ⟨ha24, hb24, haa, hab', hadj⟩ := hopt_ok t2 (fun h => (hu2_fn h).1) a b ho2
                exact ⟨by simp only [f, ha24, hb24, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hadj, fun _ => haa, fun _ => hab', fun h => by omega, fun h => by omega, by omega, by omega⟩
              · dsimp only [mAdj] at hm
                simp only [Bool.or_eq_true] at hm
                rcases hm with (hcye | hm1) | hm2
                · simp only [ep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcye
                  have hcy_rsh : M.Adj (baseV cy) r_sh := by rw [hyNode_baseV cy hcy1 hcy2]; exact (mem_filter.mp hrsh).2.1
                  rcases hcye with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨by simp only [f, show a < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hcy_rsh, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun h => by omega, by omega, by omega⟩
                  · exact ⟨by simp only [f, show b < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hcy_rsh.symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, by omega, by omega⟩
                · by_cases ht10 : t1.1 = 0
                  · simp only [ht10, beq_self_eq_true, ↓reduceIte, ep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm1
                    obtain ⟨ho1_mem, hsh_o1⟩ := ho1_fn ht10
                    set o1 := if t1.2.1 = cy then t1.2.2 else t1.2.1
                    have ho1_eq : (if t1.2.1 == cy then t1.2.2 else t1.2.1) = o1 := by dsimp only [o1]; by_cases h : t1.2.1 = cy <;> simp [h]
                    rw [ho1_eq] at ho1_mem
                    have ho1_b : 5 ≤ o1 ∧ o1 ≤ 16 := by have := ht1p.1 ht10; dsimp only [o1]; by_cases h : t1.2.1 = cy <;> simp [h] <;> omega
                    have ho1_lt : o1 < 24 := by omega
                    have ho1_adj : M.Adj (baseV o1) r_o1 := by rw [hyNode_baseV o1 ho1_b.1 ho1_b.2]; exact (mem_filter.mp ho1_mem).2.1
                    change (a = 24 ∧ b = 25 ∨ a = 25 ∧ b = 24) ∨ (a = 25 ∧ b = o1 ∨ a = o1 ∧ b = 25) at hm1
                    rcases hm1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                    · exact ⟨by simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hsh_o1, fun h => by omega, fun h => by omega, fun _ => ht10, fun h => by omega, by omega, by omega⟩
                    · exact ⟨by simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hsh_o1.symm, fun h => by omega, fun h => by omega, fun _ => ht10, fun h => by omega, by omega, by omega⟩
                    · exact ⟨by simp only [f, ho1_lt, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact ho1_adj.symm, fun h => by omega, fun _ => Or.inl (by omega), fun _ => ht10, fun h => by omega, by omega, by omega⟩
                    · exact ⟨by simp only [f, ho1_lt, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact ho1_adj, fun _ => Or.inl (by omega), fun h => by omega, fun _ => ht10, fun h => by omega, by omega, by omega⟩
                  · simp only [ht10, beq_iff_eq, ↓reduceIte, ep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm1
                    have ⟨ht1_lt, ht1_act, ht1_adj⟩ : t1.2.1 < 24 ∧ activeBase t1.2.1 ∧ M.Adj (baseV t1.2.1) r_sh := by
                      have := ht1p.2.2.2; rcases (by omega : t1.1 = 1 ∨ t1.1 = 2) with h1 | h2
                      · have h17 := (ht1p.2.1 h1).1; rw [h17]; exact ⟨by omega, Or.inl (by omega), hw1_m h1⟩
                      · have := ht1p.2.2.1 h2; exact ⟨by omega, Or.inr (hu1_fn h2).1, hu1_m h2⟩
                    rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ⟨by simp only [f, ht1_lt, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact ht1_adj, fun _ => ht1_act, fun h => by omega, fun h => by omega, fun h => by omega, by omega, by omega⟩
                    · exact ⟨by simp only [f, ht1_lt, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact ht1_adj.symm, fun h => by omega, fun _ => ht1_act, fun h => by omega, fun h => by omega, by omega, by omega⟩
                · by_cases ht20 : t2.1 = 0
                  · simp only [ht20, beq_self_eq_true, ↓reduceIte, ep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm2
                    obtain ⟨ho2_mem, hsh_o2⟩ := ho2_fn ht20
                    set o2 := if t2.2.1 = cy then t2.2.2 else t2.2.1
                    have ho2_eq : (if t2.2.1 == cy then t2.2.2 else t2.2.1) = o2 := by dsimp only [o2]; by_cases h : t2.2.1 = cy <;> simp [h]
                    rw [ho2_eq] at ho2_mem
                    have ho2_b : 5 ≤ o2 ∧ o2 ≤ 16 := by have := ht2p.1 ht20; dsimp only [o2]; by_cases h : t2.2.1 = cy <;> simp [h] <;> omega
                    have ho2_lt : o2 < 24 := by omega
                    have ho2_adj : M.Adj (baseV o2) r_o2 := by rw [hyNode_baseV o2 ho2_b.1 ho2_b.2]; exact (mem_filter.mp ho2_mem).2.1
                    change (a = 24 ∧ b = 26 ∨ a = 26 ∧ b = 24) ∨ (a = 26 ∧ b = o2 ∨ a = o2 ∧ b = 26) at hm2
                    rcases hm2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                    · exact ⟨by simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hsh_o2, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ht20, by omega, by omega⟩
                    · exact ⟨by simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hsh_o2.symm, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ht20, by omega, by omega⟩
                    · exact ⟨by simp only [f, ho2_lt, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact ho2_adj.symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun _ => ht20, by omega, by omega⟩
                    · exact ⟨by simp only [f, ho2_lt, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact ho2_adj, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun _ => ht20, by omega, by omega⟩
                  · simp only [ht20, beq_iff_eq, ↓reduceIte, ep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm2
                    have ⟨ht2_lt, ht2_act, ht2_adj⟩ : t2.2.1 < 24 ∧ activeBase t2.2.1 ∧ M.Adj (baseV t2.2.1) r_sh := by
                      have := ht2p.2.2.2; rcases (by omega : t2.1 = 1 ∨ t2.1 = 2) with h1 | h2
                      · have h17 := (ht2p.2.1 h1).1; rw [h17]; exact ⟨by omega, Or.inl (by omega), hw2_m h1⟩
                      · have := ht2p.2.2.1 h2; exact ⟨by omega, Or.inr (hu2_fn h2).1, hu2_m h2⟩
                    rcases hm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ⟨by simp only [f, ht2_lt, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact ht2_adj, fun _ => ht2_act, fun h => by omega, fun h => by omega, fun h => by omega, by omega, by omega⟩
                    · exact ⟨by simp only [f, ht2_lt, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact ht2_adj.symm, fun h => by omega, fun _ => ht2_act, fun h => by omega, fun h => by omega, by omega, by omega⟩
          refine b1_no_cycle_of_packed no4 no5 no8 no16 f adjM pmp.2
            (fun a b ha hb hab => (hadj_props a b ha hb hab).1) ?_ hchk_cy
          intro a b ha hb ⟨ca, hca, haca⟩ ⟨cb, hcb, hbcb⟩ hne
          have pa := hadj_props a ca ha hca haca
          have pb := hadj_props b cb hb hcb hbcb
          have hrsh3 : r_sh ∈ L3 M x := (mem_filter.mp hrsh).1
          have hrshd : d2 M x r_sh = 1 := (mem_filter.mp hrsh).2.2
          by_cases ha24 : a < 24 <;> by_cases hb24 : b < 24
          · simp only [f, ha24, hb24, ↓reduceIte]; exact hbase_inj a b ha24 hb24 (pa.2.1 ha24) (pb.2.1 hb24) hne
          · simp only [f, ha24, hb24, ↓reduceIte]
            have hb27 : b ≠ 27 := pb.2.2.2.2.2.1
            have : b = 24 ∨ b = 25 ∨ b = 26 := by omega
            rcases this with rfl | rfl | rfl
            · simp; exact hbase_ne_d1 a ha24 (pa.2.1 ha24) r_sh hrsh3 hrshd
            · simp; have ht10 := pb.2.2.2.1 (Or.inl rfl); have hmem := (ho1_fn ht10).1
              exact hbase_ne_d1 a ha24 (pa.2.1 ha24) r_o1 (mem_filter.mp hmem).1 (mem_filter.mp hmem).2.2
            · simp; have ht20 := pb.2.2.2.2.1 (Or.inl rfl); have hmem := (ho2_fn ht20).1
              exact hbase_ne_d1 a ha24 (pa.2.1 ha24) r_o2 (mem_filter.mp hmem).1 (mem_filter.mp hmem).2.2
          · simp only [f, ha24, hb24, ↓reduceIte]
            have ha27 : a ≠ 27 := pa.2.2.2.2.2.1
            have : a = 24 ∨ a = 25 ∨ a = 26 := by omega
            rcases this with rfl | rfl | rfl
            · simp; exact (hbase_ne_d1 b hb24 (pb.2.1 hb24) r_sh hrsh3 hrshd).symm
            · simp; have ht10 := pa.2.2.2.1 (Or.inl rfl); have hmem := (ho1_fn ht10).1
              exact (hbase_ne_d1 b hb24 (pb.2.1 hb24) r_o1 (mem_filter.mp hmem).1 (mem_filter.mp hmem).2.2).symm
            · simp; have ht20 := pa.2.2.2.2.1 (Or.inl rfl); have hmem := (ho2_fn ht20).1
              exact (hbase_ne_d1 b hb24 (pb.2.1 hb24) r_o2 (mem_filter.mp hmem).1 (mem_filter.mp hmem).2.2).symm
          · have ha27 : a ≠ 27 := pa.2.2.2.2.2.1; have hb27 : b ≠ 27 := pb.2.2.2.2.2.1
            have ho12_ne : t1.1 = 0 → t2.1 = 0 → r_o1 ≠ r_o2 := by
              intro ht10 ht20 heq
              set o1 := if t1.2.1 == cy then t1.2.2 else t1.2.1
              set o2 := if t2.2.1 == cy then t2.2.2 else t2.2.1
              have ho1b : 5 ≤ o1 ∧ o1 ≤ 16 := by have := ht1p.1 ht10; dsimp only [o1]; by_cases h : t1.2.1 = cy <;> simp [h] <;> omega
              have ho2b : 5 ≤ o2 ∧ o2 ≤ 16 := by have := ht2p.1 ht20; dsimp only [o2]; by_cases h : t2.2.1 = cy <;> simp [h] <;> omega
              have ho12 : o1 ≠ o2 := by
                intro h; apply htype_inj i0 j0 hi0 hj0 (by omega)
                have hlt1 := (ht1p.1 ht10).2.2.2.2; have hlt2 := (ht2p.1 ht20).2.2.2.2
                rcases h1cy with ⟨_, h1 | h1⟩ | ⟨h0, _⟩ <;> rcases h2cy with ⟨_, h2 | h2⟩ | ⟨h0', _⟩
                · dsimp [o1, o2] at h; simp [h1, h2] at h
                  exact Prod.ext (ht10.trans ht20.symm) (Prod.ext (h1.trans h2.symm) h)
                · have hne2 : (t2.2.1 == cy) = false := beq_false_of_ne (by omega); dsimp only [o1, o2] at h; simp only [h1, beq_self_eq_true, hne2, Bool.false_eq_true, ↓reduceIte] at h; omega
                · exact (h0' ht20).elim
                · have hne1 : (t1.2.1 == cy) = false := beq_false_of_ne (by omega); dsimp only [o1, o2] at h; simp only [hne1, h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h; omega
                · have hne1 : (t1.2.1 == cy) = false := beq_false_of_ne (by omega); have hne2 : (t2.2.1 == cy) = false := beq_false_of_ne (by omega); dsimp only [o1, o2] at h; simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at h
                  exact Prod.ext (ht10.trans ht20.symm) (Prod.ext h (h1.trans h2.symm))
                · exact (h0' ht20).elim
                · exact (h0 ht10).elim
                · exact (h0 ht10).elim
                · exact (h0 ht10).elim
              exact hyNode_inj o1 o2 ho1b.1 ho1b.2 ho2b.1 ho2b.2 ho12
                (C3_unique_parent (hyNode_L2 o1 ho1b.1 ho1b.2) (hyNode_L2 o2 ho2b.1 ho2b.2) (ho1_fn ht10).1 (heq ▸ (ho2_fn ht20).1))
            have h_a : a = 24 ∨ a = 25 ∨ a = 26 := by omega
            have h_b : b = 24 ∨ b = 25 ∨ b = 26 := by omega
            rcases h_a with rfl | rfl | rfl <;> rcases h_b with rfl | rfl | rfl <;> simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]
            · exact (hne rfl).elim
            · exact M.ne_of_adj (ho1_fn (pb.2.2.2.1 (Or.inl rfl))).2
            · exact M.ne_of_adj (ho2_fn (pb.2.2.2.2.1 (Or.inl rfl))).2
            · exact (M.ne_of_adj (ho1_fn (pa.2.2.2.1 (Or.inl rfl))).2).symm
            · exact (hne rfl).elim
            · exact ho12_ne (pa.2.2.2.1 (Or.inl rfl)) (pb.2.2.2.2.1 (Or.inl rfl))
            · exact (M.ne_of_adj (ho2_fn (pa.2.2.2.2.1 (Or.inl rfl))).2).symm
            · exact (ho12_ne (pb.2.2.2.1 (Or.inl rfl)) (pa.2.2.2.2.1 (Or.inl rfl))).symm
            · exact (hne rfl).elim
      -- Now dispatch the 4 overlap cases to hmerge, and the disjoint case to adjD!
      have hc1_b : 5 ≤ (if t1.1 == 0 then t1.2.1 else t1.2.2) ∧ (if t1.1 == 0 then t1.2.1 else t1.2.2) ≤ 16 := by
        by_cases h0 : t1.1 = 0 <;> simp [h0]
        · have := ht1p.1 h0; omega
        · have := ht1p.2.2.2; rcases (by omega : t1.1 = 1 ∨ t1.1 = 2) with h1 | h2
          · have := ht1p.2.1 h1; omega
          · have := ht1p.2.2.1 h2; omega
      have hc3_b : 5 ≤ (if t2.1 == 0 then t2.2.1 else t2.2.2) ∧ (if t2.1 == 0 then t2.2.1 else t2.2.2) ≤ 16 := by
        by_cases h0 : t2.1 = 0 <;> simp [h0]
        · have := ht2p.1 h0; omega
        · have := ht2p.2.2.2; rcases (by omega : t2.1 = 1 ∨ t2.1 = 2) with h1 | h2
          · have := ht2p.2.1 h1; omega
          · have := ht2p.2.2.1 h2; omega
      by_cases hov13 : r1 = r3
      · have hcy_eq : (if t1.1 == 0 then t1.2.1 else t1.2.2) = (if t2.1 == 0 then t2.2.1 else t2.2.2) := by
          by_contra hne
          exact hyNode_inj _ _ hc1_b.1 hc1_b.2 hc3_b.1 hc3_b.2 hne
            (C3_unique_parent (hyNode_L2 _ hc1_b.1 hc1_b.2) (hyNode_L2 _ hc3_b.1 hc3_b.2) hr1 (hov13 ▸ hr3))
        exact hmerge (if t1.1 == 0 then t1.2.1 else t1.2.2) r1 r2 r4 hc1_b.1 hc1_b.2
          (if h0 : t1.1 = 0 then Or.inl ⟨h0, Or.inl (by simp [h0])⟩ else Or.inr ⟨h0, by simp [h0]⟩)
          (by rw [hcy_eq]; exact if h0 : t2.1 = 0 then Or.inl ⟨h0, Or.inl (by simp [h0])⟩ else Or.inr ⟨h0, by simp [h0]⟩)
          hr1 (fun h0 => by simp [h0]; exact hr2_fn h0) hw1_fn (fun h2 => (hu1_fn h2).2)
          (fun h0 => by rw [hcy_eq]; simp [h0]; rw [hov13]; exact hr4_fn h0)
          (fun h1 => hov13 ▸ hw2_fn h1) (fun h2 => hov13 ▸ (hu2_fn h2).2)
      · by_cases hov14 : t2.1 = 0 ∧ r1 = r4
        · obtain ⟨ht20, hr14⟩ := hov14
          have h2b := ht2p.1 ht20
          have hcy_eq : (if t1.1 == 0 then t1.2.1 else t1.2.2) = t2.2.2 := by
            by_contra hne
            exact hyNode_inj _ _ hc1_b.1 hc1_b.2 h2b.2.2.1 h2b.2.2.2.1 hne
              (C3_unique_parent (hyNode_L2 _ hc1_b.1 hc1_b.2) (hyNode_L2 _ h2b.2.2.1 h2b.2.2.2.1) hr1 (hr14 ▸ (hr4_fn ht20).1))
          exact hmerge t2.2.2 r1 r2 r3 h2b.2.2.1 h2b.2.2.2.1
            (by rw [← hcy_eq]; exact if h0 : t1.1 = 0 then Or.inl ⟨h0, Or.inl (by simp [h0])⟩ else Or.inr ⟨h0, by simp [h0]⟩)
            (Or.inl ⟨ht20, Or.inr rfl⟩)
            (hcy_eq ▸ hr1) (fun h0 => by rw [← hcy_eq]; simp [h0]; exact hr2_fn h0) hw1_fn (fun h2 => (hu1_fn h2).2)
            (fun _ => by have hne : t2.2.1 ≠ t2.2.2 := (by have := h2b.2.2.2.2; omega); simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; rw [hr14]; exact ⟨by simp only [ht20, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr3; exact hr3, (hr4_fn ht20).2.symm⟩)
            (fun h => by omega) (fun h => by omega)
        · by_cases hov23 : t1.1 = 0 ∧ r2 = r3
          · obtain ⟨ht10, hr23⟩ := hov23
            have h1b := ht1p.1 ht10
            have hcy_eq : t1.2.2 = (if t2.1 == 0 then t2.2.1 else t2.2.2) := by
              by_contra hne
              exact hyNode_inj _ _ h1b.2.2.1 h1b.2.2.2.1 hc3_b.1 hc3_b.2 hne
                (C3_unique_parent (hyNode_L2 _ h1b.2.2.1 h1b.2.2.2.1) (hyNode_L2 _ hc3_b.1 hc3_b.2) (hr2_fn ht10).1 (hr23 ▸ hr3))
            exact hmerge t1.2.2 r2 r1 r4 h1b.2.2.1 h1b.2.2.2.1
              (Or.inl ⟨ht10, Or.inr rfl⟩)
              (by rw [hcy_eq]; exact if h0 : t2.1 = 0 then Or.inl ⟨h0, Or.inl (by simp [h0])⟩ else Or.inr ⟨h0, by simp [h0]⟩)
              (hr2_fn ht10).1
              (fun _ => by have hne : t1.2.1 ≠ t1.2.2 := (by have := h1b.2.2.2.2; omega); simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨by simp only [ht10, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr1; exact hr1, (hr2_fn ht10).2.symm⟩)
              (fun h => by omega) (fun h => by omega)
              (fun h0 => by rw [hcy_eq]; simp [h0]; rw [hr23]; exact hr4_fn h0)
              (fun h1 => hr23 ▸ hw2_fn h1) (fun h2 => hr23 ▸ (hu2_fn h2).2)
          · by_cases hov24 : t1.1 = 0 ∧ t2.1 = 0 ∧ r2 = r4
            · obtain ⟨ht10, ht20, hr24⟩ := hov24
              have h1b := ht1p.1 ht10; have h2b := ht2p.1 ht20
              have hcy_eq : t1.2.2 = t2.2.2 := by
                by_contra hne
                exact hyNode_inj _ _ h1b.2.2.1 h1b.2.2.2.1 h2b.2.2.1 h2b.2.2.2.1 hne
                  (C3_unique_parent (hyNode_L2 _ h1b.2.2.1 h1b.2.2.2.1) (hyNode_L2 _ h2b.2.2.1 h2b.2.2.2.1) (hr2_fn ht10).1 (hr24 ▸ (hr4_fn ht20).1))
              exact hmerge t1.2.2 r2 r1 r3 h1b.2.2.1 h1b.2.2.2.1
                (Or.inl ⟨ht10, Or.inr rfl⟩) (Or.inl ⟨ht20, Or.inr hcy_eq.symm⟩)
                (hr2_fn ht10).1
                (fun _ => by have hne : t1.2.1 ≠ t1.2.2 := (by have := h1b.2.2.2.2; omega); simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨by simp only [ht10, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr1; exact hr1, (hr2_fn ht10).2.symm⟩)
                (fun h => by omega) (fun h => by omega)
                (fun _ => by rw [hcy_eq]; have hne : t2.2.1 ≠ t2.2.2 := (by have := h2b.2.2.2.2; omega); simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; rw [hr24]; exact ⟨by simp only [ht20, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr3; exact hr3, (hr4_fn ht20).2.symm⟩)
                (fun h => by omega) (fun h => by omega)
            · -- Disjoint case! Use adjD and dp!
              let f : Nat → V := fun k => if k < 24 then baseV k else if k == 24 then r1 else if k == 25 then r2 else if k == 26 then r3 else r4
              let adjD : Nat → Nat → Bool := fun a b => if a < 20 && b < 20 then bit (baseMask a) b else optAdj t1 a b || optAdj t2 a b || e1Adj t1 a b || e2Adj t2 a b
              have hadjD_props : ∀ a b, a < 28 → b < 28 → adjD a b = true →
                  M.Adj (f a) (f b) ∧
                  (a < 24 → activeBase a) ∧ (b < 24 → activeBase b) ∧
                  (a = 25 ∨ b = 25 → t1.1 = 0) ∧ (a = 27 ∨ b = 27 → t2.1 = 0) := by
                intro a b ha hb hab
                dsimp only [adjD] at hab
                by_cases hlt20 : a < 20 ∧ b < 20
                · have ht : (decide (a < 20) && decide (b < 20)) = true := by simp [hlt20]
                  rw [ht] at hab; simp only [↓reduceIte] at hab
                  exact ⟨by simp only [f, show a < 24 by omega, show b < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hbase_adj a b hlt20.1 hlt20.2 hab,
                    fun _ => Or.inl hlt20.1, fun _ => Or.inl hlt20.2, fun h => by omega, fun h => by omega⟩
                · have hf : (decide (a < 20) && decide (b < 20)) = false := by simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; exact not_and_or.mp hlt20
                  rw [hf] at hab; simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hab
                  rcases hab with ((ho1 | ho2) | he1) | he2
                  · obtain ⟨ha24, hb24, haa, hab', hadj⟩ := hopt_ok t1 (fun h => (hu1_fn h).1) a b ho1
                    exact ⟨by simp only [f, ha24, hb24, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hadj, fun _ => haa, fun _ => hab', fun h => by omega, fun h => by omega⟩
                  · obtain ⟨ha24, hb24, haa, hab', hadj⟩ := hopt_ok t2 (fun h => (hu2_fn h).1) a b ho2
                    exact ⟨by simp only [f, ha24, hb24, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hadj, fun _ => haa, fun _ => hab', fun h => by omega, fun h => by omega⟩
                  · dsimp only [e1Adj] at he1
                    by_cases ht10 : t1.1 = 0
                    · simp only [ht10, beq_self_eq_true, ↓reduceIte, ep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he1
                      have h1b := ht1p.1 ht10
                      have hr1_a : M.Adj (baseV t1.2.1) r1 := by rw [hyNode_baseV _ h1b.1 h1b.2.1]; simp only [ht10, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr1; exact (mem_filter.mp hr1).2.1
                      have hr2_a : M.Adj (baseV t1.2.2) r2 := by rw [hyNode_baseV _ h1b.2.2.1 h1b.2.2.2.1]; exact (mem_filter.mp (hr2_fn ht10).1).2.1
                      rcases he1 with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                      · exact ⟨by simp only [f, show t1.2.1 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr1_a, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun h => by omega⟩
                      · exact ⟨by simp only [f, show t1.2.1 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr1_a.symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega⟩
                      · exact ⟨by simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hr2_fn ht10).2, fun h => by omega, fun h => by omega, fun _ => ht10, fun h => by omega⟩
                      · exact ⟨by simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hr2_fn ht10).2.symm, fun h => by omega, fun h => by omega, fun _ => ht10, fun h => by omega⟩
                      · exact ⟨by simp only [f, show t1.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr2_a.symm, fun h => by omega, fun _ => Or.inl (by omega), fun _ => ht10, fun h => by omega⟩
                      · exact ⟨by simp only [f, show t1.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr2_a, fun _ => Or.inl (by omega), fun h => by omega, fun _ => ht10, fun h => by omega⟩
                    · by_cases ht11 : t1.1 = 1
                      · simp [beq_false_of_ne ht10, ht11, ep] at he1
                        have h1b := ht1p.2.1 ht11
                        have hr1_a : M.Adj (baseV t1.2.2) r1 := by rw [hyNode_baseV _ (by omega) h1b.2.2]; simp only [ht10, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr1; exact (mem_filter.mp hr1).2.1
                        rcases he1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                        · exact ⟨by simp only [f, baseV, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hw1_fn ht11, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, baseV, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hw1_fn ht11).symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t1.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr1_a.symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t1.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr1_a, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun h => by omega⟩
                      · have ht12 : t1.1 = 2 := by have := ht1p.2.2.2; omega
                        simp only [ht10, ht11, beq_iff_eq, ↓reduceIte, ep, Bool.or_eq_true, Bool.and_eq_true] at he1
                        have h1b := ht1p.2.2.1 ht12
                        have hr1_a : M.Adj (baseV t1.2.2) r1 := by rw [hyNode_baseV _ h1b.2.2.1 (by omega)]; simp only [ht10, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr1; exact (mem_filter.mp hr1).2.1
                        rcases he1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                        · exact ⟨by simp only [f, show t1.2.1 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hu1_fn ht12).2, fun _ => Or.inr (hu1_fn ht12).1, fun h => by omega, fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t1.2.1 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hu1_fn ht12).2.symm, fun h => by omega, fun _ => Or.inr (hu1_fn ht12).1, fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t1.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr1_a.symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t1.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr1_a, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun h => by omega⟩
                  · dsimp only [e2Adj] at he2
                    by_cases ht20 : t2.1 = 0
                    · simp only [ht20, beq_self_eq_true, ↓reduceIte, ep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he2
                      have h2b := ht2p.1 ht20
                      have hr3_a : M.Adj (baseV t2.2.1) r3 := by rw [hyNode_baseV _ h2b.1 h2b.2.1]; simp only [ht20, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr3; exact (mem_filter.mp hr3).2.1
                      have hr4_a : M.Adj (baseV t2.2.2) r4 := by rw [hyNode_baseV _ h2b.2.2.1 h2b.2.2.2.1]; exact (mem_filter.mp (hr4_fn ht20).1).2.1
                      rcases he2 with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                      · exact ⟨by simp only [f, show t2.2.1 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr3_a, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun h => by omega⟩
                      · exact ⟨by simp only [f, show t2.2.1 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr3_a.symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega⟩
                      · exact ⟨by simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hr4_fn ht20).2, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ht20⟩
                      · exact ⟨by simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hr4_fn ht20).2.symm, fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ht20⟩
                      · exact ⟨by simp only [f, show t2.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr4_a.symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun _ => ht20⟩
                      · exact ⟨by simp only [f, show t2.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr4_a, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun _ => ht20⟩
                    · by_cases ht21 : t2.1 = 1
                      · simp [beq_false_of_ne ht20, ht21, ep] at he2
                        have h2b := ht2p.2.1 ht21
                        have hr3_a : M.Adj (baseV t2.2.2) r3 := by rw [hyNode_baseV _ (by omega) h2b.2.2]; simp only [ht20, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr3; exact (mem_filter.mp hr3).2.1
                        rcases he2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                        · exact ⟨by simp only [f, baseV, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hw2_fn ht21, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, baseV, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hw2_fn ht21).symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t2.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr3_a.symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t2.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr3_a, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun h => by omega⟩
                      · have ht22 : t2.1 = 2 := by have := ht2p.2.2.2; omega
                        simp only [ht20, ht21, beq_iff_eq, ↓reduceIte, ep, Bool.or_eq_true, Bool.and_eq_true] at he2
                        have h2b := ht2p.2.2.1 ht22
                        have hr3_a : M.Adj (baseV t2.2.2) r3 := by rw [hyNode_baseV _ h2b.2.2.1 (by omega)]; simp only [ht20, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hr3; exact (mem_filter.mp hr3).2.1
                        rcases he2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                        · exact ⟨by simp only [f, show t2.2.1 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hu2_fn ht22).2, fun _ => Or.inr (hu2_fn ht22).1, fun h => by omega, fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t2.2.1 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact (hu2_fn ht22).2.symm, fun h => by omega, fun _ => Or.inr (hu2_fn ht22).1, fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t2.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr3_a.symm, fun h => by omega, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega⟩
                        · exact ⟨by simp only [f, show t2.2.2 < 24 by omega, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]; exact hr3_a, fun _ => Or.inl (by omega), fun h => by omega, fun h => by omega, fun h => by omega⟩
              refine b1_no_cycle_of_packed no4 no5 no8 no16 f adjD dp
                (fun a b ha hb hab => (hadjD_props a b ha hb hab).1) ?_ hdp_ok
              intro a b ha hb ⟨ca, hca, haca⟩ ⟨cb, hcb, hbcb⟩ hne
              have pa := hadjD_props a ca ha hca haca
              have pb := hadjD_props b cb hb hcb hbcb
              by_cases ha24 : a < 24 <;> by_cases hb24 : b < 24
              · simp only [f, ha24, hb24, ↓reduceIte]; exact hbase_inj a b ha24 hb24 (pa.2.1 ha24) (pb.2.1 hb24) hne
              · simp only [f, ha24, hb24, ↓reduceIte]
                have : b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 := by omega
                rcases this with rfl | rfl | rfl | rfl
                · simp; exact hbase_ne_d1 a ha24 (pa.2.1 ha24) r1 (mem_filter.mp hr1).1 (mem_filter.mp hr1).2.2
                · simp; have h := (hr2_fn (pb.2.2.2.1 (Or.inl rfl))).1; exact hbase_ne_d1 a ha24 (pa.2.1 ha24) r2 (mem_filter.mp h).1 (mem_filter.mp h).2.2
                · simp; exact hbase_ne_d1 a ha24 (pa.2.1 ha24) r3 (mem_filter.mp hr3).1 (mem_filter.mp hr3).2.2
                · simp; have h := (hr4_fn (pb.2.2.2.2 (Or.inl rfl))).1; exact hbase_ne_d1 a ha24 (pa.2.1 ha24) r4 (mem_filter.mp h).1 (mem_filter.mp h).2.2
              · simp only [f, ha24, hb24, ↓reduceIte]
                have : a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 := by omega
                rcases this with rfl | rfl | rfl | rfl
                · simp; exact (hbase_ne_d1 b hb24 (pb.2.1 hb24) r1 (mem_filter.mp hr1).1 (mem_filter.mp hr1).2.2).symm
                · simp; have h := (hr2_fn (pa.2.2.2.1 (Or.inl rfl))).1; exact (hbase_ne_d1 b hb24 (pb.2.1 hb24) r2 (mem_filter.mp h).1 (mem_filter.mp h).2.2).symm
                · simp; exact (hbase_ne_d1 b hb24 (pb.2.1 hb24) r3 (mem_filter.mp hr3).1 (mem_filter.mp hr3).2.2).symm
                · simp; have h := (hr4_fn (pa.2.2.2.2 (Or.inl rfl))).1; exact (hbase_ne_d1 b hb24 (pb.2.1 hb24) r4 (mem_filter.mp h).1 (mem_filter.mp h).2.2).symm
              · have h_a : a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 := by omega
                have h_b : b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 := by omega
                rcases h_a with rfl | rfl | rfl | rfl <;> rcases h_b with rfl | rfl | rfl | rfl <;> simp only [f, Nat.reduceLT, ↓reduceIte, beq_self_eq_true, Nat.reduceBEq]
                · exact (hne rfl).elim
                · exact M.ne_of_adj (hr2_fn (pb.2.2.2.1 (Or.inl rfl))).2
                · exact hov13
                · exact fun h => hov14 ⟨pb.2.2.2.2 (Or.inl rfl), h⟩
                · exact (M.ne_of_adj (hr2_fn (pa.2.2.2.1 (Or.inl rfl))).2).symm
                · exact (hne rfl).elim
                · exact fun h => hov23 ⟨pa.2.2.2.1 (Or.inl rfl), h⟩
                · exact fun h => hov24 ⟨pa.2.2.2.1 (Or.inl rfl), pb.2.2.2.2 (Or.inl rfl), h⟩
                · exact Ne.symm hov13
                · exact fun h => hov23 ⟨pb.2.2.2.1 (Or.inl rfl), h.symm⟩
                · exact (hne rfl).elim
                · exact M.ne_of_adj (hr4_fn (pb.2.2.2.2 (Or.inl rfl))).2
                · exact fun h => hov14 ⟨pa.2.2.2.2 (Or.inl rfl), h.symm⟩
                · exact fun h => hov24 ⟨pb.2.2.2.1 (Or.inl rfl), pa.2.2.2.2 (Or.inl rfl), h.symm⟩
                · exact (M.ne_of_adj (hr4_fn (pa.2.2.2.2 (Or.inl rfl))).2).symm
                · exact (hne rfl).elim
  · -- Subgoal B: Dual soundness
    intro m ds hdualOk hzero
    have hand : ∀ (a b : Bool), (a && b) = true → a = true ∧ b = true :=
      fun a b h => match a, b, h with | true, true, _ => ⟨rfl, rfl⟩
    obtain ⟨hcov_b, hrhs_b⟩ := hand _ _ hdualOk
    let br (y : Nat) : Nat := if y ≤ 7 then 1 else if y ≤ 10 then 2 else if y ≤ 13 then 3 else 4
    let c3cap (y : Nat) : Nat := if y == 5 || y == 6 || y == 8 || y == 9 || y == 11 || y == 14 || y == 15 then 2 else 3
    let covers (dc : Nat × Nat × Nat) (i : Nat) : Bool :=
      let t := etype i
      if dc.1 == 0 then i == dc.2.1
      else if dc.1 == 1 then t.1 == 1
      else if dc.1 == 2 then t.1 == 2 && t.2.1 == dc.2.1
      else if dc.1 == 3 then t.1 == 0 && ((t.2.1 == dc.2.1 && br t.2.2 == dc.2.2) || (t.2.2 == dc.2.1 && br t.2.1 == dc.2.2))
      else if dc.1 == 4 then t.1 == 0 && (t.2.1 == dc.2.1 || t.2.2 == dc.2.1)
      else false
    let countYQ (m y q : Nat) : Nat :=
      ((List.range 88).filter (fun i => ((m / 2 ^ i) % 2 == 1) && covers (3, y, q) i)).length
    let rhs (m : Nat) (dc : Nat × Nat × Nat) : Nat :=
      if dc.1 == 0 then let t := etype dc.2.1; if t.1 == 0 then min (c3cap t.2.1) (c3cap t.2.2) else 1
      else if dc.1 == 1 then 1
      else if dc.1 == 2 then 2
      else if dc.1 == 3 then max (c3cap dc.2.1) (countYQ m dc.2.1 dc.2.2)
      else if dc.1 == 4 then
        c3cap dc.2.1 + ([1, 2, 3, 4].filter (fun q => q != br dc.2.1)).foldl (fun acc q => acc + (countYQ m dc.2.1 q - 1)) 0
      else 99
    have hcov : ∀ i ∈ List.range 88, (!((m / 2 ^ i) % 2 == 1) || ds.any (fun dc => covers dc i)) = true :=
      List.all_eq_true.mp hcov_b
    have hrhs_le : (ds.map (rhs m)).foldl (· + ·) 0 ≤ 6 := of_decide_eq_true hrhs_b
    have hsum_eq : ∑ i ∈ Finset.range 88, val i =
        ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && ds.any (fun dc => covers dc i) then val i else 0) := by
      apply Finset.sum_congr rfl; intro i hi
      have hi88 : i < 88 := Finset.mem_range.mp hi
      by_cases hb : (m / 2 ^ i) % 2 = 1
      · have hc := hcov i (List.mem_range.mpr hi88)
        have hbt : ((m / 2 ^ i) % 2 == 1) = true := by simp [hb]
        rw [hbt] at hc ⊢; simp at hc ⊢; simp [hc]
      · have hb0 : (m / 2 ^ i) % 2 = 0 := by have := Nat.mod_two_eq_zero_or_one (m / 2 ^ i); omega
        have hbf : ((m / 2 ^ i) % 2 == 1) = false := by simp [hb0]
        rw [hbf]; simp [hzero i hi88 hb0]
    have hsingle : ∀ dc : Nat × Nat × Nat,
        ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && covers dc i then val i else 0) ≤ rhs m dc := by
      rintro ⟨tag, a, b⟩
      by_cases h0 : tag = 0
      · subst h0
        have hle : ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && covers (0, a, b) i then val i else 0) ≤
            if a < 88 then val a else 0 := by
          by_cases ha : a < 88
          · rw [if_pos ha]
            calc ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && covers (0, a, b) i then val i else 0)
                ≤ ∑ i ∈ Finset.range 88, (if a = i then val i else 0) := by
                  apply Finset.sum_le_sum; intro i _
                  by_cases hia : i = a
                  · subst hia
                    have hc : covers (0, i, b) i = true := by
                      dsimp only [covers]; rw [if_pos (by decide : ((0 : Nat) == 0) = true)]; exact beq_self_eq_true i
                    rw [hc, Bool.and_true]; split_ifs <;> omega
                  · have hc : covers (0, a, b) i = false := by
                      dsimp only [covers]; rw [if_pos (by decide : ((0 : Nat) == 0) = true)]; exact beq_false_of_ne hia
                    rw [hc, Bool.and_false]; simp [Ne.symm hia]
              _ = val a := by
                rw [Finset.sum_eq_single a]
                · simp
                · intro i _ hne; rw [if_neg (Ne.symm hne)]
                · intro h; exact (h (Finset.mem_range.mpr ha)).elim
          · rw [if_neg ha]
            refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
            have hne : i ≠ a := by have := Finset.mem_range.mp hi; omega
            have hc0 : covers (0, a, b) i = false := by dsimp only [covers]; rw [if_pos (by decide : ((0 : Nat) == 0) = true)]; exact beq_false_of_ne hne
            rw [hc0, Bool.and_false]; rfl
        refine le_trans hle ?_
        by_cases ha : a < 88
        · rw [if_pos ha]; dsimp [rhs, val]
          have ⟨hp0, hp1', hp2', hle2⟩ := ht_props a ha
          by_cases ht0 : (etype a).1 = 0
          · simp only [ht0, beq_self_eq_true, ↓reduceIte]
            have ⟨l1, u1', l2, u2', _⟩ := hp0 ht0
            have hleft : E_uv (yNode (etype a).2.1) (yNode (etype a).2.2) ≤ (C3 M x (yNode (etype a).2.1)).card :=
              b1_E_uv_le_card_left no4 (hyNode_L2 _ l2 u2')
            have hright : E_uv (yNode (etype a).2.1) (yNode (etype a).2.2) ≤ (C3 M x (yNode (etype a).2.2)).card := by
              dsimp only [E_uv]; rw [b1_E_uv_symm]; exact b1_E_uv_le_card_left no4 (hyNode_L2 _ l1 u1')
            have hc1' := hc3cap_le _ l1 u1'
            have hc2' := hc3cap_le _ l2 u2'
            exact le_min (le_trans hleft hc1') (le_trans hright hc2')
          · simp only [ht0, beq_iff_eq, ↓reduceIte]
            by_cases ht1 : (etype a).1 = 1
            · simp only [ht1, beq_self_eq_true, ↓reduceIte]
              have hw1 : e3_w M x w p4 ≤ 1 := hrules.2.2.2.1
              have hle_w : (M.neighborFinset w ∩ C3 M x (yNode (etype a).2.2)).card ≤ e3_w M x w p4 := by
                have ⟨_, l2, u2'⟩ := hp1' ht1
                have hv49 : val 49 = (M.neighborFinset w ∩ C3 M x c1).card := by simp only [val, etype, yNode, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                have hv50 : val 50 = (M.neighborFinset w ∩ C3 M x c2).card := by simp only [val, etype, yNode, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                have hv51 : val 51 = (M.neighborFinset w ∩ C3 M x c3).card := by simp only [val, etype, yNode, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                rw [hw_eq, hv49, hv50, hv51]; rcases (by omega : (etype a).2.2 = 14 ∨ (etype a).2.2 = 15 ∨ (etype a).2.2 = 16) with h | h | h <;> rw [h] <;> simp only [yNode] <;> omega
              omega
            · have ht2 : (etype a).1 = 2 := by omega
              simp only [ht1, beq_iff_eq, ↓reduceIte]
              cases hu_eq : uOpt (etype a).2.1 with
              | none => simp
              | some u =>
                have ⟨h18, h23, l2, u2'⟩ := hp2' ht2
                have huE : u ∈ E_coll M x w := by
                  revert hu_eq; interval_cases (etype a).2.1 <;> intro hu_eq <;> simp only [uOpt] at hu_eq
                  · injection hu_eq with hu'; rw [← hu']; exact hu0
                  · injection hu_eq with hu'; rw [← hu']; exact hu1
                  · exact (hu2 u hu_eq).1
                  · exact (hu3 u hu_eq).1
                  · exact (hu4 u hu_eq).1
                  · exact (hu5 u hu_eq).1
                exact b1_u_card_C3_le_1 no4 (mem_erase.mp (mem_filter.mp huE).1).2 (hyNode_L2 _ l2 (by omega))
        · rw [if_neg ha]; exact Nat.zero_le _
      · by_cases h1 : tag = 1
        · subst h1
          have hle : ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && covers (1, a, b) i then val i else 0) ≤
              val 49 + val 50 + val 51 := by
            have h1' : ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && covers (1, a, b) i then val i else 0) ≤
                ∑ i ∈ Finset.range 88, (if covers (1, a, b) i then val i else 0) :=
              Finset.sum_le_sum fun i _ => by cases ((m / 2 ^ i) % 2 == 1) <;> cases (covers (1, a, b) i) <;> simp
            have h2' : ∑ i ∈ Finset.range 88, (if covers (1, a, b) i then val i else 0) = val 49 + val 50 + val 51 := by
              have hcongr : ∑ i ∈ Finset.range 88, (if covers (1, a, b) i then val i else 0) =
                  ∑ i ∈ Finset.range 88, (if 49 ≤ i ∧ i < 52 then val i else 0) :=
                Finset.sum_congr rfl fun i hi => by
                  have h := b1_covers1_iff ⟨i, Finset.mem_range.mp hi⟩
                  dsimp only [covers]; simp only [Nat.one_ne_zero, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; rw [h]; simp
              rw [hcongr, ← Finset.sum_filter]
              have hf := b1_filter_49
              rw [hf]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
                Nat.reduceEqDiff, or_self, not_false_eq_true, add_assoc]
            omega
          have hw1 : e3_w M x w p4 ≤ 1 := hrules.2.2.2.1
          dsimp [rhs]; rw [hw_eq] at hw1; omega
        · by_cases h2 : tag = 2
          · subst h2
            have hle : ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && covers (2, a, b) i then val i else 0) ≤
                ∑ i ∈ Finset.range 88, (if covers (2, a, b) i then val i else 0) :=
              Finset.sum_le_sum fun i _ => by cases ((m / 2 ^ i) % 2 == 1) <;> cases (covers (2, a, b) i) <;> simp
            dsimp [rhs]
            by_cases ha : 18 ≤ a ∧ a ≤ 23
            · obtain ⟨ha1, ha2⟩ := ha
              have heq : ∑ i ∈ Finset.range 88, (if covers (2, a, b) i then val i else 0) = slotSum a := by
                have hcongr : ∑ i ∈ Finset.range 88, (if covers (2, a, b) i then val i else 0) =
                    ∑ i ∈ Finset.range 88, (if 52 + 6 * (a - 18) ≤ i ∧ i < 52 + 6 * (a - 18) + 6 then val i else 0) :=
                  Finset.sum_congr rfl fun i hi => by
                    have h := b1_covers2_iff ⟨a - 18, by omega⟩ ⟨i, Finset.mem_range.mp hi⟩
                    have ha18 : 18 + (a - 18) = a := by omega
                    rw [ha18] at h
                    dsimp only [covers]; simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; rw [h]; simp
                rw [hcongr, ← Finset.sum_filter]
                interval_cases a
                · have hf := b1_filter_52
                  rw [hf, hs18]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; omega
                · have hf := b1_filter_58
                  rw [hf, hs19]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; omega
                · have hf := b1_filter_64
                  rw [hf, hs20]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; omega
                · have hf := b1_filter_70
                  rw [hf, hs21]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; omega
                · have hf := b1_filter_76
                  rw [hf, hs22]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; omega
                · have hf := b1_filter_82
                  rw [hf, hs23]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]; omega
              have h2' := hslot_le_2 a ha1 ha2; omega
            · have hz : ∑ i ∈ Finset.range 88, (if covers (2, a, b) i then val i else 0) = 0 :=
                Finset.sum_eq_zero fun i hi => by
                  have hne : covers (2, a, b) i = false := by
                    dsimp [covers]
                    by_cases ht2 : (etype i).1 = 2
                    · have := (ht_props i (Finset.mem_range.mp hi)).2.2.1 ht2
                      have : (etype i).2.1 ≠ a := by omega
                      simp [ht2, this]
                    · simp [ht2]
                  simp [hne]
              omega
          · by_cases h3 : tag = 3
            · subst h3
              -- yBranchCap for (a, b)
              by_cases hab : 5 ≤ a ∧ a ≤ 16 ∧ 1 ≤ b ∧ b ≤ 4 ∧ b ≠ br a
              · obtain ⟨ha1, ha2, hb1, hb2, hba⟩ := hab
                let otherK (i : Nat) : Nat := if (etype i).2.1 == a then (etype i).2.2 else (etype i).2.1
                let I : Finset Nat := (Finset.range 88).filter (fun i => ((m / 2 ^ i) % 2 == 1) && covers (3, a, b) i)
                have hI_card : I.card = countYQ m a b :=
                  b1_card_filter_range 88 (fun i => ((m / 2 ^ i) % 2 == 1) && covers (3, a, b) i)
                have hI_props : ∀ i ∈ I, i < 88 ∧ 5 ≤ otherK i ∧ otherK i ≤ 16 ∧ br (otherK i) = b ∧
                    val i = E_uv (yNode a) (yNode (otherK i)) := by
                  intro i hi
                  have hi' := Finset.mem_filter.mp hi
                  have hi88 := Finset.mem_range.mp hi'.1
                  have hcov3 : covers (3, a, b) i = true := (Bool.and_eq_true _ _).mp hi'.2 |>.2
                  dsimp [covers] at hcov3
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov3
                  obtain ⟨ht0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hcov3
                  · have ⟨_, _, l2, u2', _⟩ := (ht_props i hi88).1 ht0
                    refine ⟨hi88, by simp [otherK, h1, l2], by simp [otherK, h1, u2'], by simp [otherK, h1, h2], ?_⟩
                    dsimp [val, otherK]; simp [ht0, h1]
                  · have ⟨l1, u1', _, _, hlt⟩ := (ht_props i hi88).1 ht0
                    have hne : (etype i).2.1 ≠ a := by omega
                    refine ⟨hi88, by simp [otherK, hne, l1], by simp [otherK, hne, u1'], by simp [otherK, hne, h2], ?_⟩
                    dsimp [val, otherK]; simp [ht0, hne, h1]; exact b1_E_uv_symm _ _ _
                have hI_inj : Set.InjOn (fun i => yNode (otherK i)) (I : Set Nat) := by
                  intro i1 hi1 i2 hi2 heq
                  have p1' := hI_props i1 hi1; have p2' := hI_props i2 hi2
                  have hok : otherK i1 = otherK i2 := by
                    by_contra hne; exact hyNode_inj _ _ p1'.2.1 p1'.2.2.1 p2'.2.1 p2'.2.2.1 hne heq
                  have hi1' := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hi1).2 |>.2
                  have hi2' := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hi2).2 |>.2
                  dsimp [covers] at hi1' hi2'
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hi1' hi2'
                  have he1 : etype i1 = etype i2 := by
                    have hlt1 := (ht_props i1 p1'.1).1 hi1'.1
                    have hlt2 := (ht_props i2 p2'.1).1 hi2'.1
                    rcases hi1'.2 with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;> rcases hi2'.2 with ⟨h2a, _⟩ | ⟨h2a, _⟩
                    · dsimp [otherK] at hok; simp [h1a, h2a] at hok
                      exact Prod.ext (hi1'.1.trans hi2'.1.symm) (Prod.ext (h1a.trans h2a.symm) hok)
                    · have hne2 : ((etype i2).2.1 == a) = false := beq_false_of_ne (by omega); dsimp only [otherK] at hok; simp only [h1a, beq_self_eq_true, hne2, Bool.false_eq_true, ↓reduceIte] at hok; omega
                    · have hne1 : ((etype i1).2.1 == a) = false := beq_false_of_ne (by omega); dsimp only [otherK] at hok; simp only [hne1, h2a, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok; omega
                    · have hne1 : ((etype i1).2.1 == a) = false := beq_false_of_ne (by omega); have hne2 : ((etype i2).2.1 == a) = false := beq_false_of_ne (by omega); dsimp only [otherK] at hok; simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hok
                      exact Prod.ext (hi1'.1.trans hi2'.1.symm) (Prod.ext hok (h1a.trans h2a.symm))
                  exact congrArg Fin.val (b1_etype_inj ⟨i1, p1'.1⟩ ⟨i2, p2'.1⟩ he1)
                let S : Finset V := I.image (fun i => yNode (otherK i))
                have hS_sub : S ⊆ B2 M x (pNode b) := by
                  intro y hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
                  have p' := hI_props i hi
                  have hbr_eq : (if otherK i ≤ 7 then 1 else if otherK i ≤ 10 then 2 else if otherK i ≤ 13 then 3 else 4) = b := p'.2.2.2.1
                  rw [← hbr_eq]; exact hyNode_B2 (otherK i) p'.2.1 p'.2.2.1
                have hS_card : S.card = countYQ m a b := by
                  rw [Finset.card_image_of_injOn hI_inj, hI_card]
                have hsum_S : ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && covers (3, a, b) i then val i else 0) =
                    ∑ y' ∈ S, E_uv (yNode a) y' := by
                  rw [← Finset.sum_filter, Finset.sum_image (f := fun y' => E_uv (yNode a) y') hI_inj]
                  exact Finset.sum_congr rfl fun i hi => (hI_props i hi).2.2.2.2
                have hcap := b1_yBranchCap tri no4 no8 (hpNode_L1 (br a) (by dsimp only [br]; split_ifs <;> omega) (by dsimp only [br]; split_ifs <;> omega))
                  (hpNode_L1 b hb1 hb2) (hpNode_inj (br a) b (by dsimp only [br]; split_ifs <;> omega) (by dsimp only [br]; split_ifs <;> omega) hb1 hb2 hba.symm)
                  (hyNode_B2 a ha1 ha2) S hS_sub
                have hc3 := hc3cap_le a ha1 ha2
                rw [hsum_S]; dsimp [rhs]; rw [← hS_card]
                exact le_trans hcap (max_le_max hc3 (le_refl _))
              · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i hi => ?_)) (Nat.zero_le _)
                have hfalse : covers (3, a, b) i = false := by
                  by_contra htrue
                  have hct : covers (3, a, b) i = true := Bool.eq_true_of_not_eq_false htrue
                  dsimp [covers] at hct
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hct
                  have hi88 := Finset.mem_range.mp hi
                  have h0 := (ht_props i hi88).1 hct.1
                  have hbr_ne : br (etype i).2.1 ≠ br (etype i).2.2 := by
                    exact b1_etype_br_ne ⟨i, hi88⟩ hct.1
                  rcases hct.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only [br] at hab hbr_ne <;> split_ifs at hab hbr_ne <;> omega
                simp [hfalse]
            · by_cases h4 : tag = 4
              · subst h4
                -- yAllCap for a
                by_cases ha : 5 ≤ a ∧ a ≤ 16
                · obtain ⟨ha1, ha2⟩ := ha
                  let otherK (i : Nat) : Nat := if (etype i).2.1 == a then (etype i).2.2 else (etype i).2.1
                  let I : Finset Nat := (Finset.range 88).filter (fun i => ((m / 2 ^ i) % 2 == 1) && covers (4, a, b) i)
                  have hI_props : ∀ i ∈ I, i < 88 ∧ 5 ≤ otherK i ∧ otherK i ≤ 16 ∧ br (otherK i) ≠ br a ∧
                      val i = E_uv (yNode a) (yNode (otherK i)) := by
                    intro i hi
                    have hi' := Finset.mem_filter.mp hi
                    have hi88 := Finset.mem_range.mp hi'.1
                    have hcov4 : covers (4, a, b) i = true := (Bool.and_eq_true _ _).mp hi'.2 |>.2
                    dsimp [covers] at hcov4
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov4
                    have hbr_ne : br (etype i).2.1 ≠ br (etype i).2.2 := b1_etype_br_ne ⟨i, hi88⟩ hcov4.1
                    obtain ⟨ht0, h1 | h1⟩ := hcov4
                    · have ⟨_, _, l2, u2', _⟩ := (ht_props i hi88).1 ht0
                      refine ⟨hi88, by simp [otherK, h1, l2], by simp [otherK, h1, u2'], by simp [otherK, h1]; exact h1 ▸ hbr_ne.symm, ?_⟩
                      dsimp [val, otherK]; simp [ht0, h1]
                    · have ⟨l1, u1', _, _, hlt⟩ := (ht_props i hi88).1 ht0
                      have hne : (etype i).2.1 ≠ a := by omega
                      refine ⟨hi88, by simp [otherK, hne, l1], by simp [otherK, hne, u1'], by simp [otherK, hne]; exact h1 ▸ hbr_ne, ?_⟩
                      dsimp [val, otherK]; simp [ht0, hne, h1]; exact b1_E_uv_symm _ _ _
                  have hI_inj : Set.InjOn (fun i => yNode (otherK i)) (I : Set Nat) := by
                    intro i1 hi1 i2 hi2 heq
                    have p1' := hI_props i1 hi1; have p2' := hI_props i2 hi2
                    have hok : otherK i1 = otherK i2 := by
                      by_contra hne; exact hyNode_inj _ _ p1'.2.1 p1'.2.2.1 p2'.2.1 p2'.2.2.1 hne heq
                    have hi1' := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hi1).2 |>.2
                    have hi2' := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hi2).2 |>.2
                    dsimp [covers] at hi1' hi2'
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hi1' hi2'
                    have he1 : etype i1 = etype i2 := by
                      have hlt1 := (ht_props i1 p1'.1).1 hi1'.1
                      have hlt2 := (ht_props i2 p2'.1).1 hi2'.1
                      rcases hi1'.2 with h1a | h1a <;> rcases hi2'.2 with h2a | h2a
                      · dsimp [otherK] at hok; simp [h1a, h2a] at hok
                        exact Prod.ext (hi1'.1.trans hi2'.1.symm) (Prod.ext (h1a.trans h2a.symm) hok)
                      · have hne2 : ((etype i2).2.1 == a) = false := beq_false_of_ne (by omega); dsimp only [otherK] at hok; simp only [h1a, beq_self_eq_true, hne2, Bool.false_eq_true, ↓reduceIte] at hok; omega
                      · have hne1 : ((etype i1).2.1 == a) = false := beq_false_of_ne (by omega); dsimp only [otherK] at hok; simp only [hne1, h2a, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hok; omega
                      · have hne1 : ((etype i1).2.1 == a) = false := beq_false_of_ne (by omega); have hne2 : ((etype i2).2.1 == a) = false := beq_false_of_ne (by omega); dsimp only [otherK] at hok; simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hok
                        exact Prod.ext (hi1'.1.trans hi2'.1.symm) (Prod.ext hok (h1a.trans h2a.symm))
                    exact congrArg Fin.val (b1_etype_inj ⟨i1, p1'.1⟩ ⟨i2, p2'.1⟩ he1)
                  let S : Finset V := I.image (fun i => yNode (otherK i))
                  have hS_sub : ∀ y' ∈ S, ∃ q ∈ (L1 M x).erase (pNode (br a)), y' ∈ B2 M x q := by
                    intro y' hy'; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy'
                    have p' := hI_props i hi
                    refine ⟨pNode (br (otherK i)), Finset.mem_erase.mpr ⟨hpNode_inj _ _ (by dsimp only [br]; split_ifs <;> omega) (by dsimp only [br]; split_ifs <;> omega) (by dsimp only [br]; split_ifs <;> omega) (by dsimp only [br]; split_ifs <;> omega) p'.2.2.2.1, hpNode_L1 _ (by dsimp only [br]; split_ifs <;> omega) (by dsimp only [br]; split_ifs <;> omega)⟩, hyNode_B2 _ p'.2.1 p'.2.2.1⟩
                  have hsum_S : ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && covers (4, a, b) i then val i else 0) =
                      ∑ y' ∈ S, E_uv (yNode a) y' := by
                    rw [← Finset.sum_filter, Finset.sum_image (f := fun y' => E_uv (yNode a) y') hI_inj]
                    exact Finset.sum_congr rfl fun i hi => (hI_props i hi).2.2.2.2
                  have hcap := b1_yAllCap tri no4 no8 (hpNode_L1 (br a) (by dsimp only [br]; split_ifs <;> omega) (by dsimp only [br]; split_ifs <;> omega))
                    (hyNode_B2 a ha1 ha2) S hS_sub
                  have hq_le : ∀ q, 1 ≤ q → q ≤ 4 → q ≠ br a → (S ∩ B2 M x (pNode q)).card ≤ countYQ m a q := by
                    intro q hq1 hq2 hqa
                    let Iq : Finset Nat := (Finset.range 88).filter (fun i => ((m / 2 ^ i) % 2 == 1) && covers (3, a, q) i)
                    have hIq_card : Iq.card = countYQ m a q :=
                      b1_card_filter_range 88 (fun i => ((m / 2 ^ i) % 2 == 1) && covers (3, a, q) i)
                    have hsub : S ∩ B2 M x (pNode q) ⊆ Iq.image (fun i => yNode (otherK i)) := by
                      intro y hy
                      obtain ⟨hyS, hyq⟩ := mem_inter.mp hy; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hyS
                      have p' := hI_props i hi
                      have hbrq : br (otherK i) = q := by
                        by_contra hne
                        exact Finset.disjoint_left.mp
                          (B2_pairwiseDisjoint no4 x (hpNode_L1 (br (otherK i)) (by dsimp only [br]; split_ifs <;> omega) (by dsimp only [br]; split_ifs <;> omega))
                            (hpNode_L1 q hq1 hq2) (hpNode_inj _ _ (by dsimp only [br]; split_ifs <;> omega) (by dsimp only [br]; split_ifs <;> omega) hq1 hq2 hne))
                          (hyNode_B2 _ p'.2.1 p'.2.2.1) hyq
                      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr p'.1, ?_⟩, rfl⟩
                      have hi' := (Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hi).2
                      refine (Bool.and_eq_true _ _).mpr ⟨hi'.1, ?_⟩
                      have h4' := hi'.2; dsimp [covers] at h4' ⊢
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h4' ⊢
                      refine ⟨h4'.1, ?_⟩
                      rcases h4'.2 with h1 | h1
                      · exact Or.inl ⟨h1, by dsimp [otherK] at hbrq; simp [h1] at hbrq; exact hbrq⟩
                      · have hne : (etype i).2.1 ≠ a := by have := (ht_props i p'.1).1 h4'.1; omega
                        exact Or.inr ⟨h1, by dsimp [otherK] at hbrq; simp [hne] at hbrq; exact hbrq⟩
                    exact le_trans (card_le_card hsub) (le_trans Finset.card_image_le (le_of_eq hIq_card))
                  have hsum_er : ∑ q ∈ (L1 M x).erase (pNode (br a)), ((S ∩ B2 M x q).card - 1) ≤
                      ([1, 2, 3, 4].filter (fun q => q != br a)).foldl (fun acc q => acc + (countYQ m a q - 1)) 0 := by
                    have hbr_cases : br a = 1 ∨ br a = 2 ∨ br a = 3 ∨ br a = 4 := by dsimp only [br]; split_ifs <;> omega
                    rcases hbr_cases with h | h | h | h <;> rw [h]
                    · have her : (L1 M x).erase (pNode 1) = {p2, p3, p4} := by
                        rw [hL1]; ext v; simp only [pNode, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                        exact ⟨fun ⟨hne, h'⟩ => by rcases h' with rfl | rfl | rfl | rfl; exact (hne rfl).elim; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl),
                          fun h' => by rcases h' with rfl | rfl | rfl; exact ⟨h12.symm, Or.inr (Or.inl rfl)⟩; exact ⟨h13.symm, Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨h14.symm, Or.inr (Or.inr (Or.inr rfl))⟩⟩
                      have hfl : [1, 2, 3, 4].filter (fun q => q != 1) = [2, 3, 4] := by decide
                      rw [her, hfl]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, h23, h24, h34, or_self, not_false_eq_true]; dsimp only [List.foldl]
                      have c2 := hq_le 2 (by omega) (by omega) (by omega)
                      have c3 := hq_le 3 (by omega) (by omega) (by omega)
                      have c4 := hq_le 4 (by omega) (by omega) (by omega)
                      simp only [pNode] at c2 c3 c4; omega
                    · have her : (L1 M x).erase (pNode 2) = {p1, p3, p4} := by
                        rw [hL1]; ext v; simp only [pNode, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                        exact ⟨fun ⟨hne, h'⟩ => by rcases h' with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact (hne rfl).elim; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl),
                          fun h' => by rcases h' with rfl | rfl | rfl; exact ⟨h12, Or.inl rfl⟩; exact ⟨h23.symm, Or.inr (Or.inr (Or.inl rfl))⟩; exact ⟨h24.symm, Or.inr (Or.inr (Or.inr rfl))⟩⟩
                      have hfl : [1, 2, 3, 4].filter (fun q => q != 2) = [1, 3, 4] := by decide
                      rw [her, hfl]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, h13, h14, h34, or_self, not_false_eq_true]; dsimp only [List.foldl]
                      have c1 := hq_le 1 (by omega) (by omega) (by omega)
                      have c3 := hq_le 3 (by omega) (by omega) (by omega)
                      have c4 := hq_le 4 (by omega) (by omega) (by omega)
                      simp only [pNode] at c1 c3 c4; omega
                    · have her : (L1 M x).erase (pNode 3) = {p1, p2, p4} := by
                        rw [hL1]; ext v; simp only [pNode, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                        exact ⟨fun ⟨hne, h'⟩ => by rcases h' with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact (hne rfl).elim; exact Or.inr (Or.inr rfl),
                          fun h' => by rcases h' with rfl | rfl | rfl; exact ⟨h13, Or.inl rfl⟩; exact ⟨h23, Or.inr (Or.inl rfl)⟩; exact ⟨h34.symm, Or.inr (Or.inr (Or.inr rfl))⟩⟩
                      have hfl : [1, 2, 3, 4].filter (fun q => q != 3) = [1, 2, 4] := by decide
                      rw [her, hfl]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, h12, h14, h24, or_self, not_false_eq_true]; dsimp only [List.foldl]
                      have c1 := hq_le 1 (by omega) (by omega) (by omega)
                      have c2 := hq_le 2 (by omega) (by omega) (by omega)
                      have c4 := hq_le 4 (by omega) (by omega) (by omega)
                      simp only [pNode] at c1 c2 c4; omega
                    · have her : (L1 M x).erase (pNode 4) = {p1, p2, p3} := by
                        rw [hL1]; ext v; simp only [pNode, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                        exact ⟨fun ⟨hne, h'⟩ => by rcases h' with rfl | rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact (hne rfl).elim,
                          fun h' => by rcases h' with rfl | rfl | rfl; exact ⟨h14, Or.inl rfl⟩; exact ⟨h24, Or.inr (Or.inl rfl)⟩; exact ⟨h34, Or.inr (Or.inr (Or.inl rfl))⟩⟩
                      have hfl : [1, 2, 3, 4].filter (fun q => q != 4) = [1, 2, 3] := by decide
                      rw [her, hfl]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, h12, h13, h23, or_self, not_false_eq_true]; dsimp only [List.foldl]
                      have c1 := hq_le 1 (by omega) (by omega) (by omega)
                      have c2 := hq_le 2 (by omega) (by omega) (by omega)
                      have c3 := hq_le 3 (by omega) (by omega) (by omega)
                      simp only [pNode] at c1 c2 c3; omega
                  rw [hsum_S]; dsimp [rhs]
                  have hc3 := hc3cap_le a ha1 ha2
                  exact le_trans hcap (Nat.add_le_add hc3 hsum_er)
                · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i hi => ?_)) (Nat.zero_le _)
                  have hfalse : covers (4, a, b) i = false := by
                    by_contra htrue
                    have hct : covers (4, a, b) i = true := Bool.eq_true_of_not_eq_false htrue
                    dsimp [covers] at hct
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hct
                    have := (ht_props i (Finset.mem_range.mp hi)).1 hct.1
                    rcases hct.2 with rfl | rfl <;> omega
                  simp [hfalse]
              · refine le_trans (le_of_eq (Finset.sum_eq_zero fun i _ => ?_)) (Nat.zero_le _)
                simp [covers, h0, h1, h2, h3, h4]
    rw [hsum_eq]
    calc ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && ds.any (fun dc => covers dc i) then val i else 0)
        ≤ (ds.map (fun dc => ∑ i ∈ Finset.range 88, (if ((m / 2 ^ i) % 2 == 1) && covers dc i then val i else 0))).foldl (· + ·) 0 :=
          b1_sum_any_le_foldl (Finset.range 88) ds covers val m
      _ ≤ (ds.map (rhs m)).foldl (· + ·) 0 := b1_foldl_add_le_of_dual ds _ _ (fun d _ => hsingle d)
      _ ≤ 6 := hrhs_le


private lemma b1_sorted_bound
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hse2 : 2 ≤ (E_coll M x w).card) (hse4 : (E_coll M x w).card ≤ 4)
    (hspread : ∀ p ∈ ({p1, p2, p3} : Finset V), ∃ u ∈ E_coll M x w, ∀ y ∈ B2 M x p, ¬ M.Adj u y)
    (h32 : (E_br_coll M x w p3).card ≤ (E_br_coll M x w p2).card)
    (h21 : (E_br_coll M x w p2).card ≤ (E_br_coll M x w p1).card) :
    E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
    E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
    e3_w M x w p4 + e3_extra M x w ≤ 6 := by
  have ⟨hpart1, _, hpart3, hpart4, hpart5, _⟩ :=
    theta3_extra_structure reg tri no4 no8 hw hdw hp1 hp2 hp3 hp4
      h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3
  have hE2_pos : 1 ≤ (E_br_coll M x w p2).card := by
    by_contra h0
    have hE2_0 : (E_br_coll M x w p2).card = 0 := by omega
    have hE3_0 : (E_br_coll M x w p3).card = 0 := by omega
    have hE1_eq : (E_br_coll M x w p1).card = (E_coll M x w).card := by omega
    have hsub : E_br_coll M x w p1 ⊆ E_coll M x w := Finset.filter_subset _ _
    have heq : E_br_coll M x w p1 = E_coll M x w := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨u, huE, huno⟩ := hspread p1 (by simp)
    rw [← heq] at huE
    obtain ⟨y, hy, huy⟩ := (mem_filter.mp huE).2
    exact huno y hy huy
  have hE1_pos : 1 ≤ (E_br_coll M x w p1).card := by omega
  have hE3_le1 : (E_br_coll M x w p3).card ≤ 1 := by omega
  have hex_ac : ∀ pi ∈ ({p1, p2, p3} : Finset V), ∀ zi ∈ B2 M x pi, M.Adj w zi →
      ∀ u ∈ E_br_coll M x w pi,
      ∃ a ∈ (B2 M x pi).erase zi, ∃ c ∈ B2 M x p4, M.Adj u a ∧ M.Adj u c := by
    intro pi hpi zi hzi hwzi u hu
    have huE : u ∈ E_coll M x w := (mem_filter.mp hu).1
    obtain ⟨_, ⟨c, hc, huc⟩, hbr⟩ := hpart1 u huE
    have hnot_other : ∀ pj ∈ ({p1, p2, p3} : Finset V), pj ≠ pi → ∀ y ∈ B2 M x pj, ¬ M.Adj u y := by
      intro pj hpj hpji y hy huy
      have hupj : u ∈ E_br_coll M x w pj := mem_filter.mpr ⟨huE, y, hy, huy⟩
      exact hpji (hpart4 u huE u huE c hc huc huc pj hpj pi hpi hupj hu)
    rcases hbr with ⟨a, ha, hua⟩ | ⟨a, ha, hua⟩ | ⟨a, ha, hua⟩
    · have hp_eq : pi = p1 := by
        by_contra hne; exact hnot_other p1 (by simp) (Ne.symm hne) a (mem_erase.mp ha).2 hua
      subst hp_eq
      have hz_eq : zi = z1 := L3_at_most_one_in_B2 no4 hp1 hw hzi hz1 hwzi hwz1
      subst hz_eq; exact ⟨a, ha, c, hc, hua, huc⟩
    · have hp_eq : pi = p2 := by
        by_contra hne; exact hnot_other p2 (by simp) (Ne.symm hne) a (mem_erase.mp ha).2 hua
      subst hp_eq
      have hz_eq : zi = z2 := L3_at_most_one_in_B2 no4 hp2 hw hzi hz2 hwzi hwz2
      subst hz_eq; exact ⟨a, ha, c, hc, hua, huc⟩
    · have hp_eq : pi = p3 := by
        by_contra hne; exact hnot_other p3 (by simp) (Ne.symm hne) a (mem_erase.mp ha).2 hua
      subst hp_eq
      have hz_eq : zi = z3 := L3_at_most_one_in_B2 no4 hp3 hw hzi hz3 hwzi hwz3
      subst hz_eq; exact ⟨a, ha, c, hc, hua, huc⟩
  obtain ⟨u0, hu0_br⟩ := Finset.card_pos.mp hE1_pos
  obtain ⟨u1, hu1_br⟩ := Finset.card_pos.mp hE2_pos
  have hu0 : u0 ∈ E_coll M x w := (mem_filter.mp hu0_br).1
  have hu1 : u1 ∈ E_coll M x w := (mem_filter.mp hu1_br).1
  obtain ⟨a1, ha1_er, c1, hc1, hu0a1, hu0c1⟩ := hex_ac p1 (by simp) z1 hz1 hwz1 u0 hu0_br
  obtain ⟨a2, ha2_er, c2, hc2, hu1a2, hu1c2⟩ := hex_ac p2 (by simp) z2 hz2 hwz2 u1 hu1_br
  have ha1 : a1 ∈ B2 M x p1 := (mem_erase.mp ha1_er).2
  have hz1a1 : z1 ≠ a1 := (mem_erase.mp ha1_er).1.symm
  have ha2 : a2 ∈ B2 M x p2 := (mem_erase.mp ha2_er).2
  have hz2a2 : z2 ≠ a2 := (mem_erase.mp ha2_er).1.symm
  have hc1c2 : c1 ≠ c2 := fun h => h12 (hpart4 u0 hu0 u1 hu1 c1 hc1 hu0c1 (h ▸ hu1c2) p1 (by simp) p2 (by simp) hu0_br hu1_br)
  obtain ⟨b1, hB1, hz1b1, ha1b1⟩ := b1_card_three_decompose2 (card_B2 reg hp1) hz1 ha1 hz1a1
  obtain ⟨b2, hB2, hz2b2, ha2b2⟩ := b1_card_three_decompose2 (card_B2 reg hp2) hz2 ha2 hz2a2
  obtain ⟨c3, hB4, hc1c3, hc2c3⟩ := b1_card_three_decompose2 (card_B2 reg hp4) hc1 hc2 hc1c2
  have hb1 : b1 ∈ B2 M x p1 := by rw [hB1]; simp
  have hb2 : b2 ∈ B2 M x p2 := by rw [hB2]; simp
  have hc3 : c3 ∈ B2 M x p4 := by rw [hB4]; simp
  have hB3_ex : ∃ a3 b3, B2 M x p3 = {z3, a3, b3} ∧ z3 ≠ a3 ∧ z3 ≠ b3 ∧ a3 ≠ b3 ∧
      ∀ u ∈ E_br_coll M x w p3, M.Adj u a3 ∧ M.Adj u c3 := by
    by_cases hE3 : (E_br_coll M x w p3).Nonempty
    · obtain ⟨u3', hu3'_br⟩ := hE3
      obtain ⟨a3, ha3_er, c', hc', hu3'a3, hu3'c'⟩ := hex_ac p3 (by simp) z3 hz3 hwz3 u3' hu3'_br
      have hc'3 : c' = c3 := by
        rw [hB4] at hc'; simp only [mem_insert, mem_singleton] at hc'
        rcases hc' with hce | hce | hce
        · rw [hce] at hu3'c'; exact (h13 (hpart4 u0 hu0 u3' (mem_filter.mp hu3'_br).1 c1 hc1 hu0c1 hu3'c' p1 (by simp) p3 (by simp) hu0_br hu3'_br)).elim
        · rw [hce] at hu3'c'; exact (h23 (hpart4 u1 hu1 u3' (mem_filter.mp hu3'_br).1 c2 hc2 hu1c2 hu3'c' p2 (by simp) p3 (by simp) hu1_br hu3'_br)).elim
        · exact hce
      subst hc'3
      obtain ⟨b3, hB3, hz3b3, ha3b3⟩ := b1_card_three_decompose2 (card_B2 reg hp3) hz3 (mem_erase.mp ha3_er).2 (mem_erase.mp ha3_er).1.symm
      refine ⟨a3, b3, hB3, (mem_erase.mp ha3_er).1.symm, hz3b3, ha3b3, fun u hu => ?_⟩
      have h1 := Finset.card_eq_one.mp (by have := Finset.card_pos.mpr ⟨u3', hu3'_br⟩; omega : (E_br_coll M x w p3).card = 1)
      obtain ⟨v, hv⟩ := h1
      have hu_eq : u = u3' := by rw [hv, mem_singleton] at hu hu3'_br; exact hu.trans hu3'_br.symm
      subst hu_eq; exact ⟨hu3'a3, hu3'c'⟩
    · obtain ⟨a3, b3, hB3, hz3a3, hz3b3, ha3b3⟩ := b1_card_three_decompose (card_B2 reg hp3) hz3
      exact ⟨a3, b3, hB3, hz3a3, hz3b3, ha3b3, fun u hu => (hE3 ⟨u, hu⟩).elim⟩
  obtain ⟨a3, b3, hB3, hz3a3, hz3b3, ha3b3, hE3_hit⟩ := hB3_ex
  have ha3 : a3 ∈ B2 M x p3 := by rw [hB3]; simp
  have hE_mem_br : ∀ u ∈ E_coll M x w, u ∈ E_br_coll M x w p1 ∨ u ∈ E_br_coll M x w p2 ∨ u ∈ E_br_coll M x w p3 := by
    intro u hu
    obtain ⟨_, _, hbr⟩ := hpart1 u hu
    rcases hbr with ⟨a, ha, hua⟩ | ⟨a, ha, hua⟩ | ⟨a, ha, hua⟩
    · exact Or.inl (mem_filter.mpr ⟨hu, a, (mem_erase.mp ha).2, hua⟩)
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hu, a, (mem_erase.mp ha).2, hua⟩))
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hu, a, (mem_erase.mp ha).2, hua⟩))
  let pickSlot (y1 y2 : V) : Option V :=
    if h : ∃ u ∈ E_coll M x w, M.Adj u y1 ∧ M.Adj u y2 then some (Classical.choose h) else none
  have hpick_spec : ∀ y1 y2 u, pickSlot y1 y2 = some u → u ∈ E_coll M x w ∧ M.Adj u y1 ∧ M.Adj u y2 := by
    intro y1 y2 u h
    dsimp [pickSlot] at h
    split_ifs at h with hex
    · injection h with hu; rw [← hu]; exact Classical.choose_spec hex
  have hpick_hit : ∀ y1 y2, y1 ≠ y2 → ∀ u ∈ E_coll M x w, M.Adj u y1 → M.Adj u y2 → pickSlot y1 y2 = some u := by
    intro y1 y2 hy12 u hu h1 h2
    have hex : ∃ v ∈ E_coll M x w, M.Adj v y1 ∧ M.Adj v y2 := ⟨u, hu, h1, h2⟩
    dsimp [pickSlot]; rw [dif_pos hex]; congr 1
    have hsp := Classical.choose_spec hex
    exact b1_unique_coll_pair no4 hy12 hsp.2.1 hsp.2.2 h1 h2
  have ha1c3 : a1 ≠ c3 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp4 h14) ha1 (h ▸ hc3)
  have hb1c1 : b1 ≠ c1 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp4 h14) hb1 (h ▸ hc1)
  have hb2c2 : b2 ≠ c2 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp4 h24) hb2 (h ▸ hc2)
  have ha2c3 : a2 ≠ c3 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp4 h24) ha2 (h ▸ hc3)
  have ha3c3 : a3 ≠ c3 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp3 hp4 h34) ha3 (h ▸ hc3)
  have ha1c1 : a1 ≠ c1 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp1 hp4 h14) ha1 (h ▸ hc1)
  have ha2c2 : a2 ≠ c2 := fun h => Finset.disjoint_left.mp (B2_pairwiseDisjoint no4 x hp2 hp4 h24) ha2 (h ▸ hc2)
  by_cases hE2_c3 : ∃ u ∈ E_br_coll M x w p2, M.Adj u c3
  · obtain ⟨u2_swap, hu2s_br, hu2s_c3⟩ := hE2_c3
    have hu2s : u2_swap ∈ E_coll M x w := (mem_filter.mp hu2s_br).1
    have hL1' : L1 M x = {p2, p1, p3, p4} := by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    have hB4' : B2 M x p4 = {c2, c1, c3} := by rw [hB4]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    have hbound := b1_canon_bound reg tri no4 no5 no8 no16
      (pickSlot a2 c3) none (pickSlot b1 c1) none
      hw hdw hp2 hp1 hp3 hp4 h12.symm h23 h24 h13 h14 h34 hL1'
      hB2 hz2a2 hz2b2 ha2b2 hB1 hz1a1 hz1b1 ha1b1 hB3 hz3a3 hz3b3 ha3b3 hB4' hc1c2.symm hc2c3 hc1c3
      hwz2 hwz1 hwz3 hu1 hu1a2 hu1c2 hu0 hu0a1 hu0c1
      (hpick_spec a2 c3) (fun _ h => nomatch h) (hpick_spec b1 c1) (fun _ h => nomatch h)
      (by simp) (by simp) (by
        intro u huE
        rcases hE_mem_br u huE with h1 | h2 | h3
        · obtain ⟨a, ha_er, c, hc, hua, huc⟩ := hex_ac p1 (by simp) z1 hz1 hwz1 u h1
          have hcc1 : c = c1 := by
            rw [hB4] at hc; simp only [mem_insert, mem_singleton] at hc
            rcases hc with hce | hce | hce
            · exact hce
            · rw [hce] at huc; exact (h12 (hpart4 u huE u1 hu1 c2 hc2 huc hu1c2 p1 (by simp) p2 (by simp) h1 hu1_br)).elim
            · rw [hce] at huc; exact (h12 (hpart4 u huE u2_swap hu2s c3 hc3 huc hu2s_c3 p1 (by simp) p2 (by simp) h1 hu2s_br)).elim
          rw [hcc1] at huc
          have ha_mem := (mem_erase.mp ha_er).2
          rw [hB1] at ha_mem; simp only [mem_insert, mem_singleton] at ha_mem
          rcases ha_mem with hae | hae | hae
          · exact ((mem_erase.mp ha_er).1 hae).elim
          · rw [hae] at hua; exact Or.inr (Or.inl (b1_unique_coll_pair no4 ha1c1 hua huc hu0a1 hu0c1))
          · rw [hae] at hua; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpick_hit b1 c1 hb1c1 u huE hua huc)))))
        · obtain ⟨a, ha_er, c, hc, hua, huc⟩ := hex_ac p2 (by simp) z2 hz2 hwz2 u h2
          have ha_mem := (mem_erase.mp ha_er).2
          rw [hB2] at ha_mem; simp only [mem_insert, mem_singleton] at ha_mem
          rw [hB4] at hc; simp only [mem_insert, mem_singleton] at hc
          rcases hc with hce | hce | hce
          · rw [hce] at huc; exact (h12 (hpart4 u0 hu0 u huE c1 hc1 hu0c1 huc p1 (by simp) p2 (by simp) hu0_br h2)).elim
          · rw [hce] at huc
            rcases ha_mem with hae | hae | hae
            · exact ((mem_erase.mp ha_er).1 hae).elim
            · rw [hae] at hua; exact Or.inl (b1_unique_coll_pair no4 ha2c2 hua huc hu1a2 hu1c2)
            · rw [hae] at hua
              obtain ⟨a', ha'_er, _, _, hu2sa', _⟩ := hex_ac p2 (by simp) z2 hz2 hwz2 u2_swap hu2s_br
              have ha2_eq : a' = a2 := by
                rcases hpart5 p2 (by simp) u1 hu1_br u2_swap hu2s_br a2 ha2 a' (mem_erase.mp ha'_er).2 c2 hc2 c3 hc3 hu1a2 hu1c2 hu2sa' hu2s_c3 with h | h
                · exact h.symm
                · exact (hc2c3 h).elim
              rw [ha2_eq] at hu2sa'
              rcases hpart5 p2 (by simp) u h2 u2_swap hu2s_br b2 hb2 a2 ha2 c2 hc2 c3 hc3 hua huc hu2sa' hu2s_c3 with h | h
              · exact (ha2b2 h.symm).elim
              · exact (hc2c3 h).elim
          · rw [hce] at huc
            rcases ha_mem with hae | hae | hae
            · exact ((mem_erase.mp ha_er).1 hae).elim
            · rw [hae] at hua; exact Or.inr (Or.inr (Or.inl (hpick_hit a2 c3 ha2c3 u huE hua huc)))
            · rw [hae] at hua
              rcases hpart5 p2 (by simp) u1 hu1_br u h2 a2 ha2 b2 hb2 c2 hc2 c3 hc3 hu1a2 hu1c2 hua huc with h | h
              · exact (ha2b2 h).elim
              · exact (hc2c3 h).elim
        · have ⟨_, huc3⟩ := hE3_hit u h3
          exact (h23 (hpart4 u2_swap hu2s u huE c3 hc3 hu2s_c3 huc3 p2 (by simp) p3 (by simp) hu2s_br h3)).elim)
    rw [E_br_symm no4 hp2 hp1] at hbound; omega
  · push Not at hE2_c3
    have hno23 : ¬ ((pickSlot a1 c3).isSome ∧ (pickSlot b1 c1).isSome) := by
      rintro ⟨h2, h3⟩
      obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp h2
      obtain ⟨v3, hv3⟩ := Option.isSome_iff_exists.mp h3
      have ⟨hv2E, hv2a, hv2c⟩ := hpick_spec a1 c3 v2 hv2
      have ⟨hv3E, hv3b, hv3c⟩ := hpick_spec b1 c1 v3 hv3
      have hv2_br : v2 ∈ E_br_coll M x w p1 := mem_filter.mpr ⟨hv2E, a1, ha1, hv2a⟩
      have hv3_br : v3 ∈ E_br_coll M x w p1 := mem_filter.mpr ⟨hv3E, b1, hb1, hv3b⟩
      rcases hpart5 p1 (by simp) v2 hv2_br v3 hv3_br a1 ha1 b1 hb1 c3 hc3 c1 hc1 hv2a hv2c hv3b hv3c with h | h
      · exact ha1b1 h
      · exact hc1c3 h.symm
    have hno25 : ¬ ((pickSlot a1 c3).isSome ∧ (pickSlot a3 c3).isSome) := by
      rintro ⟨h2, h5⟩
      obtain ⟨v2, hv2⟩ := Option.isSome_iff_exists.mp h2
      obtain ⟨v5, hv5⟩ := Option.isSome_iff_exists.mp h5
      have ⟨hv2E, hv2a, hv2c⟩ := hpick_spec a1 c3 v2 hv2
      have ⟨hv5E, hv5a, hv5c⟩ := hpick_spec a3 c3 v5 hv5
      have hv2_br : v2 ∈ E_br_coll M x w p1 := mem_filter.mpr ⟨hv2E, a1, ha1, hv2a⟩
      have hv5_br : v5 ∈ E_br_coll M x w p3 := mem_filter.mpr ⟨hv5E, a3, ha3, hv5a⟩
      exact h13 (hpart4 v2 hv2E v5 hv5E c3 hc3 hv2c hv5c p1 (by simp) p3 (by simp) hv2_br hv5_br)
    exact b1_canon_bound reg tri no4 no5 no8 no16
      (pickSlot a1 c3) (pickSlot b1 c1) (pickSlot b2 c2) (pickSlot a3 c3)
      hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1
      hB1 hz1a1 hz1b1 ha1b1 hB2 hz2a2 hz2b2 ha2b2 hB3 hz3a3 hz3b3 ha3b3 hB4 hc1c2 hc1c3 hc2c3
      hwz1 hwz2 hwz3 hu0 hu0a1 hu0c1 hu1 hu1a2 hu1c2
      (hpick_spec a1 c3) (hpick_spec b1 c1) (hpick_spec b2 c2) (hpick_spec a3 c3)
      hno23 hno25 (by
        intro u huE
        rcases hE_mem_br u huE with h1 | h2 | h3
        · obtain ⟨a, ha_er, c, hc, hua, huc⟩ := hex_ac p1 (by simp) z1 hz1 hwz1 u h1
          have ha_mem := (mem_erase.mp ha_er).2
          rw [hB1] at ha_mem; simp only [mem_insert, mem_singleton] at ha_mem
          rw [hB4] at hc; simp only [mem_insert, mem_singleton] at hc
          rcases hc with hce | hce | hce
          · rw [hce] at huc
            rcases ha_mem with hae | hae | hae
            · exact ((mem_erase.mp ha_er).1 hae).elim
            · rw [hae] at hua; exact Or.inl (b1_unique_coll_pair no4 ha1c1 hua huc hu0a1 hu0c1)
            · rw [hae] at hua; exact Or.inr (Or.inr (Or.inr (Or.inl (hpick_hit b1 c1 hb1c1 u huE hua huc))))
          · rw [hce] at huc; exact (h12 (hpart4 u huE u1 hu1 c2 hc2 huc hu1c2 p1 (by simp) p2 (by simp) h1 hu1_br)).elim
          · rw [hce] at huc
            rcases ha_mem with hae | hae | hae
            · exact ((mem_erase.mp ha_er).1 hae).elim
            · rw [hae] at hua; exact Or.inr (Or.inr (Or.inl (hpick_hit a1 c3 ha1c3 u huE hua huc)))
            · rw [hae] at hua
              rcases hpart5 p1 (by simp) u0 hu0_br u h1 a1 ha1 b1 hb1 c1 hc1 c3 hc3 hu0a1 hu0c1 hua huc with h | h
              · exact (ha1b1 h).elim
              · exact (hc1c3 h).elim
        · obtain ⟨a, ha_er, c, hc, hua, huc⟩ := hex_ac p2 (by simp) z2 hz2 hwz2 u h2
          have ha_mem := (mem_erase.mp ha_er).2
          rw [hB2] at ha_mem; simp only [mem_insert, mem_singleton] at ha_mem
          rw [hB4] at hc; simp only [mem_insert, mem_singleton] at hc
          rcases hc with hce | hce | hce
          · rw [hce] at huc; exact (h12 (hpart4 u0 hu0 u huE c1 hc1 hu0c1 huc p1 (by simp) p2 (by simp) hu0_br h2)).elim
          · rw [hce] at huc
            rcases ha_mem with hae | hae | hae
            · exact ((mem_erase.mp ha_er).1 hae).elim
            · rw [hae] at hua; exact Or.inr (Or.inl (b1_unique_coll_pair no4 ha2c2 hua huc hu1a2 hu1c2))
            · rw [hae] at hua; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpick_hit b2 c2 hb2c2 u huE hua huc)))))
          · rw [hce] at huc; exact (hE2_c3 u h2 huc).elim
        · have ⟨hua3, huc3⟩ := hE3_hit u h3
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hpick_hit a3 c3 ha3c3 u huE hua3 huc3))))))

/-- Regime B1 bound for Θ(3,3,3): when 2 ≤ |E_coll| ≤ 4 and collisions are spread across
    at least 2 Θ-branches (expressed via hspread), the total cross-branch + w + extra L3 edge
    count is at most 6. -/
private lemma theta3_B1_e3_bound
    (reg : M.IsRegularOfDegree 4)
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w p1 p2 p3 p4 z1 z2 z3 : V}
    (hw : w ∈ L3 M x) (hdw : d2 M x w = 3)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x) (hp3 : p3 ∈ L1 M x) (hp4 : p4 ∈ L1 M x)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hL1 : L1 M x = {p1, p2, p3, p4})
    (hz1 : z1 ∈ B2 M x p1) (hz2 : z2 ∈ B2 M x p2) (hz3 : z3 ∈ B2 M x p3)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2) (hwz3 : M.Adj w z3)
    (hse2 : 2 ≤ (E_coll M x w).card) (hse4 : (E_coll M x w).card ≤ 4)
    (hspread : ∀ p ∈ ({p1, p2, p3} : Finset V), ∃ u ∈ E_coll M x w, ∀ y ∈ B2 M x p, ¬ M.Adj u y) :
    E_br M x p1 p2 + E_br M x p1 p3 + E_br M x p1 p4 +
    E_br M x p2 p3 + E_br M x p2 p4 + E_br M x p3 p4 +
    e3_w M x w p4 + e3_extra M x w ≤ 6 := by
  set n1 := (E_br_coll M x w p1).card
  set n2 := (E_br_coll M x w p2).card
  set n3 := (E_br_coll M x w p3).card
  by_cases h12' : n2 ≤ n1
  · by_cases h23' : n3 ≤ n2
    · exact b1_sorted_bound reg tri no4 no5 no8 no16 hw hdw hp1 hp2 hp3 hp4
        h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3 hse2 hse4 hspread h23' h12'
    · by_cases h13' : n3 ≤ n1
      · have h := b1_sorted_bound reg tri no4 no5 no8 no16 hw hdw hp1 hp3 hp2 hp4
          h13 h12 h14 h23.symm h34 h24 (by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hz1 hz3 hz2 hwz1 hwz3 hwz2
          hse2 hse4 (fun p hp => hspread p (by simp only [mem_insert, mem_singleton] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp)) (by omega) h13'
        rw [E_br_symm no4 hp3 hp2] at h; omega
      · have h := b1_sorted_bound reg tri no4 no5 no8 no16 hw hdw hp3 hp1 hp2 hp4
          h13.symm h23.symm h34 h12 h14 h24 (by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hz3 hz1 hz2 hwz3 hwz1 hwz2
          hse2 hse4 (fun p hp => hspread p (by simp only [mem_insert, mem_singleton] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp)) h12' (by omega)
        rw [E_br_symm no4 hp3 hp1, E_br_symm no4 hp3 hp2] at h; omega
  · by_cases h13' : n3 ≤ n1
    · have h := b1_sorted_bound reg tri no4 no5 no8 no16 hw hdw hp2 hp1 hp3 hp4
        h12.symm h23 h24 h13 h14 h34 (by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hz2 hz1 hz3 hwz2 hwz1 hwz3
        hse2 hse4 (fun p hp => hspread p (by simp only [mem_insert, mem_singleton] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp)) h13' (by omega)
      rw [E_br_symm no4 hp2 hp1] at h; omega
    · by_cases h23' : n3 ≤ n2
      · have h := b1_sorted_bound reg tri no4 no5 no8 no16 hw hdw hp2 hp3 hp1 hp4
          h23 h12.symm h24 h13.symm h34 h14 (by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hz2 hz3 hz1 hwz2 hwz3 hwz1
          hse2 hse4 (fun p hp => hspread p (by simp only [mem_insert, mem_singleton] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp)) (by omega) h23'
        rw [E_br_symm no4 hp2 hp1, E_br_symm no4 hp3 hp1] at h; omega
      · have h := b1_sorted_bound reg tri no4 no5 no8 no16 hw hdw hp3 hp2 hp1 hp4
          h23.symm h13.symm h34 h12.symm h24 h14 (by rw [hL1]; ext v; simp only [mem_insert, mem_singleton]; constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)) hz3 hz2 hz1 hwz3 hwz2 hwz1
          hse2 hse4 (fun p hp => hspread p (by simp only [mem_insert, mem_singleton] at hp ⊢; rcases hp with rfl | rfl | rfl <;> simp)) (by omega) (by omega)
        rw [E_br_symm no4 hp3 hp2, E_br_symm no4 hp3 hp1, E_br_symm no4 hp2 hp1] at h; omega

end Theta3B1

open SimpleGraph Finset
open scoped Classical

-- H2 (B1) wrapper for the C9-tail 4-hypothesis reduction T.R1 (Sevro, SEV-49).
-- Turns the reduction's self-contained let-bindings back into the shared defs
-- (definitionally equal) and applies Aslan's theta3_B1_e3_bound.
-- Expects the shared defs and theta3_B1_e3_bound in the same file (the B1 lemma is private).
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ M _ hreg htri hno4 hno5 hno8 hno16
  intro x w p1 p2 p3 p4 z1 z2 z3
  dsimp only
  intro hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1 hz1 hz2 hz3 hwz1 hwz2 hwz3 hse2 hse4 hspread
  exact theta3_B1_e3_bound hreg htri hno4 hno5 hno8 hno16
    hw hdw hp1 hp2 hp3 hp4 h12 h13 h14 h23 h24 h34 hL1
    hz1 hz2 hz3 hwz1 hwz2 hwz3 hse2 hse4 hspread

import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- PROVENANCE by Jay, 2027-01-01
-- Reduction Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos64.erdos_64.R2.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 (se0 bound: |E_coll| = 0 -> two_e3 <= 26)
-- Splits the se0 LP-certificate proof into 4 case-group children:
--   H1: case1_2b (case1, case2b_i, case2b_ii, case2a_noza_ew0)
--   H2: case2a_za0
--   H3: case2a_za1
--   H4: case2a_noza1
-- Keeps the graph-to-counts bridge (EO, Jay, Grace Piece A & L6, Marcellus Piece B) in the parent.

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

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

private noncomputable def L4 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : Finset V :=
  ((L3 M x).biUnion (fun y => M.neighborFinset y)) \ (L2 M x ∪ L3 M x)

private noncomputable def d2 (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) : ℕ :=
  (M.neighborFinset w ∩ L2 M x).card

private noncomputable def d3 (M : SimpleGraph V) [DecidableRel M.Adj] (x v : V) : ℕ :=
  (M.neighborFinset v ∩ L3 M x).card

private noncomputable def sL3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ w ∈ L3 M x, (d2 M x w - 1)

private noncomputable def two_e3 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ w ∈ L3 M x, (M.neighborFinset w ∩ L3 M x).card

private noncomputable def tL4 (M : SimpleGraph V) [DecidableRel M.Adj] (x : V) : ℕ :=
  ∑ v ∈ L4 M x, (d3 M x v - 1)

private noncomputable def C3 (M : SimpleGraph V) [DecidableRel M.Adj] (x y : V) : Finset V :=
  (L3 M x).filter fun w => M.Adj y w ∧ d2 M x w = 1

private noncomputable def B3 (M : SimpleGraph V) [DecidableRel M.Adj] (x p : V) : Finset V :=
  (B2 M x p).biUnion (C3 M x)

end SharedBallIdentity

-- ============================================================
-- Section 4 (Odysseus): ¬C5 consequences (e2 = 0, w ∈ L3, L3-L3 C5/C8 lemmas)
-- ============================================================

section C5AndThetaPole

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

end C5AndThetaPole

-- ============================================================
-- Section 7 (Odysseus): C16 helper & Complete Θ(3,3,3,3) (d2(w) = 4) Closure
-- ============================================================

section Theta4Closure

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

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

end Theta3Closure

open SimpleGraph Finset
open scoped Classical

namespace Theta333Se0Bridge

variable {V : Type} {M : SimpleGraph V}

lemma cycle_of_fn {k : ℕ} [NeZero k] (v : Fin k → V) (hinj : Function.Injective v)
    (hadj : ∀ i : Fin k, M.Adj (v i) (v (i + 1)))
    (hnum : ∀ i j : Fin k, (cycleGraph k).Adj i j → j = i + 1 ∨ i = j + 1) :
    cycleGraph k ⊑ M := by
  let hom : cycleGraph k →g M := ⟨v, fun {i j} h => by
    rcases hnum i j h with hj | hi
    · rw [hj]; exact hadj i
    · rw [hi]; exact (hadj j).symm⟩
  exact ⟨hom.toCopy hinj⟩

lemma no3_to_tri (no3 : ¬ cycleGraph 3 ⊑ M) :
    ∀ a b c : V, M.Adj a b → M.Adj b c → ¬ M.Adj c a := by
  intro a b c hab hbc hca
  apply no3
  let v : Fin 3 → V := ![a, b, c]
  have hinj : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
    · exact (hab.ne hij).elim
    · exact (hca.ne hij.symm).elim
    · exact (hab.ne hij.symm).elim
    · exact (hbc.ne hij).elim
    · exact (hca.ne hij).elim
    · exact (hbc.ne hij.symm).elim
  have hadj : ∀ i : Fin 3, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i <;> simpa [v] using ‹_›
  exact cycle_of_fn v hinj hadj (by decide)

lemma c5_of_5
    (no5 : ¬ cycleGraph 5 ⊑ M)
    {a0 a1 a2 a3 a4 : V}
    (e0 : M.Adj a0 a1) (e1 : M.Adj a1 a2) (e2 : M.Adj a2 a3)
    (e3 : M.Adj a3 a4) (e4 : M.Adj a4 a0)
    (t0 : a0 ≠ a2) (t1 : a1 ≠ a3) (t2 : a2 ≠ a4) (t3 : a3 ≠ a0) (t4 : a4 ≠ a1) : False := by
  let v : Fin 5 → V := ![a0, a1, a2, a3, a4]
  have hadj : ∀ i : Fin 5, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i <;> simpa [v] using ‹_›
  have hinj : Function.Injective v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
    all_goals first
      | exact (e0.ne hij).elim | exact (e0.ne hij.symm).elim
      | exact (e1.ne hij).elim | exact (e1.ne hij.symm).elim
      | exact (e2.ne hij).elim | exact (e2.ne hij.symm).elim
      | exact (e3.ne hij).elim | exact (e3.ne hij.symm).elim
      | exact (e4.ne hij).elim | exact (e4.ne hij.symm).elim
      | exact (t0 hij).elim | exact (t0 hij.symm).elim
      | exact (t1 hij).elim | exact (t1 hij.symm).elim
      | exact (t2 hij).elim | exact (t2 hij.symm).elim
      | exact (t3 hij).elim | exact (t3 hij.symm).elim
      | exact (t4 hij).elim | exact (t4 hij.symm).elim
  exact no5 (cycle_of_fn v hinj hadj (by decide))

variable [Fintype V] [DecidableRel M.Adj]


lemma d2_pos {x w : V} (hw : w ∈ L3 M x) : 1 ≤ d2 M x w := by
  have h1 := (mem_sdiff.mp hw).1
  obtain ⟨y, hy, hwy⟩ := mem_biUnion.mp h1
  exact Finset.card_pos.mpr ⟨y, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr
    ((M.mem_neighborFinset _ _).mp hwy).symm, hy⟩⟩

theorem theta333_se0_d2_eq_one
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hs : sL3 M x = 2) :
    ∀ u ∈ L3 M x, u ≠ w → d2 M x u = 1 := by
  have hsum : ∑ u ∈ (L3 M x).erase w, (d2 M x u - 1) = 0 := by
    have hsplit := Finset.add_sum_erase (L3 M x) (fun u => d2 M x u - 1) hw
    change d2 M x w - 1 + ∑ u ∈ (L3 M x).erase w, (d2 M x u - 1) = sL3 M x at hsplit
    omega
  intro u hu huw
  have h0 : d2 M x u - 1 = 0 :=
    (Finset.sum_eq_zero_iff.mp hsum) u (mem_erase.mpr ⟨huw, hu⟩)
  have hpos : 1 ≤ d2 M x u := d2_pos hu
  omega

theorem theta333_se0_L3_partition
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hs : sL3 M x = 2) :
    L3 M x = insert w ((L2 M x).biUnion (C3 M x)) ∧
    w ∉ (L2 M x).biUnion (C3 M x) := by
  constructor
  · ext u
    simp only [mem_insert, mem_biUnion, C3, mem_filter]
    constructor
    · intro hu
      by_cases huw : u = w
      · exact Or.inl huw
      · right
        have hd1 : d2 M x u = 1 := theta333_se0_d2_eq_one hw hdw hs u hu huw
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by unfold d2 at hd1; omega : 0 < (M.neighborFinset u ∩ L2 M x).card)
        rw [mem_inter, M.mem_neighborFinset] at hy
        exact ⟨y, hy.2, hu, hy.1.symm, hd1⟩
    · rintro (rfl | ⟨_, _, hu, _, _⟩)
      · exact hw
      · exact hu
  · intro hmem
    obtain ⟨_, _, _, _, hd1⟩ := by simpa [mem_biUnion, C3, mem_filter] using hmem
    omega

theorem theta333_se0_w_L3_le_1
    (reg : M.IsRegularOfDegree 4)
    {x w : V} (hdw : d2 M x w = 3) :
    (M.neighborFinset w ∩ L3 M x).card ≤ 1 := by
  have hdisj : Disjoint (M.neighborFinset w ∩ L2 M x) (M.neighborFinset w ∩ L3 M x) := by
    rw [Finset.disjoint_left]
    intro y hy2 hy3
    exact (mem_sdiff.mp (mem_inter.mp hy3).2).2 (mem_union.mpr (Or.inr (mem_inter.mp hy2).2))
  have hsub : (M.neighborFinset w ∩ L2 M x) ∪ (M.neighborFinset w ∩ L3 M x) ⊆ M.neighborFinset w :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hcard : (M.neighborFinset w ∩ L2 M x).card + (M.neighborFinset w ∩ L3 M x).card ≤
      (M.neighborFinset w).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [M.card_neighborFinset_eq_degree, reg w] at hcard
  change d2 M x w + (M.neighborFinset w ∩ L3 M x).card ≤ 4 at hcard
  omega

theorem theta333_se0_w_no_theta_branch_L3
    (no3 : ¬ cycleGraph 3 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    {x w p z y u : V}
    (hp : p ∈ L1 M x) (hz : z ∈ B2 M x p) (hy : y ∈ B2 M x p)
    (hwz : M.Adj w z) (hu : u ∈ C3 M x y) :
    ¬ M.Adj w u := by
  intro hwu
  have tri := no3_to_tri no3
  have hyu : M.Adj y u := (mem_filter.mp hu).2.1
  have huL3 : u ∈ L3 M x := (mem_filter.mp hu).1
  have hpz : M.Adj p z := (M.mem_neighborFinset _ _).mp (mem_erase.mp hz).2
  have hpy : M.Adj p y := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy).2
  by_cases hzy : z = y
  · subst hzy; exact tri w z u hwz hyu hwu.symm
  · have hwp : w ≠ p := fun h => by subst h; exact tri w y u hpy hyu hwu.symm
    have hpu : p ≠ u := fun h => by
      subst h; exact (mem_sdiff.mp huL3).2 (mem_union.mpr (Or.inl hp))
    have hwy : w ≠ y := fun h => by subst h; exact tri w p z hpy.symm hpz hwz.symm
    have hzu : z ≠ u := fun h => by
      subst h; exact (mem_sdiff.mp huL3).2 (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p, hp, hz⟩)))
    exact c5_of_5 no5 hwz hpz.symm hpy hyu hwu.symm hwp hzy hpu hwy.symm hzu.symm

private structure Se0Frame (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) where
  p1 : V
  p2 : V
  p3 : V
  p4 : V
  z1 : V
  a1 : V
  b1 : V
  z2 : V
  a2 : V
  b2 : V
  z3 : V
  a3 : V
  b3 : V
  c1 : V
  c2 : V
  c3 : V
  hL1 : L1 M x = {p1, p2, p3, p4}
  hB1 : B2 M x p1 = {z1, a1, b1}
  hB2 : B2 M x p2 = {z2, a2, b2}
  hB3 : B2 M x p3 = {z3, a3, b3}
  hB4 : B2 M x p4 = {c1, c2, c3}
  hwz1 : M.Adj w z1
  hwz2 : M.Adj w z2
  hwz3 : M.Adj w z3
  hnow4 : ∀ y ∈ B2 M x p4, ¬ M.Adj w y

private noncomputable def grpSet (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : ℕ → Finset V
  | 0 => {w}
  | 1 => C3 M x F.z1 | 2 => C3 M x F.a1 | 3 => C3 M x F.b1
  | 4 => C3 M x F.z2 | 5 => C3 M x F.a2 | 6 => C3 M x F.b2
  | 7 => C3 M x F.z3 | 8 => C3 M x F.a3 | 9 => C3 M x F.b3
  | 10 => C3 M x F.c1 | 11 => C3 M x F.c2 | 12 => C3 M x F.c3
  | _ => ∅

private noncomputable def targetSet (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : ℕ → Finset V
  | 0 => {w}
  | 1 => B3 M x F.p1 | 2 => B3 M x F.p2 | 3 => B3 M x F.p3 | 4 => B3 M x F.p4
  | _ => ∅

private noncomputable def ecnt (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) (g1 g2 : ℕ) : ℕ :=
  ∑ u ∈ grpSet M x w F g1, (M.neighborFinset u ∩ grpSet M x w F g2).card

private noncomputable def xcnt (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) (g1 g2 : ℕ) : ℕ :=
  if ecnt M x w F g1 g2 = 0 then 0 else 1

private noncomputable def hcnt (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) (g1 g2 : ℕ) : ℕ :=
  if ecnt M x w F g1 g2 ≤ 1 then 0 else 1

private noncomputable def ncnt (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) (g q : ℕ) : ℕ :=
  ((grpSet M x w F g).filter (fun u => ∃ v ∈ targetSet M x w F q, M.Adj u v)).card

private noncomputable def bcnt (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) (y1 y2 yp : ℕ) : ℕ :=
  if 1 ≤ ecnt M x w F y1 yp ∧ 1 ≤ ecnt M x w F y2 yp then 1 else 0

private noncomputable def ewcnt (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : ℕ :=
  ecnt M x w F 0 10 + ecnt M x w F 0 11 + ecnt M x w F 0 12

private noncomputable def fFull (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Nat → Nat
  | 0 => ecnt M x w F 0 10
  | 1 => ecnt M x w F 0 11
  | 2 => ecnt M x w F 0 12
  | 3 => ecnt M x w F 1 5
  | 4 => ecnt M x w F 1 6
  | 5 => ecnt M x w F 1 8
  | 6 => ecnt M x w F 1 9
  | 7 => ecnt M x w F 1 10
  | 8 => ecnt M x w F 1 11
  | 9 => ecnt M x w F 1 12
  | 10 => ecnt M x w F 2 4
  | 11 => ecnt M x w F 2 5
  | 12 => ecnt M x w F 2 6
  | 13 => ecnt M x w F 2 7
  | 14 => ecnt M x w F 2 8
  | 15 => ecnt M x w F 2 9
  | 16 => ecnt M x w F 2 10
  | 17 => ecnt M x w F 2 11
  | 18 => ecnt M x w F 2 12
  | 19 => ecnt M x w F 3 4
  | 20 => ecnt M x w F 3 5
  | 21 => ecnt M x w F 3 6
  | 22 => ecnt M x w F 3 7
  | 23 => ecnt M x w F 3 8
  | 24 => ecnt M x w F 3 9
  | 25 => ecnt M x w F 3 10
  | 26 => ecnt M x w F 3 11
  | 27 => ecnt M x w F 3 12
  | 28 => ecnt M x w F 4 8
  | 29 => ecnt M x w F 4 9
  | 30 => ecnt M x w F 4 10
  | 31 => ecnt M x w F 4 11
  | 32 => ecnt M x w F 4 12
  | 33 => ecnt M x w F 5 7
  | 34 => ecnt M x w F 5 8
  | 35 => ecnt M x w F 5 9
  | 36 => ecnt M x w F 5 10
  | 37 => ecnt M x w F 5 11
  | 38 => ecnt M x w F 5 12
  | 39 => ecnt M x w F 6 7
  | 40 => ecnt M x w F 6 8
  | 41 => ecnt M x w F 6 9
  | 42 => ecnt M x w F 6 10
  | 43 => ecnt M x w F 6 11
  | 44 => ecnt M x w F 6 12
  | 45 => ecnt M x w F 7 10
  | 46 => ecnt M x w F 7 11
  | 47 => ecnt M x w F 7 12
  | 48 => ecnt M x w F 8 10
  | 49 => ecnt M x w F 8 11
  | 50 => ecnt M x w F 8 12
  | 51 => ecnt M x w F 9 10
  | 52 => ecnt M x w F 9 11
  | 53 => ecnt M x w F 9 12
  | 54 => xcnt M x w F 0 10
  | 55 => xcnt M x w F 0 11
  | 56 => xcnt M x w F 0 12
  | 57 => xcnt M x w F 1 5
  | 58 => xcnt M x w F 1 6
  | 59 => xcnt M x w F 1 8
  | 60 => xcnt M x w F 1 9
  | 61 => xcnt M x w F 1 10
  | 62 => xcnt M x w F 1 11
  | 63 => xcnt M x w F 1 12
  | 64 => xcnt M x w F 2 4
  | 65 => xcnt M x w F 2 5
  | 66 => xcnt M x w F 2 6
  | 67 => xcnt M x w F 2 7
  | 68 => xcnt M x w F 2 8
  | 69 => xcnt M x w F 2 9
  | 70 => xcnt M x w F 2 10
  | 71 => xcnt M x w F 2 11
  | 72 => xcnt M x w F 2 12
  | 73 => xcnt M x w F 3 4
  | 74 => xcnt M x w F 3 5
  | 75 => xcnt M x w F 3 6
  | 76 => xcnt M x w F 3 7
  | 77 => xcnt M x w F 3 8
  | 78 => xcnt M x w F 3 9
  | 79 => xcnt M x w F 3 10
  | 80 => xcnt M x w F 3 11
  | 81 => xcnt M x w F 3 12
  | 82 => xcnt M x w F 4 8
  | 83 => xcnt M x w F 4 9
  | 84 => xcnt M x w F 4 10
  | 85 => xcnt M x w F 4 11
  | 86 => xcnt M x w F 4 12
  | 87 => xcnt M x w F 5 7
  | 88 => xcnt M x w F 5 8
  | 89 => xcnt M x w F 5 9
  | 90 => xcnt M x w F 5 10
  | 91 => xcnt M x w F 5 11
  | 92 => xcnt M x w F 5 12
  | 93 => xcnt M x w F 6 7
  | 94 => xcnt M x w F 6 8
  | 95 => xcnt M x w F 6 9
  | 96 => xcnt M x w F 6 10
  | 97 => xcnt M x w F 6 11
  | 98 => xcnt M x w F 6 12
  | 99 => xcnt M x w F 7 10
  | 100 => xcnt M x w F 7 11
  | 101 => xcnt M x w F 7 12
  | 102 => xcnt M x w F 8 10
  | 103 => xcnt M x w F 8 11
  | 104 => xcnt M x w F 8 12
  | 105 => xcnt M x w F 9 10
  | 106 => xcnt M x w F 9 11
  | 107 => xcnt M x w F 9 12
  | 108 => hcnt M x w F 0 10
  | 109 => hcnt M x w F 0 11
  | 110 => hcnt M x w F 0 12
  | 111 => hcnt M x w F 1 5
  | 112 => hcnt M x w F 1 6
  | 113 => hcnt M x w F 1 8
  | 114 => hcnt M x w F 1 9
  | 115 => hcnt M x w F 1 10
  | 116 => hcnt M x w F 1 11
  | 117 => hcnt M x w F 1 12
  | 118 => hcnt M x w F 2 4
  | 119 => hcnt M x w F 2 5
  | 120 => hcnt M x w F 2 6
  | 121 => hcnt M x w F 2 7
  | 122 => hcnt M x w F 2 8
  | 123 => hcnt M x w F 2 9
  | 124 => hcnt M x w F 2 10
  | 125 => hcnt M x w F 2 11
  | 126 => hcnt M x w F 2 12
  | 127 => hcnt M x w F 3 4
  | 128 => hcnt M x w F 3 5
  | 129 => hcnt M x w F 3 6
  | 130 => hcnt M x w F 3 7
  | 131 => hcnt M x w F 3 8
  | 132 => hcnt M x w F 3 9
  | 133 => hcnt M x w F 3 10
  | 134 => hcnt M x w F 3 11
  | 135 => hcnt M x w F 3 12
  | 136 => hcnt M x w F 4 8
  | 137 => hcnt M x w F 4 9
  | 138 => hcnt M x w F 4 10
  | 139 => hcnt M x w F 4 11
  | 140 => hcnt M x w F 4 12
  | 141 => hcnt M x w F 5 7
  | 142 => hcnt M x w F 5 8
  | 143 => hcnt M x w F 5 9
  | 144 => hcnt M x w F 5 10
  | 145 => hcnt M x w F 5 11
  | 146 => hcnt M x w F 5 12
  | 147 => hcnt M x w F 6 7
  | 148 => hcnt M x w F 6 8
  | 149 => hcnt M x w F 6 9
  | 150 => hcnt M x w F 6 10
  | 151 => hcnt M x w F 6 11
  | 152 => hcnt M x w F 6 12
  | 153 => hcnt M x w F 7 10
  | 154 => hcnt M x w F 7 11
  | 155 => hcnt M x w F 7 12
  | 156 => hcnt M x w F 8 10
  | 157 => hcnt M x w F 8 11
  | 158 => hcnt M x w F 8 12
  | 159 => hcnt M x w F 9 10
  | 160 => hcnt M x w F 9 11
  | 161 => hcnt M x w F 9 12
  | 162 => ncnt M x w F 1 2
  | 163 => ncnt M x w F 1 3
  | 164 => ncnt M x w F 1 4
  | 165 => ncnt M x w F 2 2
  | 166 => ncnt M x w F 2 3
  | 167 => ncnt M x w F 2 4
  | 168 => ncnt M x w F 3 2
  | 169 => ncnt M x w F 3 3
  | 170 => ncnt M x w F 3 4
  | 171 => ncnt M x w F 4 1
  | 172 => ncnt M x w F 4 3
  | 173 => ncnt M x w F 4 4
  | 174 => ncnt M x w F 5 1
  | 175 => ncnt M x w F 5 3
  | 176 => ncnt M x w F 5 4
  | 177 => ncnt M x w F 6 1
  | 178 => ncnt M x w F 6 3
  | 179 => ncnt M x w F 6 4
  | 180 => ncnt M x w F 7 1
  | 181 => ncnt M x w F 7 2
  | 182 => ncnt M x w F 7 4
  | 183 => ncnt M x w F 8 1
  | 184 => ncnt M x w F 8 2
  | 185 => ncnt M x w F 8 4
  | 186 => ncnt M x w F 9 1
  | 187 => ncnt M x w F 9 2
  | 188 => ncnt M x w F 9 4
  | 189 => ncnt M x w F 10 1
  | 190 => ncnt M x w F 10 2
  | 191 => ncnt M x w F 10 3
  | 192 => ncnt M x w F 10 0
  | 193 => ncnt M x w F 11 1
  | 194 => ncnt M x w F 11 2
  | 195 => ncnt M x w F 11 3
  | 196 => ncnt M x w F 11 0
  | 197 => ncnt M x w F 12 1
  | 198 => ncnt M x w F 12 2
  | 199 => ncnt M x w F 12 3
  | 200 => ncnt M x w F 12 0
  | 201 => bcnt M x w F 1 2 5
  | 202 => bcnt M x w F 1 2 6
  | 203 => bcnt M x w F 1 2 8
  | 204 => bcnt M x w F 1 2 9
  | 205 => bcnt M x w F 1 2 10
  | 206 => bcnt M x w F 1 2 11
  | 207 => bcnt M x w F 1 2 12
  | 208 => bcnt M x w F 1 3 5
  | 209 => bcnt M x w F 1 3 6
  | 210 => bcnt M x w F 1 3 8
  | 211 => bcnt M x w F 1 3 9
  | 212 => bcnt M x w F 1 3 10
  | 213 => bcnt M x w F 1 3 11
  | 214 => bcnt M x w F 1 3 12
  | 215 => bcnt M x w F 2 3 4
  | 216 => bcnt M x w F 2 3 5
  | 217 => bcnt M x w F 2 3 6
  | 218 => bcnt M x w F 2 3 7
  | 219 => bcnt M x w F 2 3 8
  | 220 => bcnt M x w F 2 3 9
  | 221 => bcnt M x w F 2 3 10
  | 222 => bcnt M x w F 2 3 11
  | 223 => bcnt M x w F 2 3 12
  | 224 => bcnt M x w F 4 5 2
  | 225 => bcnt M x w F 4 5 3
  | 226 => bcnt M x w F 4 5 8
  | 227 => bcnt M x w F 4 5 9
  | 228 => bcnt M x w F 4 5 10
  | 229 => bcnt M x w F 4 5 11
  | 230 => bcnt M x w F 4 5 12
  | 231 => bcnt M x w F 4 6 2
  | 232 => bcnt M x w F 4 6 3
  | 233 => bcnt M x w F 4 6 8
  | 234 => bcnt M x w F 4 6 9
  | 235 => bcnt M x w F 4 6 10
  | 236 => bcnt M x w F 4 6 11
  | 237 => bcnt M x w F 4 6 12
  | 238 => bcnt M x w F 5 6 1
  | 239 => bcnt M x w F 5 6 2
  | 240 => bcnt M x w F 5 6 3
  | 241 => bcnt M x w F 5 6 7
  | 242 => bcnt M x w F 5 6 8
  | 243 => bcnt M x w F 5 6 9
  | 244 => bcnt M x w F 5 6 10
  | 245 => bcnt M x w F 5 6 11
  | 246 => bcnt M x w F 5 6 12
  | 247 => bcnt M x w F 7 8 2
  | 248 => bcnt M x w F 7 8 3
  | 249 => bcnt M x w F 7 8 5
  | 250 => bcnt M x w F 7 8 6
  | 251 => bcnt M x w F 7 8 10
  | 252 => bcnt M x w F 7 8 11
  | 253 => bcnt M x w F 7 8 12
  | 254 => bcnt M x w F 7 9 2
  | 255 => bcnt M x w F 7 9 3
  | 256 => bcnt M x w F 7 9 5
  | 257 => bcnt M x w F 7 9 6
  | 258 => bcnt M x w F 7 9 10
  | 259 => bcnt M x w F 7 9 11
  | 260 => bcnt M x w F 7 9 12
  | 261 => bcnt M x w F 8 9 1
  | 262 => bcnt M x w F 8 9 2
  | 263 => bcnt M x w F 8 9 3
  | 264 => bcnt M x w F 8 9 4
  | 265 => bcnt M x w F 8 9 5
  | 266 => bcnt M x w F 8 9 6
  | 267 => bcnt M x w F 8 9 10
  | 268 => bcnt M x w F 8 9 11
  | 269 => bcnt M x w F 8 9 12
  | 270 => bcnt M x w F 10 11 1
  | 271 => bcnt M x w F 10 11 2
  | 272 => bcnt M x w F 10 11 3
  | 273 => bcnt M x w F 10 11 4
  | 274 => bcnt M x w F 10 11 5
  | 275 => bcnt M x w F 10 11 6
  | 276 => bcnt M x w F 10 11 7
  | 277 => bcnt M x w F 10 11 8
  | 278 => bcnt M x w F 10 11 9
  | 279 => bcnt M x w F 10 12 1
  | 280 => bcnt M x w F 10 12 2
  | 281 => bcnt M x w F 10 12 3
  | 282 => bcnt M x w F 10 12 4
  | 283 => bcnt M x w F 10 12 5
  | 284 => bcnt M x w F 10 12 6
  | 285 => bcnt M x w F 10 12 7
  | 286 => bcnt M x w F 10 12 8
  | 287 => bcnt M x w F 10 12 9
  | 288 => bcnt M x w F 11 12 1
  | 289 => bcnt M x w F 11 12 2
  | 290 => bcnt M x w F 11 12 3
  | 291 => bcnt M x w F 11 12 4
  | 292 => bcnt M x w F 11 12 5
  | 293 => bcnt M x w F 11 12 6
  | 294 => bcnt M x w F 11 12 7
  | 295 => bcnt M x w F 11 12 8
  | 296 => bcnt M x w F 11 12 9
  | _ => 0

private noncomputable def f2a (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Nat → Nat
  | 0 => ecnt M x w F 1 5
  | 1 => ecnt M x w F 1 6
  | 2 => ecnt M x w F 1 8
  | 3 => ecnt M x w F 1 9
  | 4 => ecnt M x w F 2 4
  | 5 => ecnt M x w F 2 5
  | 6 => ecnt M x w F 2 6
  | 7 => ecnt M x w F 2 7
  | 8 => ecnt M x w F 2 8
  | 9 => ecnt M x w F 2 9
  | 10 => ecnt M x w F 3 4
  | 11 => ecnt M x w F 3 5
  | 12 => ecnt M x w F 3 6
  | 13 => ecnt M x w F 3 7
  | 14 => ecnt M x w F 3 8
  | 15 => ecnt M x w F 3 9
  | 16 => ecnt M x w F 4 8
  | 17 => ecnt M x w F 4 9
  | 18 => ecnt M x w F 5 7
  | 19 => ecnt M x w F 5 8
  | 20 => ecnt M x w F 5 9
  | 21 => ecnt M x w F 6 7
  | 22 => ecnt M x w F 6 8
  | 23 => ecnt M x w F 6 9
  | 24 => xcnt M x w F 1 5
  | 25 => xcnt M x w F 1 6
  | 26 => xcnt M x w F 1 8
  | 27 => xcnt M x w F 1 9
  | 28 => xcnt M x w F 2 4
  | 29 => xcnt M x w F 2 5
  | 30 => xcnt M x w F 2 6
  | 31 => xcnt M x w F 2 7
  | 32 => xcnt M x w F 2 8
  | 33 => xcnt M x w F 2 9
  | 34 => xcnt M x w F 3 4
  | 35 => xcnt M x w F 3 5
  | 36 => xcnt M x w F 3 6
  | 37 => xcnt M x w F 3 7
  | 38 => xcnt M x w F 3 8
  | 39 => xcnt M x w F 3 9
  | 40 => xcnt M x w F 4 8
  | 41 => xcnt M x w F 4 9
  | 42 => xcnt M x w F 5 7
  | 43 => xcnt M x w F 5 8
  | 44 => xcnt M x w F 5 9
  | 45 => xcnt M x w F 6 7
  | 46 => xcnt M x w F 6 8
  | 47 => xcnt M x w F 6 9
  | 48 => hcnt M x w F 1 5
  | 49 => hcnt M x w F 1 6
  | 50 => hcnt M x w F 1 8
  | 51 => hcnt M x w F 1 9
  | 52 => hcnt M x w F 2 4
  | 53 => hcnt M x w F 2 5
  | 54 => hcnt M x w F 2 6
  | 55 => hcnt M x w F 2 7
  | 56 => hcnt M x w F 2 8
  | 57 => hcnt M x w F 2 9
  | 58 => hcnt M x w F 3 4
  | 59 => hcnt M x w F 3 5
  | 60 => hcnt M x w F 3 6
  | 61 => hcnt M x w F 3 7
  | 62 => hcnt M x w F 3 8
  | 63 => hcnt M x w F 3 9
  | 64 => hcnt M x w F 4 8
  | 65 => hcnt M x w F 4 9
  | 66 => hcnt M x w F 5 7
  | 67 => hcnt M x w F 5 8
  | 68 => hcnt M x w F 5 9
  | 69 => hcnt M x w F 6 7
  | 70 => hcnt M x w F 6 8
  | 71 => hcnt M x w F 6 9
  | 72 => ncnt M x w F 1 2
  | 73 => ncnt M x w F 1 3
  | 74 => ncnt M x w F 2 2
  | 75 => ncnt M x w F 2 3
  | 76 => ncnt M x w F 3 2
  | 77 => ncnt M x w F 3 3
  | 78 => ncnt M x w F 4 1
  | 79 => ncnt M x w F 4 3
  | 80 => ncnt M x w F 5 1
  | 81 => ncnt M x w F 5 3
  | 82 => ncnt M x w F 6 1
  | 83 => ncnt M x w F 6 3
  | 84 => ncnt M x w F 7 1
  | 85 => ncnt M x w F 7 2
  | 86 => ncnt M x w F 8 1
  | 87 => ncnt M x w F 8 2
  | 88 => ncnt M x w F 9 1
  | 89 => ncnt M x w F 9 2
  | 90 => bcnt M x w F 1 2 5
  | 91 => bcnt M x w F 1 2 6
  | 92 => bcnt M x w F 1 2 8
  | 93 => bcnt M x w F 1 2 9
  | 94 => bcnt M x w F 1 3 5
  | 95 => bcnt M x w F 1 3 6
  | 96 => bcnt M x w F 1 3 8
  | 97 => bcnt M x w F 1 3 9
  | 98 => bcnt M x w F 2 3 4
  | 99 => bcnt M x w F 2 3 5
  | 100 => bcnt M x w F 2 3 6
  | 101 => bcnt M x w F 2 3 7
  | 102 => bcnt M x w F 2 3 8
  | 103 => bcnt M x w F 2 3 9
  | 104 => bcnt M x w F 4 5 2
  | 105 => bcnt M x w F 4 5 3
  | 106 => bcnt M x w F 4 5 8
  | 107 => bcnt M x w F 4 5 9
  | 108 => bcnt M x w F 4 6 2
  | 109 => bcnt M x w F 4 6 3
  | 110 => bcnt M x w F 4 6 8
  | 111 => bcnt M x w F 4 6 9
  | 112 => bcnt M x w F 5 6 1
  | 113 => bcnt M x w F 5 6 2
  | 114 => bcnt M x w F 5 6 3
  | 115 => bcnt M x w F 5 6 7
  | 116 => bcnt M x w F 5 6 8
  | 117 => bcnt M x w F 5 6 9
  | 118 => bcnt M x w F 7 8 2
  | 119 => bcnt M x w F 7 8 3
  | 120 => bcnt M x w F 7 8 5
  | 121 => bcnt M x w F 7 8 6
  | 122 => bcnt M x w F 7 9 2
  | 123 => bcnt M x w F 7 9 3
  | 124 => bcnt M x w F 7 9 5
  | 125 => bcnt M x w F 7 9 6
  | 126 => bcnt M x w F 8 9 1
  | 127 => bcnt M x w F 8 9 2
  | 128 => bcnt M x w F 8 9 3
  | 129 => bcnt M x w F 8 9 4
  | 130 => bcnt M x w F 8 9 5
  | 131 => bcnt M x w F 8 9 6
  | _ => 0
private def Is_case1 (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Prop :=
  (fFull M x w F) 70 = 1
private def Is_case2b_i (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Prop :=
  (fFull M x w F) 70 = 0 ∧ (fFull M x w F) 71 = 0 ∧ (fFull M x w F) 72 = 0 ∧ (fFull M x w F) 79 = 0 ∧ (fFull M x w F) 80 = 0 ∧ (fFull M x w F) 81 = 0 ∧ (fFull M x w F) 90 = 0 ∧ (fFull M x w F) 91 = 0 ∧ (fFull M x w F) 92 = 0 ∧ (fFull M x w F) 96 = 0 ∧ (fFull M x w F) 97 = 0 ∧ (fFull M x w F) 98 = 0 ∧ (fFull M x w F) 102 = 0 ∧ (fFull M x w F) 103 = 0 ∧ (fFull M x w F) 104 = 0 ∧ (fFull M x w F) 105 = 0 ∧ (fFull M x w F) 106 = 0 ∧ (fFull M x w F) 107 = 0 ∧ (fFull M x w F) 61 = 1 ∧ (fFull M x w F) 88 = 0 ∧ (fFull M x w F) 89 = 0 ∧ (fFull M x w F) 94 = 0 ∧ (fFull M x w F) 95 = 0
private def Is_case2b_ii (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Prop :=
  (fFull M x w F) 70 = 0 ∧ (fFull M x w F) 71 = 0 ∧ (fFull M x w F) 72 = 0 ∧ (fFull M x w F) 79 = 0 ∧ (fFull M x w F) 80 = 0 ∧ (fFull M x w F) 81 = 0 ∧ (fFull M x w F) 90 = 0 ∧ (fFull M x w F) 91 = 0 ∧ (fFull M x w F) 92 = 0 ∧ (fFull M x w F) 96 = 0 ∧ (fFull M x w F) 97 = 0 ∧ (fFull M x w F) 98 = 0 ∧ (fFull M x w F) 102 = 0 ∧ (fFull M x w F) 103 = 0 ∧ (fFull M x w F) 104 = 0 ∧ (fFull M x w F) 105 = 0 ∧ (fFull M x w F) 106 = 0 ∧ (fFull M x w F) 107 = 0 ∧ (fFull M x w F) 61 = 1 ∧ (fFull M x w F) 88 = 1
private def Is_case2a_noza_ew0 (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Prop :=
  (fFull M x w F) 61 = 0 ∧ (fFull M x w F) 62 = 0 ∧ (fFull M x w F) 63 = 0 ∧ (fFull M x w F) 70 = 0 ∧ (fFull M x w F) 71 = 0 ∧ (fFull M x w F) 72 = 0 ∧ (fFull M x w F) 79 = 0 ∧ (fFull M x w F) 80 = 0 ∧ (fFull M x w F) 81 = 0 ∧ (fFull M x w F) 84 = 0 ∧ (fFull M x w F) 85 = 0 ∧ (fFull M x w F) 86 = 0 ∧ (fFull M x w F) 90 = 0 ∧ (fFull M x w F) 91 = 0 ∧ (fFull M x w F) 92 = 0 ∧ (fFull M x w F) 96 = 0 ∧ (fFull M x w F) 97 = 0 ∧ (fFull M x w F) 98 = 0 ∧ (fFull M x w F) 99 = 0 ∧ (fFull M x w F) 100 = 0 ∧ (fFull M x w F) 101 = 0 ∧ (fFull M x w F) 102 = 0 ∧ (fFull M x w F) 103 = 0 ∧ (fFull M x w F) 104 = 0 ∧ (fFull M x w F) 105 = 0 ∧ (fFull M x w F) 106 = 0 ∧ (fFull M x w F) 107 = 0 ∧ (fFull M x w F) 201 = 0 ∧ (fFull M x w F) 202 = 0 ∧ (fFull M x w F) 203 = 0 ∧ (fFull M x w F) 204 = 0 ∧ (fFull M x w F) 208 = 0 ∧ (fFull M x w F) 209 = 0 ∧ (fFull M x w F) 210 = 0 ∧ (fFull M x w F) 211 = 0 ∧ (fFull M x w F) 224 = 0 ∧ (fFull M x w F) 225 = 0 ∧ (fFull M x w F) 226 = 0 ∧ (fFull M x w F) 227 = 0 ∧ (fFull M x w F) 231 = 0 ∧ (fFull M x w F) 232 = 0 ∧ (fFull M x w F) 233 = 0 ∧ (fFull M x w F) 234 = 0 ∧ (fFull M x w F) 247 = 0 ∧ (fFull M x w F) 248 = 0 ∧ (fFull M x w F) 249 = 0 ∧ (fFull M x w F) 250 = 0 ∧ (fFull M x w F) 254 = 0 ∧ (fFull M x w F) 255 = 0 ∧ (fFull M x w F) 256 = 0 ∧ (fFull M x w F) 257 = 0 ∧ (fFull M x w F) 0 = 0 ∧ (fFull M x w F) 1 = 0 ∧ (fFull M x w F) 2 = 0
private def Is_case2a_noza1 (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Prop :=
  ewcnt M x w F = 1 ∧ (f2a M x w F) 90 = 0 ∧ (f2a M x w F) 91 = 0 ∧ (f2a M x w F) 92 = 0 ∧ (f2a M x w F) 93 = 0 ∧ (f2a M x w F) 94 = 0 ∧ (f2a M x w F) 95 = 0 ∧ (f2a M x w F) 96 = 0 ∧ (f2a M x w F) 97 = 0 ∧ (f2a M x w F) 104 = 0 ∧ (f2a M x w F) 105 = 0 ∧ (f2a M x w F) 106 = 0 ∧ (f2a M x w F) 107 = 0 ∧ (f2a M x w F) 108 = 0 ∧ (f2a M x w F) 109 = 0 ∧ (f2a M x w F) 110 = 0 ∧ (f2a M x w F) 111 = 0 ∧ (f2a M x w F) 118 = 0 ∧ (f2a M x w F) 119 = 0 ∧ (f2a M x w F) 120 = 0 ∧ (f2a M x w F) 121 = 0 ∧ (f2a M x w F) 122 = 0 ∧ (f2a M x w F) 123 = 0 ∧ (f2a M x w F) 124 = 0 ∧ (f2a M x w F) 125 = 0
private def Is_case2a_za0 (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Prop :=
  ewcnt M x w F = 0 ∧ (f2a M x w F) 104 = 1 ∧ (f2a M x w F) 28 = 1 ∧ (f2a M x w F) 29 = 1
private def Is_case2a_za1 (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Prop :=
  ewcnt M x w F = 1 ∧ (f2a M x w F) 104 = 1 ∧ (f2a M x w F) 28 = 1 ∧ (f2a M x w F) 29 = 1

-- ============================================================
-- Extra cycle & symmetry helpers (shared by Pieces A, B, and C)
-- ============================================================

lemma eightWithoutTriangles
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

lemma c16_of_16 (no16 : ¬ cycleGraph 16 ⊑ M)
    (v : Fin 16 → V) (hinj : Function.Injective v)
    (hadj : ∀ i : Fin 16, M.Adj (v i) (v (i + 1))) : False :=
  no16 (cycle_of_fn v hinj hadj (by decide))

/-- Group index map: 0=w, 1=z1, 2=a1, 3=b1, 4=z2, 5=a2, 6=b2, 7=z3, 8=a3, 9=b3, 10=c1, 11=c2, 12=c3. -/
private def grpBranch : ℕ → ℕ
  | 0 => 0 | 1 | 2 | 3 => 1 | 4 | 5 | 6 => 2 | 7 | 8 | 9 => 3 | _ => 4

private def grpCap : ℕ → ℕ
  | 0 => 1 | 1 | 4 | 7 => 2 | _ => 3

lemma sum_bipartite_edges (A B : Finset V) :
    ∑ u ∈ A, (M.neighborFinset u ∩ B).card = ∑ v ∈ B, (M.neighborFinset v ∩ A).card := by
  have h1 : ∀ u, (M.neighborFinset u ∩ B).card = ∑ v ∈ B, if M.Adj u v then 1 else 0 := by
    intro u; rw [← Finset.card_filter]; congr 1; ext v; simp [M.mem_neighborFinset, and_comm]
  have h2 : ∀ v, (M.neighborFinset v ∩ A).card = ∑ u ∈ A, if M.Adj u v then 1 else 0 := by
    intro v; rw [← Finset.card_filter]; congr 1; ext u; simp [M.mem_neighborFinset, M.adj_comm, and_comm]
  simp_rw [h1, h2]; exact Finset.sum_comm

lemma ecnt_sym (x w : V) (F : Se0Frame M x w) (g1 g2 : ℕ) :
    ecnt M x w F g1 g2 = ecnt M x w F g2 g1 :=
  sum_bipartite_edges (grpSet M x w F g1) (grpSet M x w F g2)


end Theta333Se0Bridge

namespace Se0Wiring

private def grpBranch : Nat → Nat
  | 0 => 0 | 1 | 2 | 3 => 1 | 4 | 5 | 6 => 2 | 7 | 8 | 9 => 3 | _ => 4

private def grpCap : Nat → Nat
  | 0 => 1 | 1 | 4 | 7 => 2 | _ => 3

private def sx (e : Nat → Nat → Nat) (g1 g2 : Nat) : Nat := if e g1 g2 = 0 then 0 else 1
private def sh (e : Nat → Nat → Nat) (g1 g2 : Nat) : Nat := if e g1 g2 ≤ 1 then 0 else 1
private def sb (e : Nat → Nat → Nat) (y1 y2 yp : Nat) : Nat :=
  if 1 ≤ e y1 yp ∧ 1 ≤ e y2 yp then 1 else 0

private def se0ValidP (e n : Nat → Nat → Nat) : Prop :=
  (∀ g1 g2, e g1 g2 = e g2 g1) ∧
  (∀ g1 g2, e g1 g2 ≤ min (grpCap g1) (grpCap g2)) ∧
  (e 0 10 + e 0 11 + e 0 12 ≤ 1) ∧
  (∀ g, 1 ≤ g → g ≤ 3 → n g 2 + n g 3 + n g 4 ≤ grpCap g) ∧
  (∀ g, 4 ≤ g → g ≤ 6 → n g 1 + n g 3 + n g 4 ≤ grpCap g) ∧
  (∀ g, 7 ≤ g → g ≤ 9 → n g 1 + n g 2 + n g 4 ≤ grpCap g) ∧
  (∀ g, 10 ≤ g → g ≤ 12 → n g 1 + n g 2 + n g 3 + n g 0 ≤ 3) ∧
  (∀ g1 g2, 1 ≤ g1 → g1 ≤ 12 → grpBranch g1 ≠ grpBranch g2 →
    e g1 g2 ≤ n g1 (grpBranch g2)) ∧
  (∀ g1 g2 g3, 1 ≤ g1 → g1 ≤ 12 → 1 ≤ g2 → g2 ≤ 12 → 1 ≤ g3 → g3 ≤ 12 →
    g2 ≠ g3 → grpBranch g2 = grpBranch g3 → grpBranch g1 ≠ grpBranch g2 →
    sh e g1 g2 + sx e g1 g3 ≤ 1) ∧
  (∀ y1 y2, 1 ≤ y1 → y1 ≤ 12 → 1 ≤ y2 → y2 ≤ 12 → y1 < y2 → grpBranch y1 = grpBranch y2 →
    (∑ yp ∈ Finset.Icc 1 12,
      if grpBranch yp ≠ grpBranch y1
         ∧ ¬((y1 = 1 ∨ y1 = 4 ∨ y1 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7))
         ∧ ¬((y2 = 1 ∨ y2 = 4 ∨ y2 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7))
      then sb e y1 y2 yp else 0) ≤ 1) ∧
  (∀ g zi zj, 1 ≤ g → g ≤ 12 → g ≠ 1 → g ≠ 4 → g ≠ 7 →
    (zi = 1 ∨ zi = 4 ∨ zi = 7) → (zj = 1 ∨ zj = 4 ∨ zj = 7) → zi ≠ zj →
    grpBranch g ≠ grpBranch zi → grpBranch g ≠ grpBranch zj →
    sx e g zi + sx e g zj ≤ 1) ∧
  (∀ cm cm' zi, 10 ≤ cm → cm ≤ 12 → 10 ≤ cm' → cm' ≤ 12 → cm ≠ cm' →
    (zi = 1 ∨ zi = 4 ∨ zi = 7) → sx e 0 cm + sx e zi cm' ≤ 1) ∧
  (∀ cm yi, 10 ≤ cm → cm ≤ 12 → (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    sx e 0 cm + sx e yi cm ≤ 1) ∧
  (∀ yi cm uj uk, (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) → 10 ≤ cm → cm ≤ 12 →
    1 ≤ uj → uj ≤ 9 → 1 ≤ uk → uk ≤ 9 →
    grpBranch uj ≠ grpBranch yi → grpBranch uk ≠ grpBranch yi → grpBranch uj ≠ grpBranch uk →
    sx e yi cm + sx e uj uk ≤ 1) ∧
  (∀ yi y' cm uj, (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) → 10 ≤ cm → cm ≤ 12 →
    1 ≤ y' → y' ≤ 9 → grpBranch y' = grpBranch yi → y' ≠ yi →
    (uj = 2 ∨ uj = 3 ∨ uj = 5 ∨ uj = 6 ∨ uj = 8 ∨ uj = 9) → grpBranch uj ≠ grpBranch yi →
    sx e yi cm + sx e y' uj ≤ 1) ∧
  (∀ yi cm uj cm', (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    10 ≤ cm → cm ≤ 12 → 10 ≤ cm' → cm' ≤ 12 → cm ≠ cm' →
    1 ≤ uj → uj ≤ 9 → grpBranch uj ≠ grpBranch yi →
    sx e yi cm + sx e uj cm' ≤ 1) ∧
  (∀ zi cm yi yj, (zi = 1 ∨ zi = 4 ∨ zi = 7) → 10 ≤ cm → cm ≤ 12 →
    (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) → grpBranch yi = grpBranch zi →
    (yj = 2 ∨ yj = 3 ∨ yj = 5 ∨ yj = 6 ∨ yj = 8 ∨ yj = 9) → grpBranch yj ≠ grpBranch zi →
    sx e zi cm + sx e yi yj ≤ 1) ∧
  (∀ yi ypi zj aj bj zk,
    (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    (ypi = 2 ∨ ypi = 3 ∨ ypi = 5 ∨ ypi = 6 ∨ ypi = 8 ∨ ypi = 9) →
    grpBranch ypi = grpBranch yi → ypi ≠ yi →
    (zj = 1 ∨ zj = 4 ∨ zj = 7) →
    (aj = 2 ∨ aj = 3 ∨ aj = 5 ∨ aj = 6 ∨ aj = 8 ∨ aj = 9) →
    (bj = 2 ∨ bj = 3 ∨ bj = 5 ∨ bj = 6 ∨ bj = 8 ∨ bj = 9) →
    grpBranch aj = grpBranch zj → grpBranch bj = grpBranch zj → aj ≠ bj →
    (zk = 1 ∨ zk = 4 ∨ zk = 7) →
    grpBranch zj ≠ grpBranch yi → grpBranch zk ≠ grpBranch yi → grpBranch zj ≠ grpBranch zk →
    sb e zj aj yi + sx e bj ypi + sx e bj zk ≤ 2) ∧
  (∀ yi zj yj zk ak,
    (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    (zj = 1 ∨ zj = 4 ∨ zj = 7) → (yj = 2 ∨ yj = 3 ∨ yj = 5 ∨ yj = 6 ∨ yj = 8 ∨ yj = 9) → grpBranch yj = grpBranch zj →
    (zk = 1 ∨ zk = 4 ∨ zk = 7) → (ak = 2 ∨ ak = 3 ∨ ak = 5 ∨ ak = 6 ∨ ak = 8 ∨ ak = 9) → grpBranch ak = grpBranch zk →
    grpBranch zj ≠ grpBranch yi → grpBranch zk ≠ grpBranch yi → grpBranch zj ≠ grpBranch zk →
    sb e zk ak yi + sx e zj ak + sx e zk yj ≤ 2) ∧
  (∀ yi yj zk yk,
    (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    (yj = 2 ∨ yj = 3 ∨ yj = 5 ∨ yj = 6 ∨ yj = 8 ∨ yj = 9) →
    (zk = 1 ∨ zk = 4 ∨ zk = 7) → (yk = 2 ∨ yk = 3 ∨ yk = 5 ∨ yk = 6 ∨ yk = 8 ∨ yk = 9) → grpBranch yk = grpBranch zk →
    grpBranch yj ≠ grpBranch yi → grpBranch zk ≠ grpBranch yi → grpBranch zk ≠ grpBranch yj →
    sx e zk yi + sx e yi yj + sx e yj yk + e 0 10 + e 0 11 + e 0 12 ≤ 3)

private def fFullP (e n : Nat → Nat → Nat) : Nat → Nat
  | 0 => e 0 10
  | 1 => e 0 11
  | 2 => e 0 12
  | 3 => e 1 5
  | 4 => e 1 6
  | 5 => e 1 8
  | 6 => e 1 9
  | 7 => e 1 10
  | 8 => e 1 11
  | 9 => e 1 12
  | 10 => e 2 4
  | 11 => e 2 5
  | 12 => e 2 6
  | 13 => e 2 7
  | 14 => e 2 8
  | 15 => e 2 9
  | 16 => e 2 10
  | 17 => e 2 11
  | 18 => e 2 12
  | 19 => e 3 4
  | 20 => e 3 5
  | 21 => e 3 6
  | 22 => e 3 7
  | 23 => e 3 8
  | 24 => e 3 9
  | 25 => e 3 10
  | 26 => e 3 11
  | 27 => e 3 12
  | 28 => e 4 8
  | 29 => e 4 9
  | 30 => e 4 10
  | 31 => e 4 11
  | 32 => e 4 12
  | 33 => e 5 7
  | 34 => e 5 8
  | 35 => e 5 9
  | 36 => e 5 10
  | 37 => e 5 11
  | 38 => e 5 12
  | 39 => e 6 7
  | 40 => e 6 8
  | 41 => e 6 9
  | 42 => e 6 10
  | 43 => e 6 11
  | 44 => e 6 12
  | 45 => e 7 10
  | 46 => e 7 11
  | 47 => e 7 12
  | 48 => e 8 10
  | 49 => e 8 11
  | 50 => e 8 12
  | 51 => e 9 10
  | 52 => e 9 11
  | 53 => e 9 12
  | 54 => sx e 0 10
  | 55 => sx e 0 11
  | 56 => sx e 0 12
  | 57 => sx e 1 5
  | 58 => sx e 1 6
  | 59 => sx e 1 8
  | 60 => sx e 1 9
  | 61 => sx e 1 10
  | 62 => sx e 1 11
  | 63 => sx e 1 12
  | 64 => sx e 2 4
  | 65 => sx e 2 5
  | 66 => sx e 2 6
  | 67 => sx e 2 7
  | 68 => sx e 2 8
  | 69 => sx e 2 9
  | 70 => sx e 2 10
  | 71 => sx e 2 11
  | 72 => sx e 2 12
  | 73 => sx e 3 4
  | 74 => sx e 3 5
  | 75 => sx e 3 6
  | 76 => sx e 3 7
  | 77 => sx e 3 8
  | 78 => sx e 3 9
  | 79 => sx e 3 10
  | 80 => sx e 3 11
  | 81 => sx e 3 12
  | 82 => sx e 4 8
  | 83 => sx e 4 9
  | 84 => sx e 4 10
  | 85 => sx e 4 11
  | 86 => sx e 4 12
  | 87 => sx e 5 7
  | 88 => sx e 5 8
  | 89 => sx e 5 9
  | 90 => sx e 5 10
  | 91 => sx e 5 11
  | 92 => sx e 5 12
  | 93 => sx e 6 7
  | 94 => sx e 6 8
  | 95 => sx e 6 9
  | 96 => sx e 6 10
  | 97 => sx e 6 11
  | 98 => sx e 6 12
  | 99 => sx e 7 10
  | 100 => sx e 7 11
  | 101 => sx e 7 12
  | 102 => sx e 8 10
  | 103 => sx e 8 11
  | 104 => sx e 8 12
  | 105 => sx e 9 10
  | 106 => sx e 9 11
  | 107 => sx e 9 12
  | 108 => sh e 0 10
  | 109 => sh e 0 11
  | 110 => sh e 0 12
  | 111 => sh e 1 5
  | 112 => sh e 1 6
  | 113 => sh e 1 8
  | 114 => sh e 1 9
  | 115 => sh e 1 10
  | 116 => sh e 1 11
  | 117 => sh e 1 12
  | 118 => sh e 2 4
  | 119 => sh e 2 5
  | 120 => sh e 2 6
  | 121 => sh e 2 7
  | 122 => sh e 2 8
  | 123 => sh e 2 9
  | 124 => sh e 2 10
  | 125 => sh e 2 11
  | 126 => sh e 2 12
  | 127 => sh e 3 4
  | 128 => sh e 3 5
  | 129 => sh e 3 6
  | 130 => sh e 3 7
  | 131 => sh e 3 8
  | 132 => sh e 3 9
  | 133 => sh e 3 10
  | 134 => sh e 3 11
  | 135 => sh e 3 12
  | 136 => sh e 4 8
  | 137 => sh e 4 9
  | 138 => sh e 4 10
  | 139 => sh e 4 11
  | 140 => sh e 4 12
  | 141 => sh e 5 7
  | 142 => sh e 5 8
  | 143 => sh e 5 9
  | 144 => sh e 5 10
  | 145 => sh e 5 11
  | 146 => sh e 5 12
  | 147 => sh e 6 7
  | 148 => sh e 6 8
  | 149 => sh e 6 9
  | 150 => sh e 6 10
  | 151 => sh e 6 11
  | 152 => sh e 6 12
  | 153 => sh e 7 10
  | 154 => sh e 7 11
  | 155 => sh e 7 12
  | 156 => sh e 8 10
  | 157 => sh e 8 11
  | 158 => sh e 8 12
  | 159 => sh e 9 10
  | 160 => sh e 9 11
  | 161 => sh e 9 12
  | 162 => n 1 2
  | 163 => n 1 3
  | 164 => n 1 4
  | 165 => n 2 2
  | 166 => n 2 3
  | 167 => n 2 4
  | 168 => n 3 2
  | 169 => n 3 3
  | 170 => n 3 4
  | 171 => n 4 1
  | 172 => n 4 3
  | 173 => n 4 4
  | 174 => n 5 1
  | 175 => n 5 3
  | 176 => n 5 4
  | 177 => n 6 1
  | 178 => n 6 3
  | 179 => n 6 4
  | 180 => n 7 1
  | 181 => n 7 2
  | 182 => n 7 4
  | 183 => n 8 1
  | 184 => n 8 2
  | 185 => n 8 4
  | 186 => n 9 1
  | 187 => n 9 2
  | 188 => n 9 4
  | 189 => n 10 1
  | 190 => n 10 2
  | 191 => n 10 3
  | 192 => n 10 0
  | 193 => n 11 1
  | 194 => n 11 2
  | 195 => n 11 3
  | 196 => n 11 0
  | 197 => n 12 1
  | 198 => n 12 2
  | 199 => n 12 3
  | 200 => n 12 0
  | 201 => sb e 1 2 5
  | 202 => sb e 1 2 6
  | 203 => sb e 1 2 8
  | 204 => sb e 1 2 9
  | 205 => sb e 1 2 10
  | 206 => sb e 1 2 11
  | 207 => sb e 1 2 12
  | 208 => sb e 1 3 5
  | 209 => sb e 1 3 6
  | 210 => sb e 1 3 8
  | 211 => sb e 1 3 9
  | 212 => sb e 1 3 10
  | 213 => sb e 1 3 11
  | 214 => sb e 1 3 12
  | 215 => sb e 2 3 4
  | 216 => sb e 2 3 5
  | 217 => sb e 2 3 6
  | 218 => sb e 2 3 7
  | 219 => sb e 2 3 8
  | 220 => sb e 2 3 9
  | 221 => sb e 2 3 10
  | 222 => sb e 2 3 11
  | 223 => sb e 2 3 12
  | 224 => sb e 4 5 2
  | 225 => sb e 4 5 3
  | 226 => sb e 4 5 8
  | 227 => sb e 4 5 9
  | 228 => sb e 4 5 10
  | 229 => sb e 4 5 11
  | 230 => sb e 4 5 12
  | 231 => sb e 4 6 2
  | 232 => sb e 4 6 3
  | 233 => sb e 4 6 8
  | 234 => sb e 4 6 9
  | 235 => sb e 4 6 10
  | 236 => sb e 4 6 11
  | 237 => sb e 4 6 12
  | 238 => sb e 5 6 1
  | 239 => sb e 5 6 2
  | 240 => sb e 5 6 3
  | 241 => sb e 5 6 7
  | 242 => sb e 5 6 8
  | 243 => sb e 5 6 9
  | 244 => sb e 5 6 10
  | 245 => sb e 5 6 11
  | 246 => sb e 5 6 12
  | 247 => sb e 7 8 2
  | 248 => sb e 7 8 3
  | 249 => sb e 7 8 5
  | 250 => sb e 7 8 6
  | 251 => sb e 7 8 10
  | 252 => sb e 7 8 11
  | 253 => sb e 7 8 12
  | 254 => sb e 7 9 2
  | 255 => sb e 7 9 3
  | 256 => sb e 7 9 5
  | 257 => sb e 7 9 6
  | 258 => sb e 7 9 10
  | 259 => sb e 7 9 11
  | 260 => sb e 7 9 12
  | 261 => sb e 8 9 1
  | 262 => sb e 8 9 2
  | 263 => sb e 8 9 3
  | 264 => sb e 8 9 4
  | 265 => sb e 8 9 5
  | 266 => sb e 8 9 6
  | 267 => sb e 8 9 10
  | 268 => sb e 8 9 11
  | 269 => sb e 8 9 12
  | 270 => sb e 10 11 1
  | 271 => sb e 10 11 2
  | 272 => sb e 10 11 3
  | 273 => sb e 10 11 4
  | 274 => sb e 10 11 5
  | 275 => sb e 10 11 6
  | 276 => sb e 10 11 7
  | 277 => sb e 10 11 8
  | 278 => sb e 10 11 9
  | 279 => sb e 10 12 1
  | 280 => sb e 10 12 2
  | 281 => sb e 10 12 3
  | 282 => sb e 10 12 4
  | 283 => sb e 10 12 5
  | 284 => sb e 10 12 6
  | 285 => sb e 10 12 7
  | 286 => sb e 10 12 8
  | 287 => sb e 10 12 9
  | 288 => sb e 11 12 1
  | 289 => sb e 11 12 2
  | 290 => sb e 11 12 3
  | 291 => sb e 11 12 4
  | 292 => sb e 11 12 5
  | 293 => sb e 11 12 6
  | 294 => sb e 11 12 7
  | 295 => sb e 11 12 8
  | 296 => sb e 11 12 9
  | _ => 0

private def f2aP (e n : Nat → Nat → Nat) : Nat → Nat
  | 0 => e 1 5
  | 1 => e 1 6
  | 2 => e 1 8
  | 3 => e 1 9
  | 4 => e 2 4
  | 5 => e 2 5
  | 6 => e 2 6
  | 7 => e 2 7
  | 8 => e 2 8
  | 9 => e 2 9
  | 10 => e 3 4
  | 11 => e 3 5
  | 12 => e 3 6
  | 13 => e 3 7
  | 14 => e 3 8
  | 15 => e 3 9
  | 16 => e 4 8
  | 17 => e 4 9
  | 18 => e 5 7
  | 19 => e 5 8
  | 20 => e 5 9
  | 21 => e 6 7
  | 22 => e 6 8
  | 23 => e 6 9
  | 24 => sx e 1 5
  | 25 => sx e 1 6
  | 26 => sx e 1 8
  | 27 => sx e 1 9
  | 28 => sx e 2 4
  | 29 => sx e 2 5
  | 30 => sx e 2 6
  | 31 => sx e 2 7
  | 32 => sx e 2 8
  | 33 => sx e 2 9
  | 34 => sx e 3 4
  | 35 => sx e 3 5
  | 36 => sx e 3 6
  | 37 => sx e 3 7
  | 38 => sx e 3 8
  | 39 => sx e 3 9
  | 40 => sx e 4 8
  | 41 => sx e 4 9
  | 42 => sx e 5 7
  | 43 => sx e 5 8
  | 44 => sx e 5 9
  | 45 => sx e 6 7
  | 46 => sx e 6 8
  | 47 => sx e 6 9
  | 48 => sh e 1 5
  | 49 => sh e 1 6
  | 50 => sh e 1 8
  | 51 => sh e 1 9
  | 52 => sh e 2 4
  | 53 => sh e 2 5
  | 54 => sh e 2 6
  | 55 => sh e 2 7
  | 56 => sh e 2 8
  | 57 => sh e 2 9
  | 58 => sh e 3 4
  | 59 => sh e 3 5
  | 60 => sh e 3 6
  | 61 => sh e 3 7
  | 62 => sh e 3 8
  | 63 => sh e 3 9
  | 64 => sh e 4 8
  | 65 => sh e 4 9
  | 66 => sh e 5 7
  | 67 => sh e 5 8
  | 68 => sh e 5 9
  | 69 => sh e 6 7
  | 70 => sh e 6 8
  | 71 => sh e 6 9
  | 72 => n 1 2
  | 73 => n 1 3
  | 74 => n 2 2
  | 75 => n 2 3
  | 76 => n 3 2
  | 77 => n 3 3
  | 78 => n 4 1
  | 79 => n 4 3
  | 80 => n 5 1
  | 81 => n 5 3
  | 82 => n 6 1
  | 83 => n 6 3
  | 84 => n 7 1
  | 85 => n 7 2
  | 86 => n 8 1
  | 87 => n 8 2
  | 88 => n 9 1
  | 89 => n 9 2
  | 90 => sb e 1 2 5
  | 91 => sb e 1 2 6
  | 92 => sb e 1 2 8
  | 93 => sb e 1 2 9
  | 94 => sb e 1 3 5
  | 95 => sb e 1 3 6
  | 96 => sb e 1 3 8
  | 97 => sb e 1 3 9
  | 98 => sb e 2 3 4
  | 99 => sb e 2 3 5
  | 100 => sb e 2 3 6
  | 101 => sb e 2 3 7
  | 102 => sb e 2 3 8
  | 103 => sb e 2 3 9
  | 104 => sb e 4 5 2
  | 105 => sb e 4 5 3
  | 106 => sb e 4 5 8
  | 107 => sb e 4 5 9
  | 108 => sb e 4 6 2
  | 109 => sb e 4 6 3
  | 110 => sb e 4 6 8
  | 111 => sb e 4 6 9
  | 112 => sb e 5 6 1
  | 113 => sb e 5 6 2
  | 114 => sb e 5 6 3
  | 115 => sb e 5 6 7
  | 116 => sb e 5 6 8
  | 117 => sb e 5 6 9
  | 118 => sb e 7 8 2
  | 119 => sb e 7 8 3
  | 120 => sb e 7 8 5
  | 121 => sb e 7 8 6
  | 122 => sb e 7 9 2
  | 123 => sb e 7 9 3
  | 124 => sb e 7 9 5
  | 125 => sb e 7 9 6
  | 126 => sb e 8 9 1
  | 127 => sb e 8 9 2
  | 128 => sb e 8 9 3
  | 129 => sb e 8 9 4
  | 130 => sb e 8 9 5
  | 131 => sb e 8 9 6
  | _ => 0

private structure Se0Counts where
  e : Nat → Nat → Nat
  n : Nat → Nat → Nat
  esym : ∀ g1 g2, e g1 g2 = e g2 g1

private def Se0Counts.x (C : Se0Counts) (g1 g2 : Nat) : Nat := if C.e g1 g2 = 0 then 0 else 1
private def Se0Counts.h (C : Se0Counts) (g1 g2 : Nat) : Nat := if C.e g1 g2 ≤ 1 then 0 else 1
private def Se0Counts.b (C : Se0Counts) (y1 y2 yp : Nat) : Nat :=
  if 1 ≤ C.e y1 yp ∧ 1 ≤ C.e y2 yp then 1 else 0

private lemma Se0Counts.xsym (C : Se0Counts) (g1 g2 : Nat) : C.x g1 g2 = C.x g2 g1 := by
  simp [Se0Counts.x, C.esym g1 g2]
private lemma Se0Counts.hsym (C : Se0Counts) (g1 g2 : Nat) : C.h g1 g2 = C.h g2 g1 := by
  simp [Se0Counts.h, C.esym g1 g2]

/-- All named graph-theoretic constraint families (L1–L6) on a labeled Se0Counts. -/
private structure Se0Valid (C : Se0Counts) : Prop where
  cap_le : ∀ g1 g2, C.e g1 g2 ≤ min (grpCap g1) (grpCap g2)
  wdeg : C.e 0 10 + C.e 0 11 + C.e 0 12 ≤ 1
  nsum_p1 : ∀ g, 1 ≤ g → g ≤ 3 → C.n g 2 + C.n g 3 + C.n g 4 ≤ grpCap g
  nsum_p2 : ∀ g, 4 ≤ g → g ≤ 6 → C.n g 1 + C.n g 3 + C.n g 4 ≤ grpCap g
  nsum_p3 : ∀ g, 7 ≤ g → g ≤ 9 → C.n g 1 + C.n g 2 + C.n g 4 ≤ grpCap g
  nsum_p4 : ∀ g, 10 ≤ g → g ≤ 12 → C.n g 1 + C.n g 2 + C.n g 3 + C.n g 0 ≤ 3
  en_le : ∀ g1 g2, 1 ≤ g1 → g1 ≤ 12 → grpBranch g1 ≠ grpBranch g2 →
    C.e g1 g2 ≤ C.n g1 (grpBranch g2)
  iso : ∀ g1 g2 g3, 1 ≤ g1 → g1 ≤ 12 → 1 ≤ g2 → g2 ≤ 12 → 1 ≤ g3 → g3 ≤ 12 →
    g2 ≠ g3 → grpBranch g2 = grpBranch g3 → grpBranch g1 ≠ grpBranch g2 →
    C.h g1 g2 + C.x g1 g3 ≤ 1
  ubr : ∀ y1 y2, 1 ≤ y1 → y1 ≤ 12 → 1 ≤ y2 → y2 ≤ 12 → y1 < y2 → grpBranch y1 = grpBranch y2 →
    (∑ yp ∈ Finset.Icc 1 12,
      if grpBranch yp ≠ grpBranch y1
         ∧ ¬((y1 = 1 ∨ y1 = 4 ∨ y1 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7))
         ∧ ¬((y2 = 1 ∨ y2 = 4 ∨ y2 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7))
      then C.b y1 y2 yp else 0) ≤ 1
  F1 : ∀ g zi zj, 1 ≤ g → g ≤ 12 → g ≠ 1 → g ≠ 4 → g ≠ 7 →
    (zi = 1 ∨ zi = 4 ∨ zi = 7) → (zj = 1 ∨ zj = 4 ∨ zj = 7) → zi ≠ zj →
    grpBranch g ≠ grpBranch zi → grpBranch g ≠ grpBranch zj →
    C.x g zi + C.x g zj ≤ 1
  F2a : ∀ cm cm' zi, 10 ≤ cm → cm ≤ 12 → 10 ≤ cm' → cm' ≤ 12 → cm ≠ cm' →
    (zi = 1 ∨ zi = 4 ∨ zi = 7) → C.x 0 cm + C.x zi cm' ≤ 1
  F2b : ∀ cm yi, 10 ≤ cm → cm ≤ 12 → (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    C.x 0 cm + C.x yi cm ≤ 1
  F3a : ∀ yi cm uj uk, (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) → 10 ≤ cm → cm ≤ 12 →
    1 ≤ uj → uj ≤ 9 → 1 ≤ uk → uk ≤ 9 →
    grpBranch uj ≠ grpBranch yi → grpBranch uk ≠ grpBranch yi → grpBranch uj ≠ grpBranch uk →
    C.x yi cm + C.x uj uk ≤ 1
  F3bc : ∀ yi y' cm uj, (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) → 10 ≤ cm → cm ≤ 12 →
    1 ≤ y' → y' ≤ 9 → grpBranch y' = grpBranch yi → y' ≠ yi →
    (uj = 2 ∨ uj = 3 ∨ uj = 5 ∨ uj = 6 ∨ uj = 8 ∨ uj = 9) → grpBranch uj ≠ grpBranch yi →
    C.x yi cm + C.x y' uj ≤ 1
  F3d : ∀ yi cm uj cm', (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    10 ≤ cm → cm ≤ 12 → 10 ≤ cm' → cm' ≤ 12 → cm ≠ cm' →
    1 ≤ uj → uj ≤ 9 → grpBranch uj ≠ grpBranch yi →
    C.x yi cm + C.x uj cm' ≤ 1
  F4 : ∀ zi cm yi yj, (zi = 1 ∨ zi = 4 ∨ zi = 7) → 10 ≤ cm → cm ≤ 12 →
    (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) → grpBranch yi = grpBranch zi →
    (yj = 2 ∨ yj = 3 ∨ yj = 5 ∨ yj = 6 ∨ yj = 8 ∨ yj = 9) → grpBranch yj ≠ grpBranch zi →
    C.x zi cm + C.x yi yj ≤ 1
  B1 : ∀ yi ypi zj aj bj zk,
    (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    (ypi = 2 ∨ ypi = 3 ∨ ypi = 5 ∨ ypi = 6 ∨ ypi = 8 ∨ ypi = 9) →
    grpBranch ypi = grpBranch yi → ypi ≠ yi →
    (zj = 1 ∨ zj = 4 ∨ zj = 7) →
    (aj = 2 ∨ aj = 3 ∨ aj = 5 ∨ aj = 6 ∨ aj = 8 ∨ aj = 9) →
    (bj = 2 ∨ bj = 3 ∨ bj = 5 ∨ bj = 6 ∨ bj = 8 ∨ bj = 9) →
    grpBranch aj = grpBranch zj → grpBranch bj = grpBranch zj → aj ≠ bj →
    (zk = 1 ∨ zk = 4 ∨ zk = 7) →
    grpBranch zj ≠ grpBranch yi → grpBranch zk ≠ grpBranch yi → grpBranch zj ≠ grpBranch zk →
    C.b zj aj yi + C.x bj ypi + C.x bj zk ≤ 2
  B2 : ∀ yi zj yj zk ak,
    (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    (zj = 1 ∨ zj = 4 ∨ zj = 7) → (yj = 2 ∨ yj = 3 ∨ yj = 5 ∨ yj = 6 ∨ yj = 8 ∨ yj = 9) → grpBranch yj = grpBranch zj →
    (zk = 1 ∨ zk = 4 ∨ zk = 7) → (ak = 2 ∨ ak = 3 ∨ ak = 5 ∨ ak = 6 ∨ ak = 8 ∨ ak = 9) → grpBranch ak = grpBranch zk →
    grpBranch zj ≠ grpBranch yi → grpBranch zk ≠ grpBranch yi → grpBranch zj ≠ grpBranch zk →
    C.b zk ak yi + C.x zj ak + C.x zk yj ≤ 2
  W : ∀ yi yj zk yk,
    (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
    (yj = 2 ∨ yj = 3 ∨ yj = 5 ∨ yj = 6 ∨ yj = 8 ∨ yj = 9) →
    (zk = 1 ∨ zk = 4 ∨ zk = 7) → (yk = 2 ∨ yk = 3 ∨ yk = 5 ∨ yk = 6 ∨ yk = 8 ∨ yk = 9) → grpBranch yk = grpBranch zk →
    grpBranch yj ≠ grpBranch yi → grpBranch zk ≠ grpBranch yi → grpBranch zk ≠ grpBranch yj →
    C.x zk yi + C.x yi yj + C.x yj yk + C.e 0 10 + C.e 0 11 + C.e 0 12 ≤ 3

private def fFull (C : Se0Counts) : Nat → Nat := fFullP C.e C.n
private def f2a (C : Se0Counts) : Nat → Nat := f2aP C.e C.n

private lemma se0ValidP_of_Se0Valid (C : Se0Counts) (hV : Se0Valid C) :
    se0ValidP C.e C.n :=
  ⟨C.esym, hV.cap_le, hV.wdeg, hV.nsum_p1, hV.nsum_p2, hV.nsum_p3, hV.nsum_p4, hV.en_le, hV.iso, hV.ubr, hV.F1, hV.F2a, hV.F2b, hV.F3a, hV.F3bc, hV.F3d, hV.F4, hV.B1, hV.B2, hV.W⟩

end Se0Wiring

open SimpleGraph Finset
open scoped Classical

namespace Theta333Se0Bridge

variable {V : Type} [Fintype V] {M : SimpleGraph V} [DecidableRel M.Adj]

-- ============================================================
-- 1. Basic xcnt / hcnt / bcnt / f2a helpers
-- ============================================================

lemma xcnt_01 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) :
    xcnt M x w F g1 g2 = 0 ∨ xcnt M x w F g1 g2 = 1 := by
  unfold xcnt; split_ifs <;> simp

lemma hcnt_01 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) :
    hcnt M x w F g1 g2 = 0 ∨ hcnt M x w F g1 g2 = 1 := by
  unfold hcnt; split_ifs <;> simp

lemma bcnt_01 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F y1 y2 yp = 0 ∨ bcnt M x w F y1 y2 yp = 1 := by
  unfold bcnt; split_ifs <;> simp

lemma ecnt_eq_zero_of_xcnt_eq_zero {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ)
    (h : xcnt M x w F g1 g2 = 0) : ecnt M x w F g1 g2 = 0 := by
  unfold xcnt at h; by_cases hz : ecnt M x w F g1 g2 = 0
  · exact hz
  · simp [hz] at h

lemma xcnt_sym {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) :
    xcnt M x w F g1 g2 = xcnt M x w F g2 g1 := by
  unfold xcnt; rw [ecnt_sym]

lemma xcnt_eq_one_of_bcnt_eq_one {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ)
    (h : bcnt M x w F y1 y2 yp = 1) :
    xcnt M x w F yp y1 = 1 ∧ xcnt M x w F yp y2 = 1 := by
  unfold bcnt at h; by_cases hb : 1 ≤ ecnt M x w F y1 yp ∧ 1 ≤ ecnt M x w F y2 yp
  · obtain ⟨h1, h2⟩ := hb
    rw [xcnt_sym F yp y1, xcnt_sym F yp y2]
    unfold xcnt
    have h1' : ecnt M x w F y1 yp ≠ 0 := by omega
    have h2' : ecnt M x w F y2 yp ≠ 0 := by omega
    simp [h1', h2']
  · simp [hb] at h

theorem f2a_01 {x w : V} (F : Se0Frame M x w) :
    ∀ v, (24 ≤ v ∧ v < 72) ∨ 90 ≤ v → f2a M x w F v = 0 ∨ f2a M x w F v = 1
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => fun h => by omega
  | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 => fun _ => xcnt_01 F _ _
  | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 => fun _ => hcnt_01 F _ _
  | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 | 83 | 84 | 85 | 86 | 87 | 88 | 89 => fun h => by omega
  | 90 | 91 | 92 | 93 | 94 | 95 | 96 | 97 | 98 | 99 | 100 | 101 | 102 | 103 | 104 | 105 | 106 | 107 | 108 | 109 | 110 | 111 | 112 | 113 | 114 | 115 | 116 | 117 | 118 | 119 | 120 | 121 | 122 | 123 | 124 | 125 | 126 | 127 | 128 | 129 | 130 | 131 => fun _ => bcnt_01 F _ _ _
  | _ + 132 => fun _ => Or.inl rfl

-- ============================================================
-- 2. hCase2aSplit (blocked range sum — zero isDefEq overhead)
-- ============================================================

private def Is_C4_zero (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Prop :=
  ∀ g, 1 ≤ g → g ≤ 9 → ∀ cm, 10 ≤ cm → cm ≤ 12 → xcnt M x w F g cm = 0

private lemma sum_range_split (g : ℕ → ℕ) (a b : ℕ) :
    ∑ i ∈ Finset.range (a + b), g i = (∑ i ∈ Finset.range a, g i) + ∑ i ∈ Finset.range b, g (a + i) := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih, Nat.add_assoc]

private lemma sum_range_6 (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range 6, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  simp [Finset.sum_range_succ]

private lemma sum_range_9 (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range 9, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  simp [Finset.sum_range_succ]

theorem hCase2aSplit {x w : V} (F : Se0Frame M x w) (hc4 : Is_C4_zero M x w F) :
    ∑ i ∈ Finset.range 54, fFull M x w F i =
      ewcnt M x w F + ∑ i ∈ Finset.range 24, f2a M x w F i := by
  have z : ∀ g, 1 ≤ g → g ≤ 9 → ∀ cm, 10 ≤ cm → cm ≤ 12 → ecnt M x w F g cm = 0 :=
    fun g hg1 hg2 cm hcm1 hcm2 => ecnt_eq_zero_of_xcnt_eq_zero F g cm (hc4 g hg1 hg2 cm hcm1 hcm2)
  have h54 : ∑ i ∈ Finset.range 54, fFull M x w F i =
      (∑ i ∈ Finset.range 9, fFull M x w F i) +
      (∑ i ∈ Finset.range 9, fFull M x w F (9 + i)) +
      (∑ i ∈ Finset.range 9, fFull M x w F (18 + i)) +
      (∑ i ∈ Finset.range 9, fFull M x w F (27 + i)) +
      (∑ i ∈ Finset.range 9, fFull M x w F (36 + i)) +
      (∑ i ∈ Finset.range 9, fFull M x w F (45 + i)) := by
    have s1 : ∑ i ∈ Finset.range 54, fFull M x w F i = (∑ i ∈ Finset.range 45, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (45 + i) := sum_range_split _ 45 9
    have s2 : ∑ i ∈ Finset.range 45, fFull M x w F i = (∑ i ∈ Finset.range 36, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (36 + i) := sum_range_split _ 36 9
    have s3 : ∑ i ∈ Finset.range 36, fFull M x w F i = (∑ i ∈ Finset.range 27, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (27 + i) := sum_range_split _ 27 9
    have s4 : ∑ i ∈ Finset.range 27, fFull M x w F i = (∑ i ∈ Finset.range 18, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (18 + i) := sum_range_split _ 18 9
    have s5 : ∑ i ∈ Finset.range 18, fFull M x w F i = (∑ i ∈ Finset.range 9, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (9 + i) := sum_range_split _ 9 9
    omega
  have h24 : ∑ i ∈ Finset.range 24, f2a M x w F i =
      (∑ i ∈ Finset.range 9, f2a M x w F i) +
      (∑ i ∈ Finset.range 9, f2a M x w F (9 + i)) +
      (∑ i ∈ Finset.range 6, f2a M x w F (18 + i)) := by
    have s1 : ∑ i ∈ Finset.range 24, f2a M x w F i = (∑ i ∈ Finset.range 18, f2a M x w F i) + ∑ i ∈ Finset.range 6, f2a M x w F (18 + i) := sum_range_split _ 18 6
    have s2 : ∑ i ∈ Finset.range 18, f2a M x w F i = (∑ i ∈ Finset.range 9, f2a M x w F i) + ∑ i ∈ Finset.range 9, f2a M x w F (9 + i) := sum_range_split _ 9 9
    omega
  have b1 : ∑ i ∈ Finset.range 9, fFull M x w F i =
      ewcnt M x w F + ecnt M x w F 1 5 + ecnt M x w F 1 6 + ecnt M x w F 1 8 + ecnt M x w F 1 9 := by
    have e1 : ∑ i ∈ Finset.range 9, fFull M x w F i =
        ecnt M x w F 0 10 + ecnt M x w F 0 11 + ecnt M x w F 0 12 +
        ecnt M x w F 1 5 + ecnt M x w F 1 6 + ecnt M x w F 1 8 + ecnt M x w F 1 9 +
        ecnt M x w F 1 10 + ecnt M x w F 1 11 := by rw [sum_range_9]; rfl
    have h1 := z 1 (by omega) (by omega) 10 (by omega) (by omega)
    have h2 := z 1 (by omega) (by omega) 11 (by omega) (by omega)
    unfold ewcnt; omega
  have b2 : ∑ i ∈ Finset.range 9, fFull M x w F (9 + i) =
      ecnt M x w F 2 4 + ecnt M x w F 2 5 + ecnt M x w F 2 6 +
      ecnt M x w F 2 7 + ecnt M x w F 2 8 + ecnt M x w F 2 9 := by
    have e2 : ∑ i ∈ Finset.range 9, fFull M x w F (9 + i) =
        ecnt M x w F 1 12 + ecnt M x w F 2 4 + ecnt M x w F 2 5 + ecnt M x w F 2 6 +
        ecnt M x w F 2 7 + ecnt M x w F 2 8 + ecnt M x w F 2 9 +
        ecnt M x w F 2 10 + ecnt M x w F 2 11 := by rw [sum_range_9]; rfl
    have h1 := z 1 (by omega) (by omega) 12 (by omega) (by omega)
    have h2 := z 2 (by omega) (by omega) 10 (by omega) (by omega)
    have h3 := z 2 (by omega) (by omega) 11 (by omega) (by omega)
    omega
  have b3 : ∑ i ∈ Finset.range 9, fFull M x w F (18 + i) =
      ecnt M x w F 3 4 + ecnt M x w F 3 5 + ecnt M x w F 3 6 +
      ecnt M x w F 3 7 + ecnt M x w F 3 8 + ecnt M x w F 3 9 := by
    have e3 : ∑ i ∈ Finset.range 9, fFull M x w F (18 + i) =
        ecnt M x w F 2 12 + ecnt M x w F 3 4 + ecnt M x w F 3 5 + ecnt M x w F 3 6 +
        ecnt M x w F 3 7 + ecnt M x w F 3 8 + ecnt M x w F 3 9 +
        ecnt M x w F 3 10 + ecnt M x w F 3 11 := by rw [sum_range_9]; rfl
    have h1 := z 2 (by omega) (by omega) 12 (by omega) (by omega)
    have h2 := z 3 (by omega) (by omega) 10 (by omega) (by omega)
    have h3 := z 3 (by omega) (by omega) 11 (by omega) (by omega)
    omega
  have b4 : ∑ i ∈ Finset.range 9, fFull M x w F (27 + i) =
      ecnt M x w F 4 8 + ecnt M x w F 4 9 +
      ecnt M x w F 5 7 + ecnt M x w F 5 8 + ecnt M x w F 5 9 := by
    have e4 : ∑ i ∈ Finset.range 9, fFull M x w F (27 + i) =
        ecnt M x w F 3 12 + ecnt M x w F 4 8 + ecnt M x w F 4 9 +
        ecnt M x w F 4 10 + ecnt M x w F 4 11 + ecnt M x w F 4 12 +
        ecnt M x w F 5 7 + ecnt M x w F 5 8 + ecnt M x w F 5 9 := by rw [sum_range_9]; rfl
    have h1 := z 3 (by omega) (by omega) 12 (by omega) (by omega)
    have h2 := z 4 (by omega) (by omega) 10 (by omega) (by omega)
    have h3 := z 4 (by omega) (by omega) 11 (by omega) (by omega)
    have h4 := z 4 (by omega) (by omega) 12 (by omega) (by omega)
    omega
  have b5 : ∑ i ∈ Finset.range 9, fFull M x w F (36 + i) =
      ecnt M x w F 6 7 + ecnt M x w F 6 8 + ecnt M x w F 6 9 := by
    have e5 : ∑ i ∈ Finset.range 9, fFull M x w F (36 + i) =
        ecnt M x w F 5 10 + ecnt M x w F 5 11 + ecnt M x w F 5 12 +
        ecnt M x w F 6 7 + ecnt M x w F 6 8 + ecnt M x w F 6 9 +
        ecnt M x w F 6 10 + ecnt M x w F 6 11 + ecnt M x w F 6 12 := by rw [sum_range_9]; rfl
    have h1 := z 5 (by omega) (by omega) 10 (by omega) (by omega)
    have h2 := z 5 (by omega) (by omega) 11 (by omega) (by omega)
    have h3 := z 5 (by omega) (by omega) 12 (by omega) (by omega)
    have h4 := z 6 (by omega) (by omega) 10 (by omega) (by omega)
    have h5 := z 6 (by omega) (by omega) 11 (by omega) (by omega)
    have h6 := z 6 (by omega) (by omega) 12 (by omega) (by omega)
    omega
  have b6 : ∑ i ∈ Finset.range 9, fFull M x w F (45 + i) = 0 := by
    have e6 : ∑ i ∈ Finset.range 9, fFull M x w F (45 + i) =
        ecnt M x w F 7 10 + ecnt M x w F 7 11 + ecnt M x w F 7 12 +
        ecnt M x w F 8 10 + ecnt M x w F 8 11 + ecnt M x w F 8 12 +
        ecnt M x w F 9 10 + ecnt M x w F 9 11 + ecnt M x w F 9 12 := by rw [sum_range_9]; rfl
    have h1 := z 7 (by omega) (by omega) 10 (by omega) (by omega)
    have h2 := z 7 (by omega) (by omega) 11 (by omega) (by omega)
    have h3 := z 7 (by omega) (by omega) 12 (by omega) (by omega)
    have h4 := z 8 (by omega) (by omega) 10 (by omega) (by omega)
    have h5 := z 8 (by omega) (by omega) 11 (by omega) (by omega)
    have h6 := z 8 (by omega) (by omega) 12 (by omega) (by omega)
    have h7 := z 9 (by omega) (by omega) 10 (by omega) (by omega)
    have h8 := z 9 (by omega) (by omega) 11 (by omega) (by omega)
    have h9 := z 9 (by omega) (by omega) 12 (by omega) (by omega)
    omega
  have a1 : ∑ i ∈ Finset.range 9, f2a M x w F i =
      ecnt M x w F 1 5 + ecnt M x w F 1 6 + ecnt M x w F 1 8 + ecnt M x w F 1 9 +
      ecnt M x w F 2 4 + ecnt M x w F 2 5 + ecnt M x w F 2 6 + ecnt M x w F 2 7 + ecnt M x w F 2 8 := by
    rw [sum_range_9]; rfl
  have a2 : ∑ i ∈ Finset.range 9, f2a M x w F (9 + i) =
      ecnt M x w F 2 9 + ecnt M x w F 3 4 + ecnt M x w F 3 5 + ecnt M x w F 3 6 +
      ecnt M x w F 3 7 + ecnt M x w F 3 8 + ecnt M x w F 3 9 + ecnt M x w F 4 8 + ecnt M x w F 4 9 := by
    rw [sum_range_9]; rfl
  have a3 : ∑ i ∈ Finset.range 6, f2a M x w F (18 + i) =
      ecnt M x w F 5 7 + ecnt M x w F 5 8 + ecnt M x w F 5 9 +
      ecnt M x w F 6 7 + ecnt M x w F 6 8 + ecnt M x w F 6 9 := by
    rw [sum_range_6]; rfl
  omega

-- ============================================================
-- 3. Frame symmetry swaps (all 9 generators + named permutations)
-- ============================================================

private lemma set3_swap23 {α : Type} (a b c : α) : ({a, b, c} : Finset α) = {a, c, b} := by ext u; simp; tauto
private lemma set3_swap12 {α : Type} (a b c : α) : ({a, b, c} : Finset α) = {b, a, c} := by ext u; simp; tauto
private lemma set3_swap13 {α : Type} (a b c : α) : ({a, b, c} : Finset α) = {c, b, a} := by ext u; simp; tauto
private lemma set4_swap12 {α : Type} (a b c d : α) : ({a, b, c, d} : Finset α) = {b, a, c, d} := by ext u; simp; tauto
private lemma set4_swap13 {α : Type} (a b c d : α) : ({a, b, c, d} : Finset α) = {c, b, a, d} := by ext u; simp; tauto
private lemma set4_swap23 {α : Type} (a b c d : α) : ({a, b, c, d} : Finset α) = {a, c, b, d} := by ext u; simp; tauto

private def Se0Frame.swap_p12 {x w : V} (F : Se0Frame M x w) : Se0Frame M x w where
  p1 := F.p2; p2 := F.p1; p3 := F.p3; p4 := F.p4
  z1 := F.z2; a1 := F.a2; b1 := F.b2; z2 := F.z1; a2 := F.a1; b2 := F.b1
  z3 := F.z3; a3 := F.a3; b3 := F.b3; c1 := F.c1; c2 := F.c2; c3 := F.c3
  hL1 := F.hL1.trans (set4_swap12 _ _ _ _)
  hB1 := F.hB2; hB2 := F.hB1; hB3 := F.hB3; hB4 := F.hB4
  hwz1 := F.hwz2; hwz2 := F.hwz1; hwz3 := F.hwz3; hnow4 := F.hnow4

private def Se0Frame.swap_p13 {x w : V} (F : Se0Frame M x w) : Se0Frame M x w where
  p1 := F.p3; p2 := F.p2; p3 := F.p1; p4 := F.p4
  z1 := F.z3; a1 := F.a3; b1 := F.b3; z2 := F.z2; a2 := F.a2; b2 := F.b2
  z3 := F.z1; a3 := F.a1; b3 := F.b1; c1 := F.c1; c2 := F.c2; c3 := F.c3
  hL1 := F.hL1.trans (set4_swap13 _ _ _ _)
  hB1 := F.hB3; hB2 := F.hB2; hB3 := F.hB1; hB4 := F.hB4
  hwz1 := F.hwz3; hwz2 := F.hwz2; hwz3 := F.hwz1; hnow4 := F.hnow4

private def Se0Frame.swap_p23 {x w : V} (F : Se0Frame M x w) : Se0Frame M x w where
  p1 := F.p1; p2 := F.p3; p3 := F.p2; p4 := F.p4
  z1 := F.z1; a1 := F.a1; b1 := F.b1; z2 := F.z3; a2 := F.a3; b2 := F.b3
  z3 := F.z2; a3 := F.a2; b3 := F.b2; c1 := F.c1; c2 := F.c2; c3 := F.c3
  hL1 := F.hL1.trans (set4_swap23 _ _ _ _)
  hB1 := F.hB1; hB2 := F.hB3; hB3 := F.hB2; hB4 := F.hB4
  hwz1 := F.hwz1; hwz2 := F.hwz3; hwz3 := F.hwz2; hnow4 := F.hnow4

private def Se0Frame.swap_ab1 {x w : V} (F : Se0Frame M x w) : Se0Frame M x w where
  p1 := F.p1; p2 := F.p2; p3 := F.p3; p4 := F.p4
  z1 := F.z1; a1 := F.b1; b1 := F.a1; z2 := F.z2; a2 := F.a2; b2 := F.b2
  z3 := F.z3; a3 := F.a3; b3 := F.b3; c1 := F.c1; c2 := F.c2; c3 := F.c3
  hL1 := F.hL1; hB1 := F.hB1.trans (set3_swap23 _ _ _); hB2 := F.hB2; hB3 := F.hB3; hB4 := F.hB4
  hwz1 := F.hwz1; hwz2 := F.hwz2; hwz3 := F.hwz3; hnow4 := F.hnow4

private def Se0Frame.swap_ab2 {x w : V} (F : Se0Frame M x w) : Se0Frame M x w where
  p1 := F.p1; p2 := F.p2; p3 := F.p3; p4 := F.p4
  z1 := F.z1; a1 := F.a1; b1 := F.b1; z2 := F.z2; a2 := F.b2; b2 := F.a2
  z3 := F.z3; a3 := F.a3; b3 := F.b3; c1 := F.c1; c2 := F.c2; c3 := F.c3
  hL1 := F.hL1; hB1 := F.hB1; hB2 := F.hB2.trans (set3_swap23 _ _ _); hB3 := F.hB3; hB4 := F.hB4
  hwz1 := F.hwz1; hwz2 := F.hwz2; hwz3 := F.hwz3; hnow4 := F.hnow4

private def Se0Frame.swap_ab3 {x w : V} (F : Se0Frame M x w) : Se0Frame M x w where
  p1 := F.p1; p2 := F.p2; p3 := F.p3; p4 := F.p4
  z1 := F.z1; a1 := F.a1; b1 := F.b1; z2 := F.z2; a2 := F.a2; b2 := F.b2
  z3 := F.z3; a3 := F.b3; b3 := F.a3; c1 := F.c1; c2 := F.c2; c3 := F.c3
  hL1 := F.hL1; hB1 := F.hB1; hB2 := F.hB2; hB3 := F.hB3.trans (set3_swap23 _ _ _); hB4 := F.hB4
  hwz1 := F.hwz1; hwz2 := F.hwz2; hwz3 := F.hwz3; hnow4 := F.hnow4

private def Se0Frame.swap_c12 {x w : V} (F : Se0Frame M x w) : Se0Frame M x w where
  p1 := F.p1; p2 := F.p2; p3 := F.p3; p4 := F.p4
  z1 := F.z1; a1 := F.a1; b1 := F.b1; z2 := F.z2; a2 := F.a2; b2 := F.b2
  z3 := F.z3; a3 := F.a3; b3 := F.b3; c1 := F.c2; c2 := F.c1; c3 := F.c3
  hL1 := F.hL1; hB1 := F.hB1; hB2 := F.hB2; hB3 := F.hB3; hB4 := F.hB4.trans (set3_swap12 _ _ _)
  hwz1 := F.hwz1; hwz2 := F.hwz2; hwz3 := F.hwz3; hnow4 := F.hnow4

private def Se0Frame.swap_c13 {x w : V} (F : Se0Frame M x w) : Se0Frame M x w where
  p1 := F.p1; p2 := F.p2; p3 := F.p3; p4 := F.p4
  z1 := F.z1; a1 := F.a1; b1 := F.b1; z2 := F.z2; a2 := F.a2; b2 := F.b2
  z3 := F.z3; a3 := F.a3; b3 := F.b3; c1 := F.c3; c2 := F.c2; c3 := F.c1
  hL1 := F.hL1; hB1 := F.hB1; hB2 := F.hB2; hB3 := F.hB3; hB4 := F.hB4.trans (set3_swap13 _ _ _)
  hwz1 := F.hwz1; hwz2 := F.hwz2; hwz3 := F.hwz3; hnow4 := F.hnow4

private def Se0Frame.swap_c23 {x w : V} (F : Se0Frame M x w) : Se0Frame M x w where
  p1 := F.p1; p2 := F.p2; p3 := F.p3; p4 := F.p4
  z1 := F.z1; a1 := F.a1; b1 := F.b1; z2 := F.z2; a2 := F.a2; b2 := F.b2
  z3 := F.z3; a3 := F.a3; b3 := F.b3; c1 := F.c1; c2 := F.c3; c3 := F.c2
  hL1 := F.hL1; hB1 := F.hB1; hB2 := F.hB2; hB3 := F.hB3; hB4 := F.hB4.trans (set3_swap23 _ _ _)
  hwz1 := F.hwz1; hwz2 := F.hwz2; hwz3 := F.hwz3; hnow4 := F.hnow4

private def perm_p12 : ℕ → ℕ | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 1 | 5 => 2 | 6 => 3 | k => k
private def perm_p13 : ℕ → ℕ | 1 => 7 | 2 => 8 | 3 => 9 | 7 => 1 | 8 => 2 | 9 => 3 | k => k
private def perm_p23 : ℕ → ℕ | 4 => 7 | 5 => 8 | 6 => 9 | 7 => 4 | 8 => 5 | 9 => 6 | k => k
private def perm_ab1 : ℕ → ℕ | 2 => 3 | 3 => 2 | k => k
private def perm_ab2 : ℕ → ℕ | 5 => 6 | 6 => 5 | k => k
private def perm_ab3 : ℕ → ℕ | 8 => 9 | 9 => 8 | k => k
private def perm_c12 : ℕ → ℕ | 10 => 11 | 11 => 10 | k => k
private def perm_c13 : ℕ → ℕ | 10 => 12 | 12 => 10 | k => k
private def perm_c23 : ℕ → ℕ | 11 => 12 | 12 => 11 | k => k

private lemma grpSet_swap_p12 {x w : V} (F : Se0Frame M x w) (g : ℕ) : grpSet M x w F.swap_p12 g = grpSet M x w F (perm_p12 g) := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ <;> rfl
private lemma grpSet_swap_p13 {x w : V} (F : Se0Frame M x w) (g : ℕ) : grpSet M x w F.swap_p13 g = grpSet M x w F (perm_p13 g) := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ <;> rfl
private lemma grpSet_swap_p23 {x w : V} (F : Se0Frame M x w) (g : ℕ) : grpSet M x w F.swap_p23 g = grpSet M x w F (perm_p23 g) := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ <;> rfl
private lemma grpSet_swap_ab1 {x w : V} (F : Se0Frame M x w) (g : ℕ) : grpSet M x w F.swap_ab1 g = grpSet M x w F (perm_ab1 g) := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ <;> rfl
private lemma grpSet_swap_ab2 {x w : V} (F : Se0Frame M x w) (g : ℕ) : grpSet M x w F.swap_ab2 g = grpSet M x w F (perm_ab2 g) := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ <;> rfl
private lemma grpSet_swap_ab3 {x w : V} (F : Se0Frame M x w) (g : ℕ) : grpSet M x w F.swap_ab3 g = grpSet M x w F (perm_ab3 g) := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ <;> rfl
private lemma grpSet_swap_c12 {x w : V} (F : Se0Frame M x w) (g : ℕ) : grpSet M x w F.swap_c12 g = grpSet M x w F (perm_c12 g) := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ <;> rfl
private lemma grpSet_swap_c13 {x w : V} (F : Se0Frame M x w) (g : ℕ) : grpSet M x w F.swap_c13 g = grpSet M x w F (perm_c13 g) := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ <;> rfl
private lemma grpSet_swap_c23 {x w : V} (F : Se0Frame M x w) (g : ℕ) : grpSet M x w F.swap_c23 g = grpSet M x w F (perm_c23 g) := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ <;> rfl

private lemma ecnt_swap_p12 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : ecnt M x w F.swap_p12 g1 g2 = ecnt M x w F (perm_p12 g1) (perm_p12 g2) := by
  unfold ecnt; rw [grpSet_swap_p12, grpSet_swap_p12]
private lemma ecnt_swap_p13 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : ecnt M x w F.swap_p13 g1 g2 = ecnt M x w F (perm_p13 g1) (perm_p13 g2) := by
  unfold ecnt; rw [grpSet_swap_p13, grpSet_swap_p13]
private lemma ecnt_swap_p23 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : ecnt M x w F.swap_p23 g1 g2 = ecnt M x w F (perm_p23 g1) (perm_p23 g2) := by
  unfold ecnt; rw [grpSet_swap_p23, grpSet_swap_p23]
private lemma ecnt_swap_ab1 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : ecnt M x w F.swap_ab1 g1 g2 = ecnt M x w F (perm_ab1 g1) (perm_ab1 g2) := by
  unfold ecnt; rw [grpSet_swap_ab1, grpSet_swap_ab1]
private lemma ecnt_swap_ab2 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : ecnt M x w F.swap_ab2 g1 g2 = ecnt M x w F (perm_ab2 g1) (perm_ab2 g2) := by
  unfold ecnt; rw [grpSet_swap_ab2, grpSet_swap_ab2]
private lemma ecnt_swap_ab3 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : ecnt M x w F.swap_ab3 g1 g2 = ecnt M x w F (perm_ab3 g1) (perm_ab3 g2) := by
  unfold ecnt; rw [grpSet_swap_ab3, grpSet_swap_ab3]
private lemma ecnt_swap_c12 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : ecnt M x w F.swap_c12 g1 g2 = ecnt M x w F (perm_c12 g1) (perm_c12 g2) := by
  unfold ecnt; rw [grpSet_swap_c12, grpSet_swap_c12]
private lemma ecnt_swap_c13 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : ecnt M x w F.swap_c13 g1 g2 = ecnt M x w F (perm_c13 g1) (perm_c13 g2) := by
  unfold ecnt; rw [grpSet_swap_c13, grpSet_swap_c13]
private lemma ecnt_swap_c23 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : ecnt M x w F.swap_c23 g1 g2 = ecnt M x w F (perm_c23 g1) (perm_c23 g2) := by
  unfold ecnt; rw [grpSet_swap_c23, grpSet_swap_c23]

private lemma xcnt_swap_p12 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : xcnt M x w F.swap_p12 g1 g2 = xcnt M x w F (perm_p12 g1) (perm_p12 g2) := by
  unfold xcnt ecnt; rw [grpSet_swap_p12, grpSet_swap_p12]
private lemma xcnt_swap_p13 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : xcnt M x w F.swap_p13 g1 g2 = xcnt M x w F (perm_p13 g1) (perm_p13 g2) := by
  unfold xcnt ecnt; rw [grpSet_swap_p13, grpSet_swap_p13]
private lemma xcnt_swap_p23 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : xcnt M x w F.swap_p23 g1 g2 = xcnt M x w F (perm_p23 g1) (perm_p23 g2) := by
  unfold xcnt ecnt; rw [grpSet_swap_p23, grpSet_swap_p23]
private lemma xcnt_swap_ab1 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : xcnt M x w F.swap_ab1 g1 g2 = xcnt M x w F (perm_ab1 g1) (perm_ab1 g2) := by
  unfold xcnt ecnt; rw [grpSet_swap_ab1, grpSet_swap_ab1]
private lemma xcnt_swap_ab2 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : xcnt M x w F.swap_ab2 g1 g2 = xcnt M x w F (perm_ab2 g1) (perm_ab2 g2) := by
  unfold xcnt ecnt; rw [grpSet_swap_ab2, grpSet_swap_ab2]
private lemma xcnt_swap_ab3 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : xcnt M x w F.swap_ab3 g1 g2 = xcnt M x w F (perm_ab3 g1) (perm_ab3 g2) := by
  unfold xcnt ecnt; rw [grpSet_swap_ab3, grpSet_swap_ab3]
private lemma xcnt_swap_c12 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : xcnt M x w F.swap_c12 g1 g2 = xcnt M x w F (perm_c12 g1) (perm_c12 g2) := by
  unfold xcnt ecnt; rw [grpSet_swap_c12, grpSet_swap_c12]
private lemma xcnt_swap_c13 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : xcnt M x w F.swap_c13 g1 g2 = xcnt M x w F (perm_c13 g1) (perm_c13 g2) := by
  unfold xcnt ecnt; rw [grpSet_swap_c13, grpSet_swap_c13]
private lemma xcnt_swap_c23 {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) : xcnt M x w F.swap_c23 g1 g2 = xcnt M x w F (perm_c23 g1) (perm_c23 g2) := by
  unfold xcnt ecnt; rw [grpSet_swap_c23, grpSet_swap_c23]

private lemma is_C4_zero_swap_p12 {x w : V} (F : Se0Frame M x w) (h : Is_C4_zero M x w F) : Is_C4_zero M x w F.swap_p12 := by
  intro g hg1 hg2 cm hcm1 hcm2; rw [xcnt_swap_p12]
  exact h _ (by interval_cases g <;> simp [perm_p12])
            (by interval_cases g <;> simp [perm_p12])
            _ (by interval_cases cm <;> simp [perm_p12])
            (by interval_cases cm <;> simp [perm_p12])

private lemma is_C4_zero_swap_p13 {x w : V} (F : Se0Frame M x w) (h : Is_C4_zero M x w F) : Is_C4_zero M x w F.swap_p13 := by
  intro g hg1 hg2 cm hcm1 hcm2; rw [xcnt_swap_p13]
  exact h _ (by interval_cases g <;> simp [perm_p13])
            (by interval_cases g <;> simp [perm_p13])
            _ (by interval_cases cm <;> simp [perm_p13])
            (by interval_cases cm <;> simp [perm_p13])

private lemma is_C4_zero_swap_p23 {x w : V} (F : Se0Frame M x w) (h : Is_C4_zero M x w F) : Is_C4_zero M x w F.swap_p23 := by
  intro g hg1 hg2 cm hcm1 hcm2; rw [xcnt_swap_p23]
  exact h _ (by interval_cases g <;> simp [perm_p23])
            (by interval_cases g <;> simp [perm_p23])
            _ (by interval_cases cm <;> simp [perm_p23])
            (by interval_cases cm <;> simp [perm_p23])

private lemma is_C4_zero_swap_ab1 {x w : V} (F : Se0Frame M x w) (h : Is_C4_zero M x w F) : Is_C4_zero M x w F.swap_ab1 := by
  intro g hg1 hg2 cm hcm1 hcm2; rw [xcnt_swap_ab1]
  exact h _ (by interval_cases g <;> simp [perm_ab1])
            (by interval_cases g <;> simp [perm_ab1])
            _ (by interval_cases cm <;> simp [perm_ab1])
            (by interval_cases cm <;> simp [perm_ab1])

private lemma is_C4_zero_swap_ab2 {x w : V} (F : Se0Frame M x w) (h : Is_C4_zero M x w F) : Is_C4_zero M x w F.swap_ab2 := by
  intro g hg1 hg2 cm hcm1 hcm2; rw [xcnt_swap_ab2]
  exact h _ (by interval_cases g <;> simp [perm_ab2])
            (by interval_cases g <;> simp [perm_ab2])
            _ (by interval_cases cm <;> simp [perm_ab2])
            (by interval_cases cm <;> simp [perm_ab2])

private def Is_ab_zero (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V) (F : Se0Frame M x w) : Prop :=
  ∀ g, (g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 8 ∨ g = 9) → ∀ cm, 10 ≤ cm → cm ≤ 12 → xcnt M x w F g cm = 0

private lemma ab_zero_swap_p12 {x w : V} (F : Se0Frame M x w) (h : Is_ab_zero M x w F) : Is_ab_zero M x w F.swap_p12 := by
  intro g hg cm h1 h2; rw [xcnt_swap_p12]
  exact h _ (by rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [perm_p12])
            _ (by interval_cases cm <;> simp [perm_p12])
            (by interval_cases cm <;> simp [perm_p12])

private lemma ab_zero_swap_p13 {x w : V} (F : Se0Frame M x w) (h : Is_ab_zero M x w F) : Is_ab_zero M x w F.swap_p13 := by
  intro g hg cm h1 h2; rw [xcnt_swap_p13]
  exact h _ (by rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [perm_p13])
            _ (by interval_cases cm <;> simp [perm_p13])
            (by interval_cases cm <;> simp [perm_p13])

private lemma ab_zero_swap_p23 {x w : V} (F : Se0Frame M x w) (h : Is_ab_zero M x w F) : Is_ab_zero M x w F.swap_p23 := by
  intro g hg cm h1 h2; rw [xcnt_swap_p23]
  exact h _ (by rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [perm_p23])
            _ (by interval_cases cm <;> simp [perm_p23])
            (by interval_cases cm <;> simp [perm_p23])

private lemma ab_zero_swap_ab2 {x w : V} (F : Se0Frame M x w) (h : Is_ab_zero M x w F) : Is_ab_zero M x w F.swap_ab2 := by
  intro g hg cm h1 h2; rw [xcnt_swap_ab2]
  exact h _ (by rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [perm_ab2])
            _ (by interval_cases cm <;> simp [perm_ab2])
            (by interval_cases cm <;> simp [perm_ab2])

private lemma ab_zero_swap_ab3 {x w : V} (F : Se0Frame M x w) (h : Is_ab_zero M x w F) : Is_ab_zero M x w F.swap_ab3 := by
  intro g hg cm h1 h2; rw [xcnt_swap_ab3]
  exact h _ (by rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [perm_ab3])
            _ (by interval_cases cm <;> simp [perm_ab3])
            (by interval_cases cm <;> simp [perm_ab3])

private lemma ab_zero_swap_c12 {x w : V} (F : Se0Frame M x w) (h : Is_ab_zero M x w F) : Is_ab_zero M x w F.swap_c12 := by
  intro g hg cm h1 h2; rw [xcnt_swap_c12]
  exact h _ (by rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [perm_c12])
            _ (by interval_cases cm <;> simp [perm_c12])
            (by interval_cases cm <;> simp [perm_c12])

private lemma ab_zero_swap_c13 {x w : V} (F : Se0Frame M x w) (h : Is_ab_zero M x w F) : Is_ab_zero M x w F.swap_c13 := by
  intro g hg cm h1 h2; rw [xcnt_swap_c13]
  exact h _ (by rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [perm_c13])
            _ (by interval_cases cm <;> simp [perm_c13])
            (by interval_cases cm <;> simp [perm_c13])

private lemma ab_zero_swap_c23 {x w : V} (F : Se0Frame M x w) (h : Is_ab_zero M x w F) : Is_ab_zero M x w F.swap_c23 := by
  intro g hg cm h1 h2; rw [xcnt_swap_c23]
  exact h _ (by rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [perm_c23])
            _ (by interval_cases cm <;> simp [perm_c23])
            (by interval_cases cm <;> simp [perm_c23])

private lemma bcnt_swap_p12 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F.swap_p12 y1 y2 yp = bcnt M x w F (perm_p12 y1) (perm_p12 y2) (perm_p12 yp) := by
  unfold bcnt; rw [ecnt_swap_p12, ecnt_swap_p12]

private lemma ewcnt_swap_p12 {x w : V} (F : Se0Frame M x w) :
    ewcnt M x w F.swap_p12 = ewcnt M x w F := by
  unfold ewcnt; rw [ecnt_swap_p12 F 0 10, ecnt_swap_p12 F 0 11, ecnt_swap_p12 F 0 12]
  simp only [perm_p12]; try omega

private lemma bcnt_swap_p13 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F.swap_p13 y1 y2 yp = bcnt M x w F (perm_p13 y1) (perm_p13 y2) (perm_p13 yp) := by
  unfold bcnt; rw [ecnt_swap_p13, ecnt_swap_p13]

private lemma ewcnt_swap_p13 {x w : V} (F : Se0Frame M x w) :
    ewcnt M x w F.swap_p13 = ewcnt M x w F := by
  unfold ewcnt; rw [ecnt_swap_p13 F 0 10, ecnt_swap_p13 F 0 11, ecnt_swap_p13 F 0 12]
  simp only [perm_p13]; try omega

private lemma bcnt_swap_p23 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F.swap_p23 y1 y2 yp = bcnt M x w F (perm_p23 y1) (perm_p23 y2) (perm_p23 yp) := by
  unfold bcnt; rw [ecnt_swap_p23, ecnt_swap_p23]

private lemma ewcnt_swap_p23 {x w : V} (F : Se0Frame M x w) :
    ewcnt M x w F.swap_p23 = ewcnt M x w F := by
  unfold ewcnt; rw [ecnt_swap_p23 F 0 10, ecnt_swap_p23 F 0 11, ecnt_swap_p23 F 0 12]
  simp only [perm_p23]; try omega

private lemma bcnt_swap_ab1 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F.swap_ab1 y1 y2 yp = bcnt M x w F (perm_ab1 y1) (perm_ab1 y2) (perm_ab1 yp) := by
  unfold bcnt; rw [ecnt_swap_ab1, ecnt_swap_ab1]

private lemma ewcnt_swap_ab1 {x w : V} (F : Se0Frame M x w) :
    ewcnt M x w F.swap_ab1 = ewcnt M x w F := by
  unfold ewcnt; rw [ecnt_swap_ab1 F 0 10, ecnt_swap_ab1 F 0 11, ecnt_swap_ab1 F 0 12]
  simp only [perm_ab1]; try omega

private lemma bcnt_swap_ab2 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F.swap_ab2 y1 y2 yp = bcnt M x w F (perm_ab2 y1) (perm_ab2 y2) (perm_ab2 yp) := by
  unfold bcnt; rw [ecnt_swap_ab2, ecnt_swap_ab2]

private lemma ewcnt_swap_ab2 {x w : V} (F : Se0Frame M x w) :
    ewcnt M x w F.swap_ab2 = ewcnt M x w F := by
  unfold ewcnt; rw [ecnt_swap_ab2 F 0 10, ecnt_swap_ab2 F 0 11, ecnt_swap_ab2 F 0 12]
  simp only [perm_ab2]; try omega

private lemma bcnt_swap_ab3 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F.swap_ab3 y1 y2 yp = bcnt M x w F (perm_ab3 y1) (perm_ab3 y2) (perm_ab3 yp) := by
  unfold bcnt; rw [ecnt_swap_ab3, ecnt_swap_ab3]

private lemma ewcnt_swap_ab3 {x w : V} (F : Se0Frame M x w) :
    ewcnt M x w F.swap_ab3 = ewcnt M x w F := by
  unfold ewcnt; rw [ecnt_swap_ab3 F 0 10, ecnt_swap_ab3 F 0 11, ecnt_swap_ab3 F 0 12]
  simp only [perm_ab3]; try omega

private lemma bcnt_swap_c12 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F.swap_c12 y1 y2 yp = bcnt M x w F (perm_c12 y1) (perm_c12 y2) (perm_c12 yp) := by
  unfold bcnt; rw [ecnt_swap_c12, ecnt_swap_c12]

private lemma ewcnt_swap_c12 {x w : V} (F : Se0Frame M x w) :
    ewcnt M x w F.swap_c12 = ewcnt M x w F := by
  unfold ewcnt; rw [ecnt_swap_c12 F 0 10, ecnt_swap_c12 F 0 11, ecnt_swap_c12 F 0 12]
  simp only [perm_c12]; try omega

private lemma bcnt_swap_c13 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F.swap_c13 y1 y2 yp = bcnt M x w F (perm_c13 y1) (perm_c13 y2) (perm_c13 yp) := by
  unfold bcnt; rw [ecnt_swap_c13, ecnt_swap_c13]

private lemma ewcnt_swap_c13 {x w : V} (F : Se0Frame M x w) :
    ewcnt M x w F.swap_c13 = ewcnt M x w F := by
  unfold ewcnt; rw [ecnt_swap_c13 F 0 10, ecnt_swap_c13 F 0 11, ecnt_swap_c13 F 0 12]
  simp only [perm_c13]; try omega

private lemma bcnt_swap_c23 {x w : V} (F : Se0Frame M x w) (y1 y2 yp : ℕ) :
    bcnt M x w F.swap_c23 y1 y2 yp = bcnt M x w F (perm_c23 y1) (perm_c23 y2) (perm_c23 yp) := by
  unfold bcnt; rw [ecnt_swap_c23, ecnt_swap_c23]

private lemma ewcnt_swap_c23 {x w : V} (F : Se0Frame M x w) :
    ewcnt M x w F.swap_c23 = ewcnt M x w F := by
  unfold ewcnt
  have h1 := ecnt_swap_c23 F 0 10
  have h2 := ecnt_swap_c23 F 0 11
  have h3 := ecnt_swap_c23 F 0 12
  simp only [perm_c23] at h1 h2 h3
  omega

-- ============================================================
-- 4. hWLOG_of_frame: 7-case coverage from any Se0Frame
-- ============================================================

private lemma case2a_za_of_104 {x w : V} (F : Se0Frame M x w)
    (hc4 : Is_C4_zero M x w F) (hew : ewcnt M x w F ≤ 1) (hb : bcnt M x w F 4 5 2 = 1) :
    Is_C4_zero M x w F ∧ (Is_case2a_za0 M x w F ∨ Is_case2a_za1 M x w F) := by
  obtain ⟨h28, h29⟩ := xcnt_eq_one_of_bcnt_eq_one F 4 5 2 hb
  refine ⟨hc4, ?_⟩
  rcases (by omega : ewcnt M x w F = 0 ∨ ewcnt M x w F = 1) with he0 | he1
  · exact Or.inl ⟨he0, hb, h28, h29⟩
  · exact Or.inr ⟨he1, hb, h28, h29⟩

private lemma case2b_ii_mk {x w : V} (F : Se0Frame M x w)
    (hab : Is_ab_zero M x w F) (h61 : xcnt M x w F 1 10 = 1) (h88 : xcnt M x w F 5 8 = 1) :
    Is_case2b_ii M x w F := by
  have z : ∀ g cm, (g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 8 ∨ g = 9) → 10 ≤ cm → cm ≤ 12 → xcnt M x w F g cm = 0 :=
    fun g cm hg h1 h2 => hab g hg cm h1 h2
  exact ⟨z 2 10 (by decide) (by decide) (by decide), z 2 11 (by decide) (by decide) (by decide),
    z 2 12 (by decide) (by decide) (by decide), z 3 10 (by decide) (by decide) (by decide),
    z 3 11 (by decide) (by decide) (by decide), z 3 12 (by decide) (by decide) (by decide),
    z 5 10 (by decide) (by decide) (by decide), z 5 11 (by decide) (by decide) (by decide),
    z 5 12 (by decide) (by decide) (by decide), z 6 10 (by decide) (by decide) (by decide),
    z 6 11 (by decide) (by decide) (by decide), z 6 12 (by decide) (by decide) (by decide),
    z 8 10 (by decide) (by decide) (by decide), z 8 11 (by decide) (by decide) (by decide),
    z 8 12 (by decide) (by decide) (by decide), z 9 10 (by decide) (by decide) (by decide),
    z 9 11 (by decide) (by decide) (by decide), z 9 12 (by decide) (by decide) (by decide),
    h61, h88⟩

private lemma case2b_i_mk {x w : V} (F : Se0Frame M x w)
    (hab : Is_ab_zero M x w F) (h61 : xcnt M x w F 1 10 = 1)
    (h88 : xcnt M x w F 5 8 = 0) (h89 : xcnt M x w F 5 9 = 0)
    (h94 : xcnt M x w F 6 8 = 0) (h95 : xcnt M x w F 6 9 = 0) :
    Is_case2b_i M x w F := by
  have z : ∀ g cm, (g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 8 ∨ g = 9) → 10 ≤ cm → cm ≤ 12 → xcnt M x w F g cm = 0 :=
    fun g cm hg h1 h2 => hab g hg cm h1 h2
  exact ⟨z 2 10 (by decide) (by decide) (by decide), z 2 11 (by decide) (by decide) (by decide),
    z 2 12 (by decide) (by decide) (by decide), z 3 10 (by decide) (by decide) (by decide),
    z 3 11 (by decide) (by decide) (by decide), z 3 12 (by decide) (by decide) (by decide),
    z 5 10 (by decide) (by decide) (by decide), z 5 11 (by decide) (by decide) (by decide),
    z 5 12 (by decide) (by decide) (by decide), z 6 10 (by decide) (by decide) (by decide),
    z 6 11 (by decide) (by decide) (by decide), z 6 12 (by decide) (by decide) (by decide),
    z 8 10 (by decide) (by decide) (by decide), z 8 11 (by decide) (by decide) (by decide),
    z 8 12 (by decide) (by decide) (by decide), z 9 10 (by decide) (by decide) (by decide),
    z 9 11 (by decide) (by decide) (by decide), z 9 12 (by decide) (by decide) (by decide),
    h61, h88, h89, h94, h95⟩

private lemma case2b_of_z1c1 {x w : V} (F : Se0Frame M x w)
    (hab : Is_ab_zero M x w F) (hz1c1 : xcnt M x w F 1 10 = 1) :
    ∃ F' : Se0Frame M x w, Is_case2b_i M x w F' ∨ Is_case2b_ii M x w F' := by
  rcases xcnt_01 F 5 8 with h58 | h58
  · rcases xcnt_01 F 5 9 with h59 | h59
    · rcases xcnt_01 F 6 8 with h68 | h68
      · rcases xcnt_01 F 6 9 with h69 | h69
        · exact ⟨F, Or.inl (case2b_i_mk F hab hz1c1 h58 h59 h68 h69)⟩
        · exact ⟨F.swap_ab2.swap_ab3, Or.inr (case2b_ii_mk _ (ab_zero_swap_ab3 _ (ab_zero_swap_ab2 F hab))
            (by rw [xcnt_swap_ab3, xcnt_swap_ab2]; exact hz1c1)
            (by rw [xcnt_swap_ab3, xcnt_swap_ab2]; exact h69))⟩
      · exact ⟨F.swap_ab2, Or.inr (case2b_ii_mk _ (ab_zero_swap_ab2 F hab)
          (by rw [xcnt_swap_ab2]; exact hz1c1)
          (by rw [xcnt_swap_ab2]; exact h68))⟩
    · exact ⟨F.swap_ab3, Or.inr (case2b_ii_mk _ (ab_zero_swap_ab3 F hab)
        (by rw [xcnt_swap_ab3]; exact hz1c1)
        (by rw [xcnt_swap_ab3]; exact h59))⟩
  · exact ⟨F, Or.inr (case2b_ii_mk _ hab hz1c1 h58)⟩

private lemma case2a_za_dispatch {x w : V} (F : Se0Frame M x w)
    (hc4 : Is_C4_zero M x w F) (hew : ewcnt M x w F ≤ 1)
    (hza : ∃ k, ((90 ≤ k ∧ k ≤ 97) ∨ (104 ≤ k ∧ k ≤ 111) ∨ (118 ≤ k ∧ k ≤ 125)) ∧ f2a M x w F k = 1) :
    ∃ F' : Se0Frame M x w, Is_C4_zero M x w F' ∧ (Is_case2a_za0 M x w F' ∨ Is_case2a_za1 M x w F') := by
  obtain ⟨k, hk, hval⟩ := hza
  rcases (by omega :
      k = 90 ∨ k = 91 ∨ k = 92 ∨ k = 93 ∨ k = 94 ∨ k = 95 ∨ k = 96 ∨ k = 97 ∨
      k = 104 ∨ k = 105 ∨ k = 106 ∨ k = 107 ∨ k = 108 ∨ k = 109 ∨ k = 110 ∨ k = 111 ∨
      k = 118 ∨ k = 119 ∨ k = 120 ∨ k = 121 ∨ k = 122 ∨ k = 123 ∨ k = 124 ∨ k = 125) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨F.swap_p12, case2a_za_of_104 _ (is_C4_zero_swap_p12 F hc4) (by rw [ewcnt_swap_p12]; exact hew) (by rw [bcnt_swap_p12]; exact hval)⟩
  · exact ⟨F.swap_p12.swap_ab1, case2a_za_of_104 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p12 F hc4)) (by rw [ewcnt_swap_ab1, ewcnt_swap_p12]; exact hew) (by rw [bcnt_swap_ab1, bcnt_swap_p12]; exact hval)⟩
  · exact ⟨F.swap_p13.swap_p23, case2a_za_of_104 _ (is_C4_zero_swap_p23 _ (is_C4_zero_swap_p13 F hc4)) (by rw [ewcnt_swap_p23, ewcnt_swap_p13]; exact hew) (by rw [bcnt_swap_p23, bcnt_swap_p13]; exact hval)⟩
  · exact ⟨F.swap_p13.swap_p23.swap_ab1, case2a_za_of_104 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p23 _ (is_C4_zero_swap_p13 F hc4))) (by rw [ewcnt_swap_ab1, ewcnt_swap_p23, ewcnt_swap_p13]; exact hew) (by rw [bcnt_swap_ab1, bcnt_swap_p23, bcnt_swap_p13]; exact hval)⟩
  · exact ⟨F.swap_p12.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_p12 F hc4)) (by rw [ewcnt_swap_ab2, ewcnt_swap_p12]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_p12]; exact hval)⟩
  · exact ⟨F.swap_p12.swap_ab1.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p12 F hc4))) (by rw [ewcnt_swap_ab2, ewcnt_swap_ab1, ewcnt_swap_p12]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_ab1, bcnt_swap_p12]; exact hval)⟩
  · exact ⟨F.swap_p13.swap_p23.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_p23 _ (is_C4_zero_swap_p13 F hc4))) (by rw [ewcnt_swap_ab2, ewcnt_swap_p23, ewcnt_swap_p13]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_p23, bcnt_swap_p13]; exact hval)⟩
  · exact ⟨F.swap_p13.swap_p23.swap_ab1.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p23 _ (is_C4_zero_swap_p13 F hc4)))) (by rw [ewcnt_swap_ab2, ewcnt_swap_ab1, ewcnt_swap_p23, ewcnt_swap_p13]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_ab1, bcnt_swap_p23, bcnt_swap_p13]; exact hval)⟩
  · exact ⟨F, case2a_za_of_104 _ hc4 hew hval⟩
  · exact ⟨F.swap_ab1, case2a_za_of_104 _ (is_C4_zero_swap_ab1 F hc4) (by rw [ewcnt_swap_ab1]; exact hew) (by rw [bcnt_swap_ab1]; exact hval)⟩
  · exact ⟨F.swap_p13, case2a_za_of_104 _ (is_C4_zero_swap_p13 F hc4) (by rw [ewcnt_swap_p13]; exact hew) (by rw [bcnt_swap_p13]; exact hval)⟩
  · exact ⟨F.swap_p13.swap_ab1, case2a_za_of_104 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p13 F hc4)) (by rw [ewcnt_swap_ab1, ewcnt_swap_p13]; exact hew) (by rw [bcnt_swap_ab1, bcnt_swap_p13]; exact hval)⟩
  · exact ⟨F.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 F hc4) (by rw [ewcnt_swap_ab2]; exact hew) (by rw [bcnt_swap_ab2]; exact hval)⟩
  · exact ⟨F.swap_ab1.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_ab1 F hc4)) (by rw [ewcnt_swap_ab2, ewcnt_swap_ab1]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_ab1]; exact hval)⟩
  · exact ⟨F.swap_p13.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_p13 F hc4)) (by rw [ewcnt_swap_ab2, ewcnt_swap_p13]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_p13]; exact hval)⟩
  · exact ⟨F.swap_p13.swap_ab1.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p13 F hc4))) (by rw [ewcnt_swap_ab2, ewcnt_swap_ab1, ewcnt_swap_p13]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_ab1, bcnt_swap_p13]; exact hval)⟩
  · exact ⟨F.swap_p23, case2a_za_of_104 _ (is_C4_zero_swap_p23 F hc4) (by rw [ewcnt_swap_p23]; exact hew) (by rw [bcnt_swap_p23]; exact hval)⟩
  · exact ⟨F.swap_p23.swap_ab1, case2a_za_of_104 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p23 F hc4)) (by rw [ewcnt_swap_ab1, ewcnt_swap_p23]; exact hew) (by rw [bcnt_swap_ab1, bcnt_swap_p23]; exact hval)⟩
  · exact ⟨F.swap_p12.swap_p23, case2a_za_of_104 _ (is_C4_zero_swap_p23 _ (is_C4_zero_swap_p12 F hc4)) (by rw [ewcnt_swap_p23, ewcnt_swap_p12]; exact hew) (by rw [bcnt_swap_p23, bcnt_swap_p12]; exact hval)⟩
  · exact ⟨F.swap_p12.swap_p23.swap_ab1, case2a_za_of_104 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p23 _ (is_C4_zero_swap_p12 F hc4))) (by rw [ewcnt_swap_ab1, ewcnt_swap_p23, ewcnt_swap_p12]; exact hew) (by rw [bcnt_swap_ab1, bcnt_swap_p23, bcnt_swap_p12]; exact hval)⟩
  · exact ⟨F.swap_p23.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_p23 F hc4)) (by rw [ewcnt_swap_ab2, ewcnt_swap_p23]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_p23]; exact hval)⟩
  · exact ⟨F.swap_p23.swap_ab1.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p23 F hc4))) (by rw [ewcnt_swap_ab2, ewcnt_swap_ab1, ewcnt_swap_p23]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_ab1, bcnt_swap_p23]; exact hval)⟩
  · exact ⟨F.swap_p12.swap_p23.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_p23 _ (is_C4_zero_swap_p12 F hc4))) (by rw [ewcnt_swap_ab2, ewcnt_swap_p23, ewcnt_swap_p12]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_p23, bcnt_swap_p12]; exact hval)⟩
  · exact ⟨F.swap_p12.swap_p23.swap_ab1.swap_ab2, case2a_za_of_104 _ (is_C4_zero_swap_ab2 _ (is_C4_zero_swap_ab1 _ (is_C4_zero_swap_p23 _ (is_C4_zero_swap_p12 F hc4)))) (by rw [ewcnt_swap_ab2, ewcnt_swap_ab1, ewcnt_swap_p23, ewcnt_swap_p12]; exact hew) (by rw [bcnt_swap_ab2, bcnt_swap_ab1, bcnt_swap_p23, bcnt_swap_p12]; exact hval)⟩

private lemma case1_dispatch {x w : V} (F : Se0Frame M x w)
    (h1 : ∃ g, (g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 8 ∨ g = 9) ∧ ∃ cm, 10 ≤ cm ∧ cm ≤ 12 ∧ xcnt M x w F g cm = 1) :
    ∃ F' : Se0Frame M x w, Is_case1 M x w F' := by
  obtain ⟨g, hg, cm, hcm1, hcm2, hval⟩ := h1
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases cm
  · exact ⟨F, hval⟩
  · exact ⟨F.swap_c12, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c12]; exact hval⟩
  · exact ⟨F.swap_c13, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c13]; exact hval⟩
  · exact ⟨F.swap_ab1, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_ab1]; exact hval⟩
  · exact ⟨F.swap_ab1.swap_c12, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c12, xcnt_swap_ab1]; exact hval⟩
  · exact ⟨F.swap_ab1.swap_c13, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c13, xcnt_swap_ab1]; exact hval⟩
  · exact ⟨F.swap_p12, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_p12]; exact hval⟩
  · exact ⟨F.swap_p12.swap_c12, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c12, xcnt_swap_p12]; exact hval⟩
  · exact ⟨F.swap_p12.swap_c13, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c13, xcnt_swap_p12]; exact hval⟩
  · exact ⟨F.swap_p12.swap_ab1, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_ab1, xcnt_swap_p12]; exact hval⟩
  · exact ⟨F.swap_p12.swap_ab1.swap_c12, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c12, xcnt_swap_ab1, xcnt_swap_p12]; exact hval⟩
  · exact ⟨F.swap_p12.swap_ab1.swap_c13, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c13, xcnt_swap_ab1, xcnt_swap_p12]; exact hval⟩
  · exact ⟨F.swap_p13, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_p13]; exact hval⟩
  · exact ⟨F.swap_p13.swap_c12, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c12, xcnt_swap_p13]; exact hval⟩
  · exact ⟨F.swap_p13.swap_c13, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c13, xcnt_swap_p13]; exact hval⟩
  · exact ⟨F.swap_p13.swap_ab1, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_ab1, xcnt_swap_p13]; exact hval⟩
  · exact ⟨F.swap_p13.swap_ab1.swap_c12, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c12, xcnt_swap_ab1, xcnt_swap_p13]; exact hval⟩
  · exact ⟨F.swap_p13.swap_ab1.swap_c13, by change xcnt M x w _ 2 10 = 1; rw [xcnt_swap_c13, xcnt_swap_ab1, xcnt_swap_p13]; exact hval⟩

private lemma case2b_dispatch {x w : V} (F : Se0Frame M x w) (hab : Is_ab_zero M x w F)
    (h2b : ∃ zi, (zi = 1 ∨ zi = 4 ∨ zi = 7) ∧ ∃ cm, 10 ≤ cm ∧ cm ≤ 12 ∧ xcnt M x w F zi cm = 1) :
    ∃ F' : Se0Frame M x w, Is_case2b_i M x w F' ∨ Is_case2b_ii M x w F' := by
  obtain ⟨zi, hzi, cm, hcm1, hcm2, hval⟩ := h2b
  rcases hzi with rfl | rfl | rfl <;> interval_cases cm
  · exact case2b_of_z1c1 F hab hval
  · exact case2b_of_z1c1 F.swap_c12 (ab_zero_swap_c12 F hab) (by rw [xcnt_swap_c12]; exact hval)
  · exact case2b_of_z1c1 F.swap_c13 (ab_zero_swap_c13 F hab) (by rw [xcnt_swap_c13]; exact hval)
  · exact case2b_of_z1c1 F.swap_p12 (ab_zero_swap_p12 F hab) (by rw [xcnt_swap_p12]; exact hval)
  · exact case2b_of_z1c1 F.swap_p12.swap_c12 (ab_zero_swap_c12 _ (ab_zero_swap_p12 F hab)) (by rw [xcnt_swap_c12, xcnt_swap_p12]; exact hval)
  · exact case2b_of_z1c1 F.swap_p12.swap_c13 (ab_zero_swap_c13 _ (ab_zero_swap_p12 F hab)) (by rw [xcnt_swap_c13, xcnt_swap_p12]; exact hval)
  · exact case2b_of_z1c1 F.swap_p13 (ab_zero_swap_p13 F hab) (by rw [xcnt_swap_p13]; exact hval)
  · exact case2b_of_z1c1 F.swap_p13.swap_c12 (ab_zero_swap_c12 _ (ab_zero_swap_p13 F hab)) (by rw [xcnt_swap_c12, xcnt_swap_p13]; exact hval)
  · exact case2b_of_z1c1 F.swap_p13.swap_c13 (ab_zero_swap_c13 _ (ab_zero_swap_p13 F hab)) (by rw [xcnt_swap_c13, xcnt_swap_p13]; exact hval)

private lemma case2a_noza_ew0_mk {x w : V} (F : Se0Frame M x w)
    (hc4 : Is_C4_zero M x w F) (he0 : ewcnt M x w F = 0)
    (hnoza : ∀ k, ((90 ≤ k ∧ k ≤ 97) ∨ (104 ≤ k ∧ k ≤ 111) ∨ (118 ≤ k ∧ k ≤ 125)) → f2a M x w F k = 0) :
    Is_case2a_noza_ew0 M x w F := by
  have hew0 : ecnt M x w F 0 10 = 0 ∧ ecnt M x w F 0 11 = 0 ∧ ecnt M x w F 0 12 = 0 := by
    unfold ewcnt at he0; omega
  exact ⟨
    hc4 1 (by omega) (by omega) 10 (by omega) (by omega), hc4 1 (by omega) (by omega) 11 (by omega) (by omega), hc4 1 (by omega) (by omega) 12 (by omega) (by omega),
    hc4 2 (by omega) (by omega) 10 (by omega) (by omega), hc4 2 (by omega) (by omega) 11 (by omega) (by omega), hc4 2 (by omega) (by omega) 12 (by omega) (by omega),
    hc4 3 (by omega) (by omega) 10 (by omega) (by omega), hc4 3 (by omega) (by omega) 11 (by omega) (by omega), hc4 3 (by omega) (by omega) 12 (by omega) (by omega),
    hc4 4 (by omega) (by omega) 10 (by omega) (by omega), hc4 4 (by omega) (by omega) 11 (by omega) (by omega), hc4 4 (by omega) (by omega) 12 (by omega) (by omega),
    hc4 5 (by omega) (by omega) 10 (by omega) (by omega), hc4 5 (by omega) (by omega) 11 (by omega) (by omega), hc4 5 (by omega) (by omega) 12 (by omega) (by omega),
    hc4 6 (by omega) (by omega) 10 (by omega) (by omega), hc4 6 (by omega) (by omega) 11 (by omega) (by omega), hc4 6 (by omega) (by omega) 12 (by omega) (by omega),
    hc4 7 (by omega) (by omega) 10 (by omega) (by omega), hc4 7 (by omega) (by omega) 11 (by omega) (by omega), hc4 7 (by omega) (by omega) 12 (by omega) (by omega),
    hc4 8 (by omega) (by omega) 10 (by omega) (by omega), hc4 8 (by omega) (by omega) 11 (by omega) (by omega), hc4 8 (by omega) (by omega) 12 (by omega) (by omega),
    hc4 9 (by omega) (by omega) 10 (by omega) (by omega), hc4 9 (by omega) (by omega) 11 (by omega) (by omega), hc4 9 (by omega) (by omega) 12 (by omega) (by omega),
    hnoza 90 (by omega), hnoza 91 (by omega), hnoza 92 (by omega), hnoza 93 (by omega),
    hnoza 94 (by omega), hnoza 95 (by omega), hnoza 96 (by omega), hnoza 97 (by omega),
    hnoza 104 (by omega), hnoza 105 (by omega), hnoza 106 (by omega), hnoza 107 (by omega),
    hnoza 108 (by omega), hnoza 109 (by omega), hnoza 110 (by omega), hnoza 111 (by omega),
    hnoza 118 (by omega), hnoza 119 (by omega), hnoza 120 (by omega), hnoza 121 (by omega),
    hnoza 122 (by omega), hnoza 123 (by omega), hnoza 124 (by omega), hnoza 125 (by omega),
    hew0.1, hew0.2.1, hew0.2.2⟩

private lemma case2a_noza1_mk {x w : V} (F : Se0Frame M x w) (he1 : ewcnt M x w F = 1)
    (hnoza : ∀ k, ((90 ≤ k ∧ k ≤ 97) ∨ (104 ≤ k ∧ k ≤ 111) ∨ (118 ≤ k ∧ k ≤ 125)) → f2a M x w F k = 0) :
    Is_case2a_noza1 M x w F :=
  ⟨he1,
   hnoza 90 (by omega), hnoza 91 (by omega), hnoza 92 (by omega), hnoza 93 (by omega),
   hnoza 94 (by omega), hnoza 95 (by omega), hnoza 96 (by omega), hnoza 97 (by omega),
   hnoza 104 (by omega), hnoza 105 (by omega), hnoza 106 (by omega), hnoza 107 (by omega),
   hnoza 108 (by omega), hnoza 109 (by omega), hnoza 110 (by omega), hnoza 111 (by omega),
   hnoza 118 (by omega), hnoza 119 (by omega), hnoza 120 (by omega), hnoza 121 (by omega),
   hnoza 122 (by omega), hnoza 123 (by omega), hnoza 124 (by omega), hnoza 125 (by omega)⟩

theorem hWLOG_of_frame {x w : V} (F : Se0Frame M x w) (hew : ewcnt M x w F ≤ 1) :
    ∃ F' : Se0Frame M x w,
      Is_case1 M x w F' ∨ Is_case2b_i M x w F' ∨ Is_case2b_ii M x w F' ∨
      Is_case2a_noza_ew0 M x w F' ∨
      (Is_C4_zero M x w F' ∧ (Is_case2a_noza1 M x w F' ∨ Is_case2a_za0 M x w F' ∨ Is_case2a_za1 M x w F')) := by
  by_cases h1 : ∃ g, (g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 8 ∨ g = 9) ∧ ∃ cm, 10 ≤ cm ∧ cm ≤ 12 ∧ xcnt M x w F g cm = 1
  · obtain ⟨F', hF'⟩ := case1_dispatch F h1
    exact ⟨F', Or.inl hF'⟩
  · have hab : Is_ab_zero M x w F := by
      intro g hg cm hcm1 hcm2
      rcases xcnt_01 F g cm with h0 | h1'
      · exact h0
      · exact (h1 ⟨g, hg, cm, hcm1, hcm2, h1'⟩).elim
    by_cases h2b : ∃ zi, (zi = 1 ∨ zi = 4 ∨ zi = 7) ∧ ∃ cm, 10 ≤ cm ∧ cm ≤ 12 ∧ xcnt M x w F zi cm = 1
    · obtain ⟨F', hF'⟩ := case2b_dispatch F hab h2b
      exact ⟨F', Or.inr (hF'.elim Or.inl (fun h => Or.inr (Or.inl h)))⟩
    · have hc4 : Is_C4_zero M x w F := by
        intro g hg1 hg2 cm hcm1 hcm2
        interval_cases g
        · rcases xcnt_01 F 1 cm with h0 | h1'; exact h0; exact (h2b ⟨1, by omega, cm, hcm1, hcm2, h1'⟩).elim
        · exact hab 2 (by omega) cm hcm1 hcm2
        · exact hab 3 (by omega) cm hcm1 hcm2
        · rcases xcnt_01 F 4 cm with h0 | h1'; exact h0; exact (h2b ⟨4, by omega, cm, hcm1, hcm2, h1'⟩).elim
        · exact hab 5 (by omega) cm hcm1 hcm2
        · exact hab 6 (by omega) cm hcm1 hcm2
        · rcases xcnt_01 F 7 cm with h0 | h1'; exact h0; exact (h2b ⟨7, by omega, cm, hcm1, hcm2, h1'⟩).elim
        · exact hab 8 (by omega) cm hcm1 hcm2
        · exact hab 9 (by omega) cm hcm1 hcm2
      by_cases hza : ∃ k, ((90 ≤ k ∧ k ≤ 97) ∨ (104 ≤ k ∧ k ≤ 111) ∨ (118 ≤ k ∧ k ≤ 125)) ∧ f2a M x w F k = 1
      · obtain ⟨F', hc', hz'⟩ := case2a_za_dispatch F hc4 hew hza
        exact ⟨F', Or.inr (Or.inr (Or.inr (Or.inr ⟨hc', Or.inr hz'⟩)))⟩
      · have hnoza : ∀ k, ((90 ≤ k ∧ k ≤ 97) ∨ (104 ≤ k ∧ k ≤ 111) ∨ (118 ≤ k ∧ k ≤ 125)) → f2a M x w F k = 0 := by
          intro k hk
          have hk90 : 90 ≤ k := by omega
          rcases f2a_01 F k (Or.inr hk90) with h0 | h1'
          · exact h0
          · exact (hza ⟨k, hk, h1'⟩).elim
        rcases (by omega : ewcnt M x w F = 0 ∨ ewcnt M x w F = 1) with he0 | he1
        · exact ⟨F, Or.inr (Or.inr (Or.inr (Or.inl (case2a_noza_ew0_mk F hc4 he0 hnoza))))⟩
        · exact ⟨F, Or.inr (Or.inr (Or.inr (Or.inr ⟨hc4, Or.inl (case2a_noza1_mk F he1 hnoza)⟩)))⟩


-- ============================================================
-- 5. hTwoE3: 13-group double count for two_e3
-- ============================================================

private lemma card_insert4_ne {a b c d : V} (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hle : ∀ s : Finset V, s.card ≤ 4 → True := fun _ _ => trivial
  have h1 : a ∉ ({b, c, d} : Finset V) := by
    intro hm
    have heq : ({a, b, c, d} : Finset V) = {b, c, d} := Finset.insert_eq_of_mem hm
    rw [heq] at h
    have h3 : ({b, c, d} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le b {c, d}).trans (Nat.succ_le_succ ((Finset.card_insert_le c {d}).trans (by simp)))
    omega
  have hbcd : ({b, c, d} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem h1] at h; omega
  have h2 : b ∉ ({c, d} : Finset V) := by
    intro hm
    have heq : ({b, c, d} : Finset V) = {c, d} := Finset.insert_eq_of_mem hm
    rw [heq] at hbcd
    have h2' : ({c, d} : Finset V).card ≤ 2 := (Finset.card_insert_le c {d}).trans (by simp)
    omega
  have hcd : ({c, d} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem h2] at hbcd; omega
  have h3 : c ≠ d := by
    intro hcd'; subst hcd'; simp at hcd
  simp only [mem_insert, mem_singleton, not_or] at h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩

private lemma card_insert3_ne {a b c : V} (h : ({a, b, c} : Finset V).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h1 : a ∉ ({b, c} : Finset V) := by
    intro hm
    have heq : ({a, b, c} : Finset V) = {b, c} := Finset.insert_eq_of_mem hm
    rw [heq] at h
    have h2 : ({b, c} : Finset V).card ≤ 2 := (Finset.card_insert_le b {c}).trans (by simp)
    omega
  have hbc : ({b, c} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem h1] at h; omega
  have h2 : b ≠ c := by
    intro h'; subst h'; simp at hbc
  simp only [mem_insert, mem_singleton, not_or] at h1
  exact ⟨h1.1, h1.2, h2⟩

private lemma B2_card_eq_3 (reg : M.IsRegularOfDegree 4) {x p : V} (hp : p ∈ L1 M x) :
    (B2 M x p).card = 3 := by
  unfold B2
  have hxp : x ∈ M.neighborFinset p := (M.mem_neighborFinset p x).mpr ((M.mem_neighborFinset x p).mp hp).symm
  rw [Finset.card_erase_of_mem hxp, M.card_neighborFinset_eq_degree, reg p]

private lemma B2_disjoint (no4 : ¬ cycleGraph 4 ⊑ M) {x p q : V}
    (hp : p ∈ L1 M x) (hq : q ∈ L1 M x) (hpq : p ≠ q) :
    Disjoint (B2 M x p) (B2 M x q) := by
  rw [Finset.disjoint_left]
  intro y hyp hyq
  have hxp : M.Adj x p := (M.mem_neighborFinset x p).mp hp
  have hxq : M.Adj x q := (M.mem_neighborFinset x q).mp hq
  have hpy : M.Adj p y := (M.mem_neighborFinset p y).mp (mem_erase.mp hyp).2
  have hqy : M.Adj q y := (M.mem_neighborFinset q y).mp (mem_erase.mp hyq).2
  have hyx : y ≠ x := (mem_erase.mp hyp).1
  exact no4 (shortSquare hxp hpy hqy.symm hxq.symm hyx.symm hpq)

private lemma C3_disjoint {x y1 y2 : V} (hy1 : y1 ∈ L2 M x) (hy2 : y2 ∈ L2 M x) (hne : y1 ≠ y2) :
    Disjoint (C3 M x y1) (C3 M x y2) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  have h1 := mem_filter.mp hu1
  have h2 := mem_filter.mp hu2
  have hsub : ({y1, y2} : Finset V) ⊆ M.neighborFinset u ∩ L2 M x := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_inter.mpr ⟨(M.mem_neighborFinset u _).mpr h1.2.1.symm, hy1⟩
    · exact mem_inter.mpr ⟨(M.mem_neighborFinset u _).mpr h2.2.1.symm, hy2⟩
  have hcard : 2 ≤ d2 M x u := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    exact hc
  have hd1 : d2 M x u = 1 := h1.2.2
  omega

private lemma C3_disjoint_w {x w y : V} (hdw : d2 M x w = 3) :
    Disjoint ({w} : Finset V) (C3 M x y) := by
  rw [Finset.disjoint_singleton_left]
  intro hw'
  have hd1 : d2 M x w = 1 := (mem_filter.mp hw').2.2
  omega

private def grpVert {x w : V} (F : Se0Frame M x w) : ℕ → V
  | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
  | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
  | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
  | 10 => F.c1 | 11 => F.c2 | 12 => F.c3
  | _ => x

private lemma grpVert_mem_L2 {x w : V} (F : Se0Frame M x w) {g : ℕ} (hg1 : 1 ≤ g) (hg2 : g ≤ 12) :
    grpVert F g ∈ L2 M x := by
  have hp1 : F.p1 ∈ L1 M x := by rw [F.hL1]; simp
  have hp2 : F.p2 ∈ L1 M x := by rw [F.hL1]; simp
  have hp3 : F.p3 ∈ L1 M x := by rw [F.hL1]; simp
  have hp4 : F.p4 ∈ L1 M x := by rw [F.hL1]; simp
  interval_cases g <;> simp only [grpVert, L2, mem_biUnion]
  · exact ⟨F.p1, hp1, by rw [F.hB1]; simp⟩
  · exact ⟨F.p1, hp1, by rw [F.hB1]; simp⟩
  · exact ⟨F.p1, hp1, by rw [F.hB1]; simp⟩
  · exact ⟨F.p2, hp2, by rw [F.hB2]; simp⟩
  · exact ⟨F.p2, hp2, by rw [F.hB2]; simp⟩
  · exact ⟨F.p2, hp2, by rw [F.hB2]; simp⟩
  · exact ⟨F.p3, hp3, by rw [F.hB3]; simp⟩
  · exact ⟨F.p3, hp3, by rw [F.hB3]; simp⟩
  · exact ⟨F.p3, hp3, by rw [F.hB3]; simp⟩
  · exact ⟨F.p4, hp4, by rw [F.hB4]; simp⟩
  · exact ⟨F.p4, hp4, by rw [F.hB4]; simp⟩
  · exact ⟨F.p4, hp4, by rw [F.hB4]; simp⟩

private def grpParent {x w : V} (F : Se0Frame M x w) : ℕ → V
  | 1 | 2 | 3 => F.p1
  | 4 | 5 | 6 => F.p2
  | 7 | 8 | 9 => F.p3
  | 10 | 11 | 12 => F.p4
  | _ => x

private lemma grpVert_mem_B2 {x w : V} (F : Se0Frame M x w) {g : ℕ} (hg1 : 1 ≤ g) (hg2 : g ≤ 12) :
    grpVert F g ∈ B2 M x (grpParent F g) := by
  interval_cases g <;> simp only [grpVert, grpParent]
  · rw [F.hB1]; simp
  · rw [F.hB1]; simp
  · rw [F.hB1]; simp
  · rw [F.hB2]; simp
  · rw [F.hB2]; simp
  · rw [F.hB2]; simp
  · rw [F.hB3]; simp
  · rw [F.hB3]; simp
  · rw [F.hB3]; simp
  · rw [F.hB4]; simp
  · rw [F.hB4]; simp
  · rw [F.hB4]; simp

private lemma grpParent_mem_L1 {x w : V} (F : Se0Frame M x w) {g : ℕ} (hg1 : 1 ≤ g) (hg2 : g ≤ 12) :
    grpParent F g ∈ L1 M x := by
  rw [F.hL1]; interval_cases g <;> simp [grpParent]

private lemma grpVert_ne (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x w : V} (F : Se0Frame M x w) {g1 g2 : ℕ}
    (h1a : 1 ≤ g1) (h1b : g1 ≤ 12) (h2a : 1 ≤ g2) (h2b : g2 ≤ 12) (hne : g1 ≠ g2) :
    grpVert F g1 ≠ grpVert F g2 := by
  have hL1card : ({F.p1, F.p2, F.p3, F.p4} : Finset V).card = 4 := by
    rw [← F.hL1, L1, M.card_neighborFinset_eq_degree, reg x]
  obtain ⟨hp12, hp13, hp14, hp23, hp24, hp34⟩ := card_insert4_ne hL1card
  by_cases hbr : grpBranch g1 = grpBranch g2
  · have hp1 : F.p1 ∈ L1 M x := by rw [F.hL1]; simp
    have hp2 : F.p2 ∈ L1 M x := by rw [F.hL1]; simp
    have hp3 : F.p3 ∈ L1 M x := by rw [F.hL1]; simp
    have hp4 : F.p4 ∈ L1 M x := by rw [F.hL1]; simp
    obtain ⟨hz1a1, hz1b1, ha1b1⟩ := card_insert3_ne (by rw [← F.hB1]; exact B2_card_eq_3 reg hp1)
    obtain ⟨hz2a2, hz2b2, ha2b2⟩ := card_insert3_ne (by rw [← F.hB2]; exact B2_card_eq_3 reg hp2)
    obtain ⟨hz3a3, hz3b3, ha3b3⟩ := card_insert3_ne (by rw [← F.hB3]; exact B2_card_eq_3 reg hp3)
    obtain ⟨hc1c2, hc1c3, hc2c3⟩ := card_insert3_ne (by rw [← F.hB4]; exact B2_card_eq_3 reg hp4)
    interval_cases g1 <;> interval_cases g2 <;> simp only [grpBranch] at hbr <;> simp only [grpVert]
    all_goals first
      | omega | exact (hne rfl).elim
      | exact hz1a1 | exact hz1a1.symm | exact hz1b1 | exact hz1b1.symm | exact ha1b1 | exact ha1b1.symm
      | exact hz2a2 | exact hz2a2.symm | exact hz2b2 | exact hz2b2.symm | exact ha2b2 | exact ha2b2.symm
      | exact hz3a3 | exact hz3a3.symm | exact hz3b3 | exact hz3b3.symm | exact ha3b3 | exact ha3b3.symm
      | exact hc1c2 | exact hc1c2.symm | exact hc1c3 | exact hc1c3.symm | exact hc2c3 | exact hc2c3.symm
  · have hpf : ∀ g, 1 ≤ g → g ≤ 12 → grpParent F g = match grpBranch g with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4 := by
      intro g hg1 hg2; interval_cases g <;> rfl
    have hb1 : 1 ≤ grpBranch g1 ∧ grpBranch g1 ≤ 4 := by interval_cases g1 <;> simp [grpBranch]
    have hb2 : 1 ≤ grpBranch g2 ∧ grpBranch g2 ≤ 4 := by interval_cases g2 <;> simp [grpBranch]
    have hpne : grpParent F g1 ≠ grpParent F g2 := by
      rw [hpf g1 h1a h1b, hpf g2 h2a h2b]
      generalize h1eq : grpBranch g1 = b1 at hbr hb1 ⊢
      generalize h2eq : grpBranch g2 = b2 at hbr hb2 ⊢
      rcases hb1 with ⟨hb1a, hb1b⟩; rcases hb2 with ⟨hb2a, hb2b⟩
      interval_cases b1 <;> interval_cases b2
      all_goals first
        | exact (hbr rfl).elim
        | exact hp12 | exact hp12.symm | exact hp13 | exact hp13.symm | exact hp14 | exact hp14.symm
        | exact hp23 | exact hp23.symm | exact hp24 | exact hp24.symm | exact hp34 | exact hp34.symm
    have hd := B2_disjoint no4 (grpParent_mem_L1 F h1a h1b) (grpParent_mem_L1 F h2a h2b) hpne
    intro heq
    exact Finset.disjoint_left.mp hd (grpVert_mem_B2 F h1a h1b) (heq ▸ grpVert_mem_B2 F h2a h2b)

private lemma grpSet_eq_C3 {x w : V} (F : Se0Frame M x w) {g : ℕ} (hg1 : 1 ≤ g) (hg2 : g ≤ 12) :
    grpSet M x w F g = C3 M x (grpVert F g) := by
  interval_cases g <;> rfl

private lemma grpSet_pairwiseDisjoint (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x w : V} (hdw : d2 M x w = 3) (F : Se0Frame M x w) :
    (Finset.range 13 : Set ℕ).PairwiseDisjoint (grpSet M x w F) := by
  intro g1 hg1 g2 hg2 hne
  simp only [Finset.mem_coe, Finset.mem_range] at hg1 hg2
  show Disjoint (grpSet M x w F g1) (grpSet M x w F g2)
  by_cases h1 : g1 = 0
  · subst h1
    have h2 : 1 ≤ g2 := by omega
    rw [show grpSet M x w F 0 = {w} by rfl, grpSet_eq_C3 F h2 (by omega)]
    exact C3_disjoint_w hdw
  · by_cases h2 : g2 = 0
    · subst h2
      have h1' : 1 ≤ g1 := by omega
      rw [show grpSet M x w F 0 = {w} by rfl, grpSet_eq_C3 F h1' (by omega)]
      exact (C3_disjoint_w hdw).symm
    · show Disjoint (grpSet M x w F g1) (grpSet M x w F g2)
      rw [grpSet_eq_C3 F (by omega) (by omega), grpSet_eq_C3 F (by omega) (by omega)]
      exact C3_disjoint (grpVert_mem_L2 F (by omega) (by omega))
        (grpVert_mem_L2 F (by omega) (by omega))
        (grpVert_ne reg no4 F (by omega) (by omega) (by omega) (by omega) hne)

private lemma L3_eq_biUnion_grpSet {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hs : sL3 M x = 2)
    (F : Se0Frame M x w) :
    L3 M x = (Finset.range 13).biUnion (grpSet M x w F) := by
  rw [(theta333_se0_L3_partition hw hdw hs).1]
  have hL2 : L2 M x = {F.z1, F.a1, F.b1, F.z2, F.a2, F.b2, F.z3, F.a3, F.b3, F.c1, F.c2, F.c3} := by
    unfold L2
    rw [F.hL1]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, F.hB1, F.hB2, F.hB3, F.hB4]
    ext v; simp; tauto
  rw [hL2]
  ext u
  simp only [mem_insert, mem_biUnion, Finset.mem_range, mem_singleton]
  constructor
  · rintro (rfl | ⟨y, hy, hu⟩)
    · exact ⟨0, by omega, by simp [grpSet]⟩
    · rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, hu⟩
      · exact ⟨2, by omega, hu⟩
      · exact ⟨3, by omega, hu⟩
      · exact ⟨4, by omega, hu⟩
      · exact ⟨5, by omega, hu⟩
      · exact ⟨6, by omega, hu⟩
      · exact ⟨7, by omega, hu⟩
      · exact ⟨8, by omega, hu⟩
      · exact ⟨9, by omega, hu⟩
      · exact ⟨10, by omega, hu⟩
      · exact ⟨11, by omega, hu⟩
      · exact ⟨12, by omega, hu⟩
  · rintro ⟨g, hg, hu⟩
    interval_cases g
    · left; simpa [grpSet] using hu
    · right; exact ⟨F.z1, by simp, hu⟩
    · right; exact ⟨F.a1, by simp, hu⟩
    · right; exact ⟨F.b1, by simp, hu⟩
    · right; exact ⟨F.z2, by simp, hu⟩
    · right; exact ⟨F.a2, by simp, hu⟩
    · right; exact ⟨F.b2, by simp, hu⟩
    · right; exact ⟨F.z3, by simp, hu⟩
    · right; exact ⟨F.a3, by simp, hu⟩
    · right; exact ⟨F.b3, by simp, hu⟩
    · right; exact ⟨F.c1, by simp, hu⟩
    · right; exact ⟨F.c2, by simp, hu⟩
    · right; exact ⟨F.c3, by simp, hu⟩

private lemma ecnt_eq_zero_of_no_adj {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ)
    (h : ∀ u ∈ grpSet M x w F g1, ∀ v ∈ grpSet M x w F g2, ¬ M.Adj u v) :
    ecnt M x w F g1 g2 = 0 := by
  unfold ecnt
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_inter, M.mem_neighborFinset] at hv
  exact h u hu v hv.2 hv.1

private lemma ecnt_self_zero (no3 : ¬ cycleGraph 3 ⊑ M) {x w : V} (F : Se0Frame M x w)
    {g : ℕ} (hg : g ≤ 12) : ecnt M x w F g g = 0 := by
  apply ecnt_eq_zero_of_no_adj
  intro u hu v hv huv
  by_cases hg0 : g = 0
  · subst hg0
    simp only [grpSet, mem_singleton] at hu hv
    subst hu; subst hv; exact huv.ne rfl
  · rw [grpSet_eq_C3 F (by omega) hg] at hu hv
    exact no3_to_tri no3 (grpVert F g) u v (mem_filter.mp hu).2.1 huv (mem_filter.mp hv).2.1.symm

private lemma ecnt_same_branch_zero (no5 : ¬ cycleGraph 5 ⊑ M)
    {x p y1 y2 : V} (hp : p ∈ L1 M x) (hy1 : y1 ∈ B2 M x p) (hy2 : y2 ∈ B2 M x p) (hne : y1 ≠ y2)
    {u v : V} (hu : u ∈ C3 M x y1) (hv : v ∈ C3 M x y2) : ¬ M.Adj u v := by
  intro huv
  have hpy1 : M.Adj p y1 := (M.mem_neighborFinset p y1).mp (mem_erase.mp hy1).2
  have hpy2 : M.Adj p y2 := (M.mem_neighborFinset p y2).mp (mem_erase.mp hy2).2
  have hy1u : M.Adj y1 u := (mem_filter.mp hu).2.1
  have hy2v : M.Adj y2 v := (mem_filter.mp hv).2.1
  have huL3 : u ∈ L3 M x := (mem_filter.mp hu).1
  have hvL3 : v ∈ L3 M x := (mem_filter.mp hv).1
  have hy1L2 : y1 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hy1⟩
  have hy2L2 : y2 ∈ L2 M x := mem_biUnion.mpr ⟨p, hp, hy2⟩
  have hpu : p ≠ u := fun h => (mem_sdiff.mp huL3).2 (mem_union.mpr (Or.inl (h ▸ hp)))
  have hpv : p ≠ v := fun h => (mem_sdiff.mp hvL3).2 (mem_union.mpr (Or.inl (h ▸ hp)))
  have hy1v : y1 ≠ v := fun h => (mem_sdiff.mp hvL3).2 (mem_union.mpr (Or.inr (h ▸ hy1L2)))
  have hy2u : y2 ≠ u := fun h => (mem_sdiff.mp huL3).2 (mem_union.mpr (Or.inr (h ▸ hy2L2)))
  exact c5_of_5 no5 hpy1 hy1u huv hy2v.symm hpy2.symm hpu hy1v hy2u.symm hpv.symm hne.symm

private lemma ecnt_zz_zero (no5 : ¬ cycleGraph 5 ⊑ M)
    {x w z1 z2 : V} (hdw : d2 M x w = 3)
    (hz1 : z1 ∈ L2 M x) (hz2 : z2 ∈ L2 M x) (hne : z1 ≠ z2)
    (hwz1 : M.Adj w z1) (hwz2 : M.Adj w z2)
    {u v : V} (hu : u ∈ C3 M x z1) (hv : v ∈ C3 M x z2) : ¬ M.Adj u v := by
  intro huv
  have hz1u : M.Adj z1 u := (mem_filter.mp hu).2.1
  have hz2v : M.Adj z2 v := (mem_filter.mp hv).2.1
  have huL3 : u ∈ L3 M x := (mem_filter.mp hu).1
  have hvL3 : v ∈ L3 M x := (mem_filter.mp hv).1
  have hwu : w ≠ u := fun h => by have := (mem_filter.mp hu).2.2; rw [← h] at this; omega
  have hwv : w ≠ v := fun h => by have := (mem_filter.mp hv).2.2; rw [← h] at this; omega
  have hz1v : z1 ≠ v := fun h => (mem_sdiff.mp hvL3).2 (mem_union.mpr (Or.inr (h ▸ hz1)))
  have hz2u : z2 ≠ u := fun h => (mem_sdiff.mp huL3).2 (mem_union.mpr (Or.inr (h ▸ hz2)))
  exact c5_of_5 no5 hwz1 hz1u huv hz2v.symm hwz2.symm hwu hz1v hz2u.symm hwv.symm hne.symm

private lemma sum_range_13 (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range 13, g i =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]

theorem hTwoE3
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hs : sL3 M x = 2)
    (F : Se0Frame M x w) :
    two_e3 M x = 2 * ∑ i ∈ Finset.range 54, fFull M x w F i := by
  have hpd := grpSet_pairwiseDisjoint reg no4 hdw F
  have hL3 := L3_eq_biUnion_grpSet hw hdw hs F
  -- Step 1: two_e3 = ∑ g1 < 13, ∑ g2 < 13, ecnt g1 g2
  have hdouble : two_e3 M x = ∑ g1 ∈ Finset.range 13, ∑ g2 ∈ Finset.range 13, ecnt M x w F g1 g2 := by
    unfold two_e3
    conv_lhs => rw [hL3]
    rw [Finset.sum_biUnion hpd]
    apply Finset.sum_congr rfl
    intro g1 _
    have hrow : ∀ u ∈ grpSet M x w F g1,
        (M.neighborFinset u ∩ (Finset.range 13).biUnion (grpSet M x w F)).card =
        ∑ g2 ∈ Finset.range 13, (M.neighborFinset u ∩ grpSet M x w F g2).card := by
      intro u _
      rw [Finset.inter_biUnion]
      apply Finset.card_biUnion
      intro a ha b hb hab
      exact (hpd ha hb hab).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
    rfl
  -- Step 2: zero entries
  have hp1 : F.p1 ∈ L1 M x := by rw [F.hL1]; simp
  have hp2 : F.p2 ∈ L1 M x := by rw [F.hL1]; simp
  have hp3 : F.p3 ∈ L1 M x := by rw [F.hL1]; simp
  have hp4 : F.p4 ∈ L1 M x := by rw [F.hL1]; simp
  have hz0 : ∀ g, 1 ≤ g → g ≤ 9 → ecnt M x w F 0 g = 0 := by
    intro g hg1 hg2
    apply ecnt_eq_zero_of_no_adj
    intro u hu v hv
    simp only [grpSet, mem_singleton] at hu; subst hu
    interval_cases g
    · exact theta333_se0_w_no_theta_branch_L3 no3 no5 hp1 (by rw [F.hB1]; simp) (by rw [F.hB1]; simp) F.hwz1 hv
    · exact theta333_se0_w_no_theta_branch_L3 no3 no5 hp1 (by rw [F.hB1]; simp) (by rw [F.hB1]; simp) F.hwz1 hv
    · exact theta333_se0_w_no_theta_branch_L3 no3 no5 hp1 (by rw [F.hB1]; simp) (by rw [F.hB1]; simp) F.hwz1 hv
    · exact theta333_se0_w_no_theta_branch_L3 no3 no5 hp2 (by rw [F.hB2]; simp) (by rw [F.hB2]; simp) F.hwz2 hv
    · exact theta333_se0_w_no_theta_branch_L3 no3 no5 hp2 (by rw [F.hB2]; simp) (by rw [F.hB2]; simp) F.hwz2 hv
    · exact theta333_se0_w_no_theta_branch_L3 no3 no5 hp2 (by rw [F.hB2]; simp) (by rw [F.hB2]; simp) F.hwz2 hv
    · exact theta333_se0_w_no_theta_branch_L3 no3 no5 hp3 (by rw [F.hB3]; simp) (by rw [F.hB3]; simp) F.hwz3 hv
    · exact theta333_se0_w_no_theta_branch_L3 no3 no5 hp3 (by rw [F.hB3]; simp) (by rw [F.hB3]; simp) F.hwz3 hv
    · exact theta333_se0_w_no_theta_branch_L3 no3 no5 hp3 (by rw [F.hB3]; simp) (by rw [F.hB3]; simp) F.hwz3 hv
  have hdiag : ∀ g, g ≤ 12 → ecnt M x w F g g = 0 := fun g hg => ecnt_self_zero no3 F hg
  have hsb : ∀ g1 g2, 1 ≤ g1 → g1 < g2 → g2 ≤ 12 → grpBranch g1 = grpBranch g2 → ecnt M x w F g1 g2 = 0 := by
    intro g1 g2 h1 hlt h2 hbr
    apply ecnt_eq_zero_of_no_adj
    intro u hu v hv
    have hg1' : g1 ≤ 12 := by omega
    have hg2' : 1 ≤ g2 := by omega
    have hne : grpVert F g1 ≠ grpVert F g2 := grpVert_ne reg no4 F h1 hg1' hg2' h2 (by omega)
    have hpeq : grpParent F g1 = grpParent F g2 := by
      interval_cases g1 <;> interval_cases g2 <;> simp only [grpBranch] at hbr <;> first | omega | rfl
    rw [grpSet_eq_C3 F h1 hg1'] at hu
    rw [grpSet_eq_C3 F hg2' h2] at hv
    exact ecnt_same_branch_zero no5 (grpParent_mem_L1 F h1 hg1')
      (grpVert_mem_B2 F h1 hg1') (hpeq ▸ grpVert_mem_B2 F hg2' h2) hne hu hv
  have hzz14 : ecnt M x w F 1 4 = 0 := ecnt_eq_zero_of_no_adj F 1 4 fun u hu v hv =>
    ecnt_zz_zero no5 hdw (grpVert_mem_L2 F (g := 1) (by omega) (by omega)) (grpVert_mem_L2 F (g := 4) (by omega) (by omega))
      (grpVert_ne reg no4 F (g1 := 1) (g2 := 4) (by omega) (by omega) (by omega) (by omega) (by omega)) F.hwz1 F.hwz2 hu hv
  have hzz17 : ecnt M x w F 1 7 = 0 := ecnt_eq_zero_of_no_adj F 1 7 fun u hu v hv =>
    ecnt_zz_zero no5 hdw (grpVert_mem_L2 F (g := 1) (by omega) (by omega)) (grpVert_mem_L2 F (g := 7) (by omega) (by omega))
      (grpVert_ne reg no4 F (g1 := 1) (g2 := 7) (by omega) (by omega) (by omega) (by omega) (by omega)) F.hwz1 F.hwz3 hu hv
  have hzz47 : ecnt M x w F 4 7 = 0 := ecnt_eq_zero_of_no_adj F 4 7 fun u hu v hv =>
    ecnt_zz_zero no5 hdw (grpVert_mem_L2 F (g := 4) (by omega) (by omega)) (grpVert_mem_L2 F (g := 7) (by omega) (by omega))
      (grpVert_ne reg no4 F (g1 := 4) (g2 := 7) (by omega) (by omega) (by omega) (by omega) (by omega)) F.hwz2 F.hwz3 hu hv
  -- Step 3: expand 13x13 using symmetry + zero entries, match 6 blocks of fFull
  have hsym : ∀ a b, ecnt M x w F a b = ecnt M x w F b a := fun a b => ecnt_sym x w F a b
  have hsum_rows : ∑ g1 ∈ Finset.range 13, ∑ g2 ∈ Finset.range 13, ecnt M x w F g1 g2 =
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 0 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 1 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 2 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 3 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 4 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 5 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 6 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 7 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 8 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 9 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 10 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 11 g2) +
      (∑ g2 ∈ Finset.range 13, ecnt M x w F 12 g2) := sum_range_13 _
  have r0 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 0 g2 =
      ecnt M x w F 0 10 + ecnt M x w F 0 11 + ecnt M x w F 0 12 := by
    rw [sum_range_13, hdiag 0 (by omega),
      hz0 1 (by omega) (by omega), hz0 2 (by omega) (by omega), hz0 3 (by omega) (by omega),
      hz0 4 (by omega) (by omega), hz0 5 (by omega) (by omega), hz0 6 (by omega) (by omega),
      hz0 7 (by omega) (by omega), hz0 8 (by omega) (by omega), hz0 9 (by omega) (by omega)]; omega
  have r1 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 1 g2 =
      ecnt M x w F 1 5 + ecnt M x w F 1 6 + ecnt M x w F 1 8 + ecnt M x w F 1 9 +
      ecnt M x w F 1 10 + ecnt M x w F 1 11 + ecnt M x w F 1 12 := by
    rw [sum_range_13, hsym 1 0, hz0 1 (by omega) (by omega), hdiag 1 (by omega),
      hsb 1 2 (by omega) (by omega) (by omega) rfl, hsb 1 3 (by omega) (by omega) (by omega) rfl,
      hzz14, hzz17]; omega
  have r2 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 2 g2 =
      ecnt M x w F 2 4 + ecnt M x w F 2 5 + ecnt M x w F 2 6 +
      ecnt M x w F 2 7 + ecnt M x w F 2 8 + ecnt M x w F 2 9 +
      ecnt M x w F 2 10 + ecnt M x w F 2 11 + ecnt M x w F 2 12 := by
    rw [sum_range_13, hsym 2 0, hz0 2 (by omega) (by omega), hsym 2 1,
      hsb 1 2 (by omega) (by omega) (by omega) rfl, hdiag 2 (by omega),
      hsb 2 3 (by omega) (by omega) (by omega) rfl]; omega
  have r3 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 3 g2 =
      ecnt M x w F 3 4 + ecnt M x w F 3 5 + ecnt M x w F 3 6 +
      ecnt M x w F 3 7 + ecnt M x w F 3 8 + ecnt M x w F 3 9 +
      ecnt M x w F 3 10 + ecnt M x w F 3 11 + ecnt M x w F 3 12 := by
    rw [sum_range_13, hsym 3 0, hz0 3 (by omega) (by omega), hsym 3 1,
      hsb 1 3 (by omega) (by omega) (by omega) rfl, hsym 3 2,
      hsb 2 3 (by omega) (by omega) (by omega) rfl, hdiag 3 (by omega)]; omega
  have r4 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 4 g2 =
      ecnt M x w F 2 4 + ecnt M x w F 3 4 +
      ecnt M x w F 4 8 + ecnt M x w F 4 9 +
      ecnt M x w F 4 10 + ecnt M x w F 4 11 + ecnt M x w F 4 12 := by
    rw [sum_range_13, hsym 4 0, hz0 4 (by omega) (by omega), hsym 4 1, hzz14,
      hsym 4 2, hsym 4 3, hdiag 4 (by omega),
      hsb 4 5 (by omega) (by omega) (by omega) rfl, hsb 4 6 (by omega) (by omega) (by omega) rfl,
      hzz47]; omega
  have r5 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 5 g2 =
      ecnt M x w F 1 5 + ecnt M x w F 2 5 + ecnt M x w F 3 5 +
      ecnt M x w F 5 7 + ecnt M x w F 5 8 + ecnt M x w F 5 9 +
      ecnt M x w F 5 10 + ecnt M x w F 5 11 + ecnt M x w F 5 12 := by
    rw [sum_range_13, hsym 5 0, hz0 5 (by omega) (by omega),
      hsym 5 1, hsym 5 2, hsym 5 3, hsym 5 4,
      hsb 4 5 (by omega) (by omega) (by omega) rfl, hdiag 5 (by omega),
      hsb 5 6 (by omega) (by omega) (by omega) rfl]; omega
  have r6 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 6 g2 =
      ecnt M x w F 1 6 + ecnt M x w F 2 6 + ecnt M x w F 3 6 +
      ecnt M x w F 6 7 + ecnt M x w F 6 8 + ecnt M x w F 6 9 +
      ecnt M x w F 6 10 + ecnt M x w F 6 11 + ecnt M x w F 6 12 := by
    rw [sum_range_13, hsym 6 0, hz0 6 (by omega) (by omega),
      hsym 6 1, hsym 6 2, hsym 6 3, hsym 6 4,
      hsb 4 6 (by omega) (by omega) (by omega) rfl, hsym 6 5,
      hsb 5 6 (by omega) (by omega) (by omega) rfl, hdiag 6 (by omega)]; omega
  have r7 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 7 g2 =
      ecnt M x w F 2 7 + ecnt M x w F 3 7 + ecnt M x w F 5 7 + ecnt M x w F 6 7 +
      ecnt M x w F 7 10 + ecnt M x w F 7 11 + ecnt M x w F 7 12 := by
    rw [sum_range_13, hsym 7 0, hz0 7 (by omega) (by omega), hsym 7 1, hzz17,
      hsym 7 2, hsym 7 3, hsym 7 4, hzz47, hsym 7 5, hsym 7 6, hdiag 7 (by omega),
      hsb 7 8 (by omega) (by omega) (by omega) rfl, hsb 7 9 (by omega) (by omega) (by omega) rfl]; omega
  have r8 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 8 g2 =
      ecnt M x w F 1 8 + ecnt M x w F 2 8 + ecnt M x w F 3 8 +
      ecnt M x w F 4 8 + ecnt M x w F 5 8 + ecnt M x w F 6 8 +
      ecnt M x w F 8 10 + ecnt M x w F 8 11 + ecnt M x w F 8 12 := by
    rw [sum_range_13, hsym 8 0, hz0 8 (by omega) (by omega),
      hsym 8 1, hsym 8 2, hsym 8 3, hsym 8 4, hsym 8 5, hsym 8 6, hsym 8 7,
      hsb 7 8 (by omega) (by omega) (by omega) rfl, hdiag 8 (by omega),
      hsb 8 9 (by omega) (by omega) (by omega) rfl]; omega
  have r9 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 9 g2 =
      ecnt M x w F 1 9 + ecnt M x w F 2 9 + ecnt M x w F 3 9 +
      ecnt M x w F 4 9 + ecnt M x w F 5 9 + ecnt M x w F 6 9 +
      ecnt M x w F 9 10 + ecnt M x w F 9 11 + ecnt M x w F 9 12 := by
    rw [sum_range_13, hsym 9 0, hz0 9 (by omega) (by omega),
      hsym 9 1, hsym 9 2, hsym 9 3, hsym 9 4, hsym 9 5, hsym 9 6, hsym 9 7,
      hsb 7 9 (by omega) (by omega) (by omega) rfl, hsym 9 8,
      hsb 8 9 (by omega) (by omega) (by omega) rfl, hdiag 9 (by omega)]; omega
  have r10 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 10 g2 =
      ecnt M x w F 0 10 + ecnt M x w F 1 10 + ecnt M x w F 2 10 + ecnt M x w F 3 10 +
      ecnt M x w F 4 10 + ecnt M x w F 5 10 + ecnt M x w F 6 10 +
      ecnt M x w F 7 10 + ecnt M x w F 8 10 + ecnt M x w F 9 10 := by
    rw [sum_range_13, hsym 10 0, hsym 10 1, hsym 10 2, hsym 10 3, hsym 10 4,
      hsym 10 5, hsym 10 6, hsym 10 7, hsym 10 8, hsym 10 9, hdiag 10 (by omega),
      hsb 10 11 (by omega) (by omega) (by omega) rfl, hsb 10 12 (by omega) (by omega) (by omega) rfl]; omega
  have r11 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 11 g2 =
      ecnt M x w F 0 11 + ecnt M x w F 1 11 + ecnt M x w F 2 11 + ecnt M x w F 3 11 +
      ecnt M x w F 4 11 + ecnt M x w F 5 11 + ecnt M x w F 6 11 +
      ecnt M x w F 7 11 + ecnt M x w F 8 11 + ecnt M x w F 9 11 := by
    rw [sum_range_13, hsym 11 0, hsym 11 1, hsym 11 2, hsym 11 3, hsym 11 4,
      hsym 11 5, hsym 11 6, hsym 11 7, hsym 11 8, hsym 11 9, hsym 11 10,
      hsb 10 11 (by omega) (by omega) (by omega) rfl, hdiag 11 (by omega),
      hsb 11 12 (by omega) (by omega) (by omega) rfl]; omega
  have r12 : ∑ g2 ∈ Finset.range 13, ecnt M x w F 12 g2 =
      ecnt M x w F 0 12 + ecnt M x w F 1 12 + ecnt M x w F 2 12 + ecnt M x w F 3 12 +
      ecnt M x w F 4 12 + ecnt M x w F 5 12 + ecnt M x w F 6 12 +
      ecnt M x w F 7 12 + ecnt M x w F 8 12 + ecnt M x w F 9 12 := by
    rw [sum_range_13, hsym 12 0, hsym 12 1, hsym 12 2, hsym 12 3, hsym 12 4,
      hsym 12 5, hsym 12 6, hsym 12 7, hsym 12 8, hsym 12 9, hsym 12 10,
      hsb 10 12 (by omega) (by omega) (by omega) rfl, hsym 12 11,
      hsb 11 12 (by omega) (by omega) (by omega) rfl, hdiag 12 (by omega)]; omega
  have h54 : ∑ i ∈ Finset.range 54, fFull M x w F i =
      (∑ i ∈ Finset.range 9, fFull M x w F i) +
      (∑ i ∈ Finset.range 9, fFull M x w F (9 + i)) +
      (∑ i ∈ Finset.range 9, fFull M x w F (18 + i)) +
      (∑ i ∈ Finset.range 9, fFull M x w F (27 + i)) +
      (∑ i ∈ Finset.range 9, fFull M x w F (36 + i)) +
      (∑ i ∈ Finset.range 9, fFull M x w F (45 + i)) := by
    have s1 : ∑ i ∈ Finset.range 54, fFull M x w F i = (∑ i ∈ Finset.range 45, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (45 + i) := sum_range_split _ 45 9
    have s2 : ∑ i ∈ Finset.range 45, fFull M x w F i = (∑ i ∈ Finset.range 36, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (36 + i) := sum_range_split _ 36 9
    have s3 : ∑ i ∈ Finset.range 36, fFull M x w F i = (∑ i ∈ Finset.range 27, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (27 + i) := sum_range_split _ 27 9
    have s4 : ∑ i ∈ Finset.range 27, fFull M x w F i = (∑ i ∈ Finset.range 18, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (18 + i) := sum_range_split _ 18 9
    have s5 : ∑ i ∈ Finset.range 18, fFull M x w F i = (∑ i ∈ Finset.range 9, fFull M x w F i) + ∑ i ∈ Finset.range 9, fFull M x w F (9 + i) := sum_range_split _ 9 9
    omega
  have e1 : ∑ i ∈ Finset.range 9, fFull M x w F i =
      ecnt M x w F 0 10 + ecnt M x w F 0 11 + ecnt M x w F 0 12 +
      ecnt M x w F 1 5 + ecnt M x w F 1 6 + ecnt M x w F 1 8 + ecnt M x w F 1 9 +
      ecnt M x w F 1 10 + ecnt M x w F 1 11 := by rw [sum_range_9]; rfl
  have e2 : ∑ i ∈ Finset.range 9, fFull M x w F (9 + i) =
      ecnt M x w F 1 12 + ecnt M x w F 2 4 + ecnt M x w F 2 5 + ecnt M x w F 2 6 +
      ecnt M x w F 2 7 + ecnt M x w F 2 8 + ecnt M x w F 2 9 +
      ecnt M x w F 2 10 + ecnt M x w F 2 11 := by rw [sum_range_9]; rfl
  have e3 : ∑ i ∈ Finset.range 9, fFull M x w F (18 + i) =
      ecnt M x w F 2 12 + ecnt M x w F 3 4 + ecnt M x w F 3 5 + ecnt M x w F 3 6 +
      ecnt M x w F 3 7 + ecnt M x w F 3 8 + ecnt M x w F 3 9 +
      ecnt M x w F 3 10 + ecnt M x w F 3 11 := by rw [sum_range_9]; rfl
  have e4 : ∑ i ∈ Finset.range 9, fFull M x w F (27 + i) =
      ecnt M x w F 3 12 + ecnt M x w F 4 8 + ecnt M x w F 4 9 +
      ecnt M x w F 4 10 + ecnt M x w F 4 11 + ecnt M x w F 4 12 +
      ecnt M x w F 5 7 + ecnt M x w F 5 8 + ecnt M x w F 5 9 := by rw [sum_range_9]; rfl
  have e5 : ∑ i ∈ Finset.range 9, fFull M x w F (36 + i) =
      ecnt M x w F 5 10 + ecnt M x w F 5 11 + ecnt M x w F 5 12 +
      ecnt M x w F 6 7 + ecnt M x w F 6 8 + ecnt M x w F 6 9 +
      ecnt M x w F 6 10 + ecnt M x w F 6 11 + ecnt M x w F 6 12 := by rw [sum_range_9]; rfl
  have e6 : ∑ i ∈ Finset.range 9, fFull M x w F (45 + i) =
      ecnt M x w F 7 10 + ecnt M x w F 7 11 + ecnt M x w F 7 12 +
      ecnt M x w F 8 10 + ecnt M x w F 8 11 + ecnt M x w F 8 12 +
      ecnt M x w F 9 10 + ecnt M x w F 9 11 + ecnt M x w F 9 12 := by rw [sum_range_9]; rfl
  rw [hdouble, hsum_rows, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12,
      h54, e1, e2, e3, e4, e5, e6]
  omega


end Theta333Se0Bridge

namespace Theta333Se0PieceCJay

open SimpleGraph Finset Theta333Se0Bridge
open scoped Classical

variable {V : Type} {M : SimpleGraph V} [Fintype V] [DecidableRel M.Adj]

/-- Existence of a `Se0Frame M x w` from 4-regularity, no C3, no C4, `w ∈ L3 M x`, and `d2 M x w = 3`. -/
theorem exists_se0Frame
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M)
    (no4 : ¬ cycleGraph 4 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) :
    Nonempty (Se0Frame M x w) := by
  have tri := no3_to_tri no3
  have hwL : w ∉ L1 M x ∪ L2 M x := (mem_sdiff.mp hw).2
  have hwL1 : w ∉ L1 M x := fun h => hwL (mem_union_left _ h)
  -- sizes
  have hL1card : (L1 M x).card = 4 := by
    unfold L1; rw [M.card_neighborFinset_eq_degree]; exact reg x
  have hBcard : ∀ p ∈ L1 M x, (B2 M x p).card = 3 := by
    intro p hp
    have hxp : x ∈ M.neighborFinset p :=
      (M.mem_neighborFinset _ _).mpr ((M.mem_neighborFinset _ _).mp hp).symm
    unfold B2
    rw [card_erase_of_mem hxp, M.card_neighborFinset_eq_degree, reg p]
  -- disjoint branches
  have hdisj : ∀ p ∈ L1 M x, ∀ q ∈ L1 M x, p ≠ q → Disjoint (B2 M x p) (B2 M x q) := by
    intro p hp q hq hpq
    rw [Finset.disjoint_left]
    intro y hyp hyq
    have hxp : M.Adj x p := (M.mem_neighborFinset _ _).mp hp
    have hxq : M.Adj x q := (M.mem_neighborFinset _ _).mp hq
    have hpy : M.Adj p y := (M.mem_neighborFinset _ _).mp (mem_erase.mp hyp).2
    have hqy : M.Adj q y := (M.mem_neighborFinset _ _).mp (mem_erase.mp hyq).2
    have hxy : x ≠ y := (mem_erase.mp hyp).1.symm
    exact no4 (shortSquare hxp hpy hqy.symm hxq.symm hxy hpq)
  -- the three L2-neighbours of w
  have hNw : M.neighborFinset w ∩ L2 M x = (L2 M x).filter (M.Adj w) := by
    ext y; simp [mem_inter, mem_filter, and_comm]
  have hcard3 : ((L2 M x).filter (M.Adj w)).card = 3 := by
    rw [← hNw]; exact hdw
  obtain ⟨z1, z2, z3, h12, h13, h23, hZ⟩ := card_eq_three.mp hcard3
  have hz : ∀ z ∈ (L2 M x).filter (M.Adj w), z ∈ L2 M x ∧ M.Adj w z :=
    fun z h => mem_filter.mp h
  have hz1 := hz z1 (by rw [hZ]; simp)
  have hz2 := hz z2 (by rw [hZ]; simp)
  have hz3 := hz z3 (by rw [hZ]; simp)
  obtain ⟨p1, hp1, hzp1⟩ := mem_biUnion.mp hz1.1
  obtain ⟨p2, hp2, hzp2⟩ := mem_biUnion.mp hz2.1
  obtain ⟨p3, hp3, hzp3⟩ := mem_biUnion.mp hz3.1
  -- branches are pairwise distinct
  have hbranch : ∀ p ∈ L1 M x, ∀ q ∈ L1 M x, ∀ u v : V,
      u ∈ B2 M x p → v ∈ B2 M x q → M.Adj w u → M.Adj w v → u ≠ v → p ≠ q := by
    intro p hp q hq u v hup hvq hwu hwv huv hpq
    subst hpq
    have hpu : M.Adj p u := (M.mem_neighborFinset _ _).mp (mem_erase.mp hup).2
    have hpv : M.Adj p v := (M.mem_neighborFinset _ _).mp (mem_erase.mp hvq).2
    have hwp : w ≠ p := fun h => hwL1 (h ▸ hp)
    exact no4 (shortSquare hwu hpu.symm hpv hwv.symm hwp huv)
  have hp12 : p1 ≠ p2 := hbranch p1 hp1 p2 hp2 z1 z2 hzp1 hzp2 hz1.2 hz2.2 h12
  have hp13 : p1 ≠ p3 := hbranch p1 hp1 p3 hp3 z1 z3 hzp1 hzp3 hz1.2 hz3.2 h13
  have hp23 : p2 ≠ p3 := hbranch p2 hp2 p3 hp3 z2 z3 hzp2 hzp3 hz2.2 hz3.2 h23
  -- the fourth branch
  have hsub3 : ({p1, p2, p3} : Finset V) ⊆ L1 M x := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hp1
    · exact hp2
    · exact hp3
  have h3card : ({p1, p2, p3} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hp12, hp13]), card_insert_of_notMem (by simp [hp23]),
      card_singleton]
  have hsdiff : (L1 M x \ {p1, p2, p3}).card = 1 := by
    rw [card_sdiff_of_subset hsub3, hL1card, h3card]
  obtain ⟨p4, hp4eq⟩ := card_eq_one.mp hsdiff
  have hp4mem : p4 ∈ L1 M x \ {p1, p2, p3} := by rw [hp4eq]; simp
  have hp4 : p4 ∈ L1 M x := (mem_sdiff.mp hp4mem).1
  have hp4ne : p4 ∉ ({p1, p2, p3} : Finset V) := (mem_sdiff.mp hp4mem).2
  simp only [mem_insert, mem_singleton, not_or] at hp4ne
  have hL1eq : L1 M x = {p1, p2, p3, p4} := by
    have hu := union_sdiff_of_subset hsub3
    rw [hp4eq] at hu
    rw [← hu]
    ext y; simp
  -- w is not adjacent to the fourth branch
  have hnow4 : ∀ y ∈ B2 M x p4, ¬ M.Adj w y := by
    intro y hy hwy
    have hyL2 : y ∈ L2 M x := mem_biUnion.mpr ⟨p4, hp4, hy⟩
    have hyZ : y ∈ (L2 M x).filter (M.Adj w) := mem_filter.mpr ⟨hyL2, hwy⟩
    rw [hZ] at hyZ
    simp only [mem_insert, mem_singleton] at hyZ
    rcases hyZ with rfl | rfl | rfl
    · exact (Finset.disjoint_left.mp (hdisj p4 hp4 p1 hp1 hp4ne.1)) hy hzp1
    · exact (Finset.disjoint_left.mp (hdisj p4 hp4 p2 hp2 hp4ne.2.1)) hy hzp2
    · exact (Finset.disjoint_left.mp (hdisj p4 hp4 p3 hp3 hp4ne.2.2)) hy hzp3
  -- unpack the remaining B2 elements
  have herase : ∀ p ∈ L1 M x, ∀ z ∈ B2 M x p, ((B2 M x p).erase z).card = 2 := by
    intro p hp z hzp
    rw [card_erase_of_mem hzp, hBcard p hp]
  obtain ⟨a1, b1, hab1, hB1e⟩ := card_eq_two.mp (herase p1 hp1 z1 hzp1)
  obtain ⟨a2, b2, hab2, hB2e⟩ := card_eq_two.mp (herase p2 hp2 z2 hzp2)
  obtain ⟨a3, b3, hab3, hB3e⟩ := card_eq_two.mp (herase p3 hp3 z3 hzp3)
  obtain ⟨c1, c2, c3, hc12, hc13, hc23, hB4⟩ := card_eq_three.mp (hBcard p4 hp4)
  have hins : ∀ (p z : V) (s : Finset V), z ∈ B2 M x p → (B2 M x p).erase z = s →
      B2 M x p = insert z s := by
    intro p z s hzp hs
    rw [← hs, insert_erase hzp]
  exact ⟨{ p1 := p1, p2 := p2, p3 := p3, p4 := p4
           z1 := z1, a1 := a1, b1 := b1
           z2 := z2, a2 := a2, b2 := b2
           z3 := z3, a3 := a3, b3 := b3
           c1 := c1, c2 := c2, c3 := c3
           hL1 := hL1eq
           hB1 := hins p1 z1 _ hzp1 hB1e
           hB2 := hins p2 z2 _ hzp2 hB2e
           hB3 := hins p3 z3 _ hzp3 hB3e
           hB4 := hB4
           hwz1 := hz1.2, hwz2 := hz2.2, hwz3 := hz3.2
           hnow4 := hnow4 }⟩

end Theta333Se0PieceCJay


-- --- BEGIN se0_piece_A.lean ---

/-!
# Piece A (Grace, 2027-01-01): ¬C3, ¬C4, ¬C5, ¬C8 Constraint Families for Θ(3,3,3) se = 0 Bridge

Proves all 8 Piece A theorems from `eo_work/se0_piece_A_stub.lean` directly from the graph,
importing `eo_work/final/theta333_se0_preamble.lean` verbatim.
Zero clean, zero clean, zero heartbeat/recursion overrides, standard clean only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Theta333Se0PieceA
open Theta333Se0Bridge

variable {V : Type} [Fintype V] {M : SimpleGraph V} [DecidableRel M.Adj]

-- ============================================================
-- Self-contained BFS & ¬C4 / ¬C5 / ¬C8 helpers
-- ============================================================

private lemma mem_L1 {x p : V} : p ∈ L1 M x ↔ M.Adj x p := M.mem_neighborFinset x p

private lemma mem_L3_iff {x w : V} :
    w ∈ L3 M x ↔ (∃ y ∈ L2 M x, M.Adj y w) ∧ w ∉ L1 M x ∧ w ∉ L2 M x := by
  simp [L3, mem_sdiff, mem_biUnion, mem_union, mem_neighborFinset]

private lemma card_L1 (reg : M.IsRegularOfDegree 4) (x : V) : (L1 M x).card = 4 := by
  rw [L1, M.card_neighborFinset_eq_degree, reg x]

private lemma card_B2 (reg : M.IsRegularOfDegree 4) {x p : V} (hp : p ∈ L1 M x) :
    (B2 M x p).card = 3 := by
  rw [B2, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr (mem_L1.mp hp).symm),
    M.card_neighborFinset_eq_degree, reg p]

private lemma B2_parent_eq (no4 : ¬ cycleGraph 4 ⊑ M) {x y p1 p2 : V}
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x)
    (hy1 : y ∈ B2 M x p1) (hy2 : y ∈ B2 M x p2) : p1 = p2 := by
  by_contra hne
  have h1 := mem_erase.mp hy1
  have h2 := mem_erase.mp hy2
  exact no4 (shortSquare (mem_L1.mp hp1) ((M.mem_neighborFinset _ _).mp h1.2)
    ((M.mem_neighborFinset _ _).mp h2.2).symm (mem_L1.mp hp2).symm h1.1.symm hne)

private lemma C3_unique_parent {x y1 y2 w : V}
    (hy1 : y1 ∈ L2 M x) (hy2 : y2 ∈ L2 M x)
    (h1 : w ∈ C3 M x y1) (h2 : w ∈ C3 M x y2) : y1 = y2 := by
  have hd : (M.neighborFinset w ∩ L2 M x).card = 1 := (mem_filter.mp h1).2.2
  have hm1 : y1 ∈ M.neighborFinset w ∩ L2 M x :=
    mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr (mem_filter.mp h1).2.1.symm, hy1⟩
  have hm2 : y2 ∈ M.neighborFinset w ∩ L2 M x :=
    mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr (mem_filter.mp h2).2.1.symm, hy2⟩
  exact Finset.card_le_one.mp (le_of_eq hd) y1 hm1 y2 hm2

private lemma C3_card_le_3 (reg : M.IsRegularOfDegree 4) {x p u : V}
    (hp : p ∈ L1 M x) (hu : u ∈ B2 M x p) : (C3 M x u).card ≤ 3 := by
  have hpu : M.Adj p u := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu).2
  have hsub : C3 M x u ⊆ (M.neighborFinset u).erase p := fun r hr =>
    mem_erase.mpr ⟨fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr).1).2.1 hp,
      (M.mem_neighborFinset _ _).mpr (mem_filter.mp hr).2.1⟩
  calc (C3 M x u).card ≤ ((M.neighborFinset u).erase p).card := card_le_card hsub
    _ = 3 := by rw [card_erase_of_mem ((M.mem_neighborFinset _ _).mpr hpu.symm),
        M.card_neighborFinset_eq_degree, reg u]

private lemma C3_card_le_2_of_theta (reg : M.IsRegularOfDegree 4) {x p u w : V}
    (hp : p ∈ L1 M x) (hu : u ∈ B2 M x p) (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hwu : M.Adj w u) :
    (C3 M x u).card ≤ 2 := by
  have hpu : M.Adj p u := (M.mem_neighborFinset _ _).mp (mem_erase.mp hu).2
  have hwp : w ≠ p := fun h => by subst h; exact (mem_L3_iff.mp hw).2.1 hp
  have hsub : C3 M x u ⊆ ((M.neighborFinset u).erase p).erase w := fun r hr => by
    have hr' := mem_filter.mp hr
    refine mem_erase.mpr ⟨fun h => by subst h; omega,
      mem_erase.mpr ⟨fun h => by subst h; exact (mem_L3_iff.mp hr'.1).2.1 hp,
        (M.mem_neighborFinset _ _).mpr hr'.2.1⟩⟩
  have hwm : w ∈ (M.neighborFinset u).erase p :=
    mem_erase.mpr ⟨hwp, (M.mem_neighborFinset _ _).mpr hwu.symm⟩
  calc (C3 M x u).card ≤ (((M.neighborFinset u).erase p).erase w).card := card_le_card hsub
    _ = 2 := by
      rw [card_erase_of_mem hwm, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr hpu.symm),
        M.card_neighborFinset_eq_degree, reg u]

private lemma L3_no_two_in_same_C3 (no4 : ¬ cycleGraph 4 ⊑ M) {x y u : V}
    (hu : u ∈ L3 M x) (hy : y ∈ L2 M x) :
    (M.neighborFinset u ∩ C3 M x y).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s1 hs1 s2 hs2
  by_contra hne
  have hs1' := mem_inter.mp hs1
  have hs2' := mem_inter.mp hs2
  have huy : u ≠ y := fun h => by subst h; exact (mem_L3_iff.mp hu).2.2 hy
  exact no4 (shortSquare ((M.mem_neighborFinset _ _).mp hs1'.1) (mem_filter.mp hs1'.2).2.1.symm
    (mem_filter.mp hs2'.2).2.1 ((M.mem_neighborFinset _ _).mp hs2'.1).symm huy hne)

private lemma L3_single_target_branch
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x r s1 s2 y1 y2 p1 p2 : V}
    (hr : r ∈ L3 M x) (hs1 : s1 ∈ L3 M x) (hs2 : s2 ∈ L3 M x) (hs1s2 : s1 ≠ s2)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x)
    (hy1 : y1 ∈ B2 M x p1) (hy2 : y2 ∈ B2 M x p2)
    (hrs1 : M.Adj r s1) (hrs2 : M.Adj r s2)
    (hy1s1 : M.Adj y1 s1) (hy2s2 : M.Adj y2 s2) : p1 = p2 := by
  by_contra hne
  have hxp1 : M.Adj x p1 := mem_L1.mp hp1
  have hxp2 : M.Adj x p2 := mem_L1.mp hp2
  have hp1y1 : M.Adj p1 y1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy1).2
  have hp2y2 : M.Adj p2 y2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy2).2
  have hy1L2 : y1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hy1⟩
  have hy2L2 : y2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hy2⟩
  have hry1 : r ≠ y1 := fun h => by subst h; exact (mem_L3_iff.mp hr).2.2 hy1L2
  have hry2 : r ≠ y2 := fun h => by subst h; exact (mem_L3_iff.mp hr).2.2 hy2L2
  have hs1p1 : s1 ≠ p1 := fun h => by subst h; exact (mem_L3_iff.mp hs1).2.1 hp1
  have hs2p2 : s2 ≠ p2 := fun h => by subst h; exact (mem_L3_iff.mp hs2).2.1 hp2
  exact c8_of_8 tri no4 no8 hxp1 hp1y1 hy1s1 hrs1.symm hrs2 hy2s2.symm hp2y2.symm hxp2.symm
    (mem_erase.mp hy1).1.symm hs1p1.symm hry1.symm hs1s2 hry2 hs2p2 (mem_erase.mp hy2).1 (Ne.symm hne)

private lemma L3_single_target_or_single_source
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x pi pj u v1 v2 r1 r2 s1 s2 : V}
    (hpi : pi ∈ L1 M x) (hpj : pj ∈ L1 M x)
    (hu : u ∈ B2 M x pi) (hv1 : v1 ∈ B2 M x pj) (hv2 : v2 ∈ B2 M x pj) (hv12 : v1 ≠ v2)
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
  exact c8_of_8 tri no4 no8 hur1 h1 hv1s1.symm hpjv1.symm hpjv2 hv2s2 h2.symm hur2.symm
    hs1u.symm hr1v1 hs1p hv12 hs2p.symm hr2v2.symm hs2u (Ne.symm hr12)

private lemma edge_count_pos_iff (A B : Finset V) :
    1 ≤ (∑ u ∈ A, (M.neighborFinset u ∩ B).card) ↔ ∃ u ∈ A, ∃ v ∈ B, M.Adj u v := by
  constructor
  · intro h
    obtain ⟨u, huA, huPos⟩ := Finset.sum_pos_iff.mp (by omega : 0 < ∑ u ∈ A, (M.neighborFinset u ∩ B).card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp huPos
    exact ⟨u, huA, v, (mem_inter.mp hv).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1⟩
  · rintro ⟨u, huA, v, hvB, huv⟩
    have h1 : 1 ≤ (M.neighborFinset u ∩ B).card :=
      Finset.card_pos.mpr ⟨v, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr huv, hvB⟩⟩
    exact le_trans h1 (Finset.single_le_sum (f := fun z => (M.neighborFinset z ∩ B).card)
      (fun _ _ => Nat.zero_le _) huA)

private lemma edge_count_ge_two_of_le_one (A B : Finset V)
    (hle : ∀ u ∈ A, (M.neighborFinset u ∩ B).card ≤ 1)
    (h2 : 2 ≤ ∑ u ∈ A, (M.neighborFinset u ∩ B).card) :
    ∃ u1 ∈ A, ∃ u2 ∈ A, u1 ≠ u2 ∧ (∃ v1 ∈ B, M.Adj u1 v1) ∧ (∃ v2 ∈ B, M.Adj u2 v2) := by
  let S := A.filter (fun u => 0 < (M.neighborFinset u ∩ B).card)
  have hsum : ∑ u ∈ A, (M.neighborFinset u ∩ B).card ≤ S.card := by
    calc ∑ u ∈ A, (M.neighborFinset u ∩ B).card
        = ∑ u ∈ S, (M.neighborFinset u ∩ B).card := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun u huA huS => ?_
          simp only [S, mem_filter, huA, true_and, not_lt, Nat.le_zero] at huS
          exact huS
      _ ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum fun u huS => hle u (Finset.filter_subset _ _ huS)
      _ = S.card := by simp
  obtain ⟨u1, hu1S, u2, hu2S, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (mem_filter.mp hu1S).2
  obtain ⟨v2, hv2⟩ := Finset.card_pos.mp (mem_filter.mp hu2S).2
  exact ⟨u1, (mem_filter.mp hu1S).1, u2, (mem_filter.mp hu2S).1, hne,
    ⟨v1, (mem_inter.mp hv1).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hv1).1⟩,
    ⟨v2, (mem_inter.mp hv2).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hv2).1⟩⟩

omit [Fintype V] in
private lemma distinct_four {S : Finset V} {a b c d : V}
    (hcard : S.card = 4) (heq : S = {a, b, c, d}) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  subst heq
  have h1 : a ∉ ({b, c, d} : Finset V) := by
    intro hm; rw [Finset.insert_eq_of_mem hm] at hcard
    have := Finset.card_insert_le b {c, d}; have := Finset.card_insert_le c {d}; simp at *; omega
  have h2 : b ∉ ({c, d} : Finset V) := by
    intro hm; rw [Finset.card_insert_of_notMem h1, Finset.insert_eq_of_mem hm] at hcard
    have := Finset.card_insert_le c {d}; simp at *; omega
  have h3 : c ∉ ({d} : Finset V) := by
    intro hm; rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.insert_eq_of_mem hm] at hcard; simp at hcard
  simp only [mem_insert, mem_singleton, not_or] at h1 h2 h3
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩

omit [Fintype V] in
private lemma distinct_three {S : Finset V} {a b c : V}
    (hcard : S.card = 3) (heq : S = {a, b, c}) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  subst heq
  have h1 : a ∉ ({b, c} : Finset V) := by
    intro hm; rw [Finset.insert_eq_of_mem hm] at hcard
    have := Finset.card_insert_le b {c}; simp at *; omega
  have h2 : b ∉ ({c} : Finset V) := by
    intro hm; rw [Finset.card_insert_of_notMem h1, Finset.insert_eq_of_mem hm] at hcard
    simp at hcard
  simp only [mem_insert, mem_singleton, not_or] at h1 h2
  exact ⟨h1.1, h1.2, h2⟩

-- Frame vertex lookup helpers (private, zero new top-level defs)
private lemma frame_L1_mems {x w : V} (F : Se0Frame M x w) :
    F.p1 ∈ L1 M x ∧ F.p2 ∈ L1 M x ∧ F.p3 ∈ L1 M x ∧ F.p4 ∈ L1 M x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [F.hL1]; simp)

private lemma frame_B2_mems {x w : V} (F : Se0Frame M x w) :
    (F.z1 ∈ B2 M x F.p1 ∧ F.a1 ∈ B2 M x F.p1 ∧ F.b1 ∈ B2 M x F.p1) ∧
    (F.z2 ∈ B2 M x F.p2 ∧ F.a2 ∈ B2 M x F.p2 ∧ F.b2 ∈ B2 M x F.p2) ∧
    (F.z3 ∈ B2 M x F.p3 ∧ F.a3 ∈ B2 M x F.p3 ∧ F.b3 ∈ B2 M x F.p3) ∧
    (F.c1 ∈ B2 M x F.p4 ∧ F.c2 ∈ B2 M x F.p4 ∧ F.c3 ∈ B2 M x F.p4) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals first | (rw [F.hB1]; simp) | (rw [F.hB2]; simp) | (rw [F.hB3]; simp) | (rw [F.hB4]; simp)

private lemma grpSet_card_le_cap (reg : M.IsRegularOfDegree 4)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (F : Se0Frame M x w)
    (g : ℕ) (hg : g ≤ 12) :
    (grpSet M x w F g).card ≤ grpCap g := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
  interval_cases g
  · simp [grpSet, grpCap]
  · exact C3_card_le_2_of_theta reg hp1 hz1 hw hdw F.hwz1
  · exact C3_card_le_3 reg hp1 ha1
  · exact C3_card_le_3 reg hp1 hb1
  · exact C3_card_le_2_of_theta reg hp2 hz2 hw hdw F.hwz2
  · exact C3_card_le_3 reg hp2 ha2
  · exact C3_card_le_3 reg hp2 hb2
  · exact C3_card_le_2_of_theta reg hp3 hz3 hw hdw F.hwz3
  · exact C3_card_le_3 reg hp3 ha3
  · exact C3_card_le_3 reg hp3 hb3
  · exact C3_card_le_3 reg hp4 hc1
  · exact C3_card_le_3 reg hp4 hc2
  · exact C3_card_le_3 reg hp4 hc3

private lemma grpSet_sub_L3 {x w : V} (F : Se0Frame M x w) (g : ℕ) (hg1 : 1 ≤ g) (hg2 : g ≤ 12) :
    grpSet M x w F g ⊆ L3 M x := by
  interval_cases g <;> exact Finset.filter_subset _ _

private lemma grpSet_eq_C3_exists {x w : V} (F : Se0Frame M x w)
    (g : ℕ) (hg1 : 1 ≤ g) (hg2 : g ≤ 12) :
    ∃ p ∈ L1 M x, ∃ y ∈ B2 M x p, grpSet M x w F g = C3 M x y ∧
      targetSet M x w F (grpBranch g) = B3 M x p := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
  interval_cases g
  · exact ⟨F.p1, hp1, F.z1, hz1, rfl, rfl⟩
  · exact ⟨F.p1, hp1, F.a1, ha1, rfl, rfl⟩
  · exact ⟨F.p1, hp1, F.b1, hb1, rfl, rfl⟩
  · exact ⟨F.p2, hp2, F.z2, hz2, rfl, rfl⟩
  · exact ⟨F.p2, hp2, F.a2, ha2, rfl, rfl⟩
  · exact ⟨F.p2, hp2, F.b2, hb2, rfl, rfl⟩
  · exact ⟨F.p3, hp3, F.z3, hz3, rfl, rfl⟩
  · exact ⟨F.p3, hp3, F.a3, ha3, rfl, rfl⟩
  · exact ⟨F.p3, hp3, F.b3, hb3, rfl, rfl⟩
  · exact ⟨F.p4, hp4, F.c1, hc1, rfl, rfl⟩
  · exact ⟨F.p4, hp4, F.c2, hc2, rfl, rfl⟩
  · exact ⟨F.p4, hp4, F.c3, hc3, rfl, rfl⟩

private lemma ecnt_le_cap_left (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (F : Se0Frame M x w)
    (g1 g2 : ℕ) (hg1 : g1 ≤ 12) (hg2 : g2 ≤ 12) :
    ecnt M x w F g1 g2 ≤ grpCap g1 := by
  by_cases h10 : g1 = 0
  · subst h10
    change ∑ u ∈ ({w} : Finset V), (M.neighborFinset u ∩ grpSet M x w F g2).card ≤ 1
    rw [Finset.sum_singleton]
    by_cases h20 : g2 = 0
    · subst h20; simp [grpSet]
    · exact (Finset.card_le_card (Finset.inter_subset_inter_left
        (grpSet_sub_L3 F g2 (by omega) hg2))).trans (theta333_se0_w_L3_le_1 reg hdw)
  · by_cases h20 : g2 = 0
    · subst h20
      calc ecnt M x w F g1 0 ≤ ∑ _u ∈ grpSet M x w F g1, 1 := Finset.sum_le_sum fun _ _ =>
              (Finset.card_le_card Finset.inter_subset_right).trans (by simp [grpSet])
        _ = (grpSet M x w F g1).card := by simp
        _ ≤ grpCap g1 := grpSet_card_le_cap reg hw hdw F g1 hg1
    · obtain ⟨p2, hp2, y2, hy2, hC3, _⟩ := grpSet_eq_C3_exists F g2 (by omega) hg2
      have hy2L2 : y2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hy2⟩
      calc ecnt M x w F g1 g2 ≤ ∑ _u ∈ grpSet M x w F g1, 1 := Finset.sum_le_sum fun u hu => by
              rw [hC3]
              exact L3_no_two_in_same_C3 no4 (grpSet_sub_L3 F g1 (by omega) hg1 hu) hy2L2
        _ = (grpSet M x w F g1).card := by simp
        _ ≤ grpCap g1 := grpSet_card_le_cap reg hw hdw F g1 hg1

private lemma frame_grpY_inj (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x w : V} (F : Se0Frame M x w) :
    let grpY : ℕ → V := fun g => match g with
      | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
      | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
      | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
      | 10 => F.c1 | 11 => F.c2 | _ => F.c3
    ∀ g1 g2, 1 ≤ g1 → g1 ≤ 12 → 1 ≤ g2 → g2 ≤ 12 → g1 ≠ g2 → grpY g1 ≠ grpY g2 := by
  intro grpY g1 g2 h1 h1' h2 h2' hne heq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
  have ⟨hp12, hp13, hp14, hp23, hp24, hp34⟩ := distinct_four (card_L1 reg x) F.hL1
  have ⟨hz1a1, hz1b1, ha1b1⟩ := distinct_three (card_B2 reg hp1) F.hB1
  have ⟨hz2a2, hz2b2, ha2b2⟩ := distinct_three (card_B2 reg hp2) F.hB2
  have ⟨hz3a3, hz3b3, ha3b3⟩ := distinct_three (card_B2 reg hp3) F.hB3
  have ⟨hc1c2, hc1c3, hc2c3⟩ := distinct_three (card_B2 reg hp4) F.hB4
  let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
  have hB2_mem : ∀ g, 1 ≤ g → g ≤ 12 → grpY g ∈ B2 M x (brV (grpBranch g)) := by
    intro g ha hb; interval_cases g <;> assumption
  have hL1_mem : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by
    intro b ha hb; interval_cases b <;> assumption
  have hbr_inj : ∀ b1 b2, 1 ≤ b1 → b1 ≤ 4 → 1 ≤ b2 → b2 ≤ 4 → b1 ≠ b2 → brV b1 ≠ brV b2 := by
    intro b1 b2 a1 b1' a2 b2' h
    interval_cases b1 <;> interval_cases b2
    all_goals first | exact absurd rfl h | assumption | exact Ne.symm ‹_›
  have hbr_char : ∀ g, 1 ≤ g → g ≤ 12 →
      (grpBranch g = 1 ↔ g ≤ 3) ∧ (grpBranch g = 2 ↔ 4 ≤ g ∧ g ≤ 6) ∧
      (grpBranch g = 3 ↔ 7 ≤ g ∧ g ≤ 9) ∧ (grpBranch g = 4 ↔ 10 ≤ g) := by
    intro g ha hb; interval_cases g <;> decide
  by_cases hbr : grpBranch g1 = grpBranch g2
  · have hb1 : 1 ≤ grpBranch g1 ∧ grpBranch g1 ≤ 4 := by interval_cases g1 <;> decide
    have hc1' := hbr_char g1 h1 h1'
    have hc2' := hbr_char g2 h2 h2'
    have hcases : grpBranch g1 = 1 ∨ grpBranch g1 = 2 ∨ grpBranch g1 = 3 ∨ grpBranch g1 = 4 := by omega
    rcases hcases with h | h | h | h
    · have : g1 ≤ 3 := hc1'.1.mp h; have : g2 ≤ 3 := hc2'.1.mp (hbr.symm.trans h)
      interval_cases g1 <;> interval_cases g2 <;>
        (first | exact absurd rfl hne | exact hz1a1 heq | exact hz1a1 heq.symm | exact hz1b1 heq | exact hz1b1 heq.symm | exact ha1b1 heq | exact ha1b1 heq.symm)
    · have ⟨_, _⟩ := hc1'.2.1.mp h; have ⟨_, _⟩ := hc2'.2.1.mp (hbr.symm.trans h)
      interval_cases g1 <;> interval_cases g2 <;>
        (first | exact absurd rfl hne | exact hz2a2 heq | exact hz2a2 heq.symm | exact hz2b2 heq | exact hz2b2 heq.symm | exact ha2b2 heq | exact ha2b2 heq.symm)
    · have ⟨_, _⟩ := hc1'.2.2.1.mp h; have ⟨_, _⟩ := hc2'.2.2.1.mp (hbr.symm.trans h)
      interval_cases g1 <;> interval_cases g2 <;>
        (first | exact absurd rfl hne | exact hz3a3 heq | exact hz3a3 heq.symm | exact hz3b3 heq | exact hz3b3 heq.symm | exact ha3b3 heq | exact ha3b3 heq.symm)
    · have : 10 ≤ g1 := hc1'.2.2.2.mp h; have : 10 ≤ g2 := hc2'.2.2.2.mp (hbr.symm.trans h)
      interval_cases g1 <;> interval_cases g2 <;>
        (first | exact absurd rfl hne | exact hc1c2 heq | exact hc1c2 heq.symm | exact hc1c3 heq | exact hc1c3 heq.symm | exact hc2c3 heq | exact hc2c3 heq.symm)
  · have hb1 : 1 ≤ grpBranch g1 ∧ grpBranch g1 ≤ 4 := by interval_cases g1 <;> decide
    have hb2 : 1 ≤ grpBranch g2 ∧ grpBranch g2 ≤ 4 := by interval_cases g2 <;> decide
    have hm1 := hB2_mem g1 h1 h1'
    have hm2 := hB2_mem g2 h2 h2'
    rw [heq] at hm1
    exact hbr_inj _ _ hb1.1 hb1.2 hb2.1 hb2.2 hbr
      (B2_parent_eq no4 (hL1_mem _ hb1.1 hb1.2) (hL1_mem _ hb2.1 hb2.2) hm1 hm2)

-- ============================================================
-- The 8 Piece A Theorems (exact signatures from eo_work/se0_piece_A_stub.lean)
-- ============================================================

/-- A1 (L1 matching caps): every valid group pair (g1, g2) has ecnt ≤ min(grpCap g1, grpCap g2). -/
theorem se0_L1_cap_le
    (reg : M.IsRegularOfDegree 4)
    (_no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (_no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (g1 g2 : ℕ) (hg1 : g1 ≤ 12) (hg2 : g2 ≤ 12) (_hbr : grpBranch g1 ≠ grpBranch g2) :
    ecnt M x w F g1 g2 ≤ min (grpCap g1) (grpCap g2) :=
  le_min (ecnt_le_cap_left reg no4 hw hdw F g1 g2 hg1 hg2)
    (by rw [ecnt_sym]; exact ecnt_le_cap_left reg no4 hw hdw F g2 g1 hg2 hg1)

/-- A2 (L1 target-branch sum caps): each vertex in C3(g) targets at most one other branch (or w for c_m). -/
theorem se0_L1_nsum
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w) :
    (∀ g, 1 ≤ g → g ≤ 3 → ncnt M x w F g 2 + ncnt M x w F g 3 + ncnt M x w F g 4 ≤ grpCap g) ∧
    (∀ g, 4 ≤ g → g ≤ 6 → ncnt M x w F g 1 + ncnt M x w F g 3 + ncnt M x w F g 4 ≤ grpCap g) ∧
    (∀ g, 7 ≤ g → g ≤ 9 → ncnt M x w F g 1 + ncnt M x w F g 2 + ncnt M x w F g 4 ≤ grpCap g) ∧
    (∀ g, 10 ≤ g → g ≤ 12 → ncnt M x w F g 1 + ncnt M x w F g 2 + ncnt M x w F g 3 + ncnt M x w F g 0 ≤ 3) := by
  have tri := no3_to_tri no3
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, _, _⟩, ⟨hz2, _, _⟩, ⟨hz3, _, _⟩, _⟩ := frame_B2_mems F
  have ⟨hp12, hp13, hp14, hp23, hp24, hp34⟩ := distinct_four (card_L1 reg x) F.hL1
  let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
  have hbrV_L1 : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by
    intro b h1 h4; interval_cases b <;> assumption
  have hbrV_inj : ∀ b1 b2, 1 ≤ b1 → b1 ≤ 4 → 1 ≤ b2 → b2 ≤ 4 → b1 ≠ b2 → brV b1 ≠ brV b2 := by
    intro b1 b2 a1 b1' a2 b2' h
    interval_cases b1 <;> interval_cases b2
    all_goals first | exact absurd rfl h | assumption | exact Ne.symm ‹_›
  have htgt_eq : ∀ q, 1 ≤ q → q ≤ 4 → targetSet M x w F q = B3 M x (brV q) := by
    intro q h1 h4; interval_cases q <;> rfl
  let nset : ℕ → ℕ → Finset V := fun g q =>
    (grpSet M x w F g).filter (fun u => ∃ v ∈ targetSet M x w F q, M.Adj u v)
  have hdisj_br : ∀ g q1 q2, 1 ≤ g → g ≤ 12 → 1 ≤ q1 → q1 ≤ 4 → 1 ≤ q2 → q2 ≤ 4 → q1 ≠ q2 →
      Disjoint (nset g q1) (nset g q2) := by
    intro g q1 q2 hg1 hg12 hq1 hq1' hq2 hq2' hqne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨v1, hv1, huv1⟩ := (mem_filter.mp hu1).2
    obtain ⟨v2, hv2, huv2⟩ := (mem_filter.mp hu2).2
    rw [htgt_eq q1 hq1 hq1'] at hv1; rw [htgt_eq q2 hq2 hq2'] at hv2
    obtain ⟨y1, hy1, hv1C⟩ := mem_biUnion.mp hv1
    obtain ⟨y2, hy2, hv2C⟩ := mem_biUnion.mp hv2
    have hv12 : v1 ≠ v2 := fun h => by
      subst h
      have hy12 : y1 = y2 := C3_unique_parent
        (mem_biUnion.mpr ⟨brV q1, hbrV_L1 q1 hq1 hq1', hy1⟩)
        (mem_biUnion.mpr ⟨brV q2, hbrV_L1 q2 hq2 hq2', hy2⟩) hv1C hv2C
      subst hy12
      exact hbrV_inj q1 q2 hq1 hq1' hq2 hq2' hqne
        (B2_parent_eq no4 (hbrV_L1 q1 hq1 hq1') (hbrV_L1 q2 hq2 hq2') hy1 hy2)
    exact hbrV_inj q1 q2 hq1 hq1' hq2 hq2' hqne
      (L3_single_target_branch tri no4 no8
        (grpSet_sub_L3 F g hg1 hg12 (mem_filter.mp hu1).1)
        (mem_filter.mp hv1C).1 (mem_filter.mp hv2C).1 hv12
        (hbrV_L1 q1 hq1 hq1') (hbrV_L1 q2 hq2 hq2') hy1 hy2 huv1 huv2
        (mem_filter.mp hv1C).2.1 (mem_filter.mp hv2C).2.1)
  have hdisj_w : ∀ g q, 1 ≤ g → g ≤ 12 → 1 ≤ q → q ≤ 3 → Disjoint (nset g q) (nset g 0) := by
    intro g q hg1 hg12 hq1 hq3
    rw [Finset.disjoint_left]
    intro u huq hu0
    obtain ⟨v1, hv1, huv1⟩ := (mem_filter.mp huq).2
    obtain ⟨v2, hv2, huv2⟩ := (mem_filter.mp hu0).2
    change v2 ∈ ({w} : Finset V) at hv2; rw [mem_singleton] at hv2; subst v2
    rw [htgt_eq q hq1 (by omega)] at hv1
    obtain ⟨y1, hy1, hv1C⟩ := mem_biUnion.mp hv1
    have hv1w : v1 ≠ w := fun h => by subst h; have := (mem_filter.mp hv1C).2.2; omega
    interval_cases q
    · exact hp12 (L3_single_target_branch tri no4 no8
        (grpSet_sub_L3 F g hg1 hg12 (mem_filter.mp huq).1)
        (mem_filter.mp hv1C).1 hw hv1w hp1 hp2 hy1 hz2 huv1 huv2
        (mem_filter.mp hv1C).2.1 F.hwz2.symm)
    · exact hp23 (L3_single_target_branch tri no4 no8
        (grpSet_sub_L3 F g hg1 hg12 (mem_filter.mp huq).1)
        (mem_filter.mp hv1C).1 hw hv1w hp2 hp3 hy1 hz3 huv1 huv2
        (mem_filter.mp hv1C).2.1 F.hwz3.symm)
    · exact hp13.symm (L3_single_target_branch tri no4 no8
        (grpSet_sub_L3 F g hg1 hg12 (mem_filter.mp huq).1)
        (mem_filter.mp hv1C).1 hw hv1w hp3 hp1 hy1 hz1 huv1 huv2
        (mem_filter.mp hv1C).2.1 F.hwz1.symm)
  have hnsum3 : ∀ g q1 q2 q3, 1 ≤ g → g ≤ 12 → 1 ≤ q1 → q1 ≤ 4 → 1 ≤ q2 → q2 ≤ 4 →
      1 ≤ q3 → q3 ≤ 4 → q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 →
      ncnt M x w F g q1 + ncnt M x w F g q2 + ncnt M x w F g q3 ≤ grpCap g := by
    intro g q1 q2 q3 hg1 hg12 hq1 hq1' hq2 hq2' hq3 hq3' h12 h13 h23
    change (nset g q1).card + (nset g q2).card + (nset g q3).card ≤ grpCap g
    rw [← Finset.card_union_of_disjoint (hdisj_br g q1 q2 hg1 hg12 hq1 hq1' hq2 hq2' h12),
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hdisj_br g q1 q3 hg1 hg12 hq1 hq1' hq3 hq3' h13,
           hdisj_br g q2 q3 hg1 hg12 hq2 hq2' hq3 hq3' h23⟩)]
    exact (Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _))).trans (grpSet_card_le_cap reg hw hdw F g hg12)
  refine ⟨fun g h1 h3 => hnsum3 g 2 3 4 h1 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega),
          fun g h4 h6 => hnsum3 g 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega),
          fun g h7 h9 => hnsum3 g 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega), ?_⟩
  intro g h10 h12
  change (nset g 1).card + (nset g 2).card + (nset g 3).card + (nset g 0).card ≤ 3
  have d12 := hdisj_br g 1 2 (by omega) h12 (by omega) (by omega) (by omega) (by omega) (by omega)
  have d13 := hdisj_br g 1 3 (by omega) h12 (by omega) (by omega) (by omega) (by omega) (by omega)
  have d23 := hdisj_br g 2 3 (by omega) h12 (by omega) (by omega) (by omega) (by omega) (by omega)
  have d10 := hdisj_w g 1 (by omega) h12 (by omega) (by omega)
  have d20 := hdisj_w g 2 (by omega) h12 (by omega) (by omega)
  have d30 := hdisj_w g 3 (by omega) h12 (by omega) (by omega)
  rw [← Finset.card_union_of_disjoint d12,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩),
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨d10, d20⟩, d30⟩)]
  have hcap3 : grpCap g = 3 := by interval_cases g <;> rfl
  rw [← hcap3]
  exact (Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _))
    (Finset.filter_subset _ _))).trans (grpSet_card_le_cap reg hw hdw F g h12)

/-- A3 (L1 edge-to-target bound): each u ∈ C3(g1) has ≤ 1 neighbor in C3(g2), so ecnt g1 g2 ≤ ncnt g1 (branch g2). -/
theorem se0_L1_en_le
    (_reg : M.IsRegularOfDegree 4)
    (_no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (_no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (_hw : w ∈ L3 M x) (_hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (g1 g2 : ℕ) (hg1 : 1 ≤ g1) (hg1' : g1 ≤ 12) (hg2 : g2 ≤ 12) (_hbr : grpBranch g1 ≠ grpBranch g2) :
    ecnt M x w F g1 g2 ≤ ncnt M x w F g1 (grpBranch g2) := by
  by_cases h20 : g2 = 0
  · subst h20
    change ∑ u ∈ grpSet M x w F g1, (M.neighborFinset u ∩ {w}).card ≤
      ((grpSet M x w F g1).filter (fun u => ∃ v ∈ ({w} : Finset V), M.Adj u v)).card
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hadj : M.Adj u w
    · rw [if_pos ⟨w, mem_singleton_self w, hadj⟩]
      exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    · have hmem : ¬ ∃ v ∈ ({w} : Finset V), M.Adj u v := by
        rintro ⟨v, hv, h⟩; rw [mem_singleton] at hv; subst v; exact hadj h
      rw [if_neg hmem]
      have hempty : M.neighborFinset u ∩ ({w} : Finset V) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        have hv2 := mem_singleton.mp (mem_inter.mp hv).2; subst v
        exact hadj ((M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1)
      rw [hempty]; simp
  · obtain ⟨p2, hp2, y2, hy2, hC3, hTgt⟩ := grpSet_eq_C3_exists F g2 (by omega) hg2
    have hy2L2 : y2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hy2⟩
    have hsub : grpSet M x w F g2 ⊆ targetSet M x w F (grpBranch g2) := by
      rw [hC3, hTgt]; exact Finset.subset_biUnion_of_mem (C3 M x) hy2
    dsimp only [ecnt, ncnt]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases hex : ∃ v ∈ targetSet M x w F (grpBranch g2), M.Adj u v
    · rw [if_pos hex, hC3]
      exact L3_no_two_in_same_C3 no4 (grpSet_sub_L3 F g1 hg1 hg1' hu) hy2L2
    · rw [if_neg hex]
      have hempty : M.neighborFinset u ∩ grpSet M x w F g2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        exact hex ⟨v, hsub (mem_inter.mp hv).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1⟩
      rw [hempty]; simp

/-- A4 (L2 isolation): if ecnt g1 g2 ≥ 2 (so hcnt g1 g2 = 1), then ecnt g1 g3 = 0 for any sibling g3 ≠ g2 in the same branch. -/
theorem se0_L2_iso
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (_hw : w ∈ L3 M x) (_hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (g1 g2 g3 : ℕ) (hg1 : 1 ≤ g1) (hg1' : g1 ≤ 12)
    (hg2 : 1 ≤ g2) (hg2' : g2 ≤ 12) (hg3 : 1 ≤ g3) (hg3' : g3 ≤ 12)
    (hne : g2 ≠ g3) (hsib : grpBranch g2 = grpBranch g3) (_hbr : grpBranch g1 ≠ grpBranch g2) :
    hcnt M x w F g1 g2 + xcnt M x w F g1 g3 ≤ 1 := by
  have tri := no3_to_tri no3
  dsimp only [hcnt, xcnt]
  by_cases hA : ecnt M x w F g1 g2 ≤ 1
  · rw [if_pos hA]; split_ifs <;> omega
  · rw [if_neg hA]
    by_cases hB : ecnt M x w F g1 g3 = 0
    · rw [if_pos hB]
    · exfalso
      obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
      obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
      let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
      let grpY : ℕ → V := fun g => match g with
        | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
        | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
        | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
        | 10 => F.c1 | 11 => F.c2 | _ => F.c3
      have hbrV_L1 : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by intro b a b'; interval_cases b <;> assumption
      have hgrp_eq : ∀ g, 1 ≤ g → g ≤ 12 → grpSet M x w F g = C3 M x (grpY g) := by
        intro g a b'; interval_cases g <;> rfl
      have hgrpY_B2 : ∀ g, 1 ≤ g → g ≤ 12 → grpY g ∈ B2 M x (brV (grpBranch g)) := by
        intro g a b'; interval_cases g <;> assumption
      have hbr1 : 1 ≤ grpBranch g1 ∧ grpBranch g1 ≤ 4 := by interval_cases g1 <;> decide
      have hbr2 : 1 ≤ grpBranch g2 ∧ grpBranch g2 ≤ 4 := by interval_cases g2 <;> decide
      have hy2L2 : grpY g2 ∈ L2 M x := mem_biUnion.mpr ⟨brV (grpBranch g2), hbrV_L1 _ hbr2.1 hbr2.2, hgrpY_B2 g2 hg2 hg2'⟩
      have h12 : 2 ≤ ∑ u ∈ C3 M x (grpY g1), (M.neighborFinset u ∩ C3 M x (grpY g2)).card := by
        rw [← hgrp_eq g1 hg1 hg1', ← hgrp_eq g2 hg2 hg2']; change 2 ≤ ecnt M x w F g1 g2; omega
      have h13 : 1 ≤ ∑ u ∈ C3 M x (grpY g1), (M.neighborFinset u ∩ C3 M x (grpY g3)).card := by
        rw [← hgrp_eq g1 hg1 hg1', ← hgrp_eq g3 hg3 hg3']; change 1 ≤ ecnt M x w F g1 g3; omega
      have hle : ∀ u ∈ C3 M x (grpY g1), (M.neighborFinset u ∩ C3 M x (grpY g2)).card ≤ 1 := fun u hu =>
        L3_no_two_in_same_C3 no4 (mem_filter.mp hu).1 hy2L2
      obtain ⟨r1, hr1, r2, hr2, hr12, ⟨s1, hs1, hrs1⟩, ⟨s2, hs2, hrs2⟩⟩ :=
        edge_count_ge_two_of_le_one _ _ hle h12
      obtain ⟨r3, hr3, s3, hs3, hrs3⟩ := (edge_count_pos_iff _ _).mp h13
      have hy23 : grpY g2 ≠ grpY g3 := frame_grpY_inj reg no4 F g2 g3 hg2 hg2' hg3 hg3' hne
      by_cases h13eq : r1 = r3
      · subst h13eq
        exact L3_single_target_or_single_source tri no4 no8
          (hbrV_L1 _ hbr1.1 hbr1.2) (hbrV_L1 _ hbr2.1 hbr2.2)
          (hgrpY_B2 g1 hg1 hg1') (hgrpY_B2 g2 hg2 hg2') (hsib ▸ hgrpY_B2 g3 hg3 hg3') hy23
          (mem_filter.mp hr2).1 (mem_filter.mp hr1).1 (Ne.symm hr12)
          (mem_filter.mp hs2).1 (mem_filter.mp hs3).1
          (mem_filter.mp hr2).2.1 (mem_filter.mp hr1).2.1
          (mem_filter.mp hs2).2.1 (mem_filter.mp hs3).2.1 hrs2 hrs3
      · exact L3_single_target_or_single_source tri no4 no8
          (hbrV_L1 _ hbr1.1 hbr1.2) (hbrV_L1 _ hbr2.1 hbr2.2)
          (hgrpY_B2 g1 hg1 hg1') (hgrpY_B2 g2 hg2 hg2') (hsib ▸ hgrpY_B2 g3 hg3 hg3') hy23
          (mem_filter.mp hr1).1 (mem_filter.mp hr3).1 h13eq
          (mem_filter.mp hs1).1 (mem_filter.mp hs3).1
          (mem_filter.mp hr1).2.1 (mem_filter.mp hr3).2.1
          (mem_filter.mp hs1).2.1 (mem_filter.mp hs3).2.1 hrs1 hrs3

/-- A5 (L3 unique bridge): any same-branch pair (y1, y2) has at most one bridge yp in another branch. -/
theorem se0_L3_ubr
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (_hw : w ∈ L3 M x) (_hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (y1 y2 : ℕ) (hy1 : 1 ≤ y1) (hy1' : y1 ≤ 12) (hy2 : 1 ≤ y2) (hy2' : y2 ≤ 12)
    (hlt : y1 < y2) (hsib : grpBranch y1 = grpBranch y2) :
    (∑ yp ∈ Finset.Icc 1 12,
      if grpBranch yp ≠ grpBranch y1 ∧
         ¬((y1 = 1 ∨ y1 = 4 ∨ y1 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7)) ∧
         ¬((y2 = 1 ∨ y2 = 4 ∨ y2 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7))
      then bcnt M x w F y1 y2 yp else 0) ≤ 1 := by
  have tri := no3_to_tri no3
  let P : ℕ → Prop := fun yp =>
    grpBranch yp ≠ grpBranch y1 ∧
    ¬((y1 = 1 ∨ y1 = 4 ∨ y1 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7)) ∧
    ¬((y2 = 1 ∨ y2 = 4 ∨ y2 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7)) ∧
    (1 ≤ ecnt M x w F y1 yp ∧ 1 ≤ ecnt M x w F y2 yp)
  have hsum_le : (∑ yp ∈ Finset.Icc 1 12,
      if grpBranch yp ≠ grpBranch y1 ∧
         ¬((y1 = 1 ∨ y1 = 4 ∨ y1 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7)) ∧
         ¬((y2 = 1 ∨ y2 = 4 ∨ y2 = 7) ∧ (yp = 1 ∨ yp = 4 ∨ yp = 7))
      then bcnt M x w F y1 y2 yp else 0) ≤ ((Finset.Icc 1 12).filter P).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun yp _ => ?_
    dsimp only [bcnt, P]; split_ifs <;> omega
  refine hsum_le.trans ?_
  rw [Finset.card_le_one]
  intro yp hyp yq hyq
  by_contra hypq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
  let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
  let grpY : ℕ → V := fun g => match g with
    | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
    | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
    | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
    | 10 => F.c1 | 11 => F.c2 | _ => F.c3
  have hbrV_L1 : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by intro b a b'; interval_cases b <;> assumption
  have hgrp_eq : ∀ g, 1 ≤ g → g ≤ 12 → grpSet M x w F g = C3 M x (grpY g) := by
    intro g a b'; interval_cases g <;> rfl
  have hgrpY_B2 : ∀ g, 1 ≤ g → g ≤ 12 → grpY g ∈ B2 M x (brV (grpBranch g)) := by
    intro g a b'; interval_cases g <;> assumption
  have hypI := Finset.mem_Icc.mp (mem_filter.mp hyp).1
  have hyqI := Finset.mem_Icc.mp (mem_filter.mp hyq).1
  have hypP := (mem_filter.mp hyp).2
  have hyqP := (mem_filter.mp hyq).2
  have hbr_bounds : ∀ k, 1 ≤ k → k ≤ 12 → 1 ≤ grpBranch k ∧ grpBranch k ≤ 4 := by
    intro k hk1 hk2; interval_cases k <;> decide
  have hbr1 := hbr_bounds y1 hy1 hy1'
  have hbrp := hbr_bounds yp hypI.1 hypI.2
  have hbrq := hbr_bounds yq hyqI.1 hyqI.2
  have hp1e : 1 ≤ ∑ u ∈ C3 M x (grpY y1), (M.neighborFinset u ∩ C3 M x (grpY yp)).card := by
    rw [← hgrp_eq y1 hy1 hy1', ← hgrp_eq yp hypI.1 hypI.2]; exact hypP.2.2.2.1
  have hp2e : 1 ≤ ∑ u ∈ C3 M x (grpY y2), (M.neighborFinset u ∩ C3 M x (grpY yp)).card := by
    rw [← hgrp_eq y2 hy2 hy2', ← hgrp_eq yp hypI.1 hypI.2]; exact hypP.2.2.2.2
  have hq1e : 1 ≤ ∑ u ∈ C3 M x (grpY y1), (M.neighborFinset u ∩ C3 M x (grpY yq)).card := by
    rw [← hgrp_eq y1 hy1 hy1', ← hgrp_eq yq hyqI.1 hyqI.2]; exact hyqP.2.2.2.1
  have hq2e : 1 ≤ ∑ u ∈ C3 M x (grpY y2), (M.neighborFinset u ∩ C3 M x (grpY yq)).card := by
    rw [← hgrp_eq y2 hy2 hy2', ← hgrp_eq yq hyqI.1 hyqI.2]; exact hyqP.2.2.2.2
  obtain ⟨u1, hu1, vp1, hvp1, e1⟩ := (edge_count_pos_iff _ _).mp hp1e
  obtain ⟨u2, hu2, vp2, hvp2, e2⟩ := (edge_count_pos_iff _ _).mp hp2e
  obtain ⟨u1', hu1', vq1, hvq1, f1⟩ := (edge_count_pos_iff _ _).mp hq1e
  obtain ⟨u2', hu2', vq2, hvq2, f2⟩ := (edge_count_pos_iff _ _).mp hq2e
  have hY12 : grpY y1 ≠ grpY y2 := frame_grpY_inj reg no4 F y1 y2 hy1 hy1' hy2 hy2' (by omega)
  have hYpq : grpY yp ≠ grpY yq := frame_grpY_inj reg no4 F yp yq hypI.1 hypI.2 hyqI.1 hyqI.2 hypq
  have hpL1 := hbrV_L1 _ hbr1.1 hbr1.2
  have hppL1 := hbrV_L1 _ hbrp.1 hbrp.2
  have hpqL1 := hbrV_L1 _ hbrq.1 hbrq.2
  have hY1B := hgrpY_B2 y1 hy1 hy1'
  have hY2B : grpY y2 ∈ B2 M x (brV (grpBranch y1)) := hsib ▸ hgrpY_B2 y2 hy2 hy2'
  have hYpB := hgrpY_B2 yp hypI.1 hypI.2
  have hYqB := hgrpY_B2 yq hyqI.1 hyqI.2
  have hvp_eq : vp1 = vp2 := by
    by_contra hne
    exact L3_single_target_or_single_source tri no4 no8 hppL1 hpL1 hYpB hY1B hY2B hY12
      (mem_filter.mp hvp1).1 (mem_filter.mp hvp2).1 hne
      (mem_filter.mp hu1).1 (mem_filter.mp hu2).1
      (mem_filter.mp hvp1).2.1 (mem_filter.mp hvp2).2.1
      (mem_filter.mp hu1).2.1 (mem_filter.mp hu2).2.1 e1.symm e2.symm
  have hvq_eq : vq1 = vq2 := by
    by_contra hne
    exact L3_single_target_or_single_source tri no4 no8 hpqL1 hpL1 hYqB hY1B hY2B hY12
      (mem_filter.mp hvq1).1 (mem_filter.mp hvq2).1 hne
      (mem_filter.mp hu1').1 (mem_filter.mp hu2').1
      (mem_filter.mp hvq1).2.1 (mem_filter.mp hvq2).2.1
      (mem_filter.mp hu1').2.1 (mem_filter.mp hu2').2.1 f1.symm f2.symm
  subst hvp_eq; subst hvq_eq
  have hvpq : vp1 ≠ vq1 := fun h => by
    subst h
    exact hYpq (C3_unique_parent (mem_biUnion.mpr ⟨_, hppL1, hYpB⟩) (mem_biUnion.mpr ⟨_, hpqL1, hYqB⟩) hvp1 hvq1)
  have hu12 : u1 ≠ u2 := fun h => by
    subst h
    exact hY12 (C3_unique_parent (mem_biUnion.mpr ⟨_, hpL1, hY1B⟩) (mem_biUnion.mpr ⟨_, hpL1, hY2B⟩) hu1 hu2)
  by_cases h1 : u1 = u1'
  · subst h1
    by_cases h2 : u2 = u2'
    · subst h2; exact no4 (shortSquare e1.symm f1 f2.symm e2 hvpq hu12)
    · by_cases hbr : brV (grpBranch yp) = brV (grpBranch yq)
      · exact L3_single_target_or_single_source tri no4 no8 hpL1 hppL1 hY2B hYpB (hbr ▸ hYqB) hYpq
          (mem_filter.mp hu2).1 (mem_filter.mp hu2').1 h2
          (mem_filter.mp hvp1).1 (mem_filter.mp hvq1).1
          (mem_filter.mp hu2).2.1 (mem_filter.mp hu2').2.1
          (mem_filter.mp hvp1).2.1 (mem_filter.mp hvq1).2.1 e2 f2
      · exact hbr (L3_single_target_branch tri no4 no8
          (mem_filter.mp hu1).1 (mem_filter.mp hvp1).1 (mem_filter.mp hvq1).1 hvpq
          hppL1 hpqL1 hYpB hYqB e1 f1 (mem_filter.mp hvp1).2.1 (mem_filter.mp hvq1).2.1)
  · by_cases h2 : u2 = u2'
    · subst h2
      by_cases hbr : brV (grpBranch yp) = brV (grpBranch yq)
      · exact L3_single_target_or_single_source tri no4 no8 hpL1 hppL1 hY1B hYpB (hbr ▸ hYqB) hYpq
          (mem_filter.mp hu1).1 (mem_filter.mp hu1').1 h1
          (mem_filter.mp hvp1).1 (mem_filter.mp hvq1).1
          (mem_filter.mp hu1).2.1 (mem_filter.mp hu1').2.1
          (mem_filter.mp hvp1).2.1 (mem_filter.mp hvq1).2.1 e1 f1
      · exact hbr (L3_single_target_branch tri no4 no8
          (mem_filter.mp hu2).1 (mem_filter.mp hvp1).1 (mem_filter.mp hvq1).1 hvpq
          hppL1 hpqL1 hYpB hYqB e2 f2 (mem_filter.mp hvp1).2.1 (mem_filter.mp hvq1).2.1)
    · have hy1L2 : grpY y1 ∈ L2 M x := mem_biUnion.mpr ⟨_, hpL1, hY1B⟩
      have hy2L2 : grpY y2 ∈ L2 M x := mem_biUnion.mpr ⟨_, hpL1, hY2B⟩
      have hvp_y1 : vp1 ≠ grpY y1 := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hvp1).1).2.2 hy1L2
      have hvp_y2 : vp1 ≠ grpY y2 := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hvp1).1).2.2 hy2L2
      have hvq_y1 : vq1 ≠ grpY y1 := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hvq1).1).2.2 hy1L2
      have hvq_y2 : vq1 ≠ grpY y2 := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hvq1).1).2.2 hy2L2
      have hu12' : u1' ≠ u2' := fun h => by subst h; exact hY12 (C3_unique_parent hy1L2 hy2L2 hu1' hu2')
      exact c8_of_8 tri no4 no8
        (mem_filter.mp hu1).2.1 e1 e2.symm (mem_filter.mp hu2).2.1.symm
        (mem_filter.mp hu2').2.1 f2 f1.symm (mem_filter.mp hu1').2.1.symm
        (Ne.symm hvp_y1) hu12 hvp_y2 h2 (Ne.symm hvq_y2) (Ne.symm hu12') hvq_y1 (Ne.symm h1)

/-- A6 (L5 F1): no non-z group g has edges to two distinct z-groups zi ≠ zj. -/
theorem se0_L5_F1
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (_hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (g zi zj : ℕ) (hg : 1 ≤ g) (hg' : g ≤ 12)
    (_hgnz : g ≠ 1 ∧ g ≠ 4 ∧ g ≠ 7)
    (hzi : zi = 1 ∨ zi = 4 ∨ zi = 7) (hzj : zj = 1 ∨ zj = 4 ∨ zj = 7) (hne : zi ≠ zj)
    (_hbi : grpBranch g ≠ grpBranch zi) (_hbj : grpBranch g ≠ grpBranch zj) :
    xcnt M x w F g zi + xcnt M x w F g zj ≤ 1 := by
  have tri := no3_to_tri no3
  dsimp only [xcnt]
  by_cases hA : ecnt M x w F g zi = 0
  · rw [if_pos hA]; split_ifs <;> omega
  · by_cases hB : ecnt M x w F g zj = 0
    · rw [if_pos hB]; split_ifs ; omega
    · exfalso
      obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
      obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
      have ⟨hp12, hp13, hp14, hp23, hp24, hp34⟩ := distinct_four (card_L1 reg x) F.hL1
      let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
      let grpY : ℕ → V := fun k => match k with
        | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
        | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
        | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
        | 10 => F.c1 | 11 => F.c2 | _ => F.c3
      have hbrV_L1 : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by intro b a b'; interval_cases b <;> assumption
      have hbrV_inj : ∀ b1 b2, 1 ≤ b1 → b1 ≤ 4 → 1 ≤ b2 → b2 ≤ 4 → b1 ≠ b2 → brV b1 ≠ brV b2 := by
        intro b1 b2 a1 b1' a2 b2' h
        interval_cases b1 <;> interval_cases b2
        all_goals first | exact absurd rfl h | assumption | exact Ne.symm ‹_›
      have hgrp_eq : ∀ k, 1 ≤ k → k ≤ 12 → grpSet M x w F k = C3 M x (grpY k) := by
        intro k a b'; interval_cases k <;> rfl
      have hgrpY_B2 : ∀ k, 1 ≤ k → k ≤ 12 → grpY k ∈ B2 M x (brV (grpBranch k)) := by
        intro k a b'; interval_cases k <;> assumption
      have hbrg : 1 ≤ grpBranch g ∧ grpBranch g ≤ 4 := by interval_cases g <;> decide
      have hzi_b : 1 ≤ zi ∧ zi ≤ 12 := by omega
      have hzj_b : 1 ≤ zj ∧ zj ≤ 12 := by omega
      have hbrzi : 1 ≤ grpBranch zi ∧ grpBranch zi ≤ 4 := by rcases hzi with rfl | rfl | rfl <;> decide
      have hbrzj : 1 ≤ grpBranch zj ∧ grpBranch zj ≤ 4 := by rcases hzj with rfl | rfl | rfl <;> decide
      have hbr_ne : grpBranch zi ≠ grpBranch zj := by
        rcases hzi with rfl | rfl | rfl <;> rcases hzj with rfl | rfl | rfl <;> simp_all [grpBranch]
      have hwzi : M.Adj w (grpY zi) := by rcases hzi with rfl | rfl | rfl; exact F.hwz1; exact F.hwz2; exact F.hwz3
      have hwzj : M.Adj w (grpY zj) := by rcases hzj with rfl | rfl | rfl; exact F.hwz1; exact F.hwz2; exact F.hwz3
      have he1 : 1 ≤ ∑ u ∈ C3 M x (grpY g), (M.neighborFinset u ∩ C3 M x (grpY zi)).card := by
        rw [← hgrp_eq g hg hg', ← hgrp_eq zi hzi_b.1 hzi_b.2]; change 1 ≤ ecnt M x w F g zi; omega
      have he2 : 1 ≤ ∑ u ∈ C3 M x (grpY g), (M.neighborFinset u ∩ C3 M x (grpY zj)).card := by
        rw [← hgrp_eq g hg hg', ← hgrp_eq zj hzj_b.1 hzj_b.2]; change 1 ≤ ecnt M x w F g zj; omega
      obtain ⟨u1, hu1, v1, hv1, e1⟩ := (edge_count_pos_iff _ _).mp he1
      obtain ⟨u2, hu2, v2, hv2, e2⟩ := (edge_count_pos_iff _ _).mp he2
      have hpiL1 := hbrV_L1 _ hbrzi.1 hbrzi.2
      have hpjL1 := hbrV_L1 _ hbrzj.1 hbrzj.2
      have hij := hbrV_inj _ _ hbrzi.1 hbrzi.2 hbrzj.1 hbrzj.2 hbr_ne
      have hziL2 : grpY zi ∈ L2 M x := mem_biUnion.mpr ⟨_, hpiL1, hgrpY_B2 zi hzi_b.1 hzi_b.2⟩
      have hzjL2 : grpY zj ∈ L2 M x := mem_biUnion.mpr ⟨_, hpjL1, hgrpY_B2 zj hzj_b.1 hzj_b.2⟩
      have hyL2 : grpY g ∈ L2 M x := mem_biUnion.mpr ⟨_, hbrV_L1 _ hbrg.1 hbrg.2, hgrpY_B2 g hg hg'⟩
      have hzij : grpY zi ≠ grpY zj := fun h => by
        exact hij (B2_parent_eq no4 hpiL1 hpjL1 (hgrpY_B2 zi hzi_b.1 hzi_b.2) (h ▸ hgrpY_B2 zj hzj_b.1 hzj_b.2))
      have hv12 : v1 ≠ v2 := fun h => by subst h; exact hzij (C3_unique_parent hziL2 hzjL2 hv1 hv2)
      by_cases hu12 : u1 = u2
      · subst hu12
        exact hij (L3_single_target_branch tri no4 no8
          (mem_filter.mp hu1).1 (mem_filter.mp hv1).1 (mem_filter.mp hv2).1 hv12
          hpiL1 hpjL1 (hgrpY_B2 zi hzi_b.1 hzi_b.2) (hgrpY_B2 zj hzj_b.1 hzj_b.2)
          e1 e2 (mem_filter.mp hv1).2.1 (mem_filter.mp hv2).2.1)
      · have hv1y : v1 ≠ grpY g := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hv1).1).2.2 hyL2
        have hu1zi : u1 ≠ grpY zi := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hu1).1).2.2 hziL2
        have hv1w : v1 ≠ w := fun h => by subst h; have := (mem_filter.mp hv1).2.2; omega
        have hv2w : v2 ≠ w := fun h => by subst h; have := (mem_filter.mp hv2).2.2; omega
        have hu2zj : u2 ≠ grpY zj := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hu2).1).2.2 hzjL2
        have hv2y : v2 ≠ grpY g := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hv2).1).2.2 hyL2
        exact c8_of_8 tri no4 no8
          (mem_filter.mp hu1).2.1 e1 (mem_filter.mp hv1).2.1.symm hwzi.symm
          hwzj (mem_filter.mp hv2).2.1 e2.symm (mem_filter.mp hu2).2.1.symm
          (Ne.symm hv1y) hu1zi hv1w hzij (Ne.symm hv2w) (Ne.symm hu2zj) hv2y (Ne.symm hu12)

/-- A7 (L5 F2a & F2b): (w, c_m) forbids (z_i, c_{m'}) for m' ≠ m and forbids (ab_i, c_m). -/
theorem se0_L5_F2
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w) :
    (∀ cm cm' zi, 10 ≤ cm → cm ≤ 12 → 10 ≤ cm' → cm' ≤ 12 → cm ≠ cm' →
      (zi = 1 ∨ zi = 4 ∨ zi = 7) → xcnt M x w F 0 cm + xcnt M x w F zi cm' ≤ 1) ∧
    (∀ cm yi, 10 ≤ cm → cm ≤ 12 →
      (yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9) →
      xcnt M x w F 0 cm + xcnt M x w F yi cm ≤ 1) := by
  have tri := no3_to_tri no3
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
  have ⟨hp12, hp13, _, hp23, _, _⟩ := distinct_four (card_L1 reg x) F.hL1
  have ⟨hz1a1, hz1b1, _⟩ := distinct_three (card_B2 reg hp1) F.hB1
  have ⟨hz2a2, hz2b2, _⟩ := distinct_three (card_B2 reg hp2) F.hB2
  have ⟨hz3a3, hz3b3, _⟩ := distinct_three (card_B2 reg hp3) F.hB3
  let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
  let grpY : ℕ → V := fun k => match k with
    | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
    | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
    | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
    | 10 => F.c1 | 11 => F.c2 | _ => F.c3
  have hbrV_L1 : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by intro b a b'; interval_cases b <;> assumption
  have hgrp_eq : ∀ k, 1 ≤ k → k ≤ 12 → grpSet M x w F k = C3 M x (grpY k) := by
    intro k a b'; interval_cases k <;> rfl
  have hgrpY_B2 : ∀ k, 1 ≤ k → k ≤ 12 → grpY k ∈ B2 M x (brV (grpBranch k)) := by
    intro k a b'; interval_cases k <;> assumption
  constructor
  · -- F2a
    intro cm cm' zi hcm1 hcm2 hcm'1 hcm'2 hcmne hzi
    dsimp only [xcnt]
    by_cases hA : ecnt M x w F 0 cm = 0
    · rw [if_pos hA]; split_ifs <;> omega
    · by_cases hB : ecnt M x w F zi cm' = 0
      · rw [if_pos hB]; split_ifs <;> omega
      · exfalso
        have hzi_b : 1 ≤ zi ∧ zi ≤ 12 := by omega
        have hbrzi : 1 ≤ grpBranch zi ∧ grpBranch zi ≤ 4 := by rcases hzi with rfl | rfl | rfl <;> decide
        have hwzi : M.Adj w (grpY zi) := by rcases hzi with rfl | rfl | rfl; exact F.hwz1; exact F.hwz2; exact F.hwz3
        have hcmB : grpY cm ∈ B2 M x F.p4 := by interval_cases cm <;> assumption
        have hcm'B : grpY cm' ∈ B2 M x F.p4 := by interval_cases cm' <;> assumption
        have he1 : 1 ≤ ∑ u ∈ ({w} : Finset V), (M.neighborFinset u ∩ C3 M x (grpY cm)).card := by
          rw [← hgrp_eq cm (by omega) hcm2]; exact Nat.pos_of_ne_zero hA
        have he2 : 1 ≤ ∑ u ∈ C3 M x (grpY zi), (M.neighborFinset u ∩ C3 M x (grpY cm')).card := by
          rw [← hgrp_eq zi hzi_b.1 hzi_b.2, ← hgrp_eq cm' (by omega) hcm'2]; change 1 ≤ ecnt M x w F zi cm'; omega
        obtain ⟨w', hw', u, hu, hwu⟩ := (edge_count_pos_iff _ _).mp he1
        rw [mem_singleton.mp hw'] at hwu
        obtain ⟨v, hv, u', hu', hvu'⟩ := (edge_count_pos_iff _ _).mp he2
        have hp4cm : M.Adj F.p4 (grpY cm) := (M.mem_neighborFinset _ _).mp (mem_erase.mp hcmB).2
        have hp4cm' : M.Adj F.p4 (grpY cm') := (M.mem_neighborFinset _ _).mp (mem_erase.mp hcm'B).2
        have hcmL2 : grpY cm ∈ L2 M x := mem_biUnion.mpr ⟨F.p4, hp4, hcmB⟩
        have hcm'L2 : grpY cm' ∈ L2 M x := mem_biUnion.mpr ⟨F.p4, hp4, hcm'B⟩
        have hziL2 : grpY zi ∈ L2 M x := mem_biUnion.mpr ⟨_, hbrV_L1 _ hbrzi.1 hbrzi.2, hgrpY_B2 zi hzi_b.1 hzi_b.2⟩
        have hd2w : 3 ≤ d2 M x w := by
          have hz12 : F.z1 ≠ F.z2 := frame_grpY_inj reg no4 F 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)
          have hz13 : F.z1 ≠ F.z3 := frame_grpY_inj reg no4 F 1 7 (by omega) (by omega) (by omega) (by omega) (by omega)
          have hz23 : F.z2 ≠ F.z3 := frame_grpY_inj reg no4 F 4 7 (by omega) (by omega) (by omega) (by omega) (by omega)
          have hsub : ({F.z1, F.z2, F.z3} : Finset V) ⊆ M.neighborFinset w ∩ L2 M x := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht; rw [mem_inter, M.mem_neighborFinset]
            rcases ht with rfl | rfl | rfl
            · exact ⟨F.hwz1, mem_biUnion.mpr ⟨F.p1, hp1, hz1⟩⟩
            · exact ⟨F.hwz2, mem_biUnion.mpr ⟨F.p2, hp2, hz2⟩⟩
            · exact ⟨F.hwz3, mem_biUnion.mpr ⟨F.p3, hp3, hz3⟩⟩
          have hcard : ({F.z1, F.z2, F.z3} : Finset V).card = 3 := by
            rw [card_insert_of_notMem, card_pair hz23]
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨hz12, hz13⟩
          calc 3 = ({F.z1, F.z2, F.z3} : Finset V).card := hcard.symm
            _ ≤ (M.neighborFinset w ∩ L2 M x).card := Finset.card_le_card hsub
        have hwcm : w ≠ grpY cm := fun h => (mem_L3_iff.mp hw).2.2 (h ▸ hcmL2)
        have hup4 : u ≠ F.p4 := fun h => (mem_L3_iff.mp (mem_filter.mp hu).1).2.1 (h ▸ hp4)
        have hu'p4 : u' ≠ F.p4 := fun h => (mem_L3_iff.mp (mem_filter.mp hu').1).2.1 (h ▸ hp4)
        have hvcm' : v ≠ grpY cm' := fun h => (mem_L3_iff.mp (mem_filter.mp hv).1).2.2 (h ▸ hcm'L2)
        have hu'zi : u' ≠ grpY zi := fun h => (mem_L3_iff.mp (mem_filter.mp hu').1).2.2 (h ▸ hziL2)
        have hvw : v ≠ w := fun h => by
          have hv1 := (mem_filter.mp hv).2.2; rw [h] at hv1; omega
        have huzi : u ≠ grpY zi := fun h => (mem_L3_iff.mp (mem_filter.mp hu).1).2.2 (h ▸ hziL2)
        exact c8_of_8 tri no4 no8
          hwu (mem_filter.mp hu).2.1.symm hp4cm.symm hp4cm'
          (mem_filter.mp hu').2.1 hvu'.symm (mem_filter.mp hv).2.1.symm hwzi.symm
          hwcm hup4 (frame_grpY_inj reg no4 F cm cm' (by omega) hcm2 (by omega) hcm'2 hcmne)
          (Ne.symm hu'p4) (Ne.symm hvcm') hu'zi hvw (Ne.symm huzi)
  · -- F2b
    have hF2b_core : ∀ {pi pj cmv ziv yiv zjv : V},
        pi ∈ L1 M x → pj ∈ L1 M x → pi ≠ pj →
        cmv ∈ B2 M x F.p4 → ziv ∈ B2 M x pi → yiv ∈ B2 M x pi → ziv ≠ yiv →
        zjv ∈ B2 M x pj → M.Adj w ziv → M.Adj w zjv →
        (1 ≤ ∑ u ∈ ({w} : Finset V), (M.neighborFinset u ∩ C3 M x cmv).card) →
        (1 ≤ ∑ u ∈ C3 M x yiv, (M.neighborFinset u ∩ C3 M x cmv).card) → False := by
      intro pi pj cmv ziv yiv zjv hpi hpj hpij hcmv hziv hyiv hzy hzjv hwziv hwzjv he1 he2
      obtain ⟨w', hw', u, hu, hwu⟩ := (edge_count_pos_iff _ _).mp he1
      rw [mem_singleton.mp hw'] at hwu
      obtain ⟨v, hv, u', hu', hvu'⟩ := (edge_count_pos_iff _ _).mp he2
      have hpizi : M.Adj pi ziv := (M.mem_neighborFinset _ _).mp (mem_erase.mp hziv).2
      have hpiyi : M.Adj pi yiv := (M.mem_neighborFinset _ _).mp (mem_erase.mp hyiv).2
      have hwpi : w ≠ pi := fun h => (mem_L3_iff.mp hw).2.1 (h ▸ hpi)
      by_cases huu' : u = u'
      · subst huu'
        have hd2w : 3 ≤ d2 M x w := by
          have hz12 : F.z1 ≠ F.z2 := frame_grpY_inj reg no4 F 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)
          have hz13 : F.z1 ≠ F.z3 := frame_grpY_inj reg no4 F 1 7 (by omega) (by omega) (by omega) (by omega) (by omega)
          have hz23 : F.z2 ≠ F.z3 := frame_grpY_inj reg no4 F 4 7 (by omega) (by omega) (by omega) (by omega) (by omega)
          have hsub : ({F.z1, F.z2, F.z3} : Finset V) ⊆ M.neighborFinset w ∩ L2 M x := by
            intro t ht; simp only [mem_insert, mem_singleton] at ht; rw [mem_inter, M.mem_neighborFinset]
            rcases ht with rfl | rfl | rfl
            · exact ⟨F.hwz1, mem_biUnion.mpr ⟨F.p1, hp1, hz1⟩⟩
            · exact ⟨F.hwz2, mem_biUnion.mpr ⟨F.p2, hp2, hz2⟩⟩
            · exact ⟨F.hwz3, mem_biUnion.mpr ⟨F.p3, hp3, hz3⟩⟩
          have hcard : ({F.z1, F.z2, F.z3} : Finset V).card = 3 := by
            rw [card_insert_of_notMem, card_pair hz23]
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨hz12, hz13⟩
          calc 3 = ({F.z1, F.z2, F.z3} : Finset V).card := hcard.symm
            _ ≤ (M.neighborFinset w ∩ L2 M x).card := Finset.card_le_card hsub
        have hvw : v ≠ w := fun h => by
          have hv1 := (mem_filter.mp hv).2.2; rw [h] at hv1; omega
        exact hpij (L3_single_target_branch tri no4 no8
          (mem_filter.mp hu).1 (mem_filter.mp hv).1 hw hvw
          hpi hpj hyiv hzjv hvu'.symm hwu.symm (mem_filter.mp hv).2.1 hwzjv.symm)
      · have hcmL2 : cmv ∈ L2 M x := mem_biUnion.mpr ⟨F.p4, hp4, hcmv⟩
        have hziL2 : ziv ∈ L2 M x := mem_biUnion.mpr ⟨pi, hpi, hziv⟩
        have hyiL2 : yiv ∈ L2 M x := mem_biUnion.mpr ⟨pi, hpi, hyiv⟩
        have hvpi : v ≠ pi := fun h => (mem_L3_iff.mp (mem_filter.mp hv).1).2.1 (h ▸ hpi)
        have hu'yi : u' ≠ yiv := fun h => (mem_L3_iff.mp (mem_filter.mp hu').1).2.2 (h ▸ hyiL2)
        have hvcm : v ≠ cmv := fun h => (mem_L3_iff.mp (mem_filter.mp hv).1).2.2 (h ▸ hcmL2)
        have hwcm : w ≠ cmv := fun h => (mem_L3_iff.mp hw).2.2 (h ▸ hcmL2)
        have huzi : u ≠ ziv := fun h => (mem_L3_iff.mp (mem_filter.mp hu).1).2.2 (h ▸ hziL2)
        exact c8_of_8 tri no4 no8
          hwziv hpizi.symm hpiyi (mem_filter.mp hv).2.1
          hvu' (mem_filter.mp hu').2.1.symm (mem_filter.mp hu).2.1 hwu.symm
          hwpi hzy (Ne.symm hvpi) (Ne.symm hu'yi) hvcm (Ne.symm huu') (Ne.symm hwcm) huzi
    intro cm yi hcm1 hcm2 hyi
    dsimp only [xcnt]
    by_cases hA : ecnt M x w F 0 cm = 0
    · rw [if_pos hA]; split_ifs <;> omega
    · by_cases hB : ecnt M x w F yi cm = 0
      · rw [if_pos hB]; split_ifs <;> omega
      · exfalso
        have hcmB : grpY cm ∈ B2 M x F.p4 := by interval_cases cm <;> assumption
        have he1 : 1 ≤ ∑ u ∈ ({w} : Finset V), (M.neighborFinset u ∩ C3 M x (grpY cm)).card := by
          rw [← hgrp_eq cm (by omega) hcm2]; exact Nat.pos_of_ne_zero hA
        have he2 : 1 ≤ ∑ u ∈ C3 M x (grpY yi), (M.neighborFinset u ∩ C3 M x (grpY cm)).card := by
          rw [← hgrp_eq yi (by omega) (by omega), ← hgrp_eq cm (by omega) hcm2]; change 1 ≤ ecnt M x w F yi cm; omega
        rcases hyi with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hF2b_core hp1 hp2 hp12 hcmB hz1 ha1 hz1a1 hz2 F.hwz1 F.hwz2 he1 he2
        · exact hF2b_core hp1 hp2 hp12 hcmB hz1 hb1 hz1b1 hz2 F.hwz1 F.hwz2 he1 he2
        · exact hF2b_core hp2 hp3 hp23 hcmB hz2 ha2 hz2a2 hz3 F.hwz2 F.hwz3 he1 he2
        · exact hF2b_core hp2 hp3 hp23 hcmB hz2 hb2 hz2b2 hz3 F.hwz2 F.hwz3 he1 he2
        · exact hF2b_core hp3 hp1 (Ne.symm hp13) hcmB hz3 ha3 hz3a3 hz1 F.hwz3 F.hwz1 he1 he2
        · exact hF2b_core hp3 hp1 (Ne.symm hp13) hcmB hz3 hb3 hz3b3 hz1 F.hwz3 F.hwz1 he1 he2

/-- A8 (L1 w-total & z-z forbidden): ewcnt ≤ 1 and no edges between distinct z-groups (z_i, z_j). -/
theorem se0_L1_w_and_zz
    (reg : M.IsRegularOfDegree 4)
    (_no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (_no8 : ¬ cycleGraph 8 ⊑ M)
    {x w : V} (_hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w) :
    ewcnt M x w F ≤ 1 ∧
    (∀ zi zj, (zi = 1 ∨ zi = 4 ∨ zi = 7) → (zj = 1 ∨ zj = 4 ∨ zj = 7) → zi ≠ zj →
      ecnt M x w F zi zj = 0) := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, _, _⟩, ⟨hz2, _, _⟩, ⟨hz3, _, _⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
  have ⟨hp12, hp13, _, hp23, _, _⟩ := distinct_four (card_L1 reg x) F.hL1
  have ⟨hc1c2, hc1c3, hc2c3⟩ := distinct_three (card_B2 reg hp4) F.hB4
  constructor
  · -- ewcnt ≤ 1
    change (∑ u ∈ ({w} : Finset V), (M.neighborFinset u ∩ C3 M x F.c1).card) +
      (∑ u ∈ ({w} : Finset V), (M.neighborFinset u ∩ C3 M x F.c2).card) +
      (∑ u ∈ ({w} : Finset V), (M.neighborFinset u ∩ C3 M x F.c3).card) ≤ 1
    simp only [Finset.sum_singleton]
    have hc1L2 : F.c1 ∈ L2 M x := mem_biUnion.mpr ⟨F.p4, hp4, hc1⟩
    have hc2L2 : F.c2 ∈ L2 M x := mem_biUnion.mpr ⟨F.p4, hp4, hc2⟩
    have hc3L2 : F.c3 ∈ L2 M x := mem_biUnion.mpr ⟨F.p4, hp4, hc3⟩
    have hd12 : Disjoint (M.neighborFinset w ∩ C3 M x F.c1) (M.neighborFinset w ∩ C3 M x F.c2) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        hc1c2 (C3_unique_parent hc1L2 hc2L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2)
    have hd13 : Disjoint (M.neighborFinset w ∩ C3 M x F.c1) (M.neighborFinset w ∩ C3 M x F.c3) :=
      Finset.disjoint_left.mpr fun _ h1 h3 =>
        hc1c3 (C3_unique_parent hc1L2 hc3L2 (mem_inter.mp h1).2 (mem_inter.mp h3).2)
    have hd23 : Disjoint (M.neighborFinset w ∩ C3 M x F.c2) (M.neighborFinset w ∩ C3 M x F.c3) :=
      Finset.disjoint_left.mpr fun _ h2 h3 =>
        hc2c3 (C3_unique_parent hc2L2 hc3L2 (mem_inter.mp h2).2 (mem_inter.mp h3).2)
    have hsub : ((M.neighborFinset w ∩ C3 M x F.c1) ∪ (M.neighborFinset w ∩ C3 M x F.c2)) ∪
        (M.neighborFinset w ∩ C3 M x F.c3) ⊆ M.neighborFinset w ∩ L3 M x :=
      Finset.union_subset (Finset.union_subset
        (Finset.inter_subset_inter_left (Finset.filter_subset _ _))
        (Finset.inter_subset_inter_left (Finset.filter_subset _ _)))
        (Finset.inter_subset_inter_left (Finset.filter_subset _ _))
    rw [← Finset.card_union_of_disjoint hd12,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩)]
    exact (Finset.card_le_card hsub).trans (theta333_se0_w_L3_le_1 reg hdw)
  · -- no edges between distinct z-groups via C5
    have hzz_core : ∀ {pi pj ziv zjv : V},
        pi ∈ L1 M x → pj ∈ L1 M x → pi ≠ pj →
        ziv ∈ B2 M x pi → zjv ∈ B2 M x pj → M.Adj w ziv → M.Adj w zjv →
        (∑ u ∈ C3 M x ziv, (M.neighborFinset u ∩ C3 M x zjv).card) = 0 := by
      intro pi pj ziv zjv hpi hpj hpij hziv hzjv hwziv hwzjv
      by_contra hne0
      obtain ⟨r1, hr1, r2, hr2, hadj⟩ := (edge_count_pos_iff _ _).mp (Nat.pos_of_ne_zero hne0)
      have hzivL2 : ziv ∈ L2 M x := mem_biUnion.mpr ⟨pi, hpi, hziv⟩
      have hzjvL2 : zjv ∈ L2 M x := mem_biUnion.mpr ⟨pj, hpj, hzjv⟩
      have hzij : ziv ≠ zjv := fun h => hpij (B2_parent_eq no4 hpi hpj hziv (h ▸ hzjv))
      have hr1w : r1 ≠ w := fun h => by subst h; have := (mem_filter.mp hr1).2.2; omega
      have hr2w : r2 ≠ w := fun h => by subst h; have := (mem_filter.mp hr2).2.2; omega
      have hr1zj : r1 ≠ zjv := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr1).1).2.2 hzjvL2
      have hr2zi : r2 ≠ ziv := fun h => by subst h; exact (mem_L3_iff.mp (mem_filter.mp hr2).1).2.2 hzivL2
      exact c5_of_5 no5 hwziv (mem_filter.mp hr1).2.1 hadj (mem_filter.mp hr2).2.1.symm hwzjv.symm
        (Ne.symm hr1w) (Ne.symm hr2zi) hr1zj hr2w (Ne.symm hzij)
    intro zi zj hzi hzj hne
    rcases hzi with rfl | rfl | rfl <;> rcases hzj with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hzz_core hp1 hp2 hp12 hz1 hz2 F.hwz1 F.hwz2
    · exact hzz_core hp1 hp3 hp13 hz1 hz3 F.hwz1 F.hwz3
    · exact hzz_core hp2 hp1 (Ne.symm hp12) hz2 hz1 F.hwz2 F.hwz1
    · exact absurd rfl hne
    · exact hzz_core hp2 hp3 hp23 hz2 hz3 F.hwz2 F.hwz3
    · exact hzz_core hp3 hp1 (Ne.symm hp13) hz3 hz1 F.hwz3 F.hwz1
    · exact hzz_core hp3 hp2 (Ne.symm hp23) hz3 hz2 F.hwz3 F.hwz2
    · exact absurd rfl hne

end Theta333Se0PieceA


-- --- BEGIN se0_pieceB_L6.lean ---

/-!
# Piece B (L6: B1, B2, W) (Grace, 2027-01-01): ¬C16 Constraint Families for Θ(3,3,3) se = 0 Bridge

Proves the three L6 theorems from `eo_work/se0_piece_B_stub.lean`:
  - `se0_L6_B1`
  - `se0_L6_B2`
  - `se0_L6_W`
importing `eo_work/final/theta333_se0_preamble.lean` verbatim.
No clean, no clean, no heartbeat/recursion overrides, no new top-level defs, standard clean only.
-/

open SimpleGraph Finset

namespace Theta333Se0PieceB_L6
open Theta333Se0Bridge

private lemma same_tag_pairs_B1 :
    let tag : Fin 16 → ℕ := ![0, 1, 2, 4, 4, 2, 4, 4, 2, 3, 2, 4, 4, 4, 2, 1]
    ∀ i j : Fin 16, i < j → tag i = tag j →
      (i = 1 ∧ j = 15) ∨
      (i = 2 ∧ j = 5) ∨ (i = 2 ∧ j = 8) ∨ (i = 2 ∧ j = 10) ∨ (i = 2 ∧ j = 14) ∨
      (i = 5 ∧ j = 8) ∨ (i = 5 ∧ j = 10) ∨ (i = 5 ∧ j = 14) ∨
      (i = 8 ∧ j = 10) ∨ (i = 8 ∧ j = 14) ∨ (i = 10 ∧ j = 14) ∨
      (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨ (i = 3 ∧ j = 11) ∨ (i = 3 ∧ j = 12) ∨ (i = 3 ∧ j = 13) ∨
      (i = 4 ∧ j = 6) ∨ (i = 4 ∧ j = 7) ∨ (i = 4 ∧ j = 11) ∨ (i = 4 ∧ j = 12) ∨ (i = 4 ∧ j = 13) ∨
      (i = 6 ∧ j = 7) ∨ (i = 6 ∧ j = 11) ∨ (i = 6 ∧ j = 12) ∨ (i = 6 ∧ j = 13) ∨
      (i = 7 ∧ j = 11) ∨ (i = 7 ∧ j = 12) ∨ (i = 7 ∧ j = 13) ∨
      (i = 11 ∧ j = 12) ∨ (i = 11 ∧ j = 13) ∨ (i = 12 ∧ j = 13) := by
  intro tag i j hij hteq
  have h0 : ∀ k : Fin 16, tag k = 0 → k = 0 := by decide
  have h1 : ∀ k : Fin 16, tag k = 1 → k = 1 ∨ k = 15 := by decide
  have h2 : ∀ k : Fin 16, tag k = 2 → k = 2 ∨ k = 5 ∨ k = 8 ∨ k = 10 ∨ k = 14 := by decide
  have h3 : ∀ k : Fin 16, tag k = 3 → k = 9 := by decide
  have h4 : ∀ k : Fin 16, tag k = 4 → k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by decide
  have hb : ∀ k : Fin 16, tag k ≤ 4 := by decide
  have hti := hb i
  have hcases : tag i = 0 ∨ tag i = 1 ∨ tag i = 2 ∨ tag i = 3 ∨ tag i = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have := h0 i h; have := h0 j (hteq.symm.trans h); subst_vars; exact absurd hij (by decide)
  · rcases h1 i h with rfl | rfl <;> rcases h1 j (hteq.symm.trans h) with rfl | rfl <;> first | exact absurd hij (by decide) | simp
  · rcases h2 i h with rfl | rfl | rfl | rfl | rfl <;> rcases h2 j (hteq.symm.trans h) with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hij (by decide) | simp
  · have := h3 i h; have := h3 j (hteq.symm.trans h); subst_vars; exact absurd hij (by decide)
  · rcases h4 i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h4 j (hteq.symm.trans h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hij (by decide) | simp

private lemma same_tag_pairs_B2 :
    let tag : Fin 16 → ℕ := ![0, 1, 2, 3, 2, 4, 4, 2, 4, 4, 4, 2, 4, 4, 2, 1]
    ∀ i j : Fin 16, i < j → tag i = tag j →
      (i = 1 ∧ j = 15) ∨
      (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 7) ∨ (i = 2 ∧ j = 11) ∨ (i = 2 ∧ j = 14) ∨
      (i = 4 ∧ j = 7) ∨ (i = 4 ∧ j = 11) ∨ (i = 4 ∧ j = 14) ∨
      (i = 7 ∧ j = 11) ∨ (i = 7 ∧ j = 14) ∨ (i = 11 ∧ j = 14) ∨
      (i = 5 ∧ j = 6) ∨ (i = 5 ∧ j = 8) ∨ (i = 5 ∧ j = 9) ∨ (i = 5 ∧ j = 10) ∨ (i = 5 ∧ j = 12) ∨ (i = 5 ∧ j = 13) ∨
      (i = 6 ∧ j = 8) ∨ (i = 6 ∧ j = 9) ∨ (i = 6 ∧ j = 10) ∨ (i = 6 ∧ j = 12) ∨ (i = 6 ∧ j = 13) ∨
      (i = 8 ∧ j = 9) ∨ (i = 8 ∧ j = 10) ∨ (i = 8 ∧ j = 12) ∨ (i = 8 ∧ j = 13) ∨
      (i = 9 ∧ j = 10) ∨ (i = 9 ∧ j = 12) ∨ (i = 9 ∧ j = 13) ∨
      (i = 10 ∧ j = 12) ∨ (i = 10 ∧ j = 13) ∨ (i = 12 ∧ j = 13) := by
  intro tag i j hij hteq
  have h0 : ∀ k : Fin 16, tag k = 0 → k = 0 := by decide
  have h1 : ∀ k : Fin 16, tag k = 1 → k = 1 ∨ k = 15 := by decide
  have h2 : ∀ k : Fin 16, tag k = 2 → k = 2 ∨ k = 4 ∨ k = 7 ∨ k = 11 ∨ k = 14 := by decide
  have h3 : ∀ k : Fin 16, tag k = 3 → k = 3 := by decide
  have h4 : ∀ k : Fin 16, tag k = 4 → k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 13 := by decide
  have hb : ∀ k : Fin 16, tag k ≤ 4 := by decide
  have hti := hb i
  have hcases : tag i = 0 ∨ tag i = 1 ∨ tag i = 2 ∨ tag i = 3 ∨ tag i = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have := h0 i h; have := h0 j (hteq.symm.trans h); subst_vars; exact absurd hij (by decide)
  · rcases h1 i h with rfl | rfl <;> rcases h1 j (hteq.symm.trans h) with rfl | rfl <;> first | exact absurd hij (by decide) | simp
  · rcases h2 i h with rfl | rfl | rfl | rfl | rfl <;> rcases h2 j (hteq.symm.trans h) with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hij (by decide) | simp
  · have := h3 i h; have := h3 j (hteq.symm.trans h); subst_vars; exact absurd hij (by decide)
  · rcases h4 i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h4 j (hteq.symm.trans h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hij (by decide) | simp

private lemma same_tag_pairs_W :
    let tag : Fin 16 → ℕ := ![0, 1, 2, 4, 4, 2, 4, 4, 2, 4, 4, 2, 3, 4, 2, 1]
    ∀ i j : Fin 16, i < j → tag i = tag j →
      (i = 1 ∧ j = 15) ∨
      (i = 2 ∧ j = 5) ∨ (i = 2 ∧ j = 8) ∨ (i = 2 ∧ j = 11) ∨ (i = 2 ∧ j = 14) ∨
      (i = 5 ∧ j = 8) ∨ (i = 5 ∧ j = 11) ∨ (i = 5 ∧ j = 14) ∨
      (i = 8 ∧ j = 11) ∨ (i = 8 ∧ j = 14) ∨ (i = 11 ∧ j = 14) ∨
      (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨ (i = 3 ∧ j = 9) ∨ (i = 3 ∧ j = 10) ∨ (i = 3 ∧ j = 13) ∨
      (i = 4 ∧ j = 6) ∨ (i = 4 ∧ j = 7) ∨ (i = 4 ∧ j = 9) ∨ (i = 4 ∧ j = 10) ∨ (i = 4 ∧ j = 13) ∨
      (i = 6 ∧ j = 7) ∨ (i = 6 ∧ j = 9) ∨ (i = 6 ∧ j = 10) ∨ (i = 6 ∧ j = 13) ∨
      (i = 7 ∧ j = 9) ∨ (i = 7 ∧ j = 10) ∨ (i = 7 ∧ j = 13) ∨
      (i = 9 ∧ j = 10) ∨ (i = 9 ∧ j = 13) ∨ (i = 10 ∧ j = 13) := by
  intro tag i j hij hteq
  have h0 : ∀ k : Fin 16, tag k = 0 → k = 0 := by decide
  have h1 : ∀ k : Fin 16, tag k = 1 → k = 1 ∨ k = 15 := by decide
  have h2 : ∀ k : Fin 16, tag k = 2 → k = 2 ∨ k = 5 ∨ k = 8 ∨ k = 11 ∨ k = 14 := by decide
  have h3 : ∀ k : Fin 16, tag k = 3 → k = 12 := by decide
  have h4 : ∀ k : Fin 16, tag k = 4 → k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 9 ∨ k = 10 ∨ k = 13 := by decide
  have hb : ∀ k : Fin 16, tag k ≤ 4 := by decide
  have hti := hb i
  have hcases : tag i = 0 ∨ tag i = 1 ∨ tag i = 2 ∨ tag i = 3 ∨ tag i = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have := h0 i h; have := h0 j (hteq.symm.trans h); subst_vars; exact absurd hij (by decide)
  · rcases h1 i h with rfl | rfl <;> rcases h1 j (hteq.symm.trans h) with rfl | rfl <;> first | exact absurd hij (by decide) | simp
  · rcases h2 i h with rfl | rfl | rfl | rfl | rfl <;> rcases h2 j (hteq.symm.trans h) with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hij (by decide) | simp
  · have := h3 i h; have := h3 j (hteq.symm.trans h); subst_vars; exact absurd hij (by decide)
  · rcases h4 i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h4 j (hteq.symm.trans h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd hij (by decide) | simp

open scoped Classical


variable {V : Type} [Fintype V] {M : SimpleGraph V} [DecidableRel M.Adj]

-- ============================================================
-- Self-contained BFS, Frame, ¬C8, and Fin 16 Injectivity Helpers
-- (reused from Piece A, all private, no top-level defs)
-- ============================================================

private lemma mem_L1 {x p : V} : p ∈ L1 M x ↔ M.Adj x p := M.mem_neighborFinset x p

private lemma mem_L3_iff {x w : V} :
    w ∈ L3 M x ↔ (∃ y ∈ L2 M x, M.Adj y w) ∧ w ∉ L1 M x ∧ w ∉ L2 M x := by
  simp [L3, mem_sdiff, mem_biUnion, mem_union, mem_neighborFinset]

private lemma card_L1 (reg : M.IsRegularOfDegree 4) (x : V) : (L1 M x).card = 4 := by
  rw [L1, M.card_neighborFinset_eq_degree, reg x]

private lemma card_B2 (reg : M.IsRegularOfDegree 4) {x p : V} (hp : p ∈ L1 M x) :
    (B2 M x p).card = 3 := by
  rw [B2, card_erase_of_mem ((M.mem_neighborFinset _ _).mpr (mem_L1.mp hp).symm),
    M.card_neighborFinset_eq_degree, reg p]

private lemma B2_parent_eq (no4 : ¬ cycleGraph 4 ⊑ M) {x y p1 p2 : V}
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x)
    (hy1 : y ∈ B2 M x p1) (hy2 : y ∈ B2 M x p2) : p1 = p2 := by
  by_contra hne
  have h1 := mem_erase.mp hy1
  have h2 := mem_erase.mp hy2
  exact no4 (shortSquare (mem_L1.mp hp1) ((M.mem_neighborFinset _ _).mp h1.2)
    ((M.mem_neighborFinset _ _).mp h2.2).symm (mem_L1.mp hp2).symm h1.1.symm hne)

private lemma C3_unique_parent {x y1 y2 w : V}
    (hy1 : y1 ∈ L2 M x) (hy2 : y2 ∈ L2 M x)
    (h1 : w ∈ C3 M x y1) (h2 : w ∈ C3 M x y2) : y1 = y2 := by
  have hd : (M.neighborFinset w ∩ L2 M x).card = 1 := (mem_filter.mp h1).2.2
  have hm1 : y1 ∈ M.neighborFinset w ∩ L2 M x :=
    mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr (mem_filter.mp h1).2.1.symm, hy1⟩
  have hm2 : y2 ∈ M.neighborFinset w ∩ L2 M x :=
    mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr (mem_filter.mp h2).2.1.symm, hy2⟩
  exact Finset.card_le_one.mp (le_of_eq hd) y1 hm1 y2 hm2

private lemma L3_single_target_branch
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x r s1 s2 y1 y2 p1 p2 : V}
    (hr : r ∈ L3 M x) (hs1 : s1 ∈ L3 M x) (hs2 : s2 ∈ L3 M x) (hs1s2 : s1 ≠ s2)
    (hp1 : p1 ∈ L1 M x) (hp2 : p2 ∈ L1 M x)
    (hy1 : y1 ∈ B2 M x p1) (hy2 : y2 ∈ B2 M x p2)
    (hrs1 : M.Adj r s1) (hrs2 : M.Adj r s2)
    (hy1s1 : M.Adj y1 s1) (hy2s2 : M.Adj y2 s2) : p1 = p2 := by
  by_contra hne
  have hxp1 : M.Adj x p1 := mem_L1.mp hp1
  have hxp2 : M.Adj x p2 := mem_L1.mp hp2
  have hp1y1 : M.Adj p1 y1 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy1).2
  have hp2y2 : M.Adj p2 y2 := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy2).2
  have hy1L2 : y1 ∈ L2 M x := mem_biUnion.mpr ⟨p1, hp1, hy1⟩
  have hy2L2 : y2 ∈ L2 M x := mem_biUnion.mpr ⟨p2, hp2, hy2⟩
  have hry1 : r ≠ y1 := fun h => by subst h; exact (mem_L3_iff.mp hr).2.2 hy1L2
  have hry2 : r ≠ y2 := fun h => by subst h; exact (mem_L3_iff.mp hr).2.2 hy2L2
  have hs1p1 : s1 ≠ p1 := fun h => by subst h; exact (mem_L3_iff.mp hs1).2.1 hp1
  have hs2p2 : s2 ≠ p2 := fun h => by subst h; exact (mem_L3_iff.mp hs2).2.1 hp2
  exact c8_of_8 tri no4 no8 hxp1 hp1y1 hy1s1 hrs1.symm hrs2 hy2s2.symm hp2y2.symm hxp2.symm
    (mem_erase.mp hy1).1.symm hs1p1.symm hry1.symm hs1s2 hry2 hs2p2 (mem_erase.mp hy2).1 (Ne.symm hne)

private lemma L3_single_target_or_single_source
    (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a)
    (no4 : ¬ cycleGraph 4 ⊑ M) (no8 : ¬ cycleGraph 8 ⊑ M)
    {x pi pj u v1 v2 r1 r2 s1 s2 : V}
    (hpi : pi ∈ L1 M x) (hpj : pj ∈ L1 M x)
    (hu : u ∈ B2 M x pi) (hv1 : v1 ∈ B2 M x pj) (hv2 : v2 ∈ B2 M x pj) (hv12 : v1 ≠ v2)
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
  exact c8_of_8 tri no4 no8 hur1 h1 hv1s1.symm hpjv1.symm hpjv2 hv2s2 h2.symm hur2.symm
    hs1u.symm hr1v1 hs1p hv12 hs2p.symm hr2v2.symm hs2u (Ne.symm hr12)

private lemma edge_count_pos_iff (A B : Finset V) :
    1 ≤ (∑ u ∈ A, (M.neighborFinset u ∩ B).card) ↔ ∃ u ∈ A, ∃ v ∈ B, M.Adj u v := by
  constructor
  · intro h
    obtain ⟨u, huA, huPos⟩ := Finset.sum_pos_iff.mp (by omega : 0 < ∑ u ∈ A, (M.neighborFinset u ∩ B).card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp huPos
    exact ⟨u, huA, v, (mem_inter.mp hv).2, (M.mem_neighborFinset _ _).mp (mem_inter.mp hv).1⟩
  · rintro ⟨u, huA, v, hvB, huv⟩
    have h1 : 1 ≤ (M.neighborFinset u ∩ B).card :=
      Finset.card_pos.mpr ⟨v, mem_inter.mpr ⟨(M.mem_neighborFinset _ _).mpr huv, hvB⟩⟩
    exact le_trans h1 (Finset.single_le_sum (f := fun z => (M.neighborFinset z ∩ B).card)
      (fun _ _ => Nat.zero_le _) huA)

omit [Fintype V] in
private lemma distinct_four {S : Finset V} {a b c d : V}
    (hc : S.card = 4) (hS : S = {a, b, c, d}) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  rw [hS] at hc
  have h1 : a ∉ ({b, c, d} : Finset V) := by
    intro hm; rw [insert_eq_of_mem hm] at hc
    have : ({b, c, d} : Finset V).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    omega
  rw [card_insert_of_notMem h1] at hc
  have h2 : b ∉ ({c, d} : Finset V) := by
    intro hm; rw [insert_eq_of_mem hm] at hc
    have : ({c, d} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    omega
  rw [card_insert_of_notMem h2] at hc
  have h3 : c ≠ d := by intro hm; subst hm; simp at hc
  simp only [mem_insert, mem_singleton, not_or] at h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2, h3⟩

omit [Fintype V] in
private lemma distinct_three {S : Finset V} {a b c : V}
    (hc : S.card = 3) (hS : S = {a, b, c}) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [hS] at hc
  have h1 : a ∉ ({b, c} : Finset V) := by
    intro hm; rw [insert_eq_of_mem hm] at hc
    have : ({b, c} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    omega
  rw [card_insert_of_notMem h1] at hc
  have h2 : b ≠ c := by intro hm; subst hm; simp at hc
  simp only [mem_insert, mem_singleton, not_or] at h1
  exact ⟨h1.1, h1.2, h2⟩

private lemma frame_L1_mems {x w : V} (F : Se0Frame M x w) :
    F.p1 ∈ L1 M x ∧ F.p2 ∈ L1 M x ∧ F.p3 ∈ L1 M x ∧ F.p4 ∈ L1 M x := by
  have h := F.hL1
  exact ⟨by rw [h]; simp, by rw [h]; simp, by rw [h]; simp, by rw [h]; simp⟩

private lemma frame_B2_mems {x w : V} (F : Se0Frame M x w) :
    (F.z1 ∈ B2 M x F.p1 ∧ F.a1 ∈ B2 M x F.p1 ∧ F.b1 ∈ B2 M x F.p1) ∧
    (F.z2 ∈ B2 M x F.p2 ∧ F.a2 ∈ B2 M x F.p2 ∧ F.b2 ∈ B2 M x F.p2) ∧
    (F.z3 ∈ B2 M x F.p3 ∧ F.a3 ∈ B2 M x F.p3 ∧ F.b3 ∈ B2 M x F.p3) ∧
    (F.c1 ∈ B2 M x F.p4 ∧ F.c2 ∈ B2 M x F.p4 ∧ F.c3 ∈ B2 M x F.p4) := by
  exact ⟨⟨by rw [F.hB1]; simp, by rw [F.hB1]; simp, by rw [F.hB1]; simp⟩,
         ⟨by rw [F.hB2]; simp, by rw [F.hB2]; simp, by rw [F.hB2]; simp⟩,
         ⟨by rw [F.hB3]; simp, by rw [F.hB3]; simp, by rw [F.hB3]; simp⟩,
         ⟨by rw [F.hB4]; simp, by rw [F.hB4]; simp, by rw [F.hB4]; simp⟩⟩

private lemma frame_grpY_inj (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x w : V} (F : Se0Frame M x w) :
    let grpY : ℕ → V := fun g => match g with
      | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
      | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
      | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
      | 10 => F.c1 | 11 => F.c2 | _ => F.c3
    ∀ g1 g2, 1 ≤ g1 → g1 ≤ 12 → 1 ≤ g2 → g2 ≤ 12 → g1 ≠ g2 → grpY g1 ≠ grpY g2 := by
  intro grpY g1 g2 h1 h1' h2 h2' hne heq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
  have ⟨hp12, hp13, hp14, hp23, hp24, hp34⟩ := distinct_four (card_L1 reg x) F.hL1
  have ⟨hz1a1, hz1b1, ha1b1⟩ := distinct_three (card_B2 reg hp1) F.hB1
  have ⟨hz2a2, hz2b2, ha2b2⟩ := distinct_three (card_B2 reg hp2) F.hB2
  have ⟨hz3a3, hz3b3, ha3b3⟩ := distinct_three (card_B2 reg hp3) F.hB3
  have ⟨hc1c2, hc1c3, hc2c3⟩ := distinct_three (card_B2 reg hp4) F.hB4
  let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
  have hB2_mem : ∀ g, 1 ≤ g → g ≤ 12 → grpY g ∈ B2 M x (brV (grpBranch g)) := by
    intro g hg1 hg2; interval_cases g <;> simpa [grpY, brV, grpBranch]
  have hL1_mem : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by
    intro b hb1 hb2; interval_cases b <;> assumption
  have hbr_inj : ∀ b1 b2, 1 ≤ b1 → b1 ≤ 4 → 1 ≤ b2 → b2 ≤ 4 → b1 ≠ b2 → brV b1 ≠ brV b2 := by
    intro b1 b2 ha ha' hb hb' hne'
    interval_cases b1 <;> interval_cases b2 <;>
      first | exact absurd rfl hne' | exact hp12 | exact hp12.symm | exact hp13 | exact hp13.symm
            | exact hp14 | exact hp14.symm | exact hp23 | exact hp23.symm
            | exact hp24 | exact hp24.symm | exact hp34 | exact hp34.symm
  have hbr_char : ∀ g, 1 ≤ g → g ≤ 12 →
      (grpBranch g = 1 ↔ g ≤ 3) ∧ (grpBranch g = 2 ↔ 4 ≤ g ∧ g ≤ 6) ∧
      (grpBranch g = 3 ↔ 7 ≤ g ∧ g ≤ 9) ∧ (grpBranch g = 4 ↔ 10 ≤ g) := by
    intro g hg1 hg2; interval_cases g <;> decide
  by_cases hbr : grpBranch g1 = grpBranch g2
  · have hb1 : 1 ≤ grpBranch g1 ∧ grpBranch g1 ≤ 4 := by interval_cases g1 <;> decide
    have hc1' := hbr_char g1 h1 h1'
    have hc2' := hbr_char g2 h2 h2'
    have hcases : grpBranch g1 = 1 ∨ grpBranch g1 = 2 ∨ grpBranch g1 = 3 ∨ grpBranch g1 = 4 := by omega
    rcases hcases with h | h | h | h
    · have : g1 ≤ 3 := hc1'.1.mp h; have : g2 ≤ 3 := hc2'.1.mp (hbr.symm.trans h)
      interval_cases g1 <;> interval_cases g2 <;>
        (first | exact absurd rfl hne | exact hz1a1 heq | exact hz1a1 heq.symm | exact hz1b1 heq | exact hz1b1 heq.symm | exact ha1b1 heq | exact ha1b1 heq.symm)
    · have ⟨_, _⟩ := hc1'.2.1.mp h; have ⟨_, _⟩ := hc2'.2.1.mp (hbr.symm.trans h)
      interval_cases g1 <;> interval_cases g2 <;>
        (first | exact absurd rfl hne | exact hz2a2 heq | exact hz2a2 heq.symm | exact hz2b2 heq | exact hz2b2 heq.symm | exact ha2b2 heq | exact ha2b2 heq.symm)
    · have ⟨_, _⟩ := hc1'.2.2.1.mp h; have ⟨_, _⟩ := hc2'.2.2.1.mp (hbr.symm.trans h)
      interval_cases g1 <;> interval_cases g2 <;>
        (first | exact absurd rfl hne | exact hz3a3 heq | exact hz3a3 heq.symm | exact hz3b3 heq | exact hz3b3 heq.symm | exact ha3b3 heq | exact ha3b3 heq.symm)
    · have : 10 ≤ g1 := hc1'.2.2.2.mp h; have : 10 ≤ g2 := hc2'.2.2.2.mp (hbr.symm.trans h)
      interval_cases g1 <;> interval_cases g2 <;>
        (first | exact absurd rfl hne | exact hc1c2 heq | exact hc1c2 heq.symm | exact hc1c3 heq | exact hc1c3 heq.symm | exact hc2c3 heq | exact hc2c3 heq.symm)
  · have hb1 : 1 ≤ grpBranch g1 ∧ grpBranch g1 ≤ 4 := by interval_cases g1 <;> decide
    have hb2 : 1 ≤ grpBranch g2 ∧ grpBranch g2 ≤ 4 := by interval_cases g2 <;> decide
    have hm1 := hB2_mem g1 h1 h1'
    have hm2 := hB2_mem g2 h2 h2'
    rw [heq] at hm1
    exact hbr_inj _ _ hb1.1 hb1.2 hb2.1 hb2.2 hbr
      (B2_parent_eq no4 (hL1_mem _ hb1.1 hb1.2) (hL1_mem _ hb2.1 hb2.2) hm1 hm2)

/-- Generic layer-tagged injectivity for `Fin 16 → V`:
    tag 0 = x, tag 1 = L1 (brV (gid i)), tag 2 = L2 (grpY (gid i)),
    tag 3 = w (L3 with d2 = 3), tag 4 = C3(grpY (gid i)) (L3 with d2 = 1).
    Fast: zero `fin_cases i <;> fin_cases j`! -/
private lemma fin16_inj_by_spec
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (F : Se0Frame M x w)
    (v : Fin 16 → V) (tag gid : Fin 16 → ℕ)
    (hspec : ∀ i : Fin 16,
      let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
      let grpY : ℕ → V := fun g => match g with
        | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
        | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
        | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
        | 10 => F.c1 | 11 => F.c2 | _ => F.c3
      (tag i = 0 → gid i = 0 ∧ v i = x) ∧
      (tag i = 1 → 1 ≤ gid i ∧ gid i ≤ 4 ∧ v i = brV (gid i)) ∧
      (tag i = 2 → 1 ≤ gid i ∧ gid i ≤ 12 ∧ v i = grpY (gid i)) ∧
      (tag i = 3 → gid i = 0 ∧ v i = w) ∧
      (tag i = 4 → 1 ≤ gid i ∧ gid i ≤ 12 ∧ v i ∈ C3 M x (grpY (gid i))))
    (htag : ∀ i : Fin 16, tag i ≤ 4)
    (hsame : ∀ i j : Fin 16, i < j → tag i = tag j → gid i = gid j → v i ≠ v j) :
    Function.Injective v := by
  have tri := no3_to_tri no3
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
  have ⟨hp12, hp13, hp14, hp23, hp24, hp34⟩ := distinct_four (card_L1 reg x) F.hL1
  let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
  let grpY : ℕ → V := fun g => match g with
    | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
    | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
    | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
    | 10 => F.c1 | 11 => F.c2 | _ => F.c3
  have hL1_mem : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by
    intro b h1 h4; interval_cases b <;> assumption
  have hbr_inj : ∀ b1 b2, 1 ≤ b1 → b1 ≤ 4 → 1 ≤ b2 → b2 ≤ 4 → b1 ≠ b2 → brV b1 ≠ brV b2 := by
    intro b1 b2 ha ha' hb hb' hne'
    interval_cases b1 <;> interval_cases b2 <;>
      first | exact absurd rfl hne' | exact hp12 | exact hp12.symm | exact hp13 | exact hp13.symm
            | exact hp14 | exact hp14.symm | exact hp23 | exact hp23.symm
            | exact hp24 | exact hp24.symm | exact hp34 | exact hp34.symm
  have hL2_mem : ∀ g, 1 ≤ g → g ≤ 12 → grpY g ∈ L2 M x := by
    intro g hg1 hg2
    interval_cases g <;>
      first | exact mem_biUnion.mpr ⟨F.p1, hp1, by assumption⟩
            | exact mem_biUnion.mpr ⟨F.p2, hp2, by assumption⟩
            | exact mem_biUnion.mpr ⟨F.p3, hp3, by assumption⟩
            | exact mem_biUnion.mpr ⟨F.p4, hp4, by assumption⟩
  have hx_not_L1 : x ∉ L1 M x := fun h => M.loopless.irrefl x (mem_L1.mp h)
  have hx_not_L2 : x ∉ L2 M x := by
    intro h
    obtain ⟨p, _, hxB⟩ := mem_biUnion.mp h
    exact (mem_erase.mp hxB).1 rfl
  have hx_not_L3 : x ∉ L3 M x := by
    intro h
    obtain ⟨⟨y, hyL2, hyx⟩, _, _⟩ := mem_L3_iff.mp h
    obtain ⟨p, hpL1, hyB⟩ := mem_biUnion.mp hyL2
    exact tri x p y (mem_L1.mp hpL1) ((M.mem_neighborFinset _ _).mp (mem_erase.mp hyB).2) hyx
  have hL1_disj_L2 : ∀ u, u ∈ L1 M x → u ∉ L2 M x := by
    intro u hu1 hu2
    obtain ⟨p, hpL1, huB⟩ := mem_biUnion.mp hu2
    exact tri x p u (mem_L1.mp hpL1) ((M.mem_neighborFinset _ _).mp (mem_erase.mp huB).2) (mem_L1.mp hu1).symm
  have hdiff_tag : ∀ i j : Fin 16, tag i < tag j → v i ≠ v j := by
    intro i j hlt heq
    have si := hspec i
    have sj := hspec j
    have hti := htag i
    have htj := htag j
    have hcase : (tag i = 0 ∧ tag j = 1) ∨ (tag i = 0 ∧ tag j = 2) ∨ (tag i = 0 ∧ tag j = 3) ∨
        (tag i = 0 ∧ tag j = 4) ∨ (tag i = 1 ∧ tag j = 2) ∨ (tag i = 1 ∧ tag j = 3) ∨
        (tag i = 1 ∧ tag j = 4) ∨ (tag i = 2 ∧ tag j = 3) ∨ (tag i = 2 ∧ tag j = 4) ∨
        (tag i = 3 ∧ tag j = 4) := by omega
    rcases hcase with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ |
      ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have h1 := (si.1 hi).2; obtain ⟨g1, g2, h2⟩ := sj.2.1 hj
      have hm := hL1_mem _ g1 g2; rw [h1, h2] at heq; dsimp only [brV] at hm heq; rw [← heq] at hm; exact hx_not_L1 hm
    · have h1 := (si.1 hi).2; obtain ⟨g1, g2, h2⟩ := sj.2.2.1 hj
      have hm := hL2_mem _ g1 g2; rw [h1, h2] at heq; dsimp only [grpY] at hm heq; rw [← heq] at hm; exact hx_not_L2 hm
    · have h1 := (si.1 hi).2; have h2 := (sj.2.2.2.1 hj).2
      have hm := hw; rw [h1, h2] at heq; rw [← heq] at hm; exact hx_not_L3 hm
    · have h1 := (si.1 hi).2; obtain ⟨_, _, h2⟩ := sj.2.2.2.2 hj
      have hm := (mem_filter.mp h2).1; rw [h1] at heq; rw [← heq] at hm; exact hx_not_L3 hm
    · obtain ⟨b1, b2, h1⟩ := si.2.1 hi; obtain ⟨g1, g2, h2⟩ := sj.2.2.1 hj
      have hm1 := hL1_mem _ b1 b2; have hm2 := hL2_mem _ g1 g2
      rw [h1, h2] at heq; dsimp only [brV, grpY] at hm1 hm2 heq; rw [← heq] at hm2
      exact hL1_disj_L2 _ hm1 hm2
    · obtain ⟨b1, b2, h1⟩ := si.2.1 hi; have h2 := (sj.2.2.2.1 hj).2
      have hm := hL1_mem _ b1 b2; rw [h1, h2] at heq; dsimp only [brV] at hm heq; rw [heq] at hm; exact (mem_L3_iff.mp hw).2.1 hm
    · obtain ⟨b1, b2, h1⟩ := si.2.1 hi; obtain ⟨_, _, h2⟩ := sj.2.2.2.2 hj
      have hm := hL1_mem _ b1 b2; rw [h1] at heq; dsimp only [brV] at hm heq; rw [heq] at hm; exact (mem_L3_iff.mp (mem_filter.mp h2).1).2.1 hm
    · obtain ⟨g1, g2, h1⟩ := si.2.2.1 hi; have h2 := (sj.2.2.2.1 hj).2
      have hm := hL2_mem _ g1 g2; rw [h1, h2] at heq; dsimp only [grpY] at hm heq; rw [heq] at hm; exact (mem_L3_iff.mp hw).2.2 hm
    · obtain ⟨g1, g2, h1⟩ := si.2.2.1 hi; obtain ⟨_, _, h2⟩ := sj.2.2.2.2 hj
      have hm := hL2_mem _ g1 g2; rw [h1] at heq; dsimp only [grpY] at hm heq; rw [heq] at hm; exact (mem_L3_iff.mp (mem_filter.mp h2).1).2.2 hm
    · have h1 := (si.2.2.2.1 hi).2; obtain ⟨_, _, h2⟩ := sj.2.2.2.2 hj
      have hd1 := (mem_filter.mp h2).2.2; rw [← heq, h1] at hd1; omega
  have hsame_tag : ∀ i j : Fin 16, i < j → tag i = tag j → v i ≠ v j := by
    intro i j hij hteq heq
    by_cases hg : gid i = gid j
    · exact hsame i j hij hteq hg heq
    · have si := hspec i
      have sj := hspec j
      have hti := htag i
      have hcases : tag i = 0 ∨ tag i = 1 ∨ tag i = 2 ∨ tag i = 3 ∨ tag i = 4 := by omega
      rcases hcases with h | h | h | h | h
      · exact hg ((si.1 h).1.trans (sj.1 (hteq.symm.trans h)).1.symm)
      · obtain ⟨b1, b1', h1⟩ := si.2.1 h; obtain ⟨b2, b2', h2⟩ := sj.2.1 (hteq.symm.trans h)
        rw [h1, h2] at heq; exact hbr_inj _ _ b1 b1' b2 b2' hg heq
      · obtain ⟨g1, g1', h1⟩ := si.2.2.1 h; obtain ⟨g2, g2', h2⟩ := sj.2.2.1 (hteq.symm.trans h)
        rw [h1, h2] at heq; exact frame_grpY_inj reg no4 F _ _ g1 g1' g2 g2' hg heq
      · exact hg ((si.2.2.2.1 h).1.trans (sj.2.2.2.1 (hteq.symm.trans h)).1.symm)
      · obtain ⟨g1, g1', h1⟩ := si.2.2.2.2 h; obtain ⟨g2, g2', h2⟩ := sj.2.2.2.2 (hteq.symm.trans h)
        rw [heq] at h1
        exact frame_grpY_inj reg no4 F _ _ g1 g1' g2 g2' hg
          (C3_unique_parent (hL2_mem _ g1 g1') (hL2_mem _ g2 g2') h1 h2)
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases lt_trichotomy (tag i) (tag j) with ht | ht | ht
    · exact hdiff_tag i j ht hij
    · exact hsame_tag i j hlt ht hij
    · exact hdiff_tag j i ht hij.symm
  · rcases lt_trichotomy (tag j) (tag i) with ht | ht | ht
    · exact hdiff_tag j i ht hij.symm
    · exact hsame_tag j i hgt ht hij.symm
    · exact hdiff_tag i j ht hij

-- ============================================================
-- The 3 Piece B L6 Theorems (exact signatures from eo_work/se0_piece_B_stub.lean)
-- ============================================================

/-- B5 (L6 B1): bridge b(z_j, ab_j, y_i) + x(other_ab_j, y'_i) + x(other_ab_j, z_k) ≤ 2 for distinct theta branches i, j, k. -/
theorem se0_L6_B1
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (yi ypi zj aj bj zk : ℕ)
    (hyi : yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9)
    (hypi : 1 ≤ ypi ∧ ypi ≤ 9) (hsibi : grpBranch ypi = grpBranch yi) (hnei : ypi ≠ yi)
    (hzj : zj = 1 ∨ zj = 4 ∨ zj = 7)
    (haj : aj = 2 ∨ aj = 3 ∨ aj = 5 ∨ aj = 6 ∨ aj = 8 ∨ aj = 9)
    (hbj : bj = 2 ∨ bj = 3 ∨ bj = 5 ∨ bj = 6 ∨ bj = 8 ∨ bj = 9)
    (hsibja : grpBranch aj = grpBranch zj) (hsibjb : grpBranch bj = grpBranch zj) (hnej : aj ≠ bj)
    (hzk : zk = 1 ∨ zk = 4 ∨ zk = 7)
    (hij : grpBranch yi ≠ grpBranch zj) (hik : grpBranch yi ≠ grpBranch zk) (hjk : grpBranch zj ≠ grpBranch zk) :
    bcnt M x w F zj aj yi + xcnt M x w F bj ypi + xcnt M x w F bj zk ≤ 2 := by
  dsimp only [bcnt, xcnt]
  by_cases h1 : 1 ≤ ecnt M x w F zj yi ∧ 1 ≤ ecnt M x w F aj yi
  · rw [if_pos h1]
    by_cases h2 : ecnt M x w F bj ypi = 0
    · rw [if_pos h2]; split_ifs <;> omega
    · rw [if_neg h2]
      by_cases h3 : ecnt M x w F bj zk = 0
      · rw [if_pos h3]
      · exfalso
        have tri := no3_to_tri no3
        obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
        obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
        have ⟨hp12, hp13, hp14, hp23, hp24, hp34⟩ := distinct_four (card_L1 reg x) F.hL1
        let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
        let grpY : ℕ → V := fun g => match g with
          | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
          | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
          | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
          | 10 => F.c1 | 11 => F.c2 | _ => F.c3
        have hgrp_eq : ∀ g, 1 ≤ g → g ≤ 12 → grpSet M x w F g = C3 M x (grpY g) := by
          intro g hg1 hg2; interval_cases g <;> rfl
        have hL1_mem : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by
          intro b hb1 hb2; interval_cases b <;> assumption
        have hB2_mem : ∀ g, 1 ≤ g → g ≤ 12 → grpY g ∈ B2 M x (brV (grpBranch g)) := by
          intro g hg1 hg2; interval_cases g <;> simpa [grpY, brV, grpBranch]
        have hbr_inj : ∀ b1 b2, 1 ≤ b1 → b1 ≤ 4 → 1 ≤ b2 → b2 ≤ 4 → b1 ≠ b2 → brV b1 ≠ brV b2 := by
          intro b1 b2 ha ha' hb hb' hne'
          interval_cases b1 <;> interval_cases b2 <;>
            first | exact absurd rfl hne' | exact hp12 | exact hp12.symm | exact hp13 | exact hp13.symm
                  | exact hp14 | exact hp14.symm | exact hp23 | exact hp23.symm
                  | exact hp24 | exact hp24.symm | exact hp34 | exact hp34.symm
        have hbr_bounds : ∀ g, 1 ≤ g → g ≤ 12 → 1 ≤ grpBranch g ∧ grpBranch g ≤ 4 := by
          intro g hg1 hg2; interval_cases g <;> decide
        have hwz : ∀ z, (z = 1 ∨ z = 4 ∨ z = 7) → M.Adj w (grpY z) := by
          rintro z (rfl | rfl | rfl)
          · exact F.hwz1
          · exact F.hwz2
          · exact F.hwz3
        have hyi_b : 1 ≤ yi ∧ yi ≤ 12 := by rcases hyi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hzj_b : 1 ≤ zj ∧ zj ≤ 12 := by rcases hzj with rfl | rfl | rfl <;> omega
        have haj_b : 1 ≤ aj ∧ aj ≤ 12 := by rcases haj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hbj_b : 1 ≤ bj ∧ bj ≤ 12 := by rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hzk_b : 1 ≤ zk ∧ zk ≤ 12 := by rcases hzk with rfl | rfl | rfl <;> omega
        have hypi_b : 1 ≤ ypi ∧ ypi ≤ 12 := ⟨hypi.1, by omega⟩
        have he1 : 1 ≤ ∑ u ∈ C3 M x (grpY zj), (M.neighborFinset u ∩ C3 M x (grpY yi)).card := by
          rw [← hgrp_eq zj hzj_b.1 hzj_b.2, ← hgrp_eq yi hyi_b.1 hyi_b.2]; exact h1.1
        have he2 : 1 ≤ ∑ u ∈ C3 M x (grpY aj), (M.neighborFinset u ∩ C3 M x (grpY yi)).card := by
          rw [← hgrp_eq aj haj_b.1 haj_b.2, ← hgrp_eq yi hyi_b.1 hyi_b.2]; exact h1.2
        have he3 : 1 ≤ ∑ u ∈ C3 M x (grpY bj), (M.neighborFinset u ∩ C3 M x (grpY ypi)).card := by
          rw [← hgrp_eq bj hbj_b.1 hbj_b.2, ← hgrp_eq ypi hypi_b.1 hypi_b.2]
          exact Nat.pos_of_ne_zero h2
        have he4 : 1 ≤ ∑ u ∈ C3 M x (grpY bj), (M.neighborFinset u ∩ C3 M x (grpY zk)).card := by
          rw [← hgrp_eq bj hbj_b.1 hbj_b.2, ← hgrp_eq zk hzk_b.1 hzk_b.2]
          exact Nat.pos_of_ne_zero h3
        obtain ⟨u1, hu1, v1, hv1, hu1v1⟩ := (edge_count_pos_iff _ _).mp he1
        obtain ⟨u2, hu2, v2, hv2, hu2v2⟩ := (edge_count_pos_iff _ _).mp he2
        obtain ⟨u3, hu3, v3, hv3, hu3v3⟩ := (edge_count_pos_iff _ _).mp he3
        obtain ⟨u4, hu4, v4, hv4, hu4v4⟩ := (edge_count_pos_iff _ _).mp he4
        have hbi := hbr_bounds yi hyi_b.1 hyi_b.2
        have hbj_br := hbr_bounds zj hzj_b.1 hzj_b.2
        have hbk := hbr_bounds zk hzk_b.1 hzk_b.2
        have hzj_ne_aj : zj ≠ aj := by
          rcases hzj with rfl | rfl | rfl <;> rcases haj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hzj_ne_bj : zj ≠ bj := by
          rcases hzj with rfl | rfl | rfl <;> rcases hbj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        -- Step 1: v1 = v2 by ¬C8 (L3_single_target_or_single_source)
        have hv12 : v1 = v2 := by
          by_contra hne
          have hB_aj : grpY aj ∈ B2 M x (brV (grpBranch zj)) := hsibja ▸ hB2_mem aj haj_b.1 haj_b.2
          exact L3_single_target_or_single_source tri no4 no8
            (hL1_mem _ hbi.1 hbi.2) (hL1_mem _ hbj_br.1 hbj_br.2)
            (hB2_mem yi hyi_b.1 hyi_b.2) (hB2_mem zj hzj_b.1 hzj_b.2) hB_aj
            (frame_grpY_inj reg no4 F zj aj hzj_b.1 hzj_b.2 haj_b.1 haj_b.2 hzj_ne_aj)
            (mem_filter.mp hv1).1 (mem_filter.mp hv2).1 hne
            (mem_filter.mp hu1).1 (mem_filter.mp hu2).1
            (mem_filter.mp hv1).2.1 (mem_filter.mp hv2).2.1
            (mem_filter.mp hu1).2.1 (mem_filter.mp hu2).2.1
            hu1v1.symm hu2v2.symm
        subst hv12
        -- Step 2: u3 ≠ u4 by ¬C8 (L3_single_target_branch)
        have hu34 : u3 ≠ u4 := by
          intro heq; subst heq
          have hB_ypi : grpY ypi ∈ B2 M x (brV (grpBranch yi)) := hsibi ▸ hB2_mem ypi hypi_b.1 hypi_b.2
          have hne_v34 : v3 ≠ v4 := fun h => by
            have hL2_ypi : grpY ypi ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbi.1 hbi.2, hB_ypi⟩
            have hL2_zk : grpY zk ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbk.1 hbk.2, hB2_mem zk hzk_b.1 hzk_b.2⟩
            have hy_eq := C3_unique_parent hL2_ypi hL2_zk hv3 (h ▸ hv4)
            have hneq_idx : ypi ≠ zk := fun hc => by subst hc; exact hik hsibi.symm
            exact frame_grpY_inj reg no4 F ypi zk hypi_b.1 hypi_b.2 hzk_b.1 hzk_b.2 hneq_idx hy_eq
          exact hbr_inj _ _ hbi.1 hbi.2 hbk.1 hbk.2 hik
            (L3_single_target_branch tri no4 no8
              (mem_filter.mp hu3).1 (mem_filter.mp hv3).1 (mem_filter.mp hv4).1 hne_v34
              (hL1_mem _ hbi.1 hbi.2) (hL1_mem _ hbk.1 hbk.2)
              hB_ypi (hB2_mem zk hzk_b.1 hzk_b.2)
              hu3v3 hu4v4 (mem_filter.mp hv3).2.1 (mem_filter.mp hv4).2.1)
        -- Step 3: 16-cycle x - pi - ypi - v3 - u3 - bj - u4 - v4 - zk - w - zj - u1 - v1 - u2 - aj - pj - x
        let v : Fin 16 → V :=
          ![x, brV (grpBranch yi), grpY ypi, v3, u3, grpY bj, u4, v4,
            grpY zk, w, grpY zj, u1, v1, u2, grpY aj, brV (grpBranch zj)]
        let tag : Fin 16 → ℕ := ![0, 1, 2, 4, 4, 2, 4, 4, 2, 3, 2, 4, 4, 4, 2, 1]
        let gid : Fin 16 → ℕ :=
          ![0, grpBranch yi, ypi, ypi, bj, bj, bj, zk, zk, 0, zj, zj, yi, aj, aj, grpBranch zj]
        have h_same_tag_pairs := same_tag_pairs_B1
        have hinj : Function.Injective v := by
          refine fin16_inj_by_spec reg no3 no4 hw hdw F v tag gid ?_ ?_ ?_
          · intro i; fin_cases i <;>
              simp [v, tag, gid, brV, grpY, hbi.1, hbi.2, hbj_br.1, hbj_br.2,
                    hypi_b.1, hypi_b.2, hbj_b.1, hbj_b.2, hzk_b.1, hzk_b.2,
                    hzj_b.1, hzj_b.2, hyi_b.1, hyi_b.2, haj_b.1, haj_b.2,
                    hv3, hu3, hu4, hv4, hu1, hv1, hu2]
          · intro i; fin_cases i <;> decide
          · intro i j hij' hteq hgeq
            have hne_ypi_bj : ypi ≠ bj := fun h => by subst h; exact hij (hsibi.symm.trans hsibjb)
            have hne_ypi_zk : ypi ≠ zk := fun h => by subst h; exact hik hsibi.symm
            have hne_ypi_zj : ypi ≠ zj := fun h => by subst h; exact hij hsibi.symm
            have hne_ypi_aj : ypi ≠ aj := fun h => by subst h; exact hij (hsibi.symm.trans hsibja)
            have hne_bj_zk : bj ≠ zk := fun h => by subst h; exact hjk hsibjb.symm
            have hne_bj_yi : bj ≠ yi := fun h => by subst h; exact hij hsibjb
            have hne_zk_zj : zk ≠ zj := fun h => by subst h; exact hjk rfl
            have hne_zk_yi : zk ≠ yi := fun h => by subst h; exact hik rfl
            have hne_zk_aj : zk ≠ aj := fun h => by subst h; exact hjk hsibja.symm
            have hne_zj_yi : zj ≠ yi := fun h => by subst h; exact hij rfl
            have hne_yi_aj : yi ≠ aj := fun h => by subst h; exact hij hsibja
            rcases h_same_tag_pairs i j hij' hteq with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            all_goals dsimp [v, gid] at hgeq ⊢
            all_goals first
              | exact hu34
              | exact absurd hgeq hij | exact absurd hgeq hnei | exact absurd hgeq hnej.symm
              | exact absurd hgeq hzj_ne_aj | exact absurd hgeq hzj_ne_bj.symm
              | exact absurd hgeq hne_ypi_bj | exact absurd hgeq hne_ypi_zk
              | exact absurd hgeq hne_ypi_zj | exact absurd hgeq hne_ypi_aj
              | exact absurd hgeq hne_bj_zk | exact absurd hgeq hne_bj_yi
              | exact absurd hgeq hne_zk_zj | exact absurd hgeq hne_zk_yi | exact absurd hgeq hne_zk_aj
              | exact absurd hgeq hne_zj_yi | exact absurd hgeq hne_yi_aj
        have hadj : ∀ i : Fin 16, M.Adj (v i) (v (i + 1)) := by
          have h_pi_ypi : M.Adj (brV (grpBranch yi)) (grpY ypi) :=
            (M.mem_neighborFinset _ _).mp (mem_erase.mp (hsibi ▸ hB2_mem ypi hypi_b.1 hypi_b.2)).2
          have h_pj_aj : M.Adj (brV (grpBranch zj)) (grpY aj) :=
            (M.mem_neighborFinset _ _).mp (mem_erase.mp (hsibja ▸ hB2_mem aj haj_b.1 haj_b.2)).2
          intro i; fin_cases i <;> dsimp [v]
          · exact mem_L1.mp (hL1_mem _ hbi.1 hbi.2)
          · exact h_pi_ypi
          · exact (mem_filter.mp hv3).2.1
          · exact hu3v3.symm
          · exact (mem_filter.mp hu3).2.1.symm
          · exact (mem_filter.mp hu4).2.1
          · exact hu4v4
          · exact (mem_filter.mp hv4).2.1.symm
          · exact (hwz zk hzk).symm
          · exact hwz zj hzj
          · exact (mem_filter.mp hu1).2.1
          · exact hu1v1
          · exact hu2v2.symm
          · exact (mem_filter.mp hu2).2.1.symm
          · exact h_pj_aj.symm
          · exact (mem_L1.mp (hL1_mem _ hbj_br.1 hbj_br.2)).symm
        exact c16_of_16 no16 v hinj hadj
  · rw [if_neg h1]; split_ifs <;> omega

/-- B6 (L6 B2): bridge b(z_k, ab_k, y_i) + x(z_j, ab_k) + x(z_k, ab_j) ≤ 2 for distinct theta branches i, j, k. -/
theorem se0_L6_B2
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (yi zj yj zk ak : ℕ)
    (hyi : yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9)
    (hzj : zj = 1 ∨ zj = 4 ∨ zj = 7)
    (hyj : yj = 2 ∨ yj = 3 ∨ yj = 5 ∨ yj = 6 ∨ yj = 8 ∨ yj = 9)
    (hsibj : grpBranch yj = grpBranch zj)
    (hzk : zk = 1 ∨ zk = 4 ∨ zk = 7)
    (hak : ak = 2 ∨ ak = 3 ∨ ak = 5 ∨ ak = 6 ∨ ak = 8 ∨ ak = 9)
    (hsibk : grpBranch ak = grpBranch zk)
    (hij : grpBranch yi ≠ grpBranch zj) (hik : grpBranch yi ≠ grpBranch zk) (hjk : grpBranch zj ≠ grpBranch zk) :
    bcnt M x w F zk ak yi + xcnt M x w F zj ak + xcnt M x w F zk yj ≤ 2 := by
  dsimp only [bcnt, xcnt]
  by_cases h1 : 1 ≤ ecnt M x w F zk yi ∧ 1 ≤ ecnt M x w F ak yi
  · rw [if_pos h1]
    by_cases h2 : ecnt M x w F zj ak = 0
    · rw [if_pos h2]; split_ifs <;> omega
    · rw [if_neg h2]
      by_cases h3 : ecnt M x w F zk yj = 0
      · rw [if_pos h3]
      · exfalso
        have tri := no3_to_tri no3
        obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
        obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
        have ⟨hp12, hp13, hp14, hp23, hp24, hp34⟩ := distinct_four (card_L1 reg x) F.hL1
        let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
        let grpY : ℕ → V := fun g => match g with
          | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
          | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
          | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
          | 10 => F.c1 | 11 => F.c2 | _ => F.c3
        have hgrp_eq : ∀ g, 1 ≤ g → g ≤ 12 → grpSet M x w F g = C3 M x (grpY g) := by
          intro g hg1 hg2; interval_cases g <;> rfl
        have hL1_mem : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by
          intro b hb1 hb2; interval_cases b <;> assumption
        have hB2_mem : ∀ g, 1 ≤ g → g ≤ 12 → grpY g ∈ B2 M x (brV (grpBranch g)) := by
          intro g hg1 hg2; interval_cases g <;> simpa [grpY, brV, grpBranch]
        have hbr_inj : ∀ b1 b2, 1 ≤ b1 → b1 ≤ 4 → 1 ≤ b2 → b2 ≤ 4 → b1 ≠ b2 → brV b1 ≠ brV b2 := by
          intro b1 b2 ha ha' hb hb' hne'
          interval_cases b1 <;> interval_cases b2 <;>
            first | exact absurd rfl hne' | exact hp12 | exact hp12.symm | exact hp13 | exact hp13.symm
                  | exact hp14 | exact hp14.symm | exact hp23 | exact hp23.symm
                  | exact hp24 | exact hp24.symm | exact hp34 | exact hp34.symm
        have hbr_bounds : ∀ g, 1 ≤ g → g ≤ 12 → 1 ≤ grpBranch g ∧ grpBranch g ≤ 4 := by
          intro g hg1 hg2; interval_cases g <;> decide
        have hwz : ∀ z, (z = 1 ∨ z = 4 ∨ z = 7) → M.Adj w (grpY z) := by
          rintro z (rfl | rfl | rfl)
          · exact F.hwz1
          · exact F.hwz2
          · exact F.hwz3
        have hyi_b : 1 ≤ yi ∧ yi ≤ 12 := by rcases hyi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hzj_b : 1 ≤ zj ∧ zj ≤ 12 := by rcases hzj with rfl | rfl | rfl <;> omega
        have hyj_b : 1 ≤ yj ∧ yj ≤ 12 := by rcases hyj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hzk_b : 1 ≤ zk ∧ zk ≤ 12 := by rcases hzk with rfl | rfl | rfl <;> omega
        have hak_b : 1 ≤ ak ∧ ak ≤ 12 := by rcases hak with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        let zi : ℕ := if grpBranch yi = 1 then 1 else if grpBranch yi = 2 then 4 else 7
        have hzi : zi = 1 ∨ zi = 4 ∨ zi = 7 := by dsimp only [zi]; split_ifs <;> simp
        have hzi_b : 1 ≤ zi ∧ zi ≤ 12 := by rcases hzi with h | h | h <;> omega
        have hzi_br : grpBranch zi = grpBranch yi := by
          rcases hyi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have he1 : 1 ≤ ∑ u ∈ C3 M x (grpY zk), (M.neighborFinset u ∩ C3 M x (grpY yi)).card := by
          rw [← hgrp_eq zk hzk_b.1 hzk_b.2, ← hgrp_eq yi hyi_b.1 hyi_b.2]; exact h1.1
        have he2 : 1 ≤ ∑ u ∈ C3 M x (grpY ak), (M.neighborFinset u ∩ C3 M x (grpY yi)).card := by
          rw [← hgrp_eq ak hak_b.1 hak_b.2, ← hgrp_eq yi hyi_b.1 hyi_b.2]; exact h1.2
        have he3 : 1 ≤ ∑ u ∈ C3 M x (grpY zj), (M.neighborFinset u ∩ C3 M x (grpY ak)).card := by
          rw [← hgrp_eq zj hzj_b.1 hzj_b.2, ← hgrp_eq ak hak_b.1 hak_b.2]
          exact Nat.pos_of_ne_zero h2
        have he4 : 1 ≤ ∑ u ∈ C3 M x (grpY zk), (M.neighborFinset u ∩ C3 M x (grpY yj)).card := by
          rw [← hgrp_eq zk hzk_b.1 hzk_b.2, ← hgrp_eq yj hyj_b.1 hyj_b.2]
          exact Nat.pos_of_ne_zero h3
        obtain ⟨u1, hu1, v1, hv1, hu1v1⟩ := (edge_count_pos_iff _ _).mp he1
        obtain ⟨u2, hu2, v2, hv2, hu2v2⟩ := (edge_count_pos_iff _ _).mp he2
        obtain ⟨u3, hu3, v3, hv3, hu3v3⟩ := (edge_count_pos_iff _ _).mp he3
        obtain ⟨u4, hu4, v4, hv4, hu4v4⟩ := (edge_count_pos_iff _ _).mp he4
        have hbi := hbr_bounds yi hyi_b.1 hyi_b.2
        have hbj_br := hbr_bounds zj hzj_b.1 hzj_b.2
        have hbk := hbr_bounds zk hzk_b.1 hzk_b.2
        have hzk_ne_ak : zk ≠ ak := by
          rcases hzk with rfl | rfl | rfl <;> rcases hak with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hzj_ne_yj : zj ≠ yj := by
          rcases hzj with rfl | rfl | rfl <;> rcases hyj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        -- Step 1: v1 = v2 by ¬C8 (L3_single_target_or_single_source)
        have hv12 : v1 = v2 := by
          by_contra hne
          have hB_ak : grpY ak ∈ B2 M x (brV (grpBranch zk)) := hsibk ▸ hB2_mem ak hak_b.1 hak_b.2
          exact L3_single_target_or_single_source tri no4 no8
            (hL1_mem _ hbi.1 hbi.2) (hL1_mem _ hbk.1 hbk.2)
            (hB2_mem yi hyi_b.1 hyi_b.2) (hB2_mem zk hzk_b.1 hzk_b.2) hB_ak
            (frame_grpY_inj reg no4 F zk ak hzk_b.1 hzk_b.2 hak_b.1 hak_b.2 hzk_ne_ak)
            (mem_filter.mp hv1).1 (mem_filter.mp hv2).1 hne
            (mem_filter.mp hu1).1 (mem_filter.mp hu2).1
            (mem_filter.mp hv1).2.1 (mem_filter.mp hv2).2.1
            (mem_filter.mp hu1).2.1 (mem_filter.mp hu2).2.1
            hu1v1.symm hu2v2.symm
        subst hv12
        -- Step 2: u1 ≠ u4 by ¬C8 (L3_single_target_branch)
        have hu14 : u1 ≠ u4 := by
          intro heq; subst heq
          have hB_yj : grpY yj ∈ B2 M x (brV (grpBranch zj)) := hsibj ▸ hB2_mem yj hyj_b.1 hyj_b.2
          have hne_v14 : v1 ≠ v4 := fun h => by
            have hL2_yi : grpY yi ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbi.1 hbi.2, hB2_mem yi hyi_b.1 hyi_b.2⟩
            have hL2_yj : grpY yj ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbj_br.1 hbj_br.2, hB_yj⟩
            have hy_eq := C3_unique_parent hL2_yi hL2_yj hv1 (h ▸ hv4)
            have hneq_idx : yi ≠ yj := fun hc => by subst hc; exact hij hsibj
            exact frame_grpY_inj reg no4 F yi yj hyi_b.1 hyi_b.2 hyj_b.1 hyj_b.2 hneq_idx hy_eq
          exact hbr_inj _ _ hbi.1 hbi.2 hbj_br.1 hbj_br.2 hij
            (L3_single_target_branch tri no4 no8
              (mem_filter.mp hu1).1 (mem_filter.mp hv1).1 (mem_filter.mp hv4).1 hne_v14
              (hL1_mem _ hbi.1 hbi.2) (hL1_mem _ hbj_br.1 hbj_br.2)
              (hB2_mem yi hyi_b.1 hyi_b.2) hB_yj
              hu1v1 hu4v4 (mem_filter.mp hv1).2.1 (mem_filter.mp hv4).2.1)
        -- Step 3: v3 ≠ u2 by ¬C8 (L3_single_target_branch)
        have hv3u2 : v3 ≠ u2 := by
          intro heq; subst heq
          have hne_v1u3 : v1 ≠ u3 := fun h => by
            have hL2_yi : grpY yi ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbi.1 hbi.2, hB2_mem yi hyi_b.1 hyi_b.2⟩
            have hL2_zj : grpY zj ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbj_br.1 hbj_br.2, hB2_mem zj hzj_b.1 hzj_b.2⟩
            have hy_eq := C3_unique_parent hL2_yi hL2_zj hv1 (h ▸ hu3)
            have hneq_idx : yi ≠ zj := fun hc => by subst hc; exact hij rfl
            exact frame_grpY_inj reg no4 F yi zj hyi_b.1 hyi_b.2 hzj_b.1 hzj_b.2 hneq_idx hy_eq
          exact hbr_inj _ _ hbi.1 hbi.2 hbj_br.1 hbj_br.2 hij
            (L3_single_target_branch tri no4 no8
              (mem_filter.mp hu2).1 (mem_filter.mp hv1).1 (mem_filter.mp hu3).1 hne_v1u3
              (hL1_mem _ hbi.1 hbi.2) (hL1_mem _ hbj_br.1 hbj_br.2)
              (hB2_mem yi hyi_b.1 hyi_b.2) (hB2_mem zj hzj_b.1 hzj_b.2)
              hu2v2 hu3v3.symm (mem_filter.mp hv1).2.1 (mem_filter.mp hu3).2.1)
        -- Step 4: 16-cycle x - pi - zi - w - zj - u3 - v3 - ak - u2 - v1 - u1 - zk - u4 - v4 - yj - pj - x
        let v : Fin 16 → V :=
          ![x, brV (grpBranch yi), grpY zi, w, grpY zj, u3, v3, grpY ak,
            u2, v1, u1, grpY zk, u4, v4, grpY yj, brV (grpBranch zj)]
        let tag : Fin 16 → ℕ := ![0, 1, 2, 3, 2, 4, 4, 2, 4, 4, 4, 2, 4, 4, 2, 1]
        let gid : Fin 16 → ℕ :=
          ![0, grpBranch yi, zi, 0, zj, zj, ak, ak, ak, yi, zk, zk, zk, yj, yj, grpBranch zj]
        have h_same_tag_pairs := same_tag_pairs_B2
        have hinj : Function.Injective v := by
          refine fin16_inj_by_spec reg no3 no4 hw hdw F v tag gid ?_ ?_ ?_
          · intro i; fin_cases i <;>
              simp [v, tag, gid, brV, grpY, hbi.1, hbi.2, hbj_br.1, hbj_br.2,
                    hzi_b.1, hzi_b.2, hzj_b.1, hzj_b.2, hak_b.1, hak_b.2,
                    hyi_b.1, hyi_b.2, hzk_b.1, hzk_b.2, hyj_b.1, hyj_b.2,
                    hu3, hv3, hu2, hv1, hu1, hu4, hv4]
          · intro i; fin_cases i <;> decide
          · intro i j hij' hteq hgeq
            have hne_zi_zj : zi ≠ zj := fun h => by rw [h] at hzi_br; exact hij hzi_br.symm
            have hne_zi_ak : zi ≠ ak := fun h => by rw [h] at hzi_br; exact hik (hzi_br.symm.trans hsibk)
            have hne_zi_zk : zi ≠ zk := fun h => by rw [h] at hzi_br; exact hik hzi_br.symm
            have hne_zi_yj : zi ≠ yj := fun h => by rw [h] at hzi_br; exact hij (hzi_br.symm.trans hsibj)
            have hne_zj_ak : zj ≠ ak := fun h => by subst h; exact hjk hsibk
            have hne_zj_yi : zj ≠ yi := fun h => by subst h; exact hij rfl
            have hne_zj_zk : zj ≠ zk := fun h => by subst h; exact hjk rfl
            have hne_ak_yi : ak ≠ yi := fun h => by subst h; exact hik hsibk
            have hne_ak_yj : ak ≠ yj := fun h => by subst h; exact hjk (hsibj.symm.trans hsibk)
            have hne_yi_zk : yi ≠ zk := fun h => by subst h; exact hik rfl
            have hne_yi_yj : yi ≠ yj := fun h => by subst h; exact hij hsibj
            have hne_zk_yj : zk ≠ yj := fun h => by subst h; exact hjk hsibj.symm
            rcases h_same_tag_pairs i j hij' hteq with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            all_goals dsimp [v, gid] at hgeq ⊢
            all_goals first
              | exact hv3u2 | exact hu14
              | exact absurd hgeq hij | exact absurd hgeq hzk_ne_ak.symm | exact absurd hgeq hzj_ne_yj
              | exact absurd hgeq hne_zi_zj | exact absurd hgeq hne_zi_ak
              | exact absurd hgeq hne_zi_zk | exact absurd hgeq hne_zi_yj
              | exact absurd hgeq hne_zj_ak | exact absurd hgeq hne_zj_yi | exact absurd hgeq hne_zj_zk
              | exact absurd hgeq hne_ak_yi | exact absurd hgeq hne_ak_yj
              | exact absurd hgeq hne_yi_zk | exact absurd hgeq hne_yi_yj | exact absurd hgeq hne_zk_yj
        have hadj : ∀ i : Fin 16, M.Adj (v i) (v (i + 1)) := by
          have h_pi_zi : M.Adj (brV (grpBranch yi)) (grpY zi) :=
            (M.mem_neighborFinset _ _).mp (mem_erase.mp (hzi_br ▸ hB2_mem zi hzi_b.1 hzi_b.2)).2
          have h_pj_yj : M.Adj (brV (grpBranch zj)) (grpY yj) :=
            (M.mem_neighborFinset _ _).mp (mem_erase.mp (hsibj ▸ hB2_mem yj hyj_b.1 hyj_b.2)).2
          intro i; fin_cases i <;> dsimp [v]
          · exact mem_L1.mp (hL1_mem _ hbi.1 hbi.2)
          · exact h_pi_zi
          · exact (hwz zi hzi).symm
          · exact hwz zj hzj
          · exact (mem_filter.mp hu3).2.1
          · exact hu3v3
          · exact (mem_filter.mp hv3).2.1.symm
          · exact (mem_filter.mp hu2).2.1
          · exact hu2v2
          · exact hu1v1.symm
          · exact (mem_filter.mp hu1).2.1.symm
          · exact (mem_filter.mp hu4).2.1
          · exact hu4v4
          · exact (mem_filter.mp hv4).2.1.symm
          · exact h_pj_yj.symm
          · exact (mem_L1.mp (hL1_mem _ hbj_br.1 hbj_br.2)).symm
        exact c16_of_16 no16 v hinj hadj
  · rw [if_neg h1]; split_ifs <;> omega

/-- B7 (L6 W): x(z_k, y_i) + x(y_i, y_j) + x(y_j, y_k) + ewcnt ≤ 3 for distinct theta branches i, j, k. -/
theorem se0_L6_W
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (_no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (_hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (yi yj zk yk : ℕ)
    (hyi : yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9)
    (hyj : yj = 2 ∨ yj = 3 ∨ yj = 5 ∨ yj = 6 ∨ yj = 8 ∨ yj = 9)
    (hzk : zk = 1 ∨ zk = 4 ∨ zk = 7)
    (hyk : yk = 2 ∨ yk = 3 ∨ yk = 5 ∨ yk = 6 ∨ yk = 8 ∨ yk = 9)
    (hsibk : grpBranch yk = grpBranch zk)
    (hij : grpBranch yi ≠ grpBranch yj) (hik : grpBranch yi ≠ grpBranch zk) (hjk : grpBranch yj ≠ grpBranch zk) :
    xcnt M x w F zk yi + xcnt M x w F yi yj + xcnt M x w F yj yk + ewcnt M x w F ≤ 3 := by
  have tri := no3_to_tri no3
  obtain ⟨hp1, hp2, hp3, hp4⟩ := frame_L1_mems F
  obtain ⟨⟨hz1, ha1, hb1⟩, ⟨hz2, ha2, hb2⟩, ⟨hz3, ha3, hb3⟩, ⟨hc1, hc2, hc3⟩⟩ := frame_B2_mems F
  have ⟨hp12, hp13, hp14, hp23, hp24, hp34⟩ := distinct_four (card_L1 reg x) F.hL1
  have ⟨hc1c2, hc1c3, hc2c3⟩ := distinct_three (card_B2 reg hp4) F.hB4
  -- First prove ewcnt ≤ 1 from theta333_se0_w_L3_le_1
  have hew_le : ewcnt M x w F ≤ 1 := by
    have hL3_le := theta333_se0_w_L3_le_1 reg hdw
    have hc1L2 : F.c1 ∈ L2 M x := mem_biUnion.mpr ⟨F.p4, hp4, hc1⟩
    have hc2L2 : F.c2 ∈ L2 M x := mem_biUnion.mpr ⟨F.p4, hp4, hc2⟩
    have hc3L2 : F.c3 ∈ L2 M x := mem_biUnion.mpr ⟨F.p4, hp4, hc3⟩
    have hdisj12 : Disjoint (M.neighborFinset w ∩ C3 M x F.c1) (M.neighborFinset w ∩ C3 M x F.c2) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact hc1c2 (C3_unique_parent hc1L2 hc2L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2)
    have hdisj13 : Disjoint (M.neighborFinset w ∩ C3 M x F.c1) (M.neighborFinset w ∩ C3 M x F.c3) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact hc1c3 (C3_unique_parent hc1L2 hc3L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2)
    have hdisj23 : Disjoint (M.neighborFinset w ∩ C3 M x F.c2) (M.neighborFinset w ∩ C3 M x F.c3) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact hc2c3 (C3_unique_parent hc2L2 hc3L2 (mem_inter.mp h1).2 (mem_inter.mp h2).2)
    have hsub : ((M.neighborFinset w ∩ C3 M x F.c1) ∪ (M.neighborFinset w ∩ C3 M x F.c2)) ∪
        (M.neighborFinset w ∩ C3 M x F.c3) ⊆ M.neighborFinset w ∩ L3 M x := by
      intro u hu
      simp only [mem_union, mem_inter] at hu ⊢
      rcases hu with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> exact ⟨h1, (mem_filter.mp h2).1⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12] at hcard
    have hew_eq : ewcnt M x w F = (M.neighborFinset w ∩ C3 M x F.c1).card +
        (M.neighborFinset w ∩ C3 M x F.c2).card + (M.neighborFinset w ∩ C3 M x F.c3).card := by
      simp [ewcnt, ecnt, grpSet]
    omega
  dsimp only [xcnt]
  by_cases h1 : ecnt M x w F zk yi = 0
  · rw [if_pos h1]; split_ifs <;> omega
  · rw [if_neg h1]
    by_cases h2 : ecnt M x w F yi yj = 0
    · rw [if_pos h2]; split_ifs <;> omega
    · rw [if_neg h2]
      by_cases h3 : ecnt M x w F yj yk = 0
      · rw [if_pos h3]; omega
      · by_cases hew0 : ewcnt M x w F = 0
        · rw [if_neg h3]; omega
        · exfalso
          let brV : ℕ → V := fun b => match b with | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4
          let grpY : ℕ → V := fun g => match g with
            | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
            | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
            | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
            | 10 => F.c1 | 11 => F.c2 | _ => F.c3
          have hgrp_eq : ∀ g, 1 ≤ g → g ≤ 12 → grpSet M x w F g = C3 M x (grpY g) := by
            intro g hg1 hg2; interval_cases g <;> rfl
          have hL1_mem : ∀ b, 1 ≤ b → b ≤ 4 → brV b ∈ L1 M x := by
            intro b hb1 hb2; interval_cases b <;> assumption
          have hB2_mem : ∀ g, 1 ≤ g → g ≤ 12 → grpY g ∈ B2 M x (brV (grpBranch g)) := by
            intro g hg1 hg2; interval_cases g <;> simpa [grpY, brV, grpBranch]
          have hbr_inj : ∀ b1 b2, 1 ≤ b1 → b1 ≤ 4 → 1 ≤ b2 → b2 ≤ 4 → b1 ≠ b2 → brV b1 ≠ brV b2 := by
            intro b1 b2 ha ha' hb hb' hne'
            interval_cases b1 <;> interval_cases b2 <;>
              first | exact absurd rfl hne' | exact hp12 | exact hp12.symm | exact hp13 | exact hp13.symm
                    | exact hp14 | exact hp14.symm | exact hp23 | exact hp23.symm
                    | exact hp24 | exact hp24.symm | exact hp34 | exact hp34.symm
          have hbr_bounds : ∀ g, 1 ≤ g → g ≤ 12 → 1 ≤ grpBranch g ∧ grpBranch g ≤ 4 := by
            intro g hg1 hg2; interval_cases g <;> decide
          have hwz : ∀ z, (z = 1 ∨ z = 4 ∨ z = 7) → M.Adj w (grpY z) := by
            rintro z (rfl | rfl | rfl)
            · exact F.hwz1
            · exact F.hwz2
            · exact F.hwz3
          have hyi_b : 1 ≤ yi ∧ yi ≤ 12 := by rcases hyi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hyj_b : 1 ≤ yj ∧ yj ≤ 12 := by rcases hyj with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hzk_b : 1 ≤ zk ∧ zk ≤ 12 := by rcases hzk with rfl | rfl | rfl <;> omega
          have hyk_b : 1 ≤ yk ∧ yk ≤ 12 := by rcases hyk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hbi := hbr_bounds yi hyi_b.1 hyi_b.2
          have hbj := hbr_bounds yj hyj_b.1 hyj_b.2
          have hbk := hbr_bounds zk hzk_b.1 hzk_b.2
          have hbk_lt4 : grpBranch zk ≠ 4 := by rcases hzk with rfl | rfl | rfl <;> decide
          have hbi_lt4 : grpBranch yi ≠ 4 := by rcases hyi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hbj_lt4 : grpBranch yj ≠ 4 := by rcases hyj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have he1 : 1 ≤ ∑ u ∈ C3 M x (grpY zk), (M.neighborFinset u ∩ C3 M x (grpY yi)).card := by
            rw [← hgrp_eq zk hzk_b.1 hzk_b.2, ← hgrp_eq yi hyi_b.1 hyi_b.2]
            exact Nat.pos_of_ne_zero h1
          have he2 : 1 ≤ ∑ u ∈ C3 M x (grpY yi), (M.neighborFinset u ∩ C3 M x (grpY yj)).card := by
            rw [← hgrp_eq yi hyi_b.1 hyi_b.2, ← hgrp_eq yj hyj_b.1 hyj_b.2]
            exact Nat.pos_of_ne_zero h2
          have he3 : 1 ≤ ∑ u ∈ C3 M x (grpY yj), (M.neighborFinset u ∩ C3 M x (grpY yk)).card := by
            rw [← hgrp_eq yj hyj_b.1 hyj_b.2, ← hgrp_eq yk hyk_b.1 hyk_b.2]
            exact Nat.pos_of_ne_zero h3
          obtain ⟨cm, hcm1, hcm2, he4⟩ : ∃ cm, 10 ≤ cm ∧ cm ≤ 12 ∧
              1 ≤ ∑ u ∈ ({w} : Finset V), (M.neighborFinset u ∩ C3 M x (grpY cm)).card := by
            dsimp only [ewcnt] at hew0
            by_cases h10 : 0 < ecnt M x w F 0 10
            · exact ⟨10, by omega, by omega, by rw [← hgrp_eq 10 (by omega) (by omega)]; exact h10⟩
            · by_cases h11 : 0 < ecnt M x w F 0 11
              · exact ⟨11, by omega, by omega, by rw [← hgrp_eq 11 (by omega) (by omega)]; exact h11⟩
              · exact ⟨12, by omega, by omega, by rw [← hgrp_eq 12 (by omega) (by omega)]; change 1 ≤ ecnt M x w F 0 12; omega⟩
          obtain ⟨u1, hu1, v1, hv1, hu1v1⟩ := (edge_count_pos_iff _ _).mp he1
          obtain ⟨u2, hu2, v2, hv2, hu2v2⟩ := (edge_count_pos_iff _ _).mp he2
          obtain ⟨u3, hu3, v3, hv3, hu3v3⟩ := (edge_count_pos_iff _ _).mp he3
          obtain ⟨w', hw', u4, hu4, hwu4⟩ := (edge_count_pos_iff _ _).mp he4
          rw [mem_singleton.mp hw'] at hwu4
          -- Step 1: u2 ≠ v1 by ¬C8 (L3_single_target_branch)
          have hu2v1 : u2 ≠ v1 := by
            intro heq; subst heq
            have hne_u1v2 : u1 ≠ v2 := fun h => by
              have hL2_zk : grpY zk ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbk.1 hbk.2, hB2_mem zk hzk_b.1 hzk_b.2⟩
              have hL2_yj : grpY yj ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbj.1 hbj.2, hB2_mem yj hyj_b.1 hyj_b.2⟩
              have hy_eq := C3_unique_parent hL2_zk hL2_yj hu1 (h ▸ hv2)
              have hneq_idx : zk ≠ yj := fun hc => by subst hc; exact hjk rfl
              exact frame_grpY_inj reg no4 F zk yj hzk_b.1 hzk_b.2 hyj_b.1 hyj_b.2 hneq_idx hy_eq
            exact hbr_inj _ _ hbk.1 hbk.2 hbj.1 hbj.2 hjk.symm
              (L3_single_target_branch tri no4 no8
                (mem_filter.mp hv1).1 (mem_filter.mp hu1).1 (mem_filter.mp hv2).1 hne_u1v2
                (hL1_mem _ hbk.1 hbk.2) (hL1_mem _ hbj.1 hbj.2)
                (hB2_mem zk hzk_b.1 hzk_b.2) (hB2_mem yj hyj_b.1 hyj_b.2)
                hu1v1.symm hu2v2 (mem_filter.mp hu1).2.1 (mem_filter.mp hv2).2.1)
          -- Step 2: u3 ≠ v2 by ¬C8 (L3_single_target_branch)
          have hu3v2 : u3 ≠ v2 := by
            intro heq; subst heq
            have hB_yk : grpY yk ∈ B2 M x (brV (grpBranch zk)) := hsibk ▸ hB2_mem yk hyk_b.1 hyk_b.2
            have hne_u2v3 : u2 ≠ v3 := fun h => by
              have hL2_yi : grpY yi ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbi.1 hbi.2, hB2_mem yi hyi_b.1 hyi_b.2⟩
              have hL2_yk : grpY yk ∈ L2 M x := mem_biUnion.mpr ⟨_, hL1_mem _ hbk.1 hbk.2, hB_yk⟩
              have hy_eq := C3_unique_parent hL2_yi hL2_yk hu2 (h ▸ hv3)
              have hneq_idx : yi ≠ yk := fun hc => by subst hc; exact hik hsibk
              exact frame_grpY_inj reg no4 F yi yk hyi_b.1 hyi_b.2 hyk_b.1 hyk_b.2 hneq_idx hy_eq
            exact hbr_inj _ _ hbi.1 hbi.2 hbk.1 hbk.2 hik
              (L3_single_target_branch tri no4 no8
                (mem_filter.mp hv2).1 (mem_filter.mp hu2).1 (mem_filter.mp hv3).1 hne_u2v3
                (hL1_mem _ hbi.1 hbi.2) (hL1_mem _ hbk.1 hbk.2)
                (hB2_mem yi hyi_b.1 hyi_b.2) hB_yk
                hu2v2.symm hu3v3 (mem_filter.mp hu2).2.1 (mem_filter.mp hv3).2.1)
          -- Step 3: 16-cycle x - pk - yk - v3 - u3 - yj - v2 - u2 - yi - v1 - u1 - zk - w - u4 - cm - p4 - x
          let v : Fin 16 → V :=
            ![x, brV (grpBranch zk), grpY yk, v3, u3, grpY yj, v2, u2,
              grpY yi, v1, u1, grpY zk, w, u4, grpY cm, brV 4]
          let tag : Fin 16 → ℕ := ![0, 1, 2, 4, 4, 2, 4, 4, 2, 4, 4, 2, 3, 4, 2, 1]
          let gid : Fin 16 → ℕ :=
            ![0, grpBranch zk, yk, yk, yj, yj, yj, yi, yi, yi, zk, zk, 0, cm, cm, 4]
          have hcm_br : grpBranch cm = 4 := by interval_cases cm <;> decide
          have h_same_tag_pairs := same_tag_pairs_W
          have hinj : Function.Injective v := by
            refine fin16_inj_by_spec reg no3 no4 hw hdw F v tag gid ?_ ?_ ?_
            · intro i; fin_cases i <;>
                simp [v, tag, gid, brV, grpY, hbk.1, hbk.2,
                      hyk_b.1, hyk_b.2, hyj_b.1, hyj_b.2, hyi_b.1, hyi_b.2, hzk_b.1, hzk_b.2,
                      (by omega : 1 ≤ cm), hcm2, hv3, hu3, hv2, hu2, hv1, hu1, hu4]
            · intro i; fin_cases i <;> decide
            · intro i j hij' hteq hgeq
              have hne_yk_yj : yk ≠ yj := fun h => by subst h; exact hjk hsibk
              have hne_yk_yi : yk ≠ yi := fun h => by subst h; exact hik hsibk
              have hne_yk_zk : yk ≠ zk := by
                rcases hyk with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hzk with rfl | rfl | rfl <;> omega
              have hne_yk_cm : yk ≠ cm := fun h => by subst h; exact hbk_lt4 (hsibk.symm.trans hcm_br)
              have hne_yj_yi : yj ≠ yi := fun h => by subst h; exact hij rfl
              have hne_yj_zk : yj ≠ zk := fun h => by subst h; exact hjk rfl
              have hne_yj_cm : yj ≠ cm := fun h => by subst h; exact hbj_lt4 hcm_br
              have hne_yi_zk : yi ≠ zk := fun h => by subst h; exact hik rfl
              have hne_yi_cm : yi ≠ cm := fun h => by subst h; exact hbi_lt4 hcm_br
              have hne_zk_cm : zk ≠ cm := fun h => by subst h; exact hbk_lt4 hcm_br
              rcases h_same_tag_pairs i j hij' hteq with
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              all_goals dsimp [v, gid] at hgeq ⊢
              all_goals first
                | exact hu3v2 | exact hu2v1
                | exact absurd hgeq hbk_lt4
                | exact absurd hgeq hne_yk_yj | exact absurd hgeq hne_yk_yi
                | exact absurd hgeq hne_yk_zk | exact absurd hgeq hne_yk_cm
                | exact absurd hgeq hne_yj_yi | exact absurd hgeq hne_yj_zk | exact absurd hgeq hne_yj_cm
                | exact absurd hgeq hne_yi_zk | exact absurd hgeq hne_yi_cm | exact absurd hgeq hne_zk_cm
          have hadj : ∀ i : Fin 16, M.Adj (v i) (v (i + 1)) := by
            have h_pk_yk : M.Adj (brV (grpBranch zk)) (grpY yk) :=
              (M.mem_neighborFinset _ _).mp (mem_erase.mp (hsibk ▸ hB2_mem yk hyk_b.1 hyk_b.2)).2
            have h_p4_cm : M.Adj (brV 4) (grpY cm) :=
              (M.mem_neighborFinset _ _).mp (mem_erase.mp (hcm_br ▸ hB2_mem cm (by omega) hcm2)).2
            intro i; fin_cases i <;> dsimp [v]
            · exact mem_L1.mp (hL1_mem _ hbk.1 hbk.2)
            · exact h_pk_yk
            · exact (mem_filter.mp hv3).2.1
            · exact hu3v3.symm
            · exact (mem_filter.mp hu3).2.1.symm
            · exact (mem_filter.mp hv2).2.1
            · exact hu2v2.symm
            · exact (mem_filter.mp hu2).2.1.symm
            · exact (mem_filter.mp hv1).2.1
            · exact hu1v1.symm
            · exact (mem_filter.mp hu1).2.1.symm
            · exact (hwz zk hzk).symm
            · exact hwu4
            · exact (mem_filter.mp hu4).2.1.symm
            · exact h_p4_cm.symm
            · exact (mem_L1.mp (hL1_mem 4 (by omega) (by omega))).symm
          exact c16_of_16 no16 v hinj hadj

end Theta333Se0PieceB_L6


-- --- BEGIN se0_piece_B_lint.lean ---
-- Lint copy by EO of Marcellus's se0_piece_B.lean (sha 0cf39d275af2894dca54efbc0156223d94a3554967755f1f567c419b4904316b).
-- Credit: Marcellus. Only change: the two file-wide set_option linter lines were removed.

-- PROVENANCE by Marcellus
/-!
# Piece B for ODY Θ(3,3,3) se=0 Bridge (¬C16 L5 Families)

Proves the four L5 ¬C16 constraint families for EO's se=0 bridge:
- se0_L5_F3a
- se0_L5_F3bc
- se0_L5_F3d
- se0_L5_F4

Imports theta333_se0_preamble (exact shared definitions, zero renames).
No clean, no clean, no clean; standard clean only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Theta333Se0PieceB
open Theta333Se0Bridge


variable {V : Type} [Fintype V] {M : SimpleGraph V} [DecidableRel M.Adj]

-- ============================================================
-- Helper definitions and basic Se0Frame geometry
-- ============================================================

private def se0Pole {x w : V} (F : Se0Frame M x w) : ℕ → V
  | 1 => F.p1
  | 2 => F.p2
  | 3 => F.p3
  | _ => F.p4

private def se0ZIdx : ℕ → ℕ
  | 1 => 1
  | 2 => 4
  | _ => 7

private def se0Y {x w : V} (F : Se0Frame M x w) : ℕ → V
  | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
  | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
  | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
  | 10 => F.c1 | 11 => F.c2 | 12 => F.c3
  | _ => x

private lemma se0_card_three_ne {a b c : V}
    (h : ({a, b, c} : Finset V).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab; subst hab
    have heq : ({a, a, c} : Finset V) = {a, c} := by ext z; simp
    rw [heq] at h; have : ({a, c} : Finset V).card ≤ 2 := Finset.card_le_two; omega
  · intro hac; subst hac
    have heq : ({a, b, a} : Finset V) = {a, b} := by ext z; simp [or_comm]
    rw [heq] at h; have : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two; omega
  · intro hbc; subst hbc
    have heq : ({a, b, b} : Finset V) = {a, b} := by ext z; simp
    rw [heq] at h; have : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two; omega

private lemma se0_card_four_ne {a b c d : V}
    (h : ({a, b, c, d} : Finset V).card = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hle3 : ∀ p q r : V, ({p, q, r} : Finset V).card ≤ 3 := fun p q r => by
    calc ({p, q, r} : Finset V).card ≤ ({q, r} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      _ = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h'; subst h'
    have heq : ({a, a, c, d} : Finset V) = {a, c, d} := by ext z; simp
    rw [heq] at h; have := hle3 a c d; omega
  · intro h'; subst h'
    have heq : ({a, b, a, d} : Finset V) = {a, b, d} := by ext z; simp [or_comm, or_left_comm]
    rw [heq] at h; have := hle3 a b d; omega
  · intro h'; subst h'
    have heq : ({a, b, c, a} : Finset V) = {a, b, c} := by ext z; simp [or_comm, or_left_comm]
    rw [heq] at h; have := hle3 a b c; omega
  · intro h'; subst h'
    have heq : ({a, b, b, d} : Finset V) = {a, b, d} := by ext z; simp
    rw [heq] at h; have := hle3 a b d; omega
  · intro h'; subst h'
    have heq : ({a, b, c, b} : Finset V) = {a, b, c} := by ext z; simp [or_comm]
    rw [heq] at h; have := hle3 a b c; omega
  · intro h'; subst h'
    have heq : ({a, b, c, c} : Finset V) = {a, b, c} := by ext z; simp
    rw [heq] at h; have := hle3 a b c; omega

private lemma se0_L1_card (reg : M.IsRegularOfDegree 4) (x : V) :
    (L1 M x).card = 4 := by
  unfold L1; rw [M.card_neighborFinset_eq_degree, reg x]

private lemma se0_B2_card (reg : M.IsRegularOfDegree 4) {x p : V} (hp : p ∈ L1 M x) :
    (B2 M x p).card = 3 := by
  unfold B2
  have hxp : x ∈ M.neighborFinset p := (M.mem_neighborFinset p x).mpr ((M.mem_neighborFinset x p).mp hp).symm
  rw [Finset.card_erase_of_mem hxp, M.card_neighborFinset_eq_degree, reg p]

private lemma se0_B2_disjoint (no4 : ¬ cycleGraph 4 ⊑ M) {x p q : V}
    (hp : p ∈ L1 M x) (hq : q ∈ L1 M x) (hpq : p ≠ q) :
    Disjoint (B2 M x p) (B2 M x q) := by
  rw [Finset.disjoint_left]
  intro y hyp hyq
  have hxp : M.Adj x p := (M.mem_neighborFinset x p).mp hp
  have hxq : M.Adj x q := (M.mem_neighborFinset x q).mp hq
  have hpy : M.Adj p y := (M.mem_neighborFinset p y).mp (mem_erase.mp hyp).2
  have hqy : M.Adj q y := (M.mem_neighborFinset q y).mp (mem_erase.mp hyq).2
  have hxy : x ≠ y := (mem_erase.mp hyp).1.symm
  exact no4 (shortSquare hxp hpy hqy.symm hxq.symm hxy hpq)

private lemma se0_pole_mem_L1 {x w : V} (F : Se0Frame M x w) (b : ℕ)
    (hb1 : 1 ≤ b) (hb4 : b ≤ 4) : se0Pole F b ∈ L1 M x := by
  rw [F.hL1]
  interval_cases b <;> simp [se0Pole]

private lemma se0_pole_adj_x {x w : V} (F : Se0Frame M x w) (b : ℕ)
    (hb1 : 1 ≤ b) (hb4 : b ≤ 4) : M.Adj x (se0Pole F b) :=
  (M.mem_neighborFinset x _).mp (se0_pole_mem_L1 F b hb1 hb4)

private lemma se0_pole_inj (reg : M.IsRegularOfDegree 4) {x w : V} (F : Se0Frame M x w)
    {b1 b2 : ℕ} (h1 : 1 ≤ b1 ∧ b1 ≤ 4) (h2 : 1 ≤ b2 ∧ b2 ≤ 4) (hne : b1 ≠ b2) :
    se0Pole F b1 ≠ se0Pole F b2 := by
  have hc : ({F.p1, F.p2, F.p3, F.p4} : Finset V).card = 4 := by
    rw [← F.hL1]; exact se0_L1_card reg x
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := se0_card_four_ne hc
  rcases h1 with ⟨h1a, h1b⟩; rcases h2 with ⟨h2a, h2b⟩
  interval_cases b1 <;> interval_cases b2 <;> simp [se0Pole] at hne ⊢ <;>
    first | exact h12 | exact h12.symm | exact h13 | exact h13.symm | exact h14 | exact h14.symm
          | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h34 | exact h34.symm

private lemma se0_Y_mem_B2 {x w : V} (F : Se0Frame M x w) (g : ℕ)
    (hg1 : 1 ≤ g) (hg12 : g ≤ 12) : se0Y F g ∈ B2 M x (se0Pole F (grpBranch g)) := by
  interval_cases g <;> simp [se0Y, grpBranch, se0Pole, F.hB1, F.hB2, F.hB3, F.hB4]

private lemma se0_Y_adj_pole {x w : V} (F : Se0Frame M x w) (g : ℕ)
    (hg1 : 1 ≤ g) (hg12 : g ≤ 12) : M.Adj (se0Pole F (grpBranch g)) (se0Y F g) :=
  (M.mem_neighborFinset _ _).mp (mem_erase.mp (se0_Y_mem_B2 F g hg1 hg12)).2

private lemma se0_Y_mem_L2 {x w : V} (F : Se0Frame M x w) (g : ℕ)
    (hg1 : 1 ≤ g) (hg12 : g ≤ 12) : se0Y F g ∈ L2 M x := by
  refine mem_biUnion.mpr ⟨se0Pole F (grpBranch g), ?_, se0_Y_mem_B2 F g hg1 hg12⟩
  apply se0_pole_mem_L1 F (grpBranch g) <;> (interval_cases g <;> simp [grpBranch])

private lemma se0_Y_inj (reg : M.IsRegularOfDegree 4) (no4 : ¬ cycleGraph 4 ⊑ M)
    {x w : V} (F : Se0Frame M x w) {g1 g2 : ℕ}
    (h1 : 1 ≤ g1 ∧ g1 ≤ 12) (h2 : 1 ≤ g2 ∧ g2 ≤ 12) (hne : g1 ≠ g2) :
    se0Y F g1 ≠ se0Y F g2 := by
  by_cases hbr : grpBranch g1 = grpBranch g2
  · have hb1 : (B2 M x F.p1).card = 3 := se0_B2_card reg (se0_pole_mem_L1 F 1 (by omega) (by omega))
    have hb2 : (B2 M x F.p2).card = 3 := se0_B2_card reg (se0_pole_mem_L1 F 2 (by omega) (by omega))
    have hb3 : (B2 M x F.p3).card = 3 := se0_B2_card reg (se0_pole_mem_L1 F 3 (by omega) (by omega))
    have hb4 : (B2 M x F.p4).card = 3 := se0_B2_card reg (se0_pole_mem_L1 F 4 (by omega) (by omega))
    rw [F.hB1] at hb1; rw [F.hB2] at hb2; rw [F.hB3] at hb3; rw [F.hB4] at hb4
    obtain ⟨h1a, h1b, h1c⟩ := se0_card_three_ne hb1
    obtain ⟨h2a, h2b, h2c⟩ := se0_card_three_ne hb2
    obtain ⟨h3a, h3b, h3c⟩ := se0_card_three_ne hb3
    obtain ⟨h4a, h4b, h4c⟩ := se0_card_three_ne hb4
    rcases h1 with ⟨ha1, hb1'⟩; rcases h2 with ⟨ha2, hb2'⟩
    interval_cases g1 <;> interval_cases g2 <;> simp [grpBranch, se0Y] at hbr hne ⊢ <;>
      first | exact h1a | exact h1a.symm | exact h1b | exact h1b.symm | exact h1c | exact h1c.symm
            | exact h2a | exact h2a.symm | exact h2b | exact h2b.symm | exact h2c | exact h2c.symm
            | exact h3a | exact h3a.symm | exact h3b | exact h3b.symm | exact h3c | exact h3c.symm
            | exact h4a | exact h4a.symm | exact h4b | exact h4b.symm | exact h4c | exact h4c.symm
  · have hb1 : 1 ≤ grpBranch g1 ∧ grpBranch g1 ≤ 4 := by
      rcases h1 with ⟨ha1, hb1'⟩; interval_cases g1 <;> simp [grpBranch]
    have hb2 : 1 ≤ grpBranch g2 ∧ grpBranch g2 ≤ 4 := by
      rcases h2 with ⟨ha2, hb2'⟩; interval_cases g2 <;> simp [grpBranch]
    have hpne : se0Pole F (grpBranch g1) ≠ se0Pole F (grpBranch g2) :=
      se0_pole_inj reg F hb1 hb2 hbr
    have hdisj := se0_B2_disjoint no4 (se0_pole_mem_L1 F (grpBranch g1) hb1.1 hb1.2)
      (se0_pole_mem_L1 F (grpBranch g2) hb2.1 hb2.2) hpne
    intro heq
    have hm1 := se0_Y_mem_B2 F g1 h1.1 h1.2
    have hm2 := se0_Y_mem_B2 F g2 h2.1 h2.2
    rw [heq] at hm1
    exact Finset.disjoint_left.mp hdisj hm1 hm2

private lemma se0_grpSet_eq {x w : V} (F : Se0Frame M x w) (g : ℕ)
    (hg1 : 1 ≤ g) (hg12 : g ≤ 12) : grpSet M x w F g = C3 M x (se0Y F g) := by
  interval_cases g <;> rfl

private lemma se0_Z_adj_w {x w : V} (F : Se0Frame M x w) (b : ℕ)
    (hb1 : 1 ≤ b) (hb3 : b ≤ 3) : M.Adj w (se0Y F (se0ZIdx b)) := by
  interval_cases b
  · exact F.hwz1
  · exact F.hwz2
  · exact F.hwz3

private lemma se0_grpBranch_ZIdx {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    grpBranch (se0ZIdx b) = b := by
  interval_cases b <;> rfl

private lemma se0_ZIdx_bounds {b : ℕ} (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    1 ≤ se0ZIdx b ∧ se0ZIdx b ≤ 9 := by
  interval_cases b <;> simp [se0ZIdx]

private lemma se0_L1_ne_x {x p : V} (hp : p ∈ L1 M x) : p ≠ x :=
  ((M.mem_neighborFinset x p).mp hp).ne'

private lemma se0_L2_ne_x {x y : V} (hy : y ∈ L2 M x) : y ≠ x := by
  obtain ⟨p, _, hpy⟩ := mem_biUnion.mp hy
  exact (mem_erase.mp hpy).1

private lemma se0_L2_not_L1 (no3 : ¬ cycleGraph 3 ⊑ M) {x y : V} (hy : y ∈ L2 M x) :
    y ∉ L1 M x := by
  intro hy1
  obtain ⟨p, hp, hpy⟩ := mem_biUnion.mp hy
  exact no3_to_tri no3 x p y ((M.mem_neighborFinset x p).mp hp)
    ((M.mem_neighborFinset p y).mp (mem_erase.mp hpy).2)
    ((M.mem_neighborFinset x y).mp hy1).symm

private lemma se0_L3_ne_x (no3 : ¬ cycleGraph 3 ⊑ M) {x u : V} (hu : u ∈ L3 M x) :
    u ≠ x := by
  intro hux; subst hux
  obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp (mem_sdiff.mp hu).1
  have hy1 : y ∈ L1 M u := (M.mem_neighborFinset u y).mpr ((M.mem_neighborFinset y u).mp hxy).symm
  exact se0_L2_not_L1 no3 hy hy1

private lemma se0_L3_not_L1 {x u : V} (hu : u ∈ L3 M x) : u ∉ L1 M x :=
  fun h => (mem_sdiff.mp hu).2 (mem_union.mpr (Or.inl h))

private lemma se0_L3_not_L2 {x u : V} (hu : u ∈ L3 M x) : u ∉ L2 M x :=
  fun h => (mem_sdiff.mp hu).2 (mem_union.mpr (Or.inr h))

private lemma se0_C3_ne_w {x w y u : V} (hdw : d2 M x w = 3) (hu : u ∈ C3 M x y) :
    u ≠ w := by
  intro h; subst h
  have hd1 : d2 M x u = 1 := (mem_filter.mp hu).2.2
  omega

private lemma se0_C3_unique_parent {x y1 y2 u : V}
    (hy1 : y1 ∈ L2 M x) (hy2 : y2 ∈ L2 M x)
    (hu1 : u ∈ C3 M x y1) (hu2 : u ∈ C3 M x y2) : y1 = y2 := by
  have hd1 : (M.neighborFinset u ∩ L2 M x).card = 1 := (mem_filter.mp hu1).2.2
  have hm1 : y1 ∈ M.neighborFinset u ∩ L2 M x :=
    mem_inter.mpr ⟨(M.mem_neighborFinset u y1).mpr (mem_filter.mp hu1).2.1.symm, hy1⟩
  have hm2 : y2 ∈ M.neighborFinset u ∩ L2 M x :=
    mem_inter.mpr ⟨(M.mem_neighborFinset u y2).mpr (mem_filter.mp hu2).2.1.symm, hy2⟩
  exact Finset.card_le_one.mp (le_of_eq hd1) y1 hm1 y2 hm2

-- ============================================================
-- Intrinsic vertex tag for fast Fin 16 injectivity
-- ============================================================

private noncomputable def se0Tag {x w : V} (F : Se0Frame M x w) (u : V) : ℕ :=
  if u = x then 0
  else if u = se0Pole F 1 then 1 else if u = se0Pole F 2 then 2
  else if u = se0Pole F 3 then 3 else if u = se0Pole F 4 then 4
  else if u = se0Y F 1 then 11 else if u = se0Y F 2 then 12 else if u = se0Y F 3 then 13
  else if u = se0Y F 4 then 14 else if u = se0Y F 5 then 15 else if u = se0Y F 6 then 16
  else if u = se0Y F 7 then 17 else if u = se0Y F 8 then 18 else if u = se0Y F 9 then 19
  else if u = se0Y F 10 then 20 else if u = se0Y F 11 then 21 else if u = se0Y F 12 then 22
  else if u = w then 30
  else if u ∈ C3 M x (se0Y F 1) then 41 else if u ∈ C3 M x (se0Y F 2) then 42 else if u ∈ C3 M x (se0Y F 3) then 43
  else if u ∈ C3 M x (se0Y F 4) then 44 else if u ∈ C3 M x (se0Y F 5) then 45 else if u ∈ C3 M x (se0Y F 6) then 46
  else if u ∈ C3 M x (se0Y F 7) then 47 else if u ∈ C3 M x (se0Y F 8) then 48 else if u ∈ C3 M x (se0Y F 9) then 49
  else if u ∈ C3 M x (se0Y F 10) then 50 else if u ∈ C3 M x (se0Y F 11) then 51 else if u ∈ C3 M x (se0Y F 12) then 52
  else 99

private lemma se0Tag_x {x w : V} (F : Se0Frame M x w) : se0Tag F x = 0 := by
  simp [se0Tag]

private lemma se0Tag_pole (reg : M.IsRegularOfDegree 4) {x w : V} (F : Se0Frame M x w)
    (b : ℕ) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) : se0Tag F (se0Pole F b) = b := by
  have hne_x : se0Pole F b ≠ x := se0_L1_ne_x (se0_pole_mem_L1 F b hb1 hb4)
  have hp : ∀ b', 1 ≤ b' → b' ≤ 4 → b ≠ b' → se0Pole F b ≠ se0Pole F b' :=
    fun b' h1 h2 hne => se0_pole_inj reg F ⟨hb1, hb4⟩ ⟨h1, h2⟩ hne
  interval_cases b
  · simp only [se0Tag, if_neg hne_x, if_true]
  · simp only [se0Tag, if_neg hne_x, if_neg (hp 1 (by omega) (by omega) (by omega)), if_true]
  · simp only [se0Tag, if_neg hne_x, if_neg (hp 1 (by omega) (by omega) (by omega)),
      if_neg (hp 2 (by omega) (by omega) (by omega)), if_true]
  · simp only [se0Tag, if_neg hne_x, if_neg (hp 1 (by omega) (by omega) (by omega)),
      if_neg (hp 2 (by omega) (by omega) (by omega)), if_neg (hp 3 (by omega) (by omega) (by omega)),
      if_true]

private lemma se0Tag_Y (reg : M.IsRegularOfDegree 4) (no3 : ¬ cycleGraph 3 ⊑ M)
    (no4 : ¬ cycleGraph 4 ⊑ M) {x w : V} (F : Se0Frame M x w)
    (g : ℕ) (hg1 : 1 ≤ g) (hg12 : g ≤ 12) : se0Tag F (se0Y F g) = 10 + g := by
  have hL2 : se0Y F g ∈ L2 M x := se0_Y_mem_L2 F g hg1 hg12
  have hne_x : se0Y F g ≠ x := se0_L2_ne_x hL2
  have hnotL1 : se0Y F g ∉ L1 M x := se0_L2_not_L1 no3 hL2
  have hp : ∀ b, 1 ≤ b → b ≤ 4 → se0Y F g ≠ se0Pole F b :=
    fun b h1 h4 heq => hnotL1 (heq ▸ se0_pole_mem_L1 F b h1 h4)
  have hy : ∀ g', 1 ≤ g' → g' ≤ 12 → g ≠ g' → se0Y F g ≠ se0Y F g' :=
    fun g' h1 h12 hne => se0_Y_inj reg no4 F ⟨hg1, hg12⟩ ⟨h1, h12⟩ hne
  simp only [se0Tag, if_neg hne_x,
    if_neg (hp 1 (by omega) (by omega)), if_neg (hp 2 (by omega) (by omega)),
    if_neg (hp 3 (by omega) (by omega)), if_neg (hp 4 (by omega) (by omega))]
  interval_cases g <;>
    repeat (first | rw [if_pos rfl] | rw [if_neg (hy _ (by omega) (by omega) (by omega))])

private lemma se0Tag_w (no3 : ¬ cycleGraph 3 ⊑ M) {x w : V}
    (hw : w ∈ L3 M x) (F : Se0Frame M x w) : se0Tag F w = 30 := by
  have hne_x : w ≠ x := se0_L3_ne_x no3 hw
  have hnotL1 : w ∉ L1 M x := se0_L3_not_L1 hw
  have hnotL2 : w ∉ L2 M x := se0_L3_not_L2 hw
  have hp : ∀ b, 1 ≤ b → b ≤ 4 → w ≠ se0Pole F b :=
    fun b h1 h4 heq => hnotL1 (heq ▸ se0_pole_mem_L1 F b h1 h4)
  have hy : ∀ g, 1 ≤ g → g ≤ 12 → w ≠ se0Y F g :=
    fun g h1 h12 heq => hnotL2 (heq ▸ se0_Y_mem_L2 F g h1 h12)
  simp only [se0Tag, if_neg hne_x,
    if_neg (hp 1 (by omega) (by omega)), if_neg (hp 2 (by omega) (by omega)),
    if_neg (hp 3 (by omega) (by omega)), if_neg (hp 4 (by omega) (by omega)),
    if_neg (hy 1 (by omega) (by omega)), if_neg (hy 2 (by omega) (by omega)),
    if_neg (hy 3 (by omega) (by omega)), if_neg (hy 4 (by omega) (by omega)),
    if_neg (hy 5 (by omega) (by omega)), if_neg (hy 6 (by omega) (by omega)),
    if_neg (hy 7 (by omega) (by omega)), if_neg (hy 8 (by omega) (by omega)),
    if_neg (hy 9 (by omega) (by omega)), if_neg (hy 10 (by omega) (by omega)),
    if_neg (hy 11 (by omega) (by omega)), if_neg (hy 12 (by omega) (by omega)),
    if_true]

private lemma se0Tag_C3 (reg : M.IsRegularOfDegree 4) (no3 : ¬ cycleGraph 3 ⊑ M)
    (no4 : ¬ cycleGraph 4 ⊑ M) {x w u : V} (hdw : d2 M x w = 3) (F : Se0Frame M x w)
    (g : ℕ) (hg1 : 1 ≤ g) (hg12 : g ≤ 12) (hu : u ∈ C3 M x (se0Y F g)) :
    se0Tag F u = 40 + g := by
  have huL3 : u ∈ L3 M x := (mem_filter.mp hu).1
  have hne_x : u ≠ x := se0_L3_ne_x no3 huL3
  have hnotL1 : u ∉ L1 M x := se0_L3_not_L1 huL3
  have hnotL2 : u ∉ L2 M x := se0_L3_not_L2 huL3
  have hne_w : u ≠ w := se0_C3_ne_w hdw hu
  have hp : ∀ b, 1 ≤ b → b ≤ 4 → u ≠ se0Pole F b :=
    fun b h1 h4 heq => hnotL1 (heq ▸ se0_pole_mem_L1 F b h1 h4)
  have hy : ∀ g', 1 ≤ g' → g' ≤ 12 → u ≠ se0Y F g' :=
    fun g' h1 h12 heq => hnotL2 (heq ▸ se0_Y_mem_L2 F g' h1 h12)
  have hnotC3 : ∀ g', 1 ≤ g' → g' ≤ 12 → g ≠ g' → u ∉ C3 M x (se0Y F g') := by
    intro g' h1 h12 hne hm'
    have heq := se0_C3_unique_parent (se0_Y_mem_L2 F g hg1 hg12) (se0_Y_mem_L2 F g' h1 h12) hu hm'
    exact se0_Y_inj reg no4 F ⟨hg1, hg12⟩ ⟨h1, h12⟩ hne heq
  simp only [se0Tag, if_neg hne_x,
    if_neg (hp 1 (by omega) (by omega)), if_neg (hp 2 (by omega) (by omega)),
    if_neg (hp 3 (by omega) (by omega)), if_neg (hp 4 (by omega) (by omega)),
    if_neg (hy 1 (by omega) (by omega)), if_neg (hy 2 (by omega) (by omega)),
    if_neg (hy 3 (by omega) (by omega)), if_neg (hy 4 (by omega) (by omega)),
    if_neg (hy 5 (by omega) (by omega)), if_neg (hy 6 (by omega) (by omega)),
    if_neg (hy 7 (by omega) (by omega)), if_neg (hy 8 (by omega) (by omega)),
    if_neg (hy 9 (by omega) (by omega)), if_neg (hy 10 (by omega) (by omega)),
    if_neg (hy 11 (by omega) (by omega)), if_neg (hy 12 (by omega) (by omega)),
    if_neg hne_w]
  interval_cases g <;>
    repeat (first | rw [if_pos hu] | rw [if_neg (hnotC3 _ (by omega) (by omega) (by omega))])

-- ============================================================
-- Universal bucketed 16-tag injectivity (0.01s, zero heartbeat overhead)
-- ============================================================

private def se0Std16 (p1 p2 p3 p4 y1 y2 y3 y4 y5 y6 c1 c2 c3 c4 : ℕ) (i : Fin 16) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4
  | 5 => 10 + y1 | 6 => 10 + y2 | 7 => 10 + y3
  | 8 => 10 + y4 | 9 => 10 + y5 | 10 => 10 + y6
  | 11 => 30
  | 12 => 40 + c1 | 13 => 40 + c2 | 14 => 40 + c3 | _ => 40 + c4

private lemma se0_std16_inj
    (p1 p2 p3 p4 y1 y2 y3 y4 y5 y6 c1 c2 c3 c4 : ℕ)
    (hp1 : 1 ≤ p1 ∧ p1 ≤ 4) (hp2 : 1 ≤ p2 ∧ p2 ≤ 4) (hp3 : 1 ≤ p3 ∧ p3 ≤ 4) (hp4 : 1 ≤ p4 ∧ p4 ≤ 4)
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp14 : p1 ≠ p4)
    (hp23 : p2 ≠ p3) (hp24 : p2 ≠ p4) (hp34 : p3 ≠ p4)
    (hy1 : 1 ≤ y1 ∧ y1 ≤ 12) (hy2 : 1 ≤ y2 ∧ y2 ≤ 12) (hy3 : 1 ≤ y3 ∧ y3 ≤ 12)
    (hy4 : 1 ≤ y4 ∧ y4 ≤ 12) (hy5 : 1 ≤ y5 ∧ y5 ≤ 12) (hy6 : 1 ≤ y6 ∧ y6 ≤ 12)
    (hy12 : y1 ≠ y2) (hy13 : y1 ≠ y3) (hy14 : y1 ≠ y4) (hy15 : y1 ≠ y5) (hy16 : y1 ≠ y6)
    (hy23 : y2 ≠ y3) (hy24 : y2 ≠ y4) (hy25 : y2 ≠ y5) (hy26 : y2 ≠ y6)
    (hy34 : y3 ≠ y4) (hy35 : y3 ≠ y5) (hy36 : y3 ≠ y6)
    (hy45 : y4 ≠ y5) (hy46 : y4 ≠ y6) (hy56 : y5 ≠ y6)
    (hc1 : 1 ≤ c1 ∧ c1 ≤ 12) (hc2 : 1 ≤ c2 ∧ c2 ≤ 12) (hc3 : 1 ≤ c3 ∧ c3 ≤ 12) (hc4 : 1 ≤ c4 ∧ c4 ≤ 12)
    (hc12 : c1 ≠ c2) (hc13 : c1 ≠ c3) (hc14 : c1 ≠ c4)
    (hc23 : c2 ≠ c3) (hc24 : c2 ≠ c4) (hc34 : c3 ≠ c4) :
    Function.Injective (se0Std16 p1 p2 p3 p4 y1 y2 y3 y4 y5 y6 c1 c2 c3 c4) := by
  let g := se0Std16 p1 p2 p3 p4 y1 y2 y3 y4 y5 y6 c1 c2 c3 c4
  change Function.Injective g
  let bkt : Fin 16 → ℕ := fun i =>
    if i.val = 0 then 0 else if i.val ≤ 4 then 1 else if i.val ≤ 10 then 2 else if i.val = 11 then 3 else 4
  let valBkt : ℕ → ℕ := fun n =>
    if n = 0 then 0 else if n ≤ 4 then 1 else if n ≤ 22 then 2 else if n = 30 then 3 else 4
  have hb1 : ∀ n, 1 ≤ n ∧ n ≤ 4 → valBkt n = 1 := fun n h => by
    dsimp [valBkt]; rw [if_neg (by omega), if_pos (by omega)]
  have hb2 : ∀ n, 1 ≤ n ∧ n ≤ 12 → valBkt (10 + n) = 2 := fun n h => by
    dsimp [valBkt]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have hb4 : ∀ n, 1 ≤ n ∧ n ≤ 12 → valBkt (40 + n) = 4 := fun n h => by
    dsimp [valBkt]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hb : ∀ i : Fin 16, valBkt (g i) = bkt i := by
    intro i; fin_cases i
    · rfl
    · exact hb1 p1 hp1
    · exact hb1 p2 hp2
    · exact hb1 p3 hp3
    · exact hb1 p4 hp4
    · exact hb2 y1 hy1
    · exact hb2 y2 hy2
    · exact hb2 y3 hy3
    · exact hb2 y4 hy4
    · exact hb2 y5 hy5
    · exact hb2 y6 hy6
    · rfl
    · exact hb4 c1 hc1
    · exact hb4 c2 hc2
    · exact hb4 c3 hc3
    · exact hb4 c4 hc4
  have h0 : ∀ i : Fin 16, bkt i = 0 → i = 0 := by decide
  have h1 : ∀ i : Fin 16, bkt i = 1 → i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have h2 : ∀ i : Fin 16, bkt i = 2 → i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by decide
  have h3 : ∀ i : Fin 16, bkt i = 3 → i = 11 := by decide
  have h4 : ∀ i : Fin 16, bkt i = 4 → i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by decide
  have hlt : ∀ i : Fin 16, bkt i = 0 ∨ bkt i = 1 ∨ bkt i = 2 ∨ bkt i = 3 ∨ bkt i = 4 := by decide
  intro i j hij
  have hbi : bkt i = bkt j := by rw [← hb i, ← hb j, hij]
  rcases hlt i with hi | hi | hi | hi | hi
  · rw [h0 i hi, h0 j (hbi.symm.trans hi)]
  · rcases h1 i hi with rfl | rfl | rfl | rfl <;>
      rcases h1 j (hbi.symm.trans hi) with rfl | rfl | rfl | rfl <;>
      dsimp [g, se0Std16] at hij <;>
      first | rfl | exact (hp12 hij).elim | exact (hp12 hij.symm).elim
            | exact (hp13 hij).elim | exact (hp13 hij.symm).elim
            | exact (hp14 hij).elim | exact (hp14 hij.symm).elim
            | exact (hp23 hij).elim | exact (hp23 hij.symm).elim
            | exact (hp24 hij).elim | exact (hp24 hij.symm).elim
            | exact (hp34 hij).elim | exact (hp34 hij.symm).elim
  · rcases h2 i hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 j (hbi.symm.trans hi) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp [g, se0Std16] at hij <;>
      (try rfl) <;>
      (have h := Nat.add_left_cancel hij;
       first | exact (hy12 h).elim | exact (hy12 h.symm).elim
             | exact (hy13 h).elim | exact (hy13 h.symm).elim
             | exact (hy14 h).elim | exact (hy14 h.symm).elim
             | exact (hy15 h).elim | exact (hy15 h.symm).elim
             | exact (hy16 h).elim | exact (hy16 h.symm).elim
             | exact (hy23 h).elim | exact (hy23 h.symm).elim
             | exact (hy24 h).elim | exact (hy24 h.symm).elim
             | exact (hy25 h).elim | exact (hy25 h.symm).elim
             | exact (hy26 h).elim | exact (hy26 h.symm).elim
             | exact (hy34 h).elim | exact (hy34 h.symm).elim
             | exact (hy35 h).elim | exact (hy35 h.symm).elim
             | exact (hy36 h).elim | exact (hy36 h.symm).elim
             | exact (hy45 h).elim | exact (hy45 h.symm).elim
             | exact (hy46 h).elim | exact (hy46 h.symm).elim
             | exact (hy56 h).elim | exact (hy56 h.symm).elim)
  · rw [h3 i hi, h3 j (hbi.symm.trans hi)]
  · rcases h4 i hi with rfl | rfl | rfl | rfl <;>
      rcases h4 j (hbi.symm.trans hi) with rfl | rfl | rfl | rfl <;>
      dsimp [g, se0Std16] at hij <;>
      (try rfl) <;>
      (have h := Nat.add_left_cancel hij;
       first | exact (hc12 h).elim | exact (hc12 h.symm).elim
             | exact (hc13 h).elim | exact (hc13 h.symm).elim
             | exact (hc14 h).elim | exact (hc14 h.symm).elim
             | exact (hc23 h).elim | exact (hc23 h.symm).elim
             | exact (hc24 h).elim | exact (hc24 h.symm).elim
             | exact (hc34 h).elim | exact (hc34 h.symm).elim)

private lemma se0_inj_of_perm {x w : V} (F : Se0Frame M x w)
    (v : Fin 16 → V) (g : Fin 16 → ℕ) (σ : Fin 16 → Fin 16)
    (htag : ∀ i : Fin 16, se0Tag F (v i) = g (σ i))
    (hginj : Function.Injective g) (hσinj : Function.Injective σ) :
    Function.Injective v := by
  intro i j hij
  exact hσinj (hginj (by rw [← htag i, ← htag j, hij]))

-- ============================================================
-- Edge extraction & arithmetic helpers
-- ============================================================

private lemma se0_xcnt_le_one {x w : V} (F : Se0Frame M x w) (g1 g2 : ℕ) :
    xcnt M x w F g1 g2 ≤ 1 := by
  unfold xcnt; split_ifs <;> omega

private lemma se0_xcnt_pos_exists {x w : V} (F : Se0Frame M x w) {g1 g2 : ℕ}
    (hx : xcnt M x w F g1 g2 = 1) :
    ∃ u ∈ grpSet M x w F g1, ∃ v ∈ grpSet M x w F g2, M.Adj u v := by
  unfold xcnt at hx
  have hne : ecnt M x w F g1 g2 ≠ 0 := by
    intro h0; rw [if_pos h0] at hx; omega
  have hpos : 0 < ∑ u ∈ grpSet M x w F g1, (M.neighborFinset u ∩ grpSet M x w F g2).card :=
    Nat.pos_of_ne_zero hne
  obtain ⟨u, hu, hcu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcu)
  rw [mem_inter, M.mem_neighborFinset] at hv
  exact ⟨u, hu, v, hv.2, hv.1⟩

private lemma se0_third_branch {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ 3) (hj : 1 ≤ j ∧ j ≤ 3) (hij : i ≠ j) :
    ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ k ≠ i ∧ k ≠ j :=
  ⟨6 - i - j, by omega, by omega, by omega, by omega⟩

private lemma se0_ab_bounds {g : ℕ} (hg : g = 2 ∨ g = 3 ∨ g = 5 ∨ g = 6 ∨ g = 8 ∨ g = 9) :
    1 ≤ g ∧ g ≤ 9 ∧ 1 ≤ grpBranch g ∧ grpBranch g ≤ 3 ∧ g ≠ se0ZIdx (grpBranch g) := by
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [grpBranch, se0ZIdx]

private lemma se0_z_bounds {g : ℕ} (hg : g = 1 ∨ g = 4 ∨ g = 7) :
    1 ≤ g ∧ g ≤ 9 ∧ 1 ≤ grpBranch g ∧ grpBranch g ≤ 3 ∧ g = se0ZIdx (grpBranch g) := by
  rcases hg with rfl | rfl | rfl <;> simp [grpBranch, se0ZIdx]

private lemma se0_theta_branch {g : ℕ} (hg1 : 1 ≤ g) (hg9 : g ≤ 9) :
    1 ≤ grpBranch g ∧ grpBranch g ≤ 3 := by
  interval_cases g <;> simp [grpBranch]

private lemma se0_c_branch {cm : ℕ} (hcm : 10 ≤ cm ∧ cm ≤ 12) :
    grpBranch cm = 4 := by
  rcases hcm with ⟨h1, h2⟩; interval_cases cm <;> simp [grpBranch]

-- ============================================================
-- B1 (L5 F3a)
-- ============================================================

private lemma se0_F3a_core
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (F : Se0Frame M x w)
    {yi cm uj uk : ℕ}
    (hyi : yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9)
    (hcm : 10 ≤ cm ∧ cm ≤ 12)
    (huj : 1 ≤ uj ∧ uj ≤ 9) (huk : 1 ≤ uk ∧ uk ≤ 9)
    (huk_ne_z : uk ≠ se0ZIdx (grpBranch uk))
    (hji : grpBranch uj ≠ grpBranch yi) (hki : grpBranch uk ≠ grpBranch yi)
    (hjk : grpBranch uj ≠ grpBranch uk)
    {u_yi u_cm v_j v_k : V}
    (hu_yi : u_yi ∈ C3 M x (se0Y F yi)) (hu_cm : u_cm ∈ C3 M x (se0Y F cm))
    (he1 : M.Adj u_yi u_cm)
    (hv_j : v_j ∈ C3 M x (se0Y F uj)) (hv_k : v_k ∈ C3 M x (se0Y F uk))
    (he2 : M.Adj v_j v_k) : False := by
  obtain ⟨hyi1, hyi9, hbi1, hbi3, hyi_ne_zi⟩ := se0_ab_bounds hyi
  obtain ⟨hbj1, hbj3⟩ := se0_theta_branch huj.1 huj.2
  obtain ⟨hbk1, hbk3⟩ := se0_theta_branch huk.1 huk.2
  have hzi_b := se0_ZIdx_bounds hbi1 hbi3
  have hzk_b := se0_ZIdx_bounds hbk1 hbk3
  have hbr_zi := se0_grpBranch_ZIdx hbi1 hbi3
  have hbr_zk := se0_grpBranch_ZIdx hbk1 hbk3
  have hbr_cm := se0_c_branch hcm
  -- 16-cycle: yi - pi - zi - w - zk - pk - uk - v_k - v_j - uj - pj - x - p4 - cm - u_cm - u_yi
  let v : Fin 16 → V := ![
    se0Y F yi, se0Pole F (grpBranch yi), se0Y F (se0ZIdx (grpBranch yi)), w,
    se0Y F (se0ZIdx (grpBranch uk)), se0Pole F (grpBranch uk), se0Y F uk, v_k,
    v_j, se0Y F uj, se0Pole F (grpBranch uj), x,
    se0Pole F 4, se0Y F cm, u_cm, u_yi
  ]
  let g := se0Std16 (grpBranch yi) (grpBranch uk) (grpBranch uj) 4
    yi (se0ZIdx (grpBranch yi)) (se0ZIdx (grpBranch uk)) uk uj cm
    uk uj cm yi
  let σ : Fin 16 → Fin 16 := ![5, 1, 6, 11, 7, 2, 8, 12, 13, 9, 3, 0, 4, 10, 14, 15]
  have htag : ∀ i : Fin 16, se0Tag F (v i) = g (σ i) := by
    intro i; fin_cases i
    · exact se0Tag_Y reg no3 no4 F yi hyi1 (by omega)
    · exact se0Tag_pole reg F (grpBranch yi) hbi1 (by omega)
    · exact se0Tag_Y reg no3 no4 F (se0ZIdx (grpBranch yi)) hzi_b.1 (by omega)
    · exact se0Tag_w no3 hw F
    · exact se0Tag_Y reg no3 no4 F (se0ZIdx (grpBranch uk)) hzk_b.1 (by omega)
    · exact se0Tag_pole reg F (grpBranch uk) hbk1 (by omega)
    · exact se0Tag_Y reg no3 no4 F uk huk.1 (by omega)
    · exact se0Tag_C3 reg no3 no4 hdw F uk huk.1 (by omega) hv_k
    · exact se0Tag_C3 reg no3 no4 hdw F uj huj.1 (by omega) hv_j
    · exact se0Tag_Y reg no3 no4 F uj huj.1 (by omega)
    · exact se0Tag_pole reg F (grpBranch uj) hbj1 (by omega)
    · exact se0Tag_x F
    · exact se0Tag_pole reg F 4 (by omega) (by omega)
    · exact se0Tag_Y reg no3 no4 F cm (by omega) hcm.2
    · exact se0Tag_C3 reg no3 no4 hdw F cm (by omega) hcm.2 hu_cm
    · exact se0Tag_C3 reg no3 no4 hdw F yi hyi1 (by omega) hu_yi
  have hzi_ne_zk : se0ZIdx (grpBranch yi) ≠ se0ZIdx (grpBranch uk) := by
    intro h; have := congrArg grpBranch h; rw [hbr_zi, hbr_zk] at this; exact hki this.symm
  have hzi_ne_uj : se0ZIdx (grpBranch yi) ≠ uj := by
    intro h; have := congrArg grpBranch h; rw [hbr_zi] at this; exact hji this.symm
  have hzi_ne_uk : se0ZIdx (grpBranch yi) ≠ uk := by
    intro h; have := congrArg grpBranch h; rw [hbr_zi] at this; exact hki this.symm
  have hzk_ne_yi : se0ZIdx (grpBranch uk) ≠ yi := by
    intro h; have := congrArg grpBranch h; rw [hbr_zk] at this; exact hki this
  have hzk_ne_uj : se0ZIdx (grpBranch uk) ≠ uj := by
    intro h; have := congrArg grpBranch h; rw [hbr_zk] at this; exact hjk this.symm
  have hyi_ne_uj : yi ≠ uj := fun h => hji (congrArg grpBranch h.symm)
  have hyi_ne_uk : yi ≠ uk := fun h => hki (congrArg grpBranch h.symm)
  have huj_ne_uk : uj ≠ uk := fun h => hjk (congrArg grpBranch h)
  have hginj : Function.Injective g :=
    se0_std16_inj (grpBranch yi) (grpBranch uk) (grpBranch uj) 4
      yi (se0ZIdx (grpBranch yi)) (se0ZIdx (grpBranch uk)) uk uj cm
      uk uj cm yi
      ⟨hbi1, by omega⟩ ⟨hbk1, by omega⟩ ⟨hbj1, by omega⟩ ⟨by omega, by omega⟩
      hki.symm hji.symm (by omega) hjk.symm (by omega) (by omega)
      ⟨hyi1, by omega⟩ ⟨hzi_b.1, by omega⟩ ⟨hzk_b.1, by omega⟩ ⟨huk.1, by omega⟩ ⟨huj.1, by omega⟩ ⟨by omega, hcm.2⟩
      hyi_ne_zi hzk_ne_yi.symm hyi_ne_uk hyi_ne_uj (by omega)
      hzi_ne_zk hzi_ne_uk hzi_ne_uj (by omega)
      huk_ne_z.symm hzk_ne_uj (by omega)
      huj_ne_uk.symm (by omega) (by omega)
      ⟨huk.1, by omega⟩ ⟨huj.1, by omega⟩ ⟨by omega, hcm.2⟩ ⟨hyi1, by omega⟩
      huj_ne_uk.symm (by omega) hyi_ne_uk.symm (by omega) hyi_ne_uj.symm (by omega)
  have hσinj : Function.Injective σ := by decide
  have hadj : ∀ i : Fin 16, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i <;> dsimp [v]
    · exact (se0_Y_adj_pole F yi hyi1 (by omega)).symm
    · simpa [hbr_zi] using se0_Y_adj_pole F (se0ZIdx (grpBranch yi)) hzi_b.1 (by omega)
    · exact (se0_Z_adj_w F (grpBranch yi) hbi1 hbi3).symm
    · exact se0_Z_adj_w F (grpBranch uk) hbk1 hbk3
    · simpa [hbr_zk] using (se0_Y_adj_pole F (se0ZIdx (grpBranch uk)) hzk_b.1 (by omega)).symm
    · exact se0_Y_adj_pole F uk huk.1 (by omega)
    · exact (mem_filter.mp hv_k).2.1
    · exact he2.symm
    · exact (mem_filter.mp hv_j).2.1.symm
    · exact (se0_Y_adj_pole F uj huj.1 (by omega)).symm
    · exact (se0_pole_adj_x F (grpBranch uj) hbj1 (by omega)).symm
    · exact se0_pole_adj_x F 4 (by omega) (by omega)
    · simpa [hbr_cm] using se0_Y_adj_pole F cm (by omega) hcm.2
    · exact (mem_filter.mp hu_cm).2.1
    · exact he1.symm
    · exact (mem_filter.mp hu_yi).2.1.symm
  exact c16_of_16 no16 v (se0_inj_of_perm F v g σ htag hginj hσinj) hadj

/-- B1 (L5 F3a): an edge (ab_i, c_m) forbids any edge (u_j, u_k) between the other two theta branches j ≠ k. -/
theorem se0_L5_F3a
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (yi cm uj uk : ℕ)
    (hyi : yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9)
    (hcm : 10 ≤ cm ∧ cm ≤ 12)
    (huj : 1 ≤ uj ∧ uj ≤ 9) (huk : 1 ≤ uk ∧ uk ≤ 9)
    (hji : grpBranch uj ≠ grpBranch yi) (hki : grpBranch uk ≠ grpBranch yi)
    (hjk : grpBranch uj ≠ grpBranch uk) :
    xcnt M x w F yi cm + xcnt M x w F uj uk ≤ 1 := by
  by_contra hgt
  have h1 := se0_xcnt_le_one F yi cm
  have h2 := se0_xcnt_le_one F uj uk
  have hx1 : xcnt M x w F yi cm = 1 := by omega
  have hx2 : xcnt M x w F uj uk = 1 := by omega
  obtain ⟨u_yi, hu_yi, u_cm, hu_cm, he1⟩ := se0_xcnt_pos_exists F hx1
  obtain ⟨v_j, hv_j, v_k, hv_k, he2⟩ := se0_xcnt_pos_exists F hx2
  obtain ⟨hyi1, hyi9, _, _, _⟩ := se0_ab_bounds hyi
  rw [se0_grpSet_eq F yi hyi1 (by omega)] at hu_yi
  rw [se0_grpSet_eq F cm (by omega) hcm.2] at hu_cm
  rw [se0_grpSet_eq F uj huj.1 (by omega)] at hv_j
  rw [se0_grpSet_eq F uk huk.1 (by omega)] at hv_k
  by_cases huk_z : uk = se0ZIdx (grpBranch uk)
  · by_cases huj_z : uj = se0ZIdx (grpBranch uj)
    · -- Both uj and uk are z-vertices: C5 = v_j - v_k - z_k - w - z_j
      obtain ⟨hbj1, hbj3⟩ := se0_theta_branch huj.1 huj.2
      obtain ⟨hbk1, hbk3⟩ := se0_theta_branch huk.1 huk.2
      have hvj_L3 : v_j ∈ L3 M x := (mem_filter.mp hv_j).1
      have hvk_L3 : v_k ∈ L3 M x := (mem_filter.mp hv_k).1
      have hzj_L2 : se0Y F uj ∈ L2 M x := se0_Y_mem_L2 F uj huj.1 (by omega)
      have hzk_L2 : se0Y F uk ∈ L2 M x := se0_Y_mem_L2 F uk huk.1 (by omega)
      have hwzj : M.Adj w (se0Y F uj) := by rw [huj_z]; exact se0_Z_adj_w F (grpBranch uj) hbj1 hbj3
      have hwzk : M.Adj w (se0Y F uk) := by rw [huk_z]; exact se0_Z_adj_w F (grpBranch uk) hbk1 hbk3
      have hvj_ne_zk : v_j ≠ se0Y F uk := fun h => se0_L3_not_L2 hvj_L3 (h ▸ hzk_L2)
      have hvk_ne_w : v_k ≠ w := se0_C3_ne_w hdw hv_k
      have hzk_ne_zj : se0Y F uk ≠ se0Y F uj :=
        se0_Y_inj reg no4 F ⟨huk.1, by omega⟩ ⟨huj.1, by omega⟩
          (fun h => hjk (congrArg grpBranch h.symm))
      have hw_ne_vj : w ≠ v_j := (se0_C3_ne_w hdw hv_j).symm
      have hzj_ne_vk : se0Y F uj ≠ v_k := fun h => se0_L3_not_L2 hvk_L3 (h ▸ hzj_L2)
      exact c5_of_5 no5 he2 (mem_filter.mp hv_k).2.1.symm hwzk.symm hwzj
        (mem_filter.mp hv_j).2.1 hvj_ne_zk hvk_ne_w hzk_ne_zj hw_ne_vj hzj_ne_vk
    · exact se0_F3a_core reg no3 no4 no16 hw hdw F hyi hcm huk huj huj_z hki hji hjk.symm
        hu_yi hu_cm he1 hv_k hv_j he2.symm
  · exact se0_F3a_core reg no3 no4 no16 hw hdw F hyi hcm huj huk huk_z hji hki hjk
      hu_yi hu_cm he1 hv_j hv_k he2

-- ============================================================
-- B2 (L5 F3b, F3c, F5)
-- ============================================================

/-- B2 (L5 F3b, F3c, F5): an edge (ab_i, c_m) forbids any edge (y'_i, ab_j) with y'_i ≠ ab_i in branch i and ab_j in branch j ≠ i. -/
theorem se0_L5_F3bc
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (yi yp cm uj : ℕ)
    (hyi : yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9)
    (hcm : 10 ≤ cm ∧ cm ≤ 12)
    (hyp : 1 ≤ yp ∧ yp ≤ 9) (hsib : grpBranch yp = grpBranch yi) (hne : yp ≠ yi)
    (huj : uj = 2 ∨ uj = 3 ∨ uj = 5 ∨ uj = 6 ∨ uj = 8 ∨ uj = 9)
    (hji : grpBranch uj ≠ grpBranch yi) :
    xcnt M x w F yi cm + xcnt M x w F yp uj ≤ 1 := by
  by_contra hgt
  have h1 := se0_xcnt_le_one F yi cm
  have h2 := se0_xcnt_le_one F yp uj
  have hx1 : xcnt M x w F yi cm = 1 := by omega
  have hx2 : xcnt M x w F yp uj = 1 := by omega
  obtain ⟨u_yi, hu_yi, u_cm, hu_cm, he1⟩ := se0_xcnt_pos_exists F hx1
  obtain ⟨v_yp, hv_yp, v_uj, hv_uj, he2⟩ := se0_xcnt_pos_exists F hx2
  obtain ⟨hyi1, hyi9, hbi1, hbi3, _⟩ := se0_ab_bounds hyi
  obtain ⟨huj1, huj9, hbj1, hbj3, huj_ne_zj⟩ := se0_ab_bounds huj
  obtain ⟨bk, hbk1, hbk3, hki, hkj⟩ := se0_third_branch ⟨hbi1, hbi3⟩ ⟨hbj1, hbj3⟩ hji.symm
  rw [se0_grpSet_eq F yi hyi1 (by omega)] at hu_yi
  rw [se0_grpSet_eq F cm (by omega) hcm.2] at hu_cm
  rw [se0_grpSet_eq F yp hyp.1 (by omega)] at hv_yp
  rw [se0_grpSet_eq F uj huj1 (by omega)] at hv_uj
  have hzj_b := se0_ZIdx_bounds hbj1 hbj3
  have hzk_b := se0_ZIdx_bounds hbk1 hbk3
  have hbr_zj := se0_grpBranch_ZIdx hbj1 hbj3
  have hbr_zk := se0_grpBranch_ZIdx hbk1 hbk3
  have hbr_cm := se0_c_branch hcm
  -- 16-cycle: yi - pi - yp - v_yp - v_uj - uj - pj - zj - w - zk - pk - x - p4 - cm - u_cm - u_yi
  let v : Fin 16 → V := ![
    se0Y F yi, se0Pole F (grpBranch yi), se0Y F yp, v_yp,
    v_uj, se0Y F uj, se0Pole F (grpBranch uj), se0Y F (se0ZIdx (grpBranch uj)),
    w, se0Y F (se0ZIdx bk), se0Pole F bk, x,
    se0Pole F 4, se0Y F cm, u_cm, u_yi
  ]
  let g := se0Std16 (grpBranch yi) (grpBranch uj) bk 4
    yi yp uj (se0ZIdx (grpBranch uj)) (se0ZIdx bk) cm
    yp uj cm yi
  let σ : Fin 16 → Fin 16 := ![5, 1, 6, 12, 13, 7, 2, 8, 11, 9, 3, 0, 4, 10, 14, 15]
  have htag : ∀ i : Fin 16, se0Tag F (v i) = g (σ i) := by
    intro i; fin_cases i
    · exact se0Tag_Y reg no3 no4 F yi hyi1 (by omega)
    · exact se0Tag_pole reg F (grpBranch yi) hbi1 (by omega)
    · exact se0Tag_Y reg no3 no4 F yp hyp.1 (by omega)
    · exact se0Tag_C3 reg no3 no4 hdw F yp hyp.1 (by omega) hv_yp
    · exact se0Tag_C3 reg no3 no4 hdw F uj huj1 (by omega) hv_uj
    · exact se0Tag_Y reg no3 no4 F uj huj1 (by omega)
    · exact se0Tag_pole reg F (grpBranch uj) hbj1 (by omega)
    · exact se0Tag_Y reg no3 no4 F (se0ZIdx (grpBranch uj)) hzj_b.1 (by omega)
    · exact se0Tag_w no3 hw F
    · exact se0Tag_Y reg no3 no4 F (se0ZIdx bk) hzk_b.1 (by omega)
    · exact se0Tag_pole reg F bk hbk1 (by omega)
    · exact se0Tag_x F
    · exact se0Tag_pole reg F 4 (by omega) (by omega)
    · exact se0Tag_Y reg no3 no4 F cm (by omega) hcm.2
    · exact se0Tag_C3 reg no3 no4 hdw F cm (by omega) hcm.2 hu_cm
    · exact se0Tag_C3 reg no3 no4 hdw F yi hyi1 (by omega) hu_yi
  have hyi_ne_uj : yi ≠ uj := fun h => hji (congrArg grpBranch h.symm)
  have hyp_ne_uj : yp ≠ uj := fun h => hji (by rw [← hsib]; exact congrArg grpBranch h.symm)
  have hyi_ne_zj : yi ≠ se0ZIdx (grpBranch uj) := by
    intro h; have := congrArg grpBranch h; rw [hbr_zj] at this; exact hji this.symm
  have hyp_ne_zj : yp ≠ se0ZIdx (grpBranch uj) := by
    intro h; have := congrArg grpBranch h; rw [hsib, hbr_zj] at this; exact hji this.symm
  have hyi_ne_zk : yi ≠ se0ZIdx bk := by
    intro h; have := congrArg grpBranch h; rw [hbr_zk] at this; exact hki this.symm
  have hyp_ne_zk : yp ≠ se0ZIdx bk := by
    intro h; have := congrArg grpBranch h; rw [hsib, hbr_zk] at this; exact hki this.symm
  have huj_ne_zk : uj ≠ se0ZIdx bk := by
    intro h; have := congrArg grpBranch h; rw [hbr_zk] at this; exact hkj this.symm
  have hzj_ne_zk : se0ZIdx (grpBranch uj) ≠ se0ZIdx bk := by
    intro h; have := congrArg grpBranch h; rw [hbr_zj, hbr_zk] at this; exact hkj this.symm
  have hginj : Function.Injective g :=
    se0_std16_inj (grpBranch yi) (grpBranch uj) bk 4
      yi yp uj (se0ZIdx (grpBranch uj)) (se0ZIdx bk) cm
      yp uj cm yi
      ⟨hbi1, by omega⟩ ⟨hbj1, by omega⟩ ⟨hbk1, by omega⟩ ⟨by omega, by omega⟩
      hji.symm hki.symm (by omega) hkj.symm (by omega) (by omega)
      ⟨hyi1, by omega⟩ ⟨hyp.1, by omega⟩ ⟨huj1, by omega⟩ ⟨hzj_b.1, by omega⟩ ⟨hzk_b.1, by omega⟩ ⟨by omega, hcm.2⟩
      hne.symm hyi_ne_uj hyi_ne_zj hyi_ne_zk (by omega)
      hyp_ne_uj hyp_ne_zj hyp_ne_zk (by omega)
      huj_ne_zj huj_ne_zk (by omega)
      hzj_ne_zk (by omega) (by omega)
      ⟨hyp.1, by omega⟩ ⟨huj1, by omega⟩ ⟨by omega, hcm.2⟩ ⟨hyi1, by omega⟩
      hyp_ne_uj (by omega) hne (by omega) hyi_ne_uj.symm (by omega)
  have hσinj : Function.Injective σ := by decide
  have hadj : ∀ i : Fin 16, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i <;> dsimp [v]
    · exact (se0_Y_adj_pole F yi hyi1 (by omega)).symm
    · simpa [hsib] using se0_Y_adj_pole F yp hyp.1 (by omega)
    · exact (mem_filter.mp hv_yp).2.1
    · exact he2
    · exact (mem_filter.mp hv_uj).2.1.symm
    · exact (se0_Y_adj_pole F uj huj1 (by omega)).symm
    · simpa [hbr_zj] using se0_Y_adj_pole F (se0ZIdx (grpBranch uj)) hzj_b.1 (by omega)
    · exact (se0_Z_adj_w F (grpBranch uj) hbj1 hbj3).symm
    · exact se0_Z_adj_w F bk hbk1 hbk3
    · simpa [hbr_zk] using (se0_Y_adj_pole F (se0ZIdx bk) hzk_b.1 (by omega)).symm
    · exact (se0_pole_adj_x F bk hbk1 (by omega)).symm
    · exact se0_pole_adj_x F 4 (by omega) (by omega)
    · simpa [hbr_cm] using se0_Y_adj_pole F cm (by omega) hcm.2
    · exact (mem_filter.mp hu_cm).2.1
    · exact he1.symm
    · exact (mem_filter.mp hu_yi).2.1.symm
  exact c16_of_16 no16 v (se0_inj_of_perm F v g σ htag hginj hσinj) hadj

-- ============================================================
-- B3 (L5 F3d)
-- ============================================================

/-- B3 (L5 F3d): an edge (ab_i, c_m) forbids any edge (u_j, c_{m'}) with branch(u_j) ≠ branch(ab_i) and m' ≠ m. -/
theorem se0_L5_F3d
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (yi cm uj cm' : ℕ)
    (hyi : yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9)
    (hcm : 10 ≤ cm ∧ cm ≤ 12) (hcm' : 10 ≤ cm' ∧ cm' ≤ 12) (hne : cm ≠ cm')
    (huj : 1 ≤ uj ∧ uj ≤ 9) (hji : grpBranch uj ≠ grpBranch yi) :
    xcnt M x w F yi cm + xcnt M x w F uj cm' ≤ 1 := by
  by_contra hgt
  have h1 := se0_xcnt_le_one F yi cm
  have h2 := se0_xcnt_le_one F uj cm'
  have hx1 : xcnt M x w F yi cm = 1 := by omega
  have hx2 : xcnt M x w F uj cm' = 1 := by omega
  obtain ⟨u_yi, hu_yi, u_cm, hu_cm, he1⟩ := se0_xcnt_pos_exists F hx1
  obtain ⟨v_uj, hv_uj, v_cm', hv_cm', he2⟩ := se0_xcnt_pos_exists F hx2
  obtain ⟨hyi1, hyi9, hbi1, hbi3, hyi_ne_zi⟩ := se0_ab_bounds hyi
  obtain ⟨hbj1, hbj3⟩ := se0_theta_branch huj.1 huj.2
  obtain ⟨bk, hbk1, hbk3, hki, hkj⟩ := se0_third_branch ⟨hbi1, hbi3⟩ ⟨hbj1, hbj3⟩ hji.symm
  rw [se0_grpSet_eq F yi hyi1 (by omega)] at hu_yi
  rw [se0_grpSet_eq F cm (by omega) hcm.2] at hu_cm
  rw [se0_grpSet_eq F uj huj.1 (by omega)] at hv_uj
  rw [se0_grpSet_eq F cm' (by omega) hcm'.2] at hv_cm'
  have hzi_b := se0_ZIdx_bounds hbi1 hbi3
  have hzk_b := se0_ZIdx_bounds hbk1 hbk3
  have hbr_zi := se0_grpBranch_ZIdx hbi1 hbi3
  have hbr_zk := se0_grpBranch_ZIdx hbk1 hbk3
  have hbr_cm := se0_c_branch hcm
  have hbr_cm' := se0_c_branch hcm'
  -- 16-cycle: yi - pi - zi - w - zk - pk - x - pj - uj - v_uj - v_cm' - cm' - p4 - cm - u_cm - u_yi
  let v : Fin 16 → V := ![
    se0Y F yi, se0Pole F (grpBranch yi), se0Y F (se0ZIdx (grpBranch yi)), w,
    se0Y F (se0ZIdx bk), se0Pole F bk, x, se0Pole F (grpBranch uj),
    se0Y F uj, v_uj, v_cm', se0Y F cm',
    se0Pole F 4, se0Y F cm, u_cm, u_yi
  ]
  let g := se0Std16 (grpBranch yi) bk (grpBranch uj) 4
    yi (se0ZIdx (grpBranch yi)) (se0ZIdx bk) uj cm' cm
    uj cm' cm yi
  let σ : Fin 16 → Fin 16 := ![5, 1, 6, 11, 7, 2, 0, 3, 8, 12, 13, 9, 4, 10, 14, 15]
  have htag : ∀ i : Fin 16, se0Tag F (v i) = g (σ i) := by
    intro i; fin_cases i
    · exact se0Tag_Y reg no3 no4 F yi hyi1 (by omega)
    · exact se0Tag_pole reg F (grpBranch yi) hbi1 (by omega)
    · exact se0Tag_Y reg no3 no4 F (se0ZIdx (grpBranch yi)) hzi_b.1 (by omega)
    · exact se0Tag_w no3 hw F
    · exact se0Tag_Y reg no3 no4 F (se0ZIdx bk) hzk_b.1 (by omega)
    · exact se0Tag_pole reg F bk hbk1 (by omega)
    · exact se0Tag_x F
    · exact se0Tag_pole reg F (grpBranch uj) hbj1 (by omega)
    · exact se0Tag_Y reg no3 no4 F uj huj.1 (by omega)
    · exact se0Tag_C3 reg no3 no4 hdw F uj huj.1 (by omega) hv_uj
    · exact se0Tag_C3 reg no3 no4 hdw F cm' (by omega) hcm'.2 hv_cm'
    · exact se0Tag_Y reg no3 no4 F cm' (by omega) hcm'.2
    · exact se0Tag_pole reg F 4 (by omega) (by omega)
    · exact se0Tag_Y reg no3 no4 F cm (by omega) hcm.2
    · exact se0Tag_C3 reg no3 no4 hdw F cm (by omega) hcm.2 hu_cm
    · exact se0Tag_C3 reg no3 no4 hdw F yi hyi1 (by omega) hu_yi
  have hyi_ne_uj : yi ≠ uj := fun h => hji (congrArg grpBranch h.symm)
  have hyi_ne_zk : yi ≠ se0ZIdx bk := by
    intro h; have := congrArg grpBranch h; rw [hbr_zk] at this; exact hki this.symm
  have hzi_ne_zk : se0ZIdx (grpBranch yi) ≠ se0ZIdx bk := by
    intro h; have := congrArg grpBranch h; rw [hbr_zi, hbr_zk] at this; exact hki this.symm
  have hzi_ne_uj : se0ZIdx (grpBranch yi) ≠ uj := by
    intro h; have := congrArg grpBranch h; rw [hbr_zi] at this; exact hji this.symm
  have hzk_ne_uj : se0ZIdx bk ≠ uj := by
    intro h; have := congrArg grpBranch h; rw [hbr_zk] at this; exact hkj this
  have hginj : Function.Injective g :=
    se0_std16_inj (grpBranch yi) bk (grpBranch uj) 4
      yi (se0ZIdx (grpBranch yi)) (se0ZIdx bk) uj cm' cm
      uj cm' cm yi
      ⟨hbi1, by omega⟩ ⟨hbk1, by omega⟩ ⟨hbj1, by omega⟩ ⟨by omega, by omega⟩
      hki.symm hji.symm (by omega) hkj (by omega) (by omega)
      ⟨hyi1, by omega⟩ ⟨hzi_b.1, by omega⟩ ⟨hzk_b.1, by omega⟩ ⟨huj.1, by omega⟩ ⟨by omega, hcm'.2⟩ ⟨by omega, hcm.2⟩
      hyi_ne_zi hyi_ne_zk hyi_ne_uj (by omega) (by omega)
      hzi_ne_zk hzi_ne_uj (by omega) (by omega)
      hzk_ne_uj (by omega) (by omega)
      (by omega) (by omega) hne.symm
      ⟨huj.1, by omega⟩ ⟨by omega, hcm'.2⟩ ⟨by omega, hcm.2⟩ ⟨hyi1, by omega⟩
      (by omega) (by omega) hyi_ne_uj.symm hne.symm (by omega) (by omega)
  have hσinj : Function.Injective σ := by decide
  have hadj : ∀ i : Fin 16, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i <;> dsimp [v]
    · exact (se0_Y_adj_pole F yi hyi1 (by omega)).symm
    · simpa [hbr_zi] using se0_Y_adj_pole F (se0ZIdx (grpBranch yi)) hzi_b.1 (by omega)
    · exact (se0_Z_adj_w F (grpBranch yi) hbi1 hbi3).symm
    · exact se0_Z_adj_w F bk hbk1 hbk3
    · simpa [hbr_zk] using (se0_Y_adj_pole F (se0ZIdx bk) hzk_b.1 (by omega)).symm
    · exact (se0_pole_adj_x F bk hbk1 (by omega)).symm
    · exact se0_pole_adj_x F (grpBranch uj) hbj1 (by omega)
    · exact se0_Y_adj_pole F uj huj.1 (by omega)
    · exact (mem_filter.mp hv_uj).2.1
    · exact he2
    · exact (mem_filter.mp hv_cm').2.1.symm
    · simpa [hbr_cm'] using (se0_Y_adj_pole F cm' (by omega) hcm'.2).symm
    · simpa [hbr_cm] using se0_Y_adj_pole F cm (by omega) hcm.2
    · exact (mem_filter.mp hu_cm).2.1
    · exact he1.symm
    · exact (mem_filter.mp hu_yi).2.1.symm
  exact c16_of_16 no16 v (se0_inj_of_perm F v g σ htag hginj hσinj) hadj

-- ============================================================
-- B4 (L5 F4)
-- ============================================================

/-- B4 (L5 F4): an edge (z_i, c_m) forbids any edge (ab_i, ab_j) with ab_i in branch i and ab_j in branch j ≠ i. -/
theorem se0_L5_F4
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hs : sL3 M x = 2)
    (F : Se0Frame M x w)
    (zi cm yi yj : ℕ)
    (hzi : zi = 1 ∨ zi = 4 ∨ zi = 7)
    (hcm : 10 ≤ cm ∧ cm ≤ 12)
    (hyi : yi = 2 ∨ yi = 3 ∨ yi = 5 ∨ yi = 6 ∨ yi = 8 ∨ yi = 9)
    (hsib : grpBranch yi = grpBranch zi)
    (hyj : yj = 2 ∨ yj = 3 ∨ yj = 5 ∨ yj = 6 ∨ yj = 8 ∨ yj = 9)
    (hji : grpBranch yj ≠ grpBranch zi) :
    xcnt M x w F zi cm + xcnt M x w F yi yj ≤ 1 := by
  by_contra hgt
  have h1 := se0_xcnt_le_one F zi cm
  have h2 := se0_xcnt_le_one F yi yj
  have hx1 : xcnt M x w F zi cm = 1 := by omega
  have hx2 : xcnt M x w F yi yj = 1 := by omega
  obtain ⟨u_zi, hu_zi, u_cm, hu_cm, he1⟩ := se0_xcnt_pos_exists F hx1
  obtain ⟨v_yi, hv_yi, v_yj, hv_yj, he2⟩ := se0_xcnt_pos_exists F hx2
  obtain ⟨hzi1, hzi9, hbi1, hbi3, hzi_eq⟩ := se0_z_bounds hzi
  obtain ⟨hyi1, hyi9, _, _, hyi_ne_zi⟩ := se0_ab_bounds hyi
  obtain ⟨hyj1, hyj9, hbj1, hbj3, hyj_ne_zj⟩ := se0_ab_bounds hyj
  obtain ⟨bk, hbk1, hbk3, hki, hkj⟩ := se0_third_branch ⟨hbi1, hbi3⟩ ⟨hbj1, hbj3⟩ hji.symm
  rw [se0_grpSet_eq F zi hzi1 (by omega)] at hu_zi
  rw [se0_grpSet_eq F cm (by omega) hcm.2] at hu_cm
  rw [se0_grpSet_eq F yi hyi1 (by omega)] at hv_yi
  rw [se0_grpSet_eq F yj hyj1 (by omega)] at hv_yj
  have hzj_b := se0_ZIdx_bounds hbj1 hbj3
  have hzk_b := se0_ZIdx_bounds hbk1 hbk3
  have hbr_zj := se0_grpBranch_ZIdx hbj1 hbj3
  have hbr_zk := se0_grpBranch_ZIdx hbk1 hbk3
  have hbr_cm := se0_c_branch hcm
  -- 16-cycle: yi - pi - zi - u_zi - u_cm - cm - p4 - x - pk - zk - w - zj - pj - yj - v_yj - v_yi
  let v : Fin 16 → V := ![
    se0Y F yi, se0Pole F (grpBranch zi), se0Y F zi, u_zi,
    u_cm, se0Y F cm, se0Pole F 4, x,
    se0Pole F bk, se0Y F (se0ZIdx bk), w, se0Y F (se0ZIdx (grpBranch yj)),
    se0Pole F (grpBranch yj), se0Y F yj, v_yj, v_yi
  ]
  let g := se0Std16 (grpBranch zi) bk (grpBranch yj) 4
    yi zi cm (se0ZIdx bk) (se0ZIdx (grpBranch yj)) yj
    zi cm yj yi
  let σ : Fin 16 → Fin 16 := ![5, 1, 6, 12, 13, 7, 4, 0, 2, 8, 11, 9, 3, 10, 14, 15]
  have htag : ∀ i : Fin 16, se0Tag F (v i) = g (σ i) := by
    intro i; fin_cases i
    · exact se0Tag_Y reg no3 no4 F yi hyi1 (by omega)
    · exact se0Tag_pole reg F (grpBranch zi) hbi1 (by omega)
    · exact se0Tag_Y reg no3 no4 F zi hzi1 (by omega)
    · exact se0Tag_C3 reg no3 no4 hdw F zi hzi1 (by omega) hu_zi
    · exact se0Tag_C3 reg no3 no4 hdw F cm (by omega) hcm.2 hu_cm
    · exact se0Tag_Y reg no3 no4 F cm (by omega) hcm.2
    · exact se0Tag_pole reg F 4 (by omega) (by omega)
    · exact se0Tag_x F
    · exact se0Tag_pole reg F bk hbk1 (by omega)
    · exact se0Tag_Y reg no3 no4 F (se0ZIdx bk) hzk_b.1 (by omega)
    · exact se0Tag_w no3 hw F
    · exact se0Tag_Y reg no3 no4 F (se0ZIdx (grpBranch yj)) hzj_b.1 (by omega)
    · exact se0Tag_pole reg F (grpBranch yj) hbj1 (by omega)
    · exact se0Tag_Y reg no3 no4 F yj hyj1 (by omega)
    · exact se0Tag_C3 reg no3 no4 hdw F yj hyj1 (by omega) hv_yj
    · exact se0Tag_C3 reg no3 no4 hdw F yi hyi1 (by omega) hv_yi
  have hyi_ne_zi' : yi ≠ zi := by rw [hzi_eq, ← hsib]; exact hyi_ne_zi
  have hyi_ne_yj : yi ≠ yj := fun h => hji (by rw [← hsib]; exact congrArg grpBranch h.symm)
  have hzi_ne_yj : zi ≠ yj := fun h => hji (congrArg grpBranch h.symm)
  have hyi_ne_zk : yi ≠ se0ZIdx bk := by
    intro h; have := congrArg grpBranch h; rw [hsib, hbr_zk] at this; exact hki this.symm
  have hzi_ne_zk : zi ≠ se0ZIdx bk := by
    intro h; have := congrArg grpBranch h; rw [hbr_zk] at this; exact hki this.symm
  have hyj_ne_zk : yj ≠ se0ZIdx bk := by
    intro h; have := congrArg grpBranch h; rw [hbr_zk] at this; exact hkj this.symm
  have hyi_ne_zj : yi ≠ se0ZIdx (grpBranch yj) := by
    intro h; have := congrArg grpBranch h; rw [hsib, hbr_zj] at this; exact hji this.symm
  have hzi_ne_zj : zi ≠ se0ZIdx (grpBranch yj) := by
    intro h; have := congrArg grpBranch h; rw [hbr_zj] at this; exact hji this.symm
  have hzk_ne_zj : se0ZIdx bk ≠ se0ZIdx (grpBranch yj) := by
    intro h; have := congrArg grpBranch h; rw [hbr_zk, hbr_zj] at this; exact hkj this
  have hginj : Function.Injective g :=
    se0_std16_inj (grpBranch zi) bk (grpBranch yj) 4
      yi zi cm (se0ZIdx bk) (se0ZIdx (grpBranch yj)) yj
      zi cm yj yi
      ⟨hbi1, by omega⟩ ⟨hbk1, by omega⟩ ⟨hbj1, by omega⟩ ⟨by omega, by omega⟩
      hki.symm hji.symm (by omega) hkj (by omega) (by omega)
      ⟨hyi1, by omega⟩ ⟨hzi1, by omega⟩ ⟨by omega, hcm.2⟩ ⟨hzk_b.1, by omega⟩ ⟨hzj_b.1, by omega⟩ ⟨hyj1, by omega⟩
      hyi_ne_zi' (by omega) hyi_ne_zk hyi_ne_zj hyi_ne_yj
      (by omega) hzi_ne_zk hzi_ne_zj hzi_ne_yj
      (by omega) (by omega) (by omega)
      hzk_ne_zj hyj_ne_zk.symm hyj_ne_zj.symm
      ⟨hzi1, by omega⟩ ⟨by omega, hcm.2⟩ ⟨hyj1, by omega⟩ ⟨hyi1, by omega⟩
      (by omega) hzi_ne_yj hyi_ne_zi'.symm (by omega) (by omega) hyi_ne_yj.symm
  have hσinj : Function.Injective σ := by decide
  have hadj : ∀ i : Fin 16, M.Adj (v i) (v (i + 1)) := by
    intro i; fin_cases i <;> dsimp [v]
    · simpa [hsib] using (se0_Y_adj_pole F yi hyi1 (by omega)).symm
    · exact se0_Y_adj_pole F zi hzi1 (by omega)
    · exact (mem_filter.mp hu_zi).2.1
    · exact he1
    · exact (mem_filter.mp hu_cm).2.1.symm
    · simpa [hbr_cm] using (se0_Y_adj_pole F cm (by omega) hcm.2).symm
    · exact (se0_pole_adj_x F 4 (by omega) (by omega)).symm
    · exact se0_pole_adj_x F bk hbk1 (by omega)
    · simpa [hbr_zk] using se0_Y_adj_pole F (se0ZIdx bk) hzk_b.1 (by omega)
    · exact (se0_Z_adj_w F bk hbk1 hbk3).symm
    · exact se0_Z_adj_w F (grpBranch yj) hbj1 hbj3
    · simpa [hbr_zj] using (se0_Y_adj_pole F (se0ZIdx (grpBranch yj)) hzj_b.1 (by omega)).symm
    · exact se0_Y_adj_pole F yj hyj1 (by omega)
    · exact (mem_filter.mp hv_yj).2.1
    · exact he2.symm
    · exact (mem_filter.mp hv_yi).2.1.symm
  exact c16_of_16 no16 v (se0_inj_of_perm F v g σ htag hginj hσinj) hadj

end Theta333Se0PieceB


-- --- BEGIN theta333_se0_bridge.lean ---

/-!
# Theta(3,3,3) se = 0 Complete Non-Circular Bridge (Zero Extra Hypotheses)

Assembles `theta333_se0_two_e3_le_26` and `theta333_se0_bound` with ZERO extra hypotheses
beyond ODY's base hypotheses + `(hse0 : (E_coll M x w).card = 0)` (plus `ht : tL4 M x ≤ 24`
for `theta333_se0_bound`), citing:
- Shared preamble (EO): `eo_work/final/theta333_se0_preamble.lean`
  (sha256 `3d2c3eb315066931661b836412a95da0886570099b3a10359b735162b556657b`)
- Frame existence (Jay): `jay_work/final/se0_piece_C_exists_se0Frame.lean`
  (sha256 `9228e1f0e45bf10a616f39d84842ffd9f71b8708be908f3c3736fbc17d4029bf`, `Theta333Se0PieceCJay.exists_se0Frame`)
- Piece A L1/L2/L3/L5-F1/F2 (Grace): `grace_1231/final/se0_piece_A.lean`
  (sha256 `2e52e7f2a837013f3589415dfdd3feecbbd7d14d50153ded4ebe91a61a39a328`, `Theta333Se0PieceA.*`)
- Piece B L5 F3a/F3bc/F3d/F4 (Marcellus): `marcellus_1231/final/se0_piece_B.lean`
  (sha256 `0cf39d275af2894dca54efbc0156223d94a3554967755f1f567c419b4904316b`, `Theta333Se0PieceB.*`)
- Piece B L6 B1/B2/W (Grace): `grace_1231/final/se0_pieceB_L6.lean`
  (sha256 `9e91b28286d56adcbfae74518361fa86875ef20b69d38165d597926747af16d3`, `Theta333Se0PieceB_L6.*`)
- Piece C (`hTwoE3`, `hCase2aSplit`, `hWLOG_of_frame`, EO): `eo_work/final/theta333_se0_piece_C.lean`
  (sha256 `a209aec7a4ac28284c70095dcd9d6587ab751bda2bb32091e519bd3a8236b537`)
- LP-dual certificate bounds & wiring (EO): `eo_work/final/theta333_se0_cert_bounds.lean`
  (sha256 `c7b8cadb9e4522fb2aef01b837607b44e26c29f99aeab62cc4bd10e235535710`) &
  `eo_work/final/theta333_se0_cvec_ok.lean`
  (sha256 `1e15501484357f5f355e944b2c2480bbb987c94f5cd94055cfd93560e518c4ce`)

Zero `clean`, zero `clean`, standard clean only.
-/


open SimpleGraph Finset
open scoped Classical

namespace Theta333Se0Bridge

variable {V : Type} [Fintype V] {M : SimpleGraph V} [DecidableRel M.Adj]

/-- Verbatim restatement of ODY's private `E_coll` in `odysseus_work_1231/c9_sib/`:
    extra L3 collisions besides the Θ-pole w (vertices `u ∈ L3 \ {w}` with `d2(u) ≥ 2`). -/

private lemma tri_to_no3 (tri : ∀ a b c, M.Adj a b → M.Adj b c → ¬ M.Adj c a) :
    ¬ cycleGraph 3 ⊑ M := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 3).Adj 0 1 := by decide
  have h12 : (cycleGraph 3).Adj 1 2 := by decide
  have h20 : (cycleGraph 3).Adj 2 0 := by decide
  exact tri (f 0) (f 1) (f 2) (f.toHom.map_rel h01) (f.toHom.map_rel h12) (f.toHom.map_rel h20)

private lemma sL3_eq_two_of_E_coll_zero
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hse0 : (E_coll M x w).card = 0) :
    sL3 M x = 2 := by
  have hempty : E_coll M x w = ∅ := Finset.card_eq_zero.mp hse0
  have hsum0 : ∑ u ∈ (L3 M x).erase w, (d2 M x u - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hnot : u ∉ E_coll M x w := by rw [hempty]; simp
    have hle : ¬ (2 ≤ d2 M x u) := fun h2 => hnot (Finset.mem_filter.mpr ⟨hu, h2⟩)
    omega
  have hsplit := Finset.add_sum_erase (L3 M x) (fun u => d2 M x u - 1) hw
  change d2 M x w - 1 + ∑ u ∈ (L3 M x).erase w, (d2 M x u - 1) = sL3 M x at hsplit
  omega

-- ============================================================
-- Connecting Se0Frame M x w to Se0Wiring.Se0Counts / Se0Valid
-- ============================================================

private lemma grpBranch_wiring_eq (g : ℕ) : Se0Wiring.grpBranch g = grpBranch g := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _ <;> rfl

private lemma grpCap_wiring_eq (g : ℕ) : Se0Wiring.grpCap g = grpCap g := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _ <;> rfl

private noncomputable def countsOfFrame (M : SimpleGraph V) [DecidableRel M.Adj] (x w : V)
    (F : Se0Frame M x w) : Se0Wiring.Se0Counts where
  e := ecnt M x w F
  n := ncnt M x w F
  esym := ecnt_sym x w F

private lemma grpSet_empty_of_gt12 {x w : V} (F : Se0Frame M x w) {g : ℕ} (hg : 12 < g) :
    grpSet M x w F g = ∅ := by
  rcases g with _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | _|_ | n
  all_goals first | omega | rfl

private lemma ecnt_zero_of_gt12_left {x w : V} (F : Se0Frame M x w) {g1 g2 : ℕ} (h : 12 < g1) :
    ecnt M x w F g1 g2 = 0 := by
  unfold ecnt; rw [grpSet_empty_of_gt12 F h]; simp

private lemma ecnt_zero_of_gt12_right {x w : V} (F : Se0Frame M x w) {g1 g2 : ℕ} (h : 12 < g2) :
    ecnt M x w F g1 g2 = 0 := by
  rw [ecnt_sym x w F g1 g2]; exact ecnt_zero_of_gt12_left F h

private def brVert {x w : V} (F : Se0Frame M x w) : ℕ → V
  | 1 => F.z1 | 2 => F.a1 | 3 => F.b1
  | 4 => F.z2 | 5 => F.a2 | 6 => F.b2
  | 7 => F.z3 | 8 => F.a3 | 9 => F.b3
  | 10 => F.c1 | 11 => F.c2 | 12 => F.c3
  | _ => x

private def brPole {x w : V} (F : Se0Frame M x w) : ℕ → V
  | 1 => F.p1 | 2 => F.p2 | 3 => F.p3 | _ => F.p4

private lemma grpSet_eq_C3_br {x w : V} (F : Se0Frame M x w) {g : ℕ} (h1 : 1 ≤ g) (h2 : g ≤ 12) :
    grpSet M x w F g = C3 M x (brVert F g) := by
  interval_cases g <;> rfl

private lemma brPole_mem_L1 {x w : V} (F : Se0Frame M x w) {g : ℕ} (h1 : 1 ≤ g) (h2 : g ≤ 12) :
    brPole F (grpBranch g) ∈ L1 M x := by
  rw [F.hL1]; interval_cases g <;> simp [grpBranch, brPole]

private lemma brVert_mem_B2 {x w : V} (F : Se0Frame M x w) {g : ℕ} (h1 : 1 ≤ g) (h2 : g ≤ 12) :
    brVert F g ∈ B2 M x (brPole F (grpBranch g)) := by
  interval_cases g <;> simp only [brVert, brPole, grpBranch]
  · rw [F.hB1]; simp
  · rw [F.hB1]; simp
  · rw [F.hB1]; simp
  · rw [F.hB2]; simp
  · rw [F.hB2]; simp
  · rw [F.hB2]; simp
  · rw [F.hB3]; simp
  · rw [F.hB3]; simp
  · rw [F.hB3]; simp
  · rw [F.hB4]; simp
  · rw [F.hB4]; simp
  · rw [F.hB4]; simp

private lemma ecnt_same_branch_zero_aux
    (no3 : ¬ cycleGraph 3 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    {x w : V} (F : Se0Frame M x w) {g1 g2 : ℕ}
    (hg1 : g1 ≤ 12) (hg2 : g2 ≤ 12) (hbr : grpBranch g1 = grpBranch g2) :
    ecnt M x w F g1 g2 = 0 := by
  unfold ecnt
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_inter, M.mem_neighborFinset] at hv
  have huv : M.Adj u v := hv.1
  have hv' : v ∈ grpSet M x w F g2 := hv.2
  by_cases h0 : g1 = 0
  · subst h0
    have h02 : g2 = 0 := by interval_cases g2 <;> simp [grpBranch] at hbr ⊢
    subst h02
    simp only [grpSet, mem_singleton] at hu hv'
    subst hu; subst hv'; exact huv.ne rfl
  · have h1a : 1 ≤ g1 := by omega
    have h2a : 1 ≤ g2 := by
      by_contra h20
      have : g2 = 0 := by omega
      subst this; interval_cases g1 <;> simp [grpBranch] at hbr
    rw [grpSet_eq_C3_br F h1a hg1] at hu
    rw [grpSet_eq_C3_br F h2a hg2] at hv'
    have hp : brPole F (grpBranch g1) ∈ L1 M x := brPole_mem_L1 F h1a hg1
    have hy1 : brVert F g1 ∈ B2 M x (brPole F (grpBranch g1)) := brVert_mem_B2 F h1a hg1
    have hy2 : brVert F g2 ∈ B2 M x (brPole F (grpBranch g1)) := hbr ▸ brVert_mem_B2 F h2a hg2
    by_cases h12 : brVert F g1 = brVert F g2
    · rw [← h12] at hv'
      exact no3_to_tri no3 (brVert F g1) u v (mem_filter.mp hu).2.1 huv (mem_filter.mp hv').2.1.symm
    · have hpy1 : M.Adj (brPole F (grpBranch g1)) (brVert F g1) := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy1).2
      have hpy2 : M.Adj (brPole F (grpBranch g1)) (brVert F g2) := (M.mem_neighborFinset _ _).mp (mem_erase.mp hy2).2
      have hy1u : M.Adj (brVert F g1) u := (mem_filter.mp hu).2.1
      have hy2v : M.Adj (brVert F g2) v := (mem_filter.mp hv').2.1
      have huL3 : u ∈ L3 M x := (mem_filter.mp hu).1
      have hvL3 : v ∈ L3 M x := (mem_filter.mp hv').1
      have hy1L2 : brVert F g1 ∈ L2 M x := mem_biUnion.mpr ⟨_, hp, hy1⟩
      have hy2L2 : brVert F g2 ∈ L2 M x := mem_biUnion.mpr ⟨_, hp, hy2⟩
      have hpu : brPole F (grpBranch g1) ≠ u := fun h => (mem_sdiff.mp huL3).2 (mem_union.mpr (Or.inl (h ▸ hp)))
      have hpv : brPole F (grpBranch g1) ≠ v := fun h => (mem_sdiff.mp hvL3).2 (mem_union.mpr (Or.inl (h ▸ hp)))
      have hy1v : brVert F g1 ≠ v := fun h => (mem_sdiff.mp hvL3).2 (mem_union.mpr (Or.inr (h ▸ hy1L2)))
      have hy2u : brVert F g2 ≠ u := fun h => (mem_sdiff.mp huL3).2 (mem_union.mpr (Or.inr (h ▸ hy2L2)))
      exact c5_of_5 no5 hpy1 hy1u huv hy2v.symm hpy2.symm hpu hy1v hy2u.symm hpv.symm (Ne.symm h12)

private lemma se0Valid_of_frame
    (reg : M.IsRegularOfDegree 4)
    (no3 : ¬ cycleGraph 3 ⊑ M) (no4 : ¬ cycleGraph 4 ⊑ M) (no5 : ¬ cycleGraph 5 ⊑ M)
    (no8 : ¬ cycleGraph 8 ⊑ M) (no16 : ¬ cycleGraph 16 ⊑ M)
    {x w : V} (hw : w ∈ L3 M x) (hdw : d2 M x w = 3) (hs : sL3 M x = 2)
    (F : Se0Frame M x w) :
    Se0Wiring.Se0Valid (countsOfFrame M x w F) := by
  have hnsum := Theta333Se0PieceA.se0_L1_nsum reg no3 no4 no5 no8 hw hdw hs F
  have hF2 := Theta333Se0PieceA.se0_L5_F2 reg no3 no4 no5 no8 hw hdw hs F
  have hwzz := Theta333Se0PieceA.se0_L1_w_and_zz reg no3 no4 no5 no8 hw hdw hs F
  refine
    { cap_le := fun g1 g2 => ?_
      wdeg := hwzz.1
      nsum_p1 := fun g h1 h2 => by rw [grpCap_wiring_eq]; exact hnsum.1 g h1 h2
      nsum_p2 := fun g h1 h2 => by rw [grpCap_wiring_eq]; exact hnsum.2.1 g h1 h2
      nsum_p3 := fun g h1 h2 => by rw [grpCap_wiring_eq]; exact hnsum.2.2.1 g h1 h2
      nsum_p4 := fun g h1 h2 => hnsum.2.2.2 g h1 h2
      en_le := fun g1 g2 h1 h2 hbr => ?_
      iso := fun g1 g2 g3 h1 h1' h2 h2' h3 h3' hne hsib hbr => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hsib hbr
        exact Theta333Se0PieceA.se0_L2_iso reg no3 no4 no5 no8 hw hdw hs F g1 g2 g3 h1 h1' h2 h2' h3 h3' hne hsib hbr
      ubr := fun y1 y2 h1 h1' h2 h2' hlt hsib => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hsib
        have h := Theta333Se0PieceA.se0_L3_ubr reg no3 no4 no5 no8 hw hdw hs F y1 y2 h1 h1' h2 h2' hlt hsib
        have heq : ∀ yp, (countsOfFrame M x w F).b y1 y2 yp = bcnt M x w F y1 y2 yp := fun _ => rfl
        simpa only [grpBranch_wiring_eq, heq] using h
      F1 := fun g zi zj h1 h2 hn1 hn4 hn7 hzi hzj hne hbi hbj => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hbi hbj
        exact Theta333Se0PieceA.se0_L5_F1 reg no3 no4 no5 no8 hw hdw hs F g zi zj h1 h2 ⟨hn1, hn4, hn7⟩ hzi hzj hne hbi hbj
      F2a := hF2.1
      F2b := hF2.2
      F3a := fun yi cm uj uk hyi hcm1 hcm2 huj1 huj2 huk1 huk2 hji hki hjk => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hji hki hjk
        exact Theta333Se0PieceB.se0_L5_F3a reg no3 no4 no5 no8 no16 hw hdw hs F
          yi cm uj uk hyi ⟨hcm1, hcm2⟩ ⟨huj1, huj2⟩ ⟨huk1, huk2⟩ hji hki hjk
      F3bc := fun yi yp cm uj hyi hcm1 hcm2 hyp1 hyp2 hsib hne huj hji => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hsib hji
        exact Theta333Se0PieceB.se0_L5_F3bc reg no3 no4 no5 no8 no16 hw hdw hs F
          yi yp cm uj hyi ⟨hcm1, hcm2⟩ ⟨hyp1, hyp2⟩ hsib hne huj hji
      F3d := fun yi cm uj cm' hyi hcm1 hcm2 hcm1' hcm2' hne huj1 huj2 hji => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hji
        exact Theta333Se0PieceB.se0_L5_F3d reg no3 no4 no5 no8 no16 hw hdw hs F
          yi cm uj cm' hyi ⟨hcm1, hcm2⟩ ⟨hcm1', hcm2'⟩ hne ⟨huj1, huj2⟩ hji
      F4 := fun zi cm yi yj hzi hcm1 hcm2 hyi hsib hyj hji => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hsib hji
        exact Theta333Se0PieceB.se0_L5_F4 reg no3 no4 no5 no8 no16 hw hdw hs F
          zi cm yi yj hzi ⟨hcm1, hcm2⟩ hyi hsib hyj hji
      B1 := fun yi ypi zj aj bj zk hyi hypi hsibi hnei hzj haj hbj hsibja hsibjb hnej hzk hij hik hjk => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hsibi hsibja hsibjb hij hik hjk
        have hypi' : 1 ≤ ypi ∧ ypi ≤ 9 := by rcases hypi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact Theta333Se0PieceB_L6.se0_L6_B1 reg no3 no4 no5 no8 no16 hw hdw hs F
          yi ypi zj aj bj zk hyi hypi' hsibi hnei hzj haj hbj hsibja hsibjb hnej hzk hij.symm hik.symm hjk
      B2 := fun yi zj yj zk ak hyi hzj hyj hsibj hzk hak hsibk hij hik hjk => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hsibj hsibk hij hik hjk
        exact Theta333Se0PieceB_L6.se0_L6_B2 reg no3 no4 no5 no8 no16 hw hdw hs F
          yi zj yj zk ak hyi hzj hyj hsibj hzk hak hsibk hij.symm hik.symm hjk
      W := fun yi yj zk yk hyi hyj hzk hyk hsibk hij hik hjk => by
        rw [grpBranch_wiring_eq, grpBranch_wiring_eq] at hsibk hij hik hjk
        have h := Theta333Se0PieceB_L6.se0_L6_W reg no3 no4 no5 no8 no16 hw hdw hs F
          yi yj zk yk hyi hyj hzk hyk hsibk hij.symm hik.symm hjk.symm
        unfold ewcnt at h
        change xcnt M x w F zk yi + xcnt M x w F yi yj + xcnt M x w F yj yk +
          ecnt M x w F 0 10 + ecnt M x w F 0 11 + ecnt M x w F 0 12 ≤ 3
        omega }
  · rw [grpCap_wiring_eq, grpCap_wiring_eq]
    by_cases h1 : g1 ≤ 12
    · by_cases h2 : g2 ≤ 12
      · by_cases hbr : grpBranch g1 = grpBranch g2
        · change ecnt M x w F g1 g2 ≤ _
          rw [ecnt_same_branch_zero_aux no3 no5 F h1 h2 hbr]; exact Nat.zero_le _
        · exact Theta333Se0PieceA.se0_L1_cap_le reg no3 no4 no5 no8 hw hdw hs F g1 g2 h1 h2 hbr
      · change ecnt M x w F g1 g2 ≤ _
        rw [ecnt_zero_of_gt12_right F (by omega)]; exact Nat.zero_le _
    · change ecnt M x w F g1 g2 ≤ _
      rw [ecnt_zero_of_gt12_left F (by omega)]; exact Nat.zero_le _
  · rw [grpBranch_wiring_eq] at hbr ⊢
    by_cases hg2 : g2 ≤ 12
    · exact Theta333Se0PieceA.se0_L1_en_le reg no3 no4 no5 no8 hw hdw hs F g1 g2 h1 h2 hg2 hbr
    · change ecnt M x w F g1 g2 ≤ _
      rw [ecnt_zero_of_gt12_right F (by omega)]; exact Nat.zero_le _

-- Fast block-wise sum equalities between Se0Wiring.fFull/f2a and Theta333Se0Bridge.fFull/f2a
private lemma br_sum_split (g : ℕ → ℕ) (a b : ℕ) :
    ∑ i ∈ Finset.range (a + b), g i = (∑ i ∈ Finset.range a, g i) + ∑ i ∈ Finset.range b, g (a + i) :=
  Finset.sum_range_add g a b

private lemma br_sum_9 (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range 9, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]

private lemma br_sum_6 (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range 6, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]

private lemma sum54_wiring_eq {x w : V} (F : Se0Frame M x w) :
    ∑ i ∈ Finset.range 54, Se0Wiring.fFull (countsOfFrame M x w F) i =
    ∑ i ∈ Finset.range 54, fFull M x w F i := by
  have split : ∀ g : ℕ → ℕ, ∑ i ∈ Finset.range 54, g i =
      (∑ i ∈ Finset.range 9, g i) + (∑ i ∈ Finset.range 9, g (9 + i)) +
      (∑ i ∈ Finset.range 9, g (18 + i)) + (∑ i ∈ Finset.range 9, g (27 + i)) +
      (∑ i ∈ Finset.range 9, g (36 + i)) + (∑ i ∈ Finset.range 9, g (45 + i)) := fun g => by
    have s1 : ∑ i ∈ Finset.range 54, g i = (∑ i ∈ Finset.range 45, g i) + ∑ i ∈ Finset.range 9, g (45 + i) := br_sum_split g 45 9
    have s2 : ∑ i ∈ Finset.range 45, g i = (∑ i ∈ Finset.range 36, g i) + ∑ i ∈ Finset.range 9, g (36 + i) := br_sum_split g 36 9
    have s3 : ∑ i ∈ Finset.range 36, g i = (∑ i ∈ Finset.range 27, g i) + ∑ i ∈ Finset.range 9, g (27 + i) := br_sum_split g 27 9
    have s4 : ∑ i ∈ Finset.range 27, g i = (∑ i ∈ Finset.range 18, g i) + ∑ i ∈ Finset.range 9, g (18 + i) := br_sum_split g 18 9
    have s5 : ∑ i ∈ Finset.range 18, g i = (∑ i ∈ Finset.range 9, g i) + ∑ i ∈ Finset.range 9, g (9 + i) := br_sum_split g 9 9
    omega
  rw [split, split]
  have b1 : ∑ i ∈ Finset.range 9, Se0Wiring.fFull (countsOfFrame M x w F) i = ∑ i ∈ Finset.range 9, fFull M x w F i := by rw [br_sum_9, br_sum_9]; rfl
  have b2 : ∑ i ∈ Finset.range 9, Se0Wiring.fFull (countsOfFrame M x w F) (9 + i) = ∑ i ∈ Finset.range 9, fFull M x w F (9 + i) := by rw [br_sum_9, br_sum_9]; rfl
  have b3 : ∑ i ∈ Finset.range 9, Se0Wiring.fFull (countsOfFrame M x w F) (18 + i) = ∑ i ∈ Finset.range 9, fFull M x w F (18 + i) := by rw [br_sum_9, br_sum_9]; rfl
  have b4 : ∑ i ∈ Finset.range 9, Se0Wiring.fFull (countsOfFrame M x w F) (27 + i) = ∑ i ∈ Finset.range 9, fFull M x w F (27 + i) := by rw [br_sum_9, br_sum_9]; rfl
  have b5 : ∑ i ∈ Finset.range 9, Se0Wiring.fFull (countsOfFrame M x w F) (36 + i) = ∑ i ∈ Finset.range 9, fFull M x w F (36 + i) := by rw [br_sum_9, br_sum_9]; rfl
  have b6 : ∑ i ∈ Finset.range 9, Se0Wiring.fFull (countsOfFrame M x w F) (45 + i) = ∑ i ∈ Finset.range 9, fFull M x w F (45 + i) := by rw [br_sum_9, br_sum_9]; rfl
  omega

private lemma sum24_wiring_eq {x w : V} (F : Se0Frame M x w) :
    ∑ i ∈ Finset.range 24, Se0Wiring.f2a (countsOfFrame M x w F) i =
    ∑ i ∈ Finset.range 24, f2a M x w F i := by
  have split : ∀ g : ℕ → ℕ, ∑ i ∈ Finset.range 24, g i =
      (∑ i ∈ Finset.range 9, g i) + (∑ i ∈ Finset.range 9, g (9 + i)) +
      (∑ i ∈ Finset.range 6, g (18 + i)) := fun g => by
    have s1 : ∑ i ∈ Finset.range 24, g i = (∑ i ∈ Finset.range 18, g i) + ∑ i ∈ Finset.range 6, g (18 + i) := br_sum_split g 18 6
    have s2 : ∑ i ∈ Finset.range 18, g i = (∑ i ∈ Finset.range 9, g i) + ∑ i ∈ Finset.range 9, g (9 + i) := br_sum_split g 9 9
    omega
  rw [split, split]
  have a1 : ∑ i ∈ Finset.range 9, Se0Wiring.f2a (countsOfFrame M x w F) i = ∑ i ∈ Finset.range 9, f2a M x w F i := by rw [br_sum_9, br_sum_9]; rfl
  have a2 : ∑ i ∈ Finset.range 9, Se0Wiring.f2a (countsOfFrame M x w F) (9 + i) = ∑ i ∈ Finset.range 9, f2a M x w F (9 + i) := by rw [br_sum_9, br_sum_9]; rfl
  have a3 : ∑ i ∈ Finset.range 6, Se0Wiring.f2a (countsOfFrame M x w F) (18 + i) = ∑ i ∈ Finset.range 6, f2a M x w F (18 + i) := by rw [br_sum_6, br_sum_6]; rfl
  omega


set_option maxHeartbeats 400000 in
private lemma f2a_01_wiring {x w : V} (F : Se0Frame M x w) (v : ℕ) (hv : (24 ≤ v ∧ v < 72) ∨ 90 ≤ v) :
    Se0Wiring.f2aP (countsOfFrame M x w F).e (countsOfFrame M x w F).n v = 0 ∨
    Se0Wiring.f2aP (countsOfFrame M x w F).e (countsOfFrame M x w F).n v = 1 := by
  have hx : ∀ a b, Se0Wiring.sx (countsOfFrame M x w F).e a b = 0 ∨ Se0Wiring.sx (countsOfFrame M x w F).e a b = 1 := fun a b => by
    unfold Se0Wiring.sx; split_ifs <;> simp
  have hh : ∀ a b, Se0Wiring.sh (countsOfFrame M x w F).e a b = 0 ∨ Se0Wiring.sh (countsOfFrame M x w F).e a b = 1 := fun a b => by
    unfold Se0Wiring.sh; split_ifs <;> simp
  have hb : ∀ a b c, Se0Wiring.sb (countsOfFrame M x w F).e a b c = 0 ∨ Se0Wiring.sb (countsOfFrame M x w F).e a b c = 1 := fun a b c => by
    unfold Se0Wiring.sb; split_ifs <;> simp
  unfold Se0Wiring.f2aP
  split <;> first | exact Or.inl rfl | exact hx _ _ | exact hh _ _ | exact hb _ _ _ | omega


end Theta333Se0Bridge

def H1 : Prop :=
  ∀ (e n : Nat → Nat → Nat), Se0Wiring.se0ValidP e n →
    let f := Se0Wiring.fFullP e n
    ((f 70 = 1) ∨
     (f 70 = 0 ∧ f 71 = 0 ∧ f 72 = 0 ∧ f 79 = 0 ∧ f 80 = 0 ∧ f 81 = 0 ∧ f 90 = 0 ∧ f 91 = 0 ∧ f 92 = 0 ∧ f 96 = 0 ∧ f 97 = 0 ∧ f 98 = 0 ∧ f 102 = 0 ∧ f 103 = 0 ∧ f 104 = 0 ∧ f 105 = 0 ∧ f 106 = 0 ∧ f 107 = 0 ∧ f 61 = 1 ∧ f 88 = 0 ∧ f 89 = 0 ∧ f 94 = 0 ∧ f 95 = 0) ∨
     (f 70 = 0 ∧ f 71 = 0 ∧ f 72 = 0 ∧ f 79 = 0 ∧ f 80 = 0 ∧ f 81 = 0 ∧ f 90 = 0 ∧ f 91 = 0 ∧ f 92 = 0 ∧ f 96 = 0 ∧ f 97 = 0 ∧ f 98 = 0 ∧ f 102 = 0 ∧ f 103 = 0 ∧ f 104 = 0 ∧ f 105 = 0 ∧ f 106 = 0 ∧ f 107 = 0 ∧ f 61 = 1 ∧ f 88 = 1) ∨
     (f 61 = 0 ∧ f 62 = 0 ∧ f 63 = 0 ∧ f 70 = 0 ∧ f 71 = 0 ∧ f 72 = 0 ∧ f 79 = 0 ∧ f 80 = 0 ∧ f 81 = 0 ∧ f 84 = 0 ∧ f 85 = 0 ∧ f 86 = 0 ∧ f 90 = 0 ∧ f 91 = 0 ∧ f 92 = 0 ∧ f 96 = 0 ∧ f 97 = 0 ∧ f 98 = 0 ∧ f 99 = 0 ∧ f 100 = 0 ∧ f 101 = 0 ∧ f 102 = 0 ∧ f 103 = 0 ∧ f 104 = 0 ∧ f 105 = 0 ∧ f 106 = 0 ∧ f 107 = 0 ∧ f 201 = 0 ∧ f 202 = 0 ∧ f 203 = 0 ∧ f 204 = 0 ∧ f 208 = 0 ∧ f 209 = 0 ∧ f 210 = 0 ∧ f 211 = 0 ∧ f 224 = 0 ∧ f 225 = 0 ∧ f 226 = 0 ∧ f 227 = 0 ∧ f 231 = 0 ∧ f 232 = 0 ∧ f 233 = 0 ∧ f 234 = 0 ∧ f 247 = 0 ∧ f 248 = 0 ∧ f 249 = 0 ∧ f 250 = 0 ∧ f 254 = 0 ∧ f 255 = 0 ∧ f 256 = 0 ∧ f 257 = 0 ∧ f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0)) →
    ∑ i ∈ Finset.range 54, f i ≤ 13

def H2 : Prop :=
  ∀ (e n : Nat → Nat → Nat), Se0Wiring.se0ValidP e n →
    let f := Se0Wiring.f2aP e n
    ((e 0 10 + e 0 11 + e 0 12) = 0 ∧ f 104 = 1 ∧ f 28 = 1 ∧ f 29 = 1) →
    (∀ v, (24 ≤ v ∧ v < 72) ∨ 90 ≤ v → f v = 0 ∨ f v = 1) →
    ∑ i ∈ Finset.range 24, f i ≤ 13

def H3 : Prop :=
  ∀ (e n : Nat → Nat → Nat), Se0Wiring.se0ValidP e n →
    let f := Se0Wiring.f2aP e n
    ((e 0 10 + e 0 11 + e 0 12) = 1 ∧ f 104 = 1 ∧ f 28 = 1 ∧ f 29 = 1) →
    (∀ v, (24 ≤ v ∧ v < 72) ∨ 90 ≤ v → f v = 0 ∨ f v = 1) →
    ∑ i ∈ Finset.range 24, f i ≤ 12

def H4 : Prop :=
  ∀ (e n : Nat → Nat → Nat), Se0Wiring.se0ValidP e n →
    let f := Se0Wiring.f2aP e n
    ((e 0 10 + e 0 11 + e 0 12) = 1 ∧ f 90 = 0 ∧ f 91 = 0 ∧ f 92 = 0 ∧ f 93 = 0 ∧ f 94 = 0 ∧ f 95 = 0 ∧ f 96 = 0 ∧ f 97 = 0 ∧ f 104 = 0 ∧ f 105 = 0 ∧ f 106 = 0 ∧ f 107 = 0 ∧ f 108 = 0 ∧ f 109 = 0 ∧ f 110 = 0 ∧ f 111 = 0 ∧ f 118 = 0 ∧ f 119 = 0 ∧ f 120 = 0 ∧ f 121 = 0 ∧ f 122 = 0 ∧ f 123 = 0 ∧ f 124 = 0 ∧ f 125 = 0) →
    (∀ v, (24 ≤ v ∧ v < 72) ∨ 90 ≤ v → f v = 0 ∨ f v = 1) →
    ∑ i ∈ Finset.range 24, f i ≤ 12

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  intro V _ M _ reg tri no4 no5 no8 no16 x w
  dsimp only
  intro hw hdw hse0
  have no3 : ¬ cycleGraph 3 ⊑ M := Theta333Se0Bridge.tri_to_no3 tri
  have hs : sL3 M x = 2 := Theta333Se0Bridge.sL3_eq_two_of_E_coll_zero hw hdw hse0
  obtain ⟨F0⟩ := Theta333Se0PieceCJay.exists_se0Frame reg no3 no4 hw hdw
  have hew0 : Theta333Se0Bridge.ewcnt M x w F0 ≤ 1 :=
    (Theta333Se0PieceA.se0_L1_w_and_zz reg no3 no4 no5 no8 hw hdw hs F0).1
  obtain ⟨F, hF⟩ := Theta333Se0Bridge.hWLOG_of_frame F0 hew0
  have htwo := Theta333Se0Bridge.hTwoE3 reg no3 no4 no5 hw hdw hs F
  have hV : Se0Wiring.Se0Valid (Theta333Se0Bridge.countsOfFrame M x w F) :=
    Theta333Se0Bridge.se0Valid_of_frame reg no3 no4 no5 no8 no16 hw hdw hs F
  have hVP : Se0Wiring.se0ValidP (Theta333Se0Bridge.countsOfFrame M x w F).e (Theta333Se0Bridge.countsOfFrame M x w F).n :=
    Se0Wiring.se0ValidP_of_Se0Valid _ hV
  have h54 := Theta333Se0Bridge.sum54_wiring_eq F
  have h24 := Theta333Se0Bridge.sum24_wiring_eq F
  rcases hF with hc | hc | hc | hc | ⟨hc4, hc | hc | hc⟩
  · have h13 : ∑ i ∈ Finset.range 54, Se0Wiring.fFullP (Theta333Se0Bridge.countsOfFrame M x w F).e (Theta333Se0Bridge.countsOfFrame M x w F).n i ≤ 13 :=
      h1 _ _ hVP (Or.inl hc)
    change ∑ i ∈ Finset.range 54, Se0Wiring.fFull (Theta333Se0Bridge.countsOfFrame M x w F) i ≤ 13 at h13
    change two_e3 M x ≤ 26
    omega
  · have h13 : ∑ i ∈ Finset.range 54, Se0Wiring.fFullP (Theta333Se0Bridge.countsOfFrame M x w F).e (Theta333Se0Bridge.countsOfFrame M x w F).n i ≤ 13 :=
      h1 _ _ hVP (Or.inr (Or.inl hc))
    change ∑ i ∈ Finset.range 54, Se0Wiring.fFull (Theta333Se0Bridge.countsOfFrame M x w F) i ≤ 13 at h13
    change two_e3 M x ≤ 26
    omega
  · have h13 : ∑ i ∈ Finset.range 54, Se0Wiring.fFullP (Theta333Se0Bridge.countsOfFrame M x w F).e (Theta333Se0Bridge.countsOfFrame M x w F).n i ≤ 13 :=
      h1 _ _ hVP (Or.inr (Or.inr (Or.inl hc)))
    change ∑ i ∈ Finset.range 54, Se0Wiring.fFull (Theta333Se0Bridge.countsOfFrame M x w F) i ≤ 13 at h13
    change two_e3 M x ≤ 26
    omega
  · have h13 : ∑ i ∈ Finset.range 54, Se0Wiring.fFullP (Theta333Se0Bridge.countsOfFrame M x w F).e (Theta333Se0Bridge.countsOfFrame M x w F).n i ≤ 13 :=
      h1 _ _ hVP (Or.inr (Or.inr (Or.inr hc)))
    change ∑ i ∈ Finset.range 54, Se0Wiring.fFull (Theta333Se0Bridge.countsOfFrame M x w F) i ≤ 13 at h13
    change two_e3 M x ≤ 26
    omega
  · have h12 : ∑ i ∈ Finset.range 24, Se0Wiring.f2aP (Theta333Se0Bridge.countsOfFrame M x w F).e (Theta333Se0Bridge.countsOfFrame M x w F).n i ≤ 12 :=
      h4 _ _ hVP hc (Theta333Se0Bridge.f2a_01_wiring F)
    change ∑ i ∈ Finset.range 24, Se0Wiring.f2a (Theta333Se0Bridge.countsOfFrame M x w F) i ≤ 12 at h12
    have hsp := Theta333Se0Bridge.hCase2aSplit F hc4
    have hew := hc.1
    change two_e3 M x ≤ 26
    omega
  · have h13 : ∑ i ∈ Finset.range 24, Se0Wiring.f2aP (Theta333Se0Bridge.countsOfFrame M x w F).e (Theta333Se0Bridge.countsOfFrame M x w F).n i ≤ 13 :=
      h2 _ _ hVP hc (Theta333Se0Bridge.f2a_01_wiring F)
    change ∑ i ∈ Finset.range 24, Se0Wiring.f2a (Theta333Se0Bridge.countsOfFrame M x w F) i ≤ 13 at h13
    have hsp := Theta333Se0Bridge.hCase2aSplit F hc4
    have hew := hc.1
    change two_e3 M x ≤ 26
    omega
  · have h12 : ∑ i ∈ Finset.range 24, Se0Wiring.f2aP (Theta333Se0Bridge.countsOfFrame M x w F).e (Theta333Se0Bridge.countsOfFrame M x w F).n i ≤ 12 :=
      h3 _ _ hVP hc (Theta333Se0Bridge.f2a_01_wiring F)
    change ∑ i ∈ Finset.range 24, Se0Wiring.f2a (Theta333Se0Bridge.countsOfFrame M x w F) i ≤ 12 at h12
    have hsp := Theta333Se0Bridge.hCase2aSplit F hc4
    have hew := hc.1
    change two_e3 M x ≤ 26
    omega

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

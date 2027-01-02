import OMAReductions.R_arxiv_2007_06066_R2
import Mathlib

open OMA.S_arxiv_2007_06066 SimpleGraph

namespace OMA.P_arxiv_2007_06066_R2

lemma add_leaf {V : Type} (G : SimpleGraph V) (x y : V)
    (ha : G.IsAcyclic) (hi : ∀ z, ¬ G.Adj x z) (hne : x ≠ y) :
    (G ⊔ SimpleGraph.edge x y).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
  refine ⟨ha, ?_⟩
  rintro ⟨p⟩
  cases p with
  | nil => exact Or.inl rfl
  | cons h _ => exact (hi _ h).elim

def Linear {V : Type} (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ v, (G.neighborSet v).ncard ≤ 2

lemma edge_neighbors {V : Type} (G : SimpleGraph V) (x y z : V) (hne : x ≠ y) :
    (G ⊔ SimpleGraph.edge x y).neighborSet z =
      G.neighborSet z ∪ {w | (z = x ∧ w = y) ∨ (z = y ∧ w = x)} := by
  ext w
  simp [SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj, Sym2.eq_iff]
  <;> grind

lemma linear_add {V : Type} [Finite V] (G : SimpleGraph V) (x y : V)
    (hl : Linear G) (hi : ∀ z, ¬ G.Adj x z) (hne : x ≠ y)
    (hy : (G.neighborSet y).ncard ≤ 1) : Linear (G ⊔ SimpleGraph.edge x y) := by
  refine ⟨add_leaf G x y hl.1 hi hne, ?_⟩
  intro z
  rw [edge_neighbors G x y z hne]
  by_cases hx : z = x
  · subst z
    have hempty : G.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem hi
    simp [hempty, hne]
  by_cases hz : z = y
  · subst z
    simp only [hx, false_and, true_and, or_false, false_or, Set.setOf_eq_eq_singleton]
    have h := Set.ncard_union_le (G.neighborSet y) {x}
    simp only [Set.ncard_singleton] at h
    omega
  simpa [hx, hz] using hl.2 z

def Split {V : Type} (G : SimpleGraph V) (s : Finset V) (A B : SimpleGraph V) : Prop :=
  Linear A ∧ Linear B ∧ ∀ x y,
    ((A.Adj x y ∨ B.Adj x y) ↔ G.Adj x y ∧ x ∈ s ∧ y ∈ s) ∧
    ¬ (A.Adj x y ∧ B.Adj x y)

lemma Split.swap {V : Type} {G A B : SimpleGraph V} {s : Finset V}
    (h : Split G s A B) : Split G s B A := by
  refine ⟨h.2.1, h.1, fun x y => ?_⟩
  have := h.2.2 x y
  tauto

lemma Split.isolated {V : Type} {G A B : SimpleGraph V} {s : Finset V}
    (h : Split G s A B) {v : V} (hv : v ∉ s) : ∀ w, ¬ A.Adj v w := by
  intro w hw
  exact hv (((h.2.2 v w).1.mp (Or.inl hw)).2.1)

lemma Split.capacity {n : ℕ} {G A B : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Finset (Fin n)} (h : Split G s A B) (hm : G.maxDegree ≤ 3)
    {v x : Fin n} (hv : v ∉ s) (hx : G.Adj v x) :
    (A.neighborSet x).ncard + (B.neighborSet x).ncard ≤ 2 := by
  have hd : Disjoint (A.neighborSet x) (B.neighborSet x) := by
    rw [Set.disjoint_left]
    exact fun y ha hb => (h.2.2 x y).2 ⟨ha, hb⟩
  have hnot : v ∉ A.neighborSet x ∪ B.neighborSet x := by
    intro hw
    exact hv ((h.2.2 x v).1.mp hw).2.2
  have hs : insert v (A.neighborSet x ∪ B.neighborSet x) ⊆ G.neighborSet x := by
    rintro y (rfl | hy)
    · exact hx.symm
    · exact ((h.2.2 x y).1.mp hy).1
  have hh := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hnot, Set.ncard_union_eq hd] at hh
  have heq : (G.neighborSet x).ncard = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  have hle := G.degree_le_maxDegree x
  omega

lemma sup_edge_adj_iff {V : Type} (G : SimpleGraph V) {x y : V} (hne : x ≠ y)
    (a b : V) : (G ⊔ SimpleGraph.edge x y).Adj a b ↔
      G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  change b ∈ (G ⊔ SimpleGraph.edge x y).neighborSet a ↔ _
  rw [edge_neighbors G x y a hne]
  rfl

lemma linear_fork {V : Type} [Finite V] (A : SimpleGraph V) (v x y : V)
    (hl : Linear A) (hi : ∀ z, ¬ A.Adj v z)
    (hx : (A.neighborSet x).ncard = 0) (hy : (A.neighborSet y).ncard = 0)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    Linear (A ⊔ SimpleGraph.edge v x ⊔ SimpleGraph.edge y v) := by
  have hfirst := linear_add A v x hl hi hvx (by omega)
  apply linear_add _ y v hfirst _ hvy.symm
  · rw [edge_neighbors A v x v hvx]
    have hempty : A.neighborSet v = ∅ := Set.eq_empty_of_forall_notMem hi
    simp [hempty, hvx]
  · intro z hz
    rw [sup_edge_adj_iff A hvx] at hz
    have hy' : A.neighborSet y = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hy
    have hno : ¬ A.Adj y z := by
      change z ∉ A.neighborSet y
      simp [hy']
    grind

lemma Split.insert_two {n : ℕ} {G A B : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Finset (Fin n)} (h : Split G s A B) (hm : G.maxDegree ≤ 3)
    {v x y : Fin n} (hv : v ∉ s) (hx : G.Adj v x) (hy : G.Adj v y)
    (hxy : x ≠ y) (hN : ∀ w, (G.Adj v w ∧ w ∈ s) ↔ w = x ∨ w = y) :
    ∃ C D, Split G (insert v s) C D := by
  have hvx := G.ne_of_adj hx
  have hvy := G.ne_of_adj hy
  have hcross : ∀ C D : SimpleGraph (Fin n), Split G s C D →
      (C.neighborSet x).ncard ≤ 1 → (D.neighborSet y).ncard ≤ 1 →
      ∃ C' D', Split G (insert v s) C' D' := by
    intro C D hs hcx hdy
    refine ⟨C ⊔ SimpleGraph.edge v x, D ⊔ SimpleGraph.edge v y,
      linear_add C v x hs.1 (hs.isolated hv) hvx hcx,
      linear_add D v y hs.2.1 (hs.swap.isolated hv) hvy hdy, ?_⟩
    intro a b
    rw [sup_edge_adj_iff C hvx, sup_edge_adj_iff D hvy]
    simp only [Finset.mem_insert]
    have hab := hs.2.2 a b
    have ha := hN a
    have hb := hN b
    have hsym : G.Adj a v ↔ G.Adj v a := G.adj_comm a v
    have hirr : ¬ G.Adj v v := G.loopless.irrefl v
    grind
  have hboth : ∀ C D : SimpleGraph (Fin n), Split G s C D →
      (C.neighborSet x).ncard = 0 → (C.neighborSet y).ncard = 0 →
      ∃ C' D', Split G (insert v s) C' D' := by
    intro C D hs hcx hcy
    refine ⟨C ⊔ SimpleGraph.edge v x ⊔ SimpleGraph.edge y v, D,
      linear_fork C v x y hs.1 (hs.isolated hv) hcx hcy hvx hvy hxy,
      hs.2.1, ?_⟩
    intro a b
    rw [sup_edge_adj_iff _ hvy.symm, sup_edge_adj_iff C hvx]
    simp only [Finset.mem_insert]
    have hab := hs.2.2 a b
    have ha := hN a
    have hb := hN b
    have hsym : G.Adj a v ↔ G.Adj v a := G.adj_comm a v
    have hirr : ¬ G.Adj v v := G.loopless.irrefl v
    grind
  have hcapx := h.capacity hm hv hx
  have hcapy := h.capacity hm hv hy
  by_cases hax : (A.neighborSet x).ncard ≤ 1
  · by_cases hby : (B.neighborSet y).ncard ≤ 1
    · exact hcross A B h hax hby
    · by_cases hbx : (B.neighborSet x).ncard ≤ 1
      · exact hcross B A h.swap hbx (by omega)
      · exact hboth A B h (by omega) (by omega)
  · by_cases hay : (A.neighborSet y).ncard ≤ 1
    · exact hcross B A h.swap (by omega) hay
    · exact hboth B A h.swap (by omega) (by omega)

lemma Split.insert_one {n : ℕ} {G A B : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {s : Finset (Fin n)} (h : Split G s A B) (hm : G.maxDegree ≤ 3)
    {v x : Fin n} (hv : v ∉ s) (hx : G.Adj v x)
    (hN : ∀ w, (G.Adj v w ∧ w ∈ s) ↔ w = x) :
    ∃ C D, Split G (insert v s) C D := by
  have hvx := G.ne_of_adj hx
  have hext : ∀ C D : SimpleGraph (Fin n), Split G s C D →
      (C.neighborSet x).ncard ≤ 1 → ∃ C' D', Split G (insert v s) C' D' := by
    intro C D hs hcx
    refine ⟨C ⊔ SimpleGraph.edge v x, D,
      linear_add C v x hs.1 (hs.isolated hv) hvx hcx, hs.2.1, ?_⟩
    intro a b
    rw [sup_edge_adj_iff C hvx]
    simp only [Finset.mem_insert]
    have hab := hs.2.2 a b
    have ha := hN a
    have hb := hN b
    have hsym := G.adj_comm a v
    have hirr : ¬ G.Adj v v := G.loopless.irrefl v
    grind
  have hcap := h.capacity hm hv hx
  by_cases ha : (A.neighborSet x).ncard ≤ 1
  · exact hext A B h ha
  · exact hext B A h.swap (by omega)

lemma exists_split {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (hm : G.maxDegree ≤ 3) (s : Finset (Fin n)) :
    ∃ A B, Split G s A B := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v, hvs, hd⟩ := hdeg s hs
      let t := s.erase v
      have hv : v ∉ t := Finset.notMem_erase _ _
      obtain ⟨A, B, h⟩ := ih t (Finset.erase_ssubset hvs)
      have heq : insert v t = s := Finset.insert_erase hvs
      let N := t.filter (G.Adj v)
      have hcard : N.card ≤ 2 := by
        apply le_trans _ hd
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      have hmem : ∀ w, (G.Adj v w ∧ w ∈ t) ↔ w ∈ N := by
        intro w
        simp [N, and_comm]
      rw [← heq]
      have hcases : N.card = 0 ∨ N.card = 1 ∨ N.card = 2 := by omega
      rcases hcases with hzero | hone | htwo
      · have hempty := Finset.card_eq_zero.mp hzero
        refine ⟨A, B, h.1, h.2.1, ?_⟩
        intro a b
        have hab := h.2.2 a b
        have ha := hmem a
        have hb := hmem b
        rw [hempty] at ha hb
        simp only [Finset.notMem_empty, iff_false] at ha hb
        simp only [Finset.mem_insert]
        have hsym := G.adj_comm a v
        have hirr : ¬ G.Adj v v := G.loopless.irrefl v
        grind
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hone
        have hN : ∀ w, (G.Adj v w ∧ w ∈ t) ↔ w = x := by
          intro w
          rw [hmem, hx, Finset.mem_singleton]
        exact h.insert_one hm hv ((hN x).mpr rfl).1 hN
      · obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp htwo
        have hN : ∀ w, (G.Adj v w ∧ w ∈ t) ↔ w = x ∨ w = y := by
          intro w
          rw [hmem, hpair, Finset.mem_insert, Finset.mem_singleton]
        exact h.insert_two hm hv ((hN x).mpr (Or.inl rfl)).1
          ((hN y).mpr (Or.inr rfl)).1 hxy hN
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      have hl : Linear (⊥ : SimpleGraph (Fin n)) := by
        refine ⟨SimpleGraph.isAcyclic_bot, ?_⟩
        intro v
        simp
      exact ⟨⊥, ⊥, hl, hl, by simp⟩

lemma Split.coloring {n : ℕ} {G A B : SimpleGraph (Fin n)}
    (h : Split G Finset.univ A B) : ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c := by
  classical
  let c : Sym2 (Fin n) → Fin 2 := fun e => if e ∈ A.edgeSet then 0 else 1
  have hA : colorClass G c 0 = A := by
    ext x y
    have hab := h.2.2 x y
    simp only [Finset.mem_univ, and_true] at hab
    have hne := G.ne_of_adj (a := x) (b := y)
    simp only [colorClass, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq,
      SimpleGraph.mem_edgeSet, c]
    by_cases ha : A.Adj x y <;> simp [ha] <;> grind
  have hB : colorClass G c 1 = B := by
    ext x y
    have hab := h.2.2 x y
    simp only [Finset.mem_univ, and_true] at hab
    have hne := G.ne_of_adj (a := x) (b := y)
    simp only [colorClass, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq,
      SimpleGraph.mem_edgeSet, c]
    by_cases ha : A.Adj x y <;> simp [ha] <;> grind
  refine ⟨c, ?_⟩
  intro i
  fin_cases i
  · change Linear (colorClass G c 0)
    rw [hA]
    exact h.1
  · change Linear (colorClass G c 1)
    rw [hB]
    exact h.2.1

end OMA.P_arxiv_2007_06066_R2

open OMA.P_arxiv_2007_06066_R2 in
theorem OMA.solution : OMA.R_arxiv_2007_06066_R2.H1 := by
  unfold OMA.R_arxiv_2007_06066_R2.H1
  intro n G inst hdeg hmax hn hv hE
  obtain ⟨A, B, h⟩ := exists_split G hdeg hmax.le Finset.univ
  exact h.coloring
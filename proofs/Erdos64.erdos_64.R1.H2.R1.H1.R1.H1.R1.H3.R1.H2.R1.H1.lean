import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
# Every edge lies in a pentagon below the cubic girth-six Moore bound

The two depth-two trees growing away from an edge have seven vertices each.
Coincidences within a tree create a triangle or square. If there is no
pentagon through the edge, the trees are disjoint.
-/

-- Step Erdos64.erdos_64.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1
-- Credit: @sashaMSU

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro V G _ _ _ bound _ reg _ tri sq _ bad
  obtain ⟨a, b, ab, no⟩ := bad
  let kids := fun x y => (G.neighborFinset x).erase y
  let side := fun x y => insert x (kids x y ∪ (kids x y).biUnion fun u => kids u x)
  have mem : ∀ x y u, u ∈ kids x y ↔ u ≠ y ∧ G.Adj x u := by
    intro x y u
    simp [kids]
  have size : ∀ x y, G.Adj x y → (kids x y).card = 2 := by
    intro x y h
    unfold kids
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h), card_neighborFinset_eq_degree, reg]
  have seven : ∀ x y, G.Adj x y → (side x y).card = 7 := by
    intro x y h
    have pair : (↑(kids x y) : Set V).PairwiseDisjoint (fun u => kids u x) := by
      intro u hu v hv ne
      refine Finset.disjoint_left.mpr fun w hw hw' => ?_
      obtain ⟨wx, uw⟩ := (mem _ _ _).mp hw
      exact (sq _ _ _ _ ((mem _ _ _).mp hu).2 uw ((mem _ _ _).mp hw').2.symm
        ((mem _ _ _).mp hv).2.symm).elim wx.symm ne
    have dis : Disjoint (kids x y) ((kids x y).biUnion fun u => kids u x) := by
      refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨u, hu, uv⟩ := mem_biUnion.mp hv'
      exact tri _ _ _ ((mem _ _ _).mp hu).2 ((mem _ _ _).mp uv).2 ((mem _ _ _).mp hv).2.symm
    have out : x ∉ kids x y ∪ (kids x y).biUnion (fun u => kids u x) := by
      intro hx
      rcases mem_union.mp hx with hx | hx
      · exact ((mem _ _ _).mp hx).2.ne rfl
      obtain ⟨u, _, hu⟩ := mem_biUnion.mp hx
      exact ((mem _ _ _).mp hu).1 rfl
    unfold side
    rw [card_insert_of_notMem out, card_union_of_disjoint dis, card_biUnion pair]
    rw [sum_congr rfl (g := fun _ => 2) (fun u hu => size u x ((mem _ _ _).mp hu).2.symm)]
    simp [size x y h]
  have cases' : ∀ x y w, w ∈ side x y →
      w = x ∨ (w ≠ y ∧ G.Adj x w) ∨ ∃ u, u ≠ y ∧ G.Adj x u ∧ w ≠ x ∧ G.Adj u w := by
    intro x y w hw
    simpa only [side, mem_insert, mem_union, mem_biUnion, mem, and_assoc] using hw
  have dis : Disjoint (side a b) (side b a) := by
    refine Finset.disjoint_left.mpr fun w wa wb => ?_
    rcases cases' a b w wa with rfl | ⟨wb', aw⟩ | ⟨u, ub, au, wa', uw⟩
    · rcases cases' b w w wb with e | ⟨ne, _⟩ | ⟨v, _, bv, _, vw⟩
      · exact ab.ne e
      · exact ne rfl
      · exact tri _ _ _ ab bv vw
    · rcases cases' b a w wb with e | ⟨_, bw⟩ | ⟨v, va, bv, _, vw⟩
      · exact wb' e
      · exact tri _ _ _ ab bw aw.symm
      · exact (sq _ _ _ _ ab bv vw aw.symm).elim va.symm wb'.symm
    · rcases cases' b a w wb with rfl | ⟨_, bw⟩ | ⟨v, _, bv, _, vw⟩
      · exact tri _ _ _ au uw ab.symm
      · exact (sq _ _ _ _ ab bw uw.symm au.symm).elim wa'.symm ub.symm
      · exact no ⟨v, w, u, bv, vw, uw.symm, au.symm⟩
  have h := card_le_univ (side a b ∪ side b a)
  rw [card_union_of_disjoint dis, seven a b ab, seven b a ab.symm] at h
  omega


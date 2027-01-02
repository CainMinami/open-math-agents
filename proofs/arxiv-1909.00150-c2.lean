import OMAStatements.S_arxiv_1909_00150_c2
open OMA.S_arxiv_1909_00150_c2
namespace Subdivision

abbrev V := Fin 6

def links (u v : V) : Prop :=
  (u = 0 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨
  (u = 1 ∧ (v = 2 ∨ v = 3 ∨ v = 5)) ∨ (u = 4 ∧ v = 5)

instance (u v : V) : Decidable (links u v) := by unfold links; infer_instance

def G : SimpleGraph V where
  Adj u v := links u v ∨ links v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := by constructor; exact (by decide : ∀ u : V, ¬ (links u u ∨ links u u))

instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (links u v ∨ links v u))


lemma connected : G.Connected := by
  have r : ∀ v, G.Reachable 0 v := by
    have a := (show G.Adj 0 2 by decide).reachable
    have b := a.trans (show G.Adj 2 1 by decide).reachable
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact b
    · exact a
    · exact (show G.Adj 0 3 by decide).reachable
    · exact (show G.Adj 0 4 by decide).reachable
    · exact b.trans (show G.Adj 1 5 by decide).reachable
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

lemma degrees : G.minDegree = 2 ∧ G.maxDegree = 3 := by
  have d : ∀ u, G.degree u = if u = 0 ∨ u = 1 then 3 else 2 := by decide +kernel
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have a := G.minDegree_le_degree 2
  have b := G.degree_le_maxDegree 0
  rw [d] at hu hv
  rw [show G.degree 2 = 2 by decide +kernel] at a
  rw [show G.degree 0 = 3 by decide +kernel] at b
  split_ifs at hu hv <;> omega

/- At a two-valent vertex u the shared edge uv cannot witness non-inclusion.
The other edge uw must therefore avoid every colour at v. -/
lemma avoid {c : V → V → Fin 6} (hc : InclusionColouring G c)
    (u v w x : V) (uv : G.Adj u v)
    (two : ∀ y, G.Adj u y → y = v ∨ y = w) (vx : G.Adj v x) :
    c u w ≠ c v x := by
  obtain ⟨y, hy, h⟩ := hc.2.2 u v uv
  rcases two y hy with rfl | rfl
  · exact (h u uv.symm (hc.1 u y)).elim
  · exact h x vx

lemma impossible (c : V → V → Fin 6) (hc : InclusionColouring G c) : False := by
  have proper := hc.2.1
  have h01 : c 0 2 ≠ c 0 3 := by
    exact proper 0 2 3 (by decide) (by decide) (by decide)
  have h02 : c 0 2 ≠ c 0 4 := by
    exact proper 0 2 4 (by decide) (by decide) (by decide)
  have h03 : c 0 2 ≠ c 1 2 := by
    rw [hc.1 0 2]
    exact avoid hc 2 1 0 2 (by decide) (by decide) (by decide)
  have h04 : c 0 2 ≠ c 1 3 := by
    rw [hc.1 0 2]
    exact avoid hc 2 1 0 3 (by decide) (by decide) (by decide)
  have h05 : c 0 2 ≠ c 1 5 := by
    rw [hc.1 0 2]
    exact avoid hc 2 1 0 5 (by decide) (by decide) (by decide)
  have h06 : c 0 2 ≠ c 4 5 := by
    apply Ne.symm
    exact avoid hc 4 0 5 2 (by decide) (by decide) (by decide)
  have h12 : c 0 3 ≠ c 0 4 := by
    exact proper 0 3 4 (by decide) (by decide) (by decide)
  have h13 : c 0 3 ≠ c 1 2 := by
    rw [hc.1 0 3]
    exact avoid hc 3 1 0 2 (by decide) (by decide) (by decide)
  have h14 : c 0 3 ≠ c 1 3 := by
    rw [hc.1 0 3]
    exact avoid hc 3 1 0 3 (by decide) (by decide) (by decide)
  have h15 : c 0 3 ≠ c 1 5 := by
    rw [hc.1 0 3]
    exact avoid hc 3 1 0 5 (by decide) (by decide) (by decide)
  have h16 : c 0 3 ≠ c 4 5 := by
    apply Ne.symm
    exact avoid hc 4 0 5 3 (by decide) (by decide) (by decide)
  have h23 : c 0 4 ≠ c 1 2 := by
    apply Ne.symm
    rw [hc.1 1 2]
    exact avoid hc 2 0 1 4 (by decide) (by decide) (by decide)
  have h24 : c 0 4 ≠ c 1 3 := by
    apply Ne.symm
    rw [hc.1 1 3]
    exact avoid hc 3 0 1 4 (by decide) (by decide) (by decide)
  have h25 : c 0 4 ≠ c 1 5 := by
    rw [hc.1 0 4]
    rw [hc.1 1 5]
    exact avoid hc 4 5 0 1 (by decide) (by decide) (by decide)
  have h26 : c 0 4 ≠ c 4 5 := by
    rw [hc.1 0 4]
    exact proper 4 0 5 (by decide) (by decide) (by decide)
  have h34 : c 1 2 ≠ c 1 3 := by
    exact proper 1 2 3 (by decide) (by decide) (by decide)
  have h35 : c 1 2 ≠ c 1 5 := by
    exact proper 1 2 5 (by decide) (by decide) (by decide)
  have h36 : c 1 2 ≠ c 4 5 := by
    apply Ne.symm
    rw [hc.1 4 5]
    exact avoid hc 5 1 4 2 (by decide) (by decide) (by decide)
  have h45 : c 1 3 ≠ c 1 5 := by
    exact proper 1 3 5 (by decide) (by decide) (by decide)
  have h46 : c 1 3 ≠ c 4 5 := by
    apply Ne.symm
    rw [hc.1 4 5]
    exact avoid hc 5 1 4 3 (by decide) (by decide) (by decide)
  have h56 : c 1 5 ≠ c 4 5 := by
    rw [hc.1 1 5]
    exact avoid hc 5 4 1 5 (by decide) (by decide) (by decide)

  let l := [c 0 2, c 0 3, c 0 4, c 1 2, c 1 3, c 1 5, c 4 5]
  have nd : l.Nodup := by simp [l, *]
  have h := Finset.card_le_univ l.toFinset
  rw [List.toFinset_card_of_nodup nd, Fintype.card_fin] at h
  exact (by decide : ¬ 7 ≤ 6) h

end Subdivision

open Subdivision

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00150_c2.main) := by
  intro claim
  have notCycle : IsEmpty (G ≃g SimpleGraph.cycleGraph 5) := by
    constructor
    intro iso
    have h := Fintype.card_congr iso.toEquiv
    simp [V] at h
  have h := claim V G connected degrees.1.ge notCycle
  rw [degrees.1, degrees.2] at h
  have bound : ⌈((1 : ℚ) + 1 / ((↑(2 : ℕ) : ℚ) - 1)) * (↑(3 : ℕ) : ℚ)⌉₊ = 6 := by
    norm_num
  rw [bound] at h
  obtain ⟨c, hc⟩ := h
  exact impossible c hc

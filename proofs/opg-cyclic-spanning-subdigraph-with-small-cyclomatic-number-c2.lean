import OMAStatements.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number_c2

open OMA.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number_c2
open Relation

namespace TwoStars

abbrev V := Fin 2 × Fin 3

def edge (x y : V) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (x.2 = 0 ∨ y.2 = 0))

def G : Digraph V := { Adj := edge }

theorem covered : AllStrongComponentsNontrivial G := by
  have h : ∀ x : V, ∃ y : V, y ≠ x ∧ edge x y ∧ edge y x := by
    unfold edge
    decide
  intro x
  obtain ⟨y, hn, a, b⟩ := h x
  exact ⟨y, hn, .single a, .single b⟩

theorem bound : stabilityNumber G ≤ 2 := by
  apply csSup_le
  · exact ⟨0, ∅, rfl, by simp [IsStable]⟩
  rintro k ⟨S, rfl, hs⟩
  let f : V → Bool := fun x => decide (x.2 = 2)
  have hi : Set.InjOn f (S : Set V) := by
    intro x hx y hy he
    by_contra hn
    have h : ∀ a b : V, a ≠ b → f a = f b → edge a b ∨ edge b a := by
      unfold f edge
      decide
    exact (h x y hn he).elim (hs x hx y hy hn) (hs y hy x hx (Ne.symm hn))
  rw [← Finset.card_image_of_injOn hi]
  exact (Finset.card_le_univ _).trans (by decide)

def required : Finset (V × V) :=
  Finset.univ.filter fun p => p.1.1 = p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
    (p.1.2 = 0 ∨ p.2.2 = 0)

theorem lower (H : Digraph V) (sub : ∀ x y, H.Adj x y → G.Adj x y)
    (cy : IsCyclic H) (cov : AllStrongComponentsNontrivial H) : 8 ≤ numArcs H := by
  have mono : ∀ {x y}, ReflTransGen H.Adj x y → x.1 ≤ y.1 := by
    intro x y h
    induction h with
    | refl => exact le_rfl
    | tail _ e ih =>
      rcases sub _ _ e with lt | eq
      · exact ih.trans lt.le
      · exact ih.trans eq.1.le
  have inside (x y) (e : H.Adj x y) :
      x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (x.2 = 0 ∨ y.2 = 0) :=
    Or.resolve_left (show edge x y from sub x y e) (not_lt_of_ge (mono (cy x y e)))
  have leaf (i : Fin 2) (j : Fin 3) (hj : j ≠ 0) :
      H.Adj (i,j) (i,0) ∧ H.Adj (i,0) (i,j) := by
    obtain ⟨u, ne, a, b⟩ := cov (i,j)
    constructor
    · rcases a.cases_head with eq | ⟨v, e, _⟩
      · exact (ne eq.symm).elim
      obtain ⟨h, _, z⟩ := inside _ _ e
      have hv : v = (i,0) := Prod.ext h.symm (z.resolve_left hj)
      exact hv ▸ e
    · rcases b.cases_tail with eq | ⟨v, _, e⟩
      · exact (ne eq.symm).elim
      obtain ⟨h, _, z⟩ := inside _ _ e
      have hv : v = (i,0) := Prod.ext h (z.resolve_right hj)
      exact hv ▸ e
  have count : required.card = 8 := by decide
  rw [← count]
  apply Finset.card_le_card
  rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ hp
  simp only [required, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨rfl, hn, hz⟩ := hp
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hz with rfl | rfl
  · exact (leaf i l hn.symm).2
  · exact (leaf i j hn).1

end TwoStars

open TwoStars

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_cyclic_spanning_subdigraph_with_small_cyclomatic_number_c2.main) := by
  intro claim
  have loopless : ∀ x, ¬ G.Adj x x := by
    change ∀ x : V, ¬ edge x x
    unfold edge
    decide
  obtain ⟨H, sub, cy, cov, h⟩ := claim V G loopless covered
  have ha := lower H sub cy cov
  have hb := bound
  have hc : Fintype.card V = 6 := by decide
  unfold cyclomaticNumber at h
  omega

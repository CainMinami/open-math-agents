import OMAStatements.S_mo_186131_c2
import Mathlib

namespace FFactor186131

open OMA.S_mo_186131_c2

lemma card_neighborSet_eq {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) : Nat.card (H.neighborSet v) = H.degree v := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

lemma necessary (V : Type) [Fintype V] (G : SimpleGraph V) (f : V → ℕ)
    (h : ∃ H, IsFFactor G H f) : Even (∑ v, f v) ∧ ∀ v, f v ≤ Nat.card (G.neighborSet v) := by
  classical
  obtain ⟨H, hle, hdeg⟩ := h
  constructor
  · have hs : ∑ v, f v = ∑ v, H.degree v := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← hdeg v, card_neighborSet_eq]
    rw [hs, SimpleGraph.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  · intro v
    rw [← hdeg v]
    have hsub : H.neighborSet v ⊆ G.neighborSet v := fun w hw => hle hw
    exact Nat.card_mono (Set.toFinite _) hsub

lemma adj_pos {V : Type} [Finite V] (H : SimpleGraph V) (v w : V) (h : H.Adj v w) :
    0 < Nat.card (H.neighborSet v) := by
  have : Nonempty (H.neighborSet v) := ⟨⟨w, h⟩⟩
  exact Nat.card_pos

end FFactor186131

open OMA.S_mo_186131_c2 FFactor186131 in
theorem OMA.solution : type_of% @OMA.S_mo_186131_c2.main := by
  refine ⟨necessary, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three]
  · intro v
    fin_cases v
    · have hadj : (SimpleGraph.pathGraph 3).Adj 0 1 := by
        rw [SimpleGraph.pathGraph_adj]; decide
      exact adj_pos _ _ _ hadj
    · simp
    · have hadj : (SimpleGraph.pathGraph 3).Adj 2 1 := by
        rw [SimpleGraph.pathGraph_adj]; decide
      exact adj_pos _ _ _ hadj
  · rintro ⟨H, hle, hdeg⟩
    have h0 : Nat.card (H.neighborSet 0) = 1 := hdeg 0
    have hpos : 0 < Nat.card (H.neighborSet 0) := by omega
    obtain ⟨⟨w, hw⟩⟩ : Nonempty (H.neighborSet 0) := (Nat.card_pos_iff.mp hpos).1
    have hGw : (SimpleGraph.pathGraph 3).Adj 0 w := hle hw
    rw [SimpleGraph.pathGraph_adj] at hGw
    have hw1 : w = 1 := by
      fin_cases w <;> simp_all
    subst hw1
    have h1 := adj_pos H 1 0 hw.symm
    have h1' : Nat.card (H.neighborSet 1) = 0 := hdeg 1
    omega

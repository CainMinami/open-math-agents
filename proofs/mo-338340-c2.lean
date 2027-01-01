import OMAStatements.S_mo_338340_c2
import Mathlib

namespace W3aMo338340

theorem split {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (v : V) :
    (M.filter (G.Adj v)).card + (Mᶜ.filter (G.Adj v)).card = G.degree v := by
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (disjoint_compl_right (a := M))),
    ← Finset.filter_union, Finset.union_compl, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

end W3aMo338340

open OMA.S_mo_338340_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_338340_c2.main := by
  intro V _ _ G _ t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N hM hN v hv
    rw [Finset.mem_inter, not_and_or] at hv
    rcases hv with hv | hv
    · refine le_trans (Finset.card_le_card ?_) (hM v hv)
      exact Finset.filter_subset_filter _ Finset.inter_subset_left
    · refine le_trans (Finset.card_le_card ?_) (hN v hv)
      exact Finset.filter_subset_filter _ Finset.inter_subset_right
  · intro v hv
    exact absurd (Finset.mem_univ v) hv
  · intro δ M hδ hM v hv
    have h1 := W3aMo338340.split G M v
    have h2 := hM v hv
    have h3 := hδ v
    omega
  · intro d M hd
    constructor
    · intro hM v hv
      have h1 := W3aMo338340.split G M v
      have h2 := hM v hv
      have h3 := hd v
      omega
    · intro h v hv
      have h1 := W3aMo338340.split G M v
      have h2 := h v hv
      have h3 := hd v
      omega

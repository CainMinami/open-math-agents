import OMAStatements.S_mo_258398_c2
import Mathlib

-- Credit: @TataSatyaPratheek
-- Proof. (→) For x in an open U, regularity gives a closed t ∈ 𝓝 x with t ⊆ U; take V = interior t
-- and W = tᶜ. (←) Use the criterion "every neighbourhood s of x contains a closed neighbourhood":
-- apply the condition to U = interior s; then Wᶜ is closed, contains the open V ∋ x, and Wᶜ ⊆ U ⊆ s
-- because U ∪ W = univ.

open Topology Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_258398_c2.main := by
  intro X _
  constructor
  · intro hreg x U hU hxU
    obtain ⟨t, ht, htc, htU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
    refine ⟨interior t, tᶜ, isOpen_interior, htc.isOpen_compl, mem_interior_iff_mem_nhds.2 ht,
      ?_, ?_⟩
    · ext y
      simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
        not_not]
      exact fun hy => interior_subset hy
    · ext y
      simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hy : y ∈ t
      · exact Or.inl (htU hy)
      · exact Or.inr hy
  · intro hc
    refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs => ?_
    obtain ⟨V, W, hV, hW, hxV, hVW, hUW⟩ :=
      hc x (interior s) isOpen_interior (mem_interior_iff_mem_nhds.2 hs)
    refine ⟨Wᶜ, ?_, hW.isClosed_compl, ?_⟩
    · refine mem_of_superset (hV.mem_nhds hxV) fun y hy hyW => ?_
      have : y ∈ V ∩ W := ⟨hy, hyW⟩
      rw [hVW] at this
      exact this
    · intro y hy
      have : y ∈ interior s ∪ W := by rw [hUW]; exact mem_univ y
      rcases this with h | h
      · exact interior_subset h
      · exact absurd h hy

import OMAReductions.R_oeis_a338309_R1

-- Credit: @charlesbreeze
-- Source: https://oeis.org/A338309, @yuka30240's statement and @thatoneguy006's R1.
-- The unused-value condition at a later index excludes every earlier successor.
theorem OMA.solution : OMA.R_oeis_a338309_R1.H3 := by
  classical
  intro a ha m s small
  have fresh {i j : ℕ+} (lt : i < j) : a (i + 1) ≠ a (j + 1) :=
    (ha.2 j).1.2.2 _ (PNat.add_one_le_iff.mpr lt)
  refine Finset.card_le_card_of_injOn (fun i => a (i + 1)) ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small i hi), (ha.2 i).1.1⟩
  · intro i _ j _ h
    exact le_antisymm (le_of_not_gt (fun l => fresh l h.symm)) (le_of_not_gt (fun l => fresh l h))

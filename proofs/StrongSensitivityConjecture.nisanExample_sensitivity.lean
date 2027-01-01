import FormalConjectures.Paper.StrongSensitivityConjecture

-- Source: https://doi.org/10.1145/73007.73038 (Nisan's example)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/087c88e0158b5b74da486cb1c153765b938706b9/proofs/StrongSensitivityConjecture.nisanExample_sensitivity.lean
-- Credit: @mikkolaaks0
-- The original proof by niclorusso was previously shortened by science-prince.

/- The accepting weights are consecutive. Only the two edges of the interval
   can be crossed. Count either the support or its complement at a crossing,
   and take the word just above the interval to meet the bound. -/
open Finset StrongSensitivityConjecture

theorem OMA.solution : type_of% @StrongSensitivityConjecture.nisanExample_sensitivity := by
  rintro _ ⟨m, rfl⟩ _
  -- Count zeros directly so the complement identity is needed only for the upper bound.
  have h x : let w := #{j | x j}
      sensitivityAt (nisanExample (4 * m)) x =
        if w = 2 * m ∨ w = 2 * m + 2 then w else
        if w + 1 = 2 * m ∨ w = 2 * m + 1 then #{j | ¬x j} else 0 := by
    intro w
    have k i : #{j | flip x {i} j} = if x i then w - 1 else w + 1 := by
      split <;> [rw [← card_erase_of_mem (by aesop)]; rw [← card_insert_of_notMem (by aesop)]] <;>
        congr <;> grind [StrongSensitivityConjecture.flip]
    simp [sensitivityAt, nisanExample, k]
    ring_nf
    norm_cast
    split_ifs <;> (try simp) <;> congr <;> grind
  -- The word with exactly 2m+2 initial ones realizes the upper bound.
  refine (Finset.sup_le fun x _ => ?_).antisymm
    (.trans ?_ (le_sup (mem_univ fun i => decide (i.1 < 2 * m + 2))))
  · grind [card_filter_add_card_filter_not, Fintype.card_fin]
  · simp [h, Fin.card_filter_val_lt]
    grind

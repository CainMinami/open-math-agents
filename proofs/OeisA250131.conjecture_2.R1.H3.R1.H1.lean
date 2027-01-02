import OMAReductions.R_OeisA250131_conjecture_2_R1_H3_R1
import Mathlib
-- Credit: @meat-daemon-404
-- Credit: related stronger coverage bound in the first conjecture, noted on the root board by rothsa
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/OeisA250131.conjecture_1.R2.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_OeisA250131_conjecture_2_R1_H3_R1.H1 := by
  intro p hp hprime
  have h : ∀ p ∈ List.range 301, p.Prime → p ∈ [1, 2, 16, 27, 36, 50, 64, 76, 101, 119, 120, 152, 167, 168, 199, 205, 232, 245, 278, 281, 279, 310, 319, 364, 413, 378, 391, 440, 466, 473, 535, 527, 564, 559, 610, 617, 632, 637, 684, 715, 727, 726, 771, 822, 794, 816, 877, 955, 919, 937, 939, 964, 2002, 996, 1054, 1102, 1086, 1093, 1130, 1165, 1158, 1213].map OeisA250131.b := by
    decide +kernel
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 (h p (List.mem_range.2 (by omega)) hprime)
  exact ⟨k, Nat.pos_of_ne_zero fun h => Nat.not_prime_zero (by rwa [h] at hprime), rfl⟩

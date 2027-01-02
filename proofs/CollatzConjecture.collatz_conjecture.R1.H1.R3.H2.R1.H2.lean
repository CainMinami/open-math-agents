-- Credit: @charlesbreeze with GPT-6
-- Credit: @vcheckk for the reduction; Terras (1976) for the stopping-time sieve.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/431705
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f043d20f164f0130062e383c27200e322fb71a5e/reductions/CollatzConjecture.collatz_conjecture.R1.H1.R3.H2.R1.lean

import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1

private def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

private def survivors : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem sieve : ∀ r : Fin 1024,
    (∀ d : Fin 10, 2 ^ (d.val+1) <
      3 ^ ((Finset.range (d.val+1)).filter fun i => step^[i] r.val % 2 = 1).card) →
    r.val ∈ survivors := by
  decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3_H2_R1.H2 := by
  intro r hr h
  change r ∈ survivors
  apply sieve ⟨r, hr⟩
  intro d
  exact h (d.val+1) (by omega) (by have := d.isLt; omega)

import OMAReductions.R_mo_243771_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- The 16 remaining primes in this window have a prime factorial residue with k ≤ 10.
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_243771_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp h5 h4 hcomp
  have check : ∀ i : Fin 601, let p := i.val
      300 < p → p.Prime → 5 < p → p % 4 = 1 →
      ¬ ((p % 3 = 2 ∧ ((p + 1) / 6).Prime) ∨ (p % 3 = 1 ∧ ((5 * p + 1) / 6).Prime)) →
      ∃ j : Fin 11, 2 < j.val ∧ j.val ≤ (p - 1) / 2 ∧ (j.val.factorial % p).Prime := by
    decide +kernel
  obtain ⟨j, hj, hbound, hprime⟩ := check ⟨p, by omega⟩ hlo hp h5 h4 hcomp
  exact ⟨j.val.factorial % p, j.val, hprime, Nat.mod_lt _ hp.pos,
    hj.le, hbound, Or.inl ⟨hj, Nat.mod_mod _ _⟩⟩

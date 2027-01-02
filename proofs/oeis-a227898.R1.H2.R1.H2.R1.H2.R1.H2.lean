import OMAReductions.R_oeis_a227898_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a227898_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n x hx hnx hs hc
  have hp := Nat.minFac_prime hx.ne'
  have hd := Nat.minFac_dvd x
  have h2 : x.minFac^2 ≤ x := by
    exact Nat.minFac_sq_le_self (by omega) hc
  have hl : x.minFac < n := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hm := Finset.mem_range.mpr hl
  exact ⟨x.minFac,hm,hp,lt_of_not_ge (fun h => hs _ hm hp h hd),h2,hd⟩

import OMAReductions.R_oeis_a384618_R2_H2_R1
import Mathlib

open Finset OMA.S_oeis_a384618

theorem OMA.solution : OMA.R_oeis_a384618_R2_H2_R1.H3 := by
  intro p L R hp
  have prev := Nat.findGreatest_spec (show 2 ≤ p-1 by omega) Nat.prime_two
  have below := Nat.findGreatest_le (P := Nat.Prime) (p-1)
  let A := {q : ℕ | p < q ∧ q.Prime}
  have ne : A.Nonempty := by
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨q,hq,hprime⟩
  have aft : p < sInf A ∧ (sInf A).Prime := Nat.sInf_mem ne
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [mem_erase,mem_filter,mem_Icc]
  change _ ↔ L < p-Nat.findGreatest Nat.Prime (p-1) ∧ R < sInf A - p
  constructor
  · intro no
    constructor
    · by_contra! h
      exact no _ ⟨by omega,⟨by omega,by omega⟩,prev⟩
    · by_contra! h
      exact no _ ⟨by omega,⟨by omega,by omega⟩,aft.2⟩
  · rintro ⟨hL,hR⟩ q ⟨diff,⟨lo,hi⟩,prime⟩
    rcases lt_or_gt_of_ne diff with lt | gt
    · have := Nat.le_findGreatest (show q ≤ p-1 by omega) prime
      omega
    · have := Nat.sInf_le (show q ∈ A from ⟨gt,prime⟩)
      omega

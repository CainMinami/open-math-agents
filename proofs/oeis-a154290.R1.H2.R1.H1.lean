import OMAReductions.R_oeis_a154290_R1_H2_R1

open OMA.S_oeis_a154290

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
private lemma offsets : ∀ d < 26, d < 2 ∨ d = 18 ∨ ∃ s < 9, ∃ t < 7, 2 ≤ s ∧
    Nat.fib s + L t = d ∧ (Nat.fib s % 2 = 1 ∨ L t % 2 = 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a154290_R1_H2_R1.H1 := by
  intro d hd
  rcases offsets d (by omega) with he|he|⟨s,_,t,_,hs,eq,ho⟩
  · omega
  · omega
  exact ⟨s,t,hs,eq,by simpa only [Nat.odd_iff] using ho⟩

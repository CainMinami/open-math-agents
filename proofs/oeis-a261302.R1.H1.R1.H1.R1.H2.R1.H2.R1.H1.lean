import OMAReductions.R_oeis_a261302_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a261302 (a)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem bound : ∀ n ≤ 602, 301 < n → Nat.gcd (a n) (2*n+1) = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a261302_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hi hp
  dsimp only
  intro hg
  rw [bound n hi hlo] at hg
  exact False.elim (Nat.lt_irrefl 1 hg)

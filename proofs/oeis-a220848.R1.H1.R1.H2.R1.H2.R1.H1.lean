import OMAReductions.R_oeis_a220848_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a220848_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a220848_R1_H1_R1_H2_R1_H2_R1.H1
  intro n x hn hx
  have hx1 : x - 1 = n ^ 2 + n + n.minFac := by omega
  have hf : n.minFac ≤ n := Nat.minFac_le (by omega)
  have h1 : n ≤ (x - 1).sqrt := by
    rw [Nat.le_sqrt]
    nlinarith
  have h2 : (x - 1).sqrt ≤ n := by
    by_contra h
    have h' : n + 1 ≤ (x - 1).sqrt := by omega
    rw [Nat.le_sqrt] at h'
    nlinarith
  omega

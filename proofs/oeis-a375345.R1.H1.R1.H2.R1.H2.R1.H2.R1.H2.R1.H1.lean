import OMAReductions.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a375345

theorem omaMono (n : ℕ) : Monotone (b n) := by
  apply monotone_nat_of_le_succ
  intro m
  show b n m ≤ b n m + Nat.gcd (b n m) (n - (m + 1))
  omega

set_option maxHeartbeats 4000000 in
theorem omaKey : ∀ i : Fin 1200, b (1201 + i.val) (1200 + i.val) < 3 * (1201 + i.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro n m h1 h2 _ hm
  obtain ⟨i, rfl⟩ : ∃ i, n = 1201 + i := ⟨n - 1201, by omega⟩
  have hk := omaKey ⟨i, by omega⟩
  have hmono := omaMono (1201 + i) (show m ≤ 1200 + i by omega)
  simp only at hk
  omega


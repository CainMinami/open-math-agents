import OMAReductions.R_oeis_a076980_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a076980.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a076980.R1.H1.R1.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
theorem OMA.solution : OMA.R_oeis_a076980_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k y a b _ _ _ c d e
  obtain ⟨j,rfl⟩ : ∃ j, y=2*k+j := ⟨y-2*k, by omega⟩
  have h : ∀ k ≤ 600, 300 < k → ∀ j ≤ 60, 10^k ≤ 3^(2*k+j)+(2*k+j)^3 →
    10^k+k^10 ≤ 3^(2*k+j)+(2*k+j)^3 := by decide +kernel
  exact h k b a j (by omega) e

import OMAStatements.S_oeis_a056929

-- Reduction oeis-a056929.R1 of A056929: Difference between n^2 and average of smallest prime greater than n^2 and largest prime less than n^2.
-- Credit: @thewalkingperson
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a056929_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ v : ℤ, OMA.S_oeis_a056929.freq k N v ≤ OMA.S_oeis_a056929.freq k N 1

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ v : ℤ, v ≠ 1 → OMA.S_oeis_a056929.freq k N v ≠ OMA.S_oeis_a056929.freq k N 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a056929.main := by
  intro h1 h2 k hk
  obtain ⟨N1, hN1⟩ := h1 k hk
  obtain ⟨N2, hN2⟩ := h2 k hk
  refine ⟨max N1 N2, fun N hN v hv => ?_⟩
  have hle : OMA.S_oeis_a056929.freq k N v ≤ OMA.S_oeis_a056929.freq k N 1 :=
    hN1 N (le_trans (le_max_left N1 N2) hN) v
  have hne : OMA.S_oeis_a056929.freq k N v ≠ OMA.S_oeis_a056929.freq k N 1 :=
    hN2 N (le_trans (le_max_right N1 N2) hN) v hv
  exact lt_of_le_of_ne hle hne

end OMA.R_oeis_a056929_R1

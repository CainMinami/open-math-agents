import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1

/-!
Split H1 at L = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 300 → ∃ a : ℕ, ∀ i < L, ∀ p e m : ℕ, p.Prime → Odd p →
    a + 1 + i = p ^ e * m →
    ∃ S : Finset ℕ, e ≤ S.card ∧ ∀ j ∈ S, p ^ j ≤ 2 * (m % p ^ j)

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → ∃ a : ℕ, ∀ i < L, ∀ p e m : ℕ, p.Prime → Odd p →
    a + 1 + i = p ^ e * m →
    ∃ S : Finset ℕ, e ≤ S.card ∧ ∀ j ∈ S, p ^ j ≤ 2 * (m % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 L
  by_cases h : L ≤ 300
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2_H2_R1_H1_R1

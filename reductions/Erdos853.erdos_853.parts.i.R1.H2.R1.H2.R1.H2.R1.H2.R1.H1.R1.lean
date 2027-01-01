import OMAReductions.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (708, 1416] at k = 1062.
-/

namespace OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 708 < k → k ≤ 1062 → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime

def H2 : Prop :=
  ∀ k : ℕ, 1062 < k → k ≤ 1416 → ∃ p : ℕ, p.Prime ∧ (p + 2 * k).Prime ∧
    ∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 1062
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

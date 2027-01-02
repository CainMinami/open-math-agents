import OMAReductions.R_Erdos398_erdos_398_R2_H1_R1

/-!
Refine H2 at p = 616.
-/

namespace OMA.R_Erdos398_erdos_398_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 308 < p → p ≤ 616 → p.Prime → p ^ 2 ∣ (p - 1).factorial + 1 →
    ∀ k : ℕ, ((p - 1).factorial + 1) / p ^ 2 ≠ k ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 616 < p → p.Prime → p ^ 2 ∣ (p - 1).factorial + 1 →
    ∀ k : ℕ, ((p - 1).factorial + 1) / p ^ 2 ≠ k ^ 2

theorem main : H1 → H2 → OMA.R_Erdos398_erdos_398_R2_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 616
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Erdos398_erdos_398_R2_H1_R1_H2_R1

import OMAReductions.R_Erdos398_erdos_398_R2

/-!
Split H2 at n = 308.
-/

namespace OMA.R_Erdos398_erdos_398_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 308 → ¬ (n + 1).Prime →
    (∀ p : ℕ, (p = n + 2 ∨ p = n + 3) → p.Prime → p % 8 = 1 ∨ p % 8 = 7) →
    ∀ m : ℕ, n.factorial + 1 ≠ m ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → ¬ (n + 1).Prime →
    (∀ p : ℕ, (p = n + 2 ∨ p = n + 3) → p.Prime → p % 8 = 1 ∨ p % 8 = 7) →
    ∀ m : ℕ, n.factorial + 1 ≠ m ^ 2

theorem main : H1 → H2 → OMA.R_Erdos398_erdos_398_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 308
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos398_erdos_398_R2_H2_R1

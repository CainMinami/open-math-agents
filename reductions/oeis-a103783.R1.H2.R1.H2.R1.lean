import OMAReductions.R_oeis_a103783_R1_H2_R1

/-!
Refine H2 at k = 20.
-/

namespace OMA.R_oeis_a103783_R1_H2_R1_H2_R1

open OMA.S_oeis_a103783

def H1 : Prop :=
  ∀ k : ℕ, 10 < k → k ≤ 20 → ∃ n : ℕ, 1 ≤ n ∧ n < pr k ^ 2 ∧
      (∀ q : ℕ, q.Prime → pr k + 2 ≤ q →
        q ^ 2 ≤ primorial (pr k) * n - 1 →
        ¬ q ∣ primorial (pr k) * n - 1)

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∃ n : ℕ, 1 ≤ n ∧ n < pr k ^ 2 ∧
      (∀ q : ℕ, q.Prime → pr k + 2 ≤ q →
        q ^ 2 ≤ primorial (pr k) * n - 1 →
        ¬ q ∣ primorial (pr k) * n - 1)

theorem main : H1 → H2 → OMA.R_oeis_a103783_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 20
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a103783_R1_H2_R1_H2_R1

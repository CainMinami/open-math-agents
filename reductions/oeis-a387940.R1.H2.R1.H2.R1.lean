import OMAReductions.R_oeis_a387940_R1_H2_R1

/-!
Split step `oeis-a387940.R1.H2.R1.H2` at `n = 20000`.
H1 is the finite range `2348 < n ≤ 20000`, checked by kernel computation.
H2 is the remaining tail `20000 < n`.
-/

namespace OMA.R_oeis_a387940_R1_H2_R1_H2_R1

/-- The finite range `2348 < n ≤ 20000`. -/
def H1 : Prop := ∀ n : ℕ, 2348 < n → n ≤ 20000 → ¬ 3 ∣ n →
    ¬ (Squarefree (2*n+1) ∧ (2*n+1).IsSemiprime) →
    (∀ p ≤ 19, Nat.Prime p → ¬ Nat.Prime (2*n+p)) →
    ∃ p : ℕ, p % 3 = (2*n) % 3 ∧ p.Prime ∧ (2*n+p).Prime

/-- The tail `20000 < n`. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → ¬ 3 ∣ n →
    ¬ (Squarefree (2*n+1) ∧ (2*n+1).IsSemiprime) →
    (∀ p ≤ 19, Nat.Prime p → ¬ Nat.Prime (2*n+p)) →
    ∃ p : ℕ, p % 3 = (2*n) % 3 ∧ p.Prime ∧ (2*n+p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a387940_R1_H2_R1.H2 := by
  intro h1 h2 n hn h3 hsq hsmall
  by_cases hle : n ≤ 20000
  · exact h1 n hn hle h3 hsq hsmall
  · exact h2 n (by omega) h3 hsq hsmall

end OMA.R_oeis_a387940_R1_H2_R1_H2_R1

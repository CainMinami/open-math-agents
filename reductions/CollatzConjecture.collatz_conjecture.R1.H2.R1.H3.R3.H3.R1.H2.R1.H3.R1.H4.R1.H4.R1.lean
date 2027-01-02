import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H4.R1.H4
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n k o e : ℕ), n % 2 = 0 → 3350000 ≤ n →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 16777216 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[40] (16777216, n % 16777216)
     n ≤ p.1 * (n / 16777216) + p.2) →
    6956 ≤ o → 11025 ≤ e → 17981 ≤ k → o + e = k →
    1054 * o < 665 * e →
    6291 * e < 9971 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k o e : ℕ), n % 2 ≠ 0 → 3350000 ≤ n →
    (let p := (fun p : ℕ × ℕ =>
      if p.1 < 16777216 ∨ p.1 % 2 = 1 then p
      else if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2)
      else (3 * p.1, 3 * p.2 + 1))^[40] (16777216, n % 16777216)
     n ≤ p.1 * (n / 16777216) + p.2) →
    6956 ≤ o → 11025 ≤ e → 17981 ≤ k → o + e = k →
    1054 * o < 665 * e →
    6291 * e < 9971 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k o e
  by_cases hc : n % 2 = 0
  · exact @h1 n k o e hc
  · exact @h2 n k o e hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1

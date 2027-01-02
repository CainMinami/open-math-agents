import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R2

-- Reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H2.R2.H4.R1 of step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H2.R2.H4
-- Credit: @adavidzh


namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R2_H4_R1

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 50000 ≤ n →
    n % 1024 ∈ ([511, 763, 859, 1007] : List ℕ) →
    n % 3 ≠ 2 →
    (∀ m : ℕ, m ≤ 44 →
      let r := n % 268435456
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      e ≤ 28 → 2 ^ e * 1000 ^ o ≤ 3001 ^ o) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 50000 ≤ n →
    n % 1024 ∈ ([511, 763, 859, 1007] : List ℕ) →
    n % 3 ≠ 2 →
    (∀ m : ℕ, m ≤ 44 →
      let r := n % 268435456
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] r % 2 = 1)).card
      e ≤ 28 → 2 ^ e * 1000 ^ o ≤ 3001 ^ o) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card
      3001 ^ o < 2 ^ e * 1000 ^ o

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R2.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H2_R2_H4_R1

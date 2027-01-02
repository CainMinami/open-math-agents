import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R2.H2.R1 of step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R2.H2
-- Credit: @adavidzh

open Function Finset CollatzConjecture

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2_H2_R1

open OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (n k o e : ℕ), n % 2 = 0 → 80497519 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    1636 ≤ o → 2593 ≤ e → 4229 ≤ k → o + e = k →
    1054 * o < 665 * e →
    971 * e < 1539 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    let S := (range k).image (fun i => collatzStep^[i] n)
    let O := (S.filter (fun x => x % 2 = 1)).card
    let E := (S.filter (fun x => ¬ x % 2 = 1)).card
    15601 ≤ O → 3^O < 2^E →
    (2^E)^9 * (n-3) ≤ (3^O)^9 * (n-3+3*O) →
    ∃ i : ℕ, collatzStep^[i] n < n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n k o e : ℕ), n % 2 ≠ 0 → 80497519 ≤ n →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    1636 ≤ o → 2593 ≤ e → 4229 ≤ k → o + e = k →
    1054 * o < 665 * e →
    971 * e < 1539 * o →
    3 ^ o < 2 ^ e →
    2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    collatzStep^[k] n = n →
    let S := (range k).image (fun i => collatzStep^[i] n)
    let O := (S.filter (fun x => x % 2 = 1)).card
    let E := (S.filter (fun x => ¬ x % 2 = 1)).card
    15601 ≤ O → 3^O < 2^E →
    (2^E)^9 * (n-3) ≤ (3^O)^9 * (n-3+3*O) →
    ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 →
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n k o e
  by_cases hc : n % 2 = 0
  · exact @h1 n k o e hc
  · exact @h2 n k o e hc

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R2_H2_R1

import OMAReductions.R_oeis_a285797_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a285797_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → Odd n →
    let s := (Finset.range (n / 2 + 1)).filter fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
    3 * (∑ u ∈ s, (-1 : ℤ) ^ u.primeFactors.card *
      (-1 : ℤ) ^ (n - 2 * u).primeFactors.card) < 2 * (s.card : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → Odd n →
    let s := (Finset.range (n / 2 + 1)).filter fun u =>
      Odd u ∧ Odd (n - 2 * u) ∧ Squarefree u ∧ Squarefree (n - 2 * u)
    3 * (∑ u ∈ s, (-1 : ℤ) ^ u.primeFactors.card *
      (-1 : ℤ) ^ (n - 2 * u).primeFactors.card) < 2 * (s.card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a285797_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a285797_R1_H2_R1_H2_R1_H2_R1

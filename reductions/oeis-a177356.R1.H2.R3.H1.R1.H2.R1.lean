import OMAReductions.R_oeis_a177356_R1_H2_R3_H1_R1

/-!
Refine H2 at b = 606.
-/

namespace OMA.R_oeis_a177356_R1_H2_R3_H1_R1_H2_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ b : ℕ, 303 < b → b ≤ 606 → ∀ L : ℕ, ∃ n > L, b ∣ n ∧
    ∀ x : ℕ, 0 < x → x < n → b ∣ x →
      ∃ k : ℕ, 0 < k ∧ ∃ d : ℕ → ℕ, (∀ i < k, d i < b) ∧
        |(b : ℤ)^k * x - ∑ i ∈ Finset.range k,
          (b : ℤ)^(k-1-i) * (i+1+n : ℕ) * d i| ≤ 1

def H2 : Prop :=
  ∀ b : ℕ, 606 < b → ∀ L : ℕ, ∃ n > L, b ∣ n ∧
    ∀ x : ℕ, 0 < x → x < n → b ∣ x →
      ∃ k : ℕ, 0 < k ∧ ∃ d : ℕ → ℕ, (∀ i < k, d i < b) ∧
        |(b : ℤ)^k * x - ∑ i ∈ Finset.range k,
          (b : ℤ)^(k-1-i) * (i+1+n : ℕ) * d i| ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R3_H1_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 606
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a177356_R1_H2_R3_H1_R1_H2_R1

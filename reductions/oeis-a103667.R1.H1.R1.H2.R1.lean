import OMAReductions.R_oeis_a103667_R1_H1_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a103667_R1_H1_R1_H2_R1

open Filter Topology

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → ∃ N0 : ℕ, ∀ M N : ℕ, N0 ≤ M → N0 ≤ N →
    |(OMA.S_oeis_a103667.countGood M : ℝ) / (OMA.S_oeis_a103667.primePi M : ℝ) -
      (OMA.S_oeis_a103667.countGood N : ℝ) / (OMA.S_oeis_a103667.primePi N : ℝ)| ≤
      1 / ((k + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → ∃ N0 : ℕ, ∀ M N : ℕ, N0 ≤ M → N0 ≤ N →
    |(OMA.S_oeis_a103667.countGood M : ℝ) / (OMA.S_oeis_a103667.primePi M : ℝ) -
      (OMA.S_oeis_a103667.countGood N : ℝ) / (OMA.S_oeis_a103667.primePi N : ℝ)| ≤
      1 / ((k + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a103667_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a103667_R1_H1_R1_H2_R1

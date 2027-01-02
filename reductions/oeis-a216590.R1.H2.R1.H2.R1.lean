import OMAReductions.R_oeis_a216590_R1_H2_R1

/-!
Refine H2 at p = 10164191158.
-/

namespace OMA.R_oeis_a216590_R1_H2_R1_H2_R1

open OMA.S_oeis_a216590

def H1 : Prop :=
  ∀ p : ℕ, 5082095579 < p → p ≤ 10164191158 → p.Prime → ∃ t ∈ Finset.Icc 1 (p/1470), ∀ i ∈ Finset.Icc 1 7, (p-i*(210*t)).Prime

def H2 : Prop :=
  ∀ p : ℕ, 10164191158 < p → p.Prime → ∃ t ∈ Finset.Icc 1 (p/1470), ∀ i ∈ Finset.Icc 1 7, (p-i*(210*t)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a216590_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 10164191158
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a216590_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a265437_R1_H1_R1

/-!
Refine H2 at n = 177843590339381623423137292296418.
-/

namespace OMA.R_oeis_a265437_R1_H1_R1_H2_R1

open OMA.S_oeis_a265437

def H1 : Prop :=
  ∀ n : ℕ, 88921795169690811711568646148209 < n → n ≤ 177843590339381623423137292296418 → n < 177843590339381623423137292296355 → ¬ 3 ∣ n → ∃ p : ℕ, p.Prime ∧ ds p = n

def H2 : Prop :=
  ∀ n : ℕ, 177843590339381623423137292296418 < n → n < 177843590339381623423137292296355 → ¬ 3 ∣ n → ∃ p : ℕ, p.Prime ∧ ds p = n

theorem main : H1 → H2 → OMA.R_oeis_a265437_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 177843590339381623423137292296418
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a265437_R1_H1_R1_H2_R1

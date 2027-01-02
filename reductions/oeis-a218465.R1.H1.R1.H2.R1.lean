import OMAReductions.R_oeis_a218465_R1_H1_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_oeis_a218465_R1_H1_R1_H2_R1

open OMA.S_oeis_a218465 Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → {b : ℕ | 2 * n + 1 < b ∧ (forward n b).Prime ∧ (backward n b).Prime}.Infinite

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → {b : ℕ | 2 * n + 1 < b ∧ (forward n b).Prime ∧ (backward n b).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a218465_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a218465_R1_H1_R1_H2_R1

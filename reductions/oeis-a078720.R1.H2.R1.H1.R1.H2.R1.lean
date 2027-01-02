import OMAReductions.R_oeis_a078720_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 4000.
-/

namespace OMA.R_oeis_a078720_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a078720

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 4000 → ([27,31,47,63,71,91,103,111,127] : List ℕ).contains (n % 256) = true →
    ∃ t : ℕ, f^[t] n = 1

def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → ([27,31,47,63,71,91,103,111,127] : List ℕ).contains (n % 256) = true →
    ∃ t : ℕ, f^[t] n = 1

theorem main : H1 → H2 → OMA.R_oeis_a078720_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a078720_R1_H2_R1_H1_R1_H2_R1

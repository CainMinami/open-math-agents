import OMAReductions.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1_H2_R1

open Finset Nat
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → Odd n → ¬n.Prime →
    (∀ p : ℕ, p.Prime → p∣n → ¬(p-1)∣(n-3)) →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ 59≤p) →
    (∀ p : ℕ, p.Prime → p∣n →
      (59≤p ∨ (p=37 ∧ (n-3)%36=32)) ∧
      p^2∣∑i∈Ico 1 p,i^((n-3)%(p*(p-1)))) →
    (∑i∈Ico 1 n,i^(n-2))%n^4≠0

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → Odd n → ¬n.Prime →
    (∀ p : ℕ, p.Prime → p∣n → ¬(p-1)∣(n-3)) →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ 59≤p) →
    (∀ p : ℕ, p.Prime → p∣n →
      (59≤p ∨ (p=37 ∧ (n-3)%36=32)) ∧
      p^2∣∑i∈Ico 1 p,i^((n-3)%(p*(p-1)))) →
    (∑i∈Ico 1 n,i^(n-2))%n^4≠0

theorem main : H1 → H2 → OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1_H2_R1

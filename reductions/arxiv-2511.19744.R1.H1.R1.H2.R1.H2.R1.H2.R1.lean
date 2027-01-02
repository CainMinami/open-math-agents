import OMAReductions.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2511_19744

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → 10^60 < n → 55 ∣ n →
    ((¬ 3 ∣ n ∧ 23 ∣ n ∧ ∀ p ∈ ({47, 461, 1013, 2531} : Finset ℕ), p ∣ n) ∨
      (3 ∣ n ∧ (({7, 13, 23, 31, 61, 67, 331, 661} : Finset ℕ).filter
        (fun p => ¬ p ∣ n)).card ≤ 1)) →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → 10^60 < n → 55 ∣ n →
    ((¬ 3 ∣ n ∧ 23 ∣ n ∧ ∀ p ∈ ({47, 461, 1013, 2531} : Finset ℕ), p ∣ n) ∨
      (3 ∣ n ∧ (({7, 13, 23, 31, 61, 67, 331, 661} : Finset ℕ).filter
        (fun p => ¬ p ∣ n)).card ≤ 1)) →
    ∃ p q : ℕ, p ≠ q ∧ IsTodaPrime n p ∧ IsTodaPrime n q

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1_H2_R1

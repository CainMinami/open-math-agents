import OMAReductions.R_oeis_a237643_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a237643_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → ∀ r : ℕ, r < n →
    let p := Nat.nth Nat.Prime
    let L := Nat.primeCounting (2 * p (n-1) * n)
    let J := (Ico 1 (L-1)).filter fun j => (j+1) % n = r
    let s : ℚ := ↑((Nat.log 2 n)^2)
    let u := fun j => ((p j - 1) % n : ℕ)
    (∑ j ∈ J, s * ((u (j+1) : ℚ) - u j) / (s * ↑(p (j+1) - p j) + 1)) <
      (1 - 1 / (3*s)) * J.card

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → ∀ r : ℕ, r < n →
    let p := Nat.nth Nat.Prime
    let L := Nat.primeCounting (2 * p (n-1) * n)
    let J := (Ico 1 (L-1)).filter fun j => (j+1) % n = r
    let s : ℚ := ↑((Nat.log 2 n)^2)
    let u := fun j => ((p j - 1) % n : ℕ)
    (∑ j ∈ J, s * ((u (j+1) : ℚ) - u j) / (s * ↑(p (j+1) - p j) + 1)) <
      (1 - 1 / (3*s)) * J.card

theorem main : H1 → H2 → OMA.R_oeis_a237643_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237643_R1_H2_R1_H2_R1

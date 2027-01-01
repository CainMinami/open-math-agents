import OMAReductions.R_oeis_a187808_R2_H2_R2

/-!
Refine H1 at n = 1000.
-/

namespace OMA.R_oeis_a187808_R2_H2_R2_H1_R1

open OMA.S_oeis_a187808

def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 1000 → n ∉ ({641, 711, 979} : Finset ℕ) →
    let y := max 31 (Nat.log 4 (n-5))
    let z := Nat.sqrt (2*n+3)
    let R := (fun t : ℕ =>
      (Finset.Ico 4 (n-1)).filter fun (k : ℕ) =>
        ∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
          (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0)
    37 ≤ z → (Nat.log 2 y)^4 * (R y).card ≤ (Nat.log 2 z + 1)^4 * (R z).card

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → n ∉ ({641, 711, 979} : Finset ℕ) →
    let y := max 31 (Nat.log 4 (n-5))
    let z := Nat.sqrt (2*n+3)
    let R := (fun t : ℕ =>
      (Finset.Ico 4 (n-1)).filter fun (k : ℕ) =>
        ∀ p ∈ t.primesLE, (2 * (k : ZMod p) - 3) * (2 * (k : ZMod p) + 3) *
          (n * (n - (k : ZMod p)) - 1) * (n * (n + (k : ZMod p)) - 1) ≠ 0)
    37 ≤ z → (Nat.log 2 y)^4 * (R y).card ≤ (Nat.log 2 z + 1)^4 * (R z).card

theorem main : H1 → H2 → OMA.R_oeis_a187808_R2_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a187808_R2_H2_R2_H1_R1

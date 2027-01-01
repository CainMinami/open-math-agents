import OMAReductions.R_oeis_a261302_R1_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_oeis_a261302_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a261302 (a)

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → 0 < a n →
    let g := Nat.gcd (a n) (2 * n + 1)
    let y := a (n + 1)
    let C := 2 * y + (2 * (n + 1) + 1)
    1 < g → 2 * g ≤ y → g ∣ y → Nat.Coprime y C →
    y ^ 2 < C → ¬ C.Prime → C.minFac ≤ y

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → 0 < a n →
    let g := Nat.gcd (a n) (2 * n + 1)
    let y := a (n + 1)
    let C := 2 * y + (2 * (n + 1) + 1)
    1 < g → 2 * g ≤ y → g ∣ y → Nat.Coprime y C →
    y ^ 2 < C → ¬ C.Prime → C.minFac ≤ y

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a261302_R1_H1_R1_H1_R1_H2_R1_H2_R1

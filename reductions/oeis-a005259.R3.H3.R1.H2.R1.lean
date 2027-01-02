import OMAReductions.R_oeis_a005259_R3_H3_R1

/-!
Refine H2 at m = 604.
-/

namespace OMA.R_oeis_a005259_R3_H3_R1_H2_R1

open Polynomial Finset OMA.S_oeis_a005259

def H1 : Prop :=
  ∀ m : ℕ, 302 < m → m ≤ 604 → (∀ p r : ℕ, p.Prime → 5 ≤ p → (p % 8 = 3 ∨ p % 8 = 5) →
      (¬ 36 ^ (p-1) ≡ 1 [MOD p^2]) → m ≠ p^(r+1)) →
    Irreducible (aperyPoly m) → Irreducible (aperyPoly (2*m))

def H2 : Prop :=
  ∀ m : ℕ, 604 < m → (∀ p r : ℕ, p.Prime → 5 ≤ p → (p % 8 = 3 ∨ p % 8 = 5) →
      (¬ 36 ^ (p-1) ≡ 1 [MOD p^2]) → m ≠ p^(r+1)) →
    Irreducible (aperyPoly m) → Irreducible (aperyPoly (2*m))

theorem main : H1 → H2 → OMA.R_oeis_a005259_R3_H3_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 604
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005259_R3_H3_R1_H2_R1

import OMAReductions.R_oeis_a338139_c2_R1
import Mathlib

/-!
# Reduction oeis-a338139-c2.R1.H2.R1

The tail `H2` of `oeis-a338139-c2.R1` is the conjunction of Sun's two independent four-squares
clauses for `2000 < n`. They are separated: `H1` is the first clause (a representation with
`z ≤ w` and `x ^ 2 + 26 y ^ 2 - 11 x y` a power of `2`), and `H2` is the second clause (for
`n ≡ 1, 2 (mod 4)`, a representation with `x ^ 2 + 26 y ^ 2 - 11 x y` a power of `4`). Neither
clause implies the other, so each can be attacked on its own.
-/

namespace OMA.R_oeis_a338139_c2_R1_H2_R1

/-- The first clause on the tail `2000 < n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

/-- The second clause on the tail `2000 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → (n % 4 = 1 ∨ n % 4 = 2) →
    ∃ x y z w k : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 4 ^ k

theorem main : H1 → H2 → OMA.R_oeis_a338139_c2_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a338139_c2_R1_H2_R1

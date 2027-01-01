-- corrects: oeis-a157795
import Mathlib

/-!
Fujimura's problem for n = 3, cited in https://oeis.org/A157795.
The three vertices are obtained by increasing each coordinate in turn
by the same positive integer.
-/

namespace OMA.S_oeis_a157795_c2

def Admissible (n : ℕ) (S : Finset (ℕ × ℕ × ℕ)) : Prop :=
  (∀ p ∈ S, p.1 + p.2.1 + p.2.2 = n) ∧
  ∀ a b c r : ℕ, 0 < r →
    (a + r, b, c) ∈ S → (a, b + r, c) ∈ S → (a, b, c + r) ∉ S

theorem main :
    IsGreatest {k : ℕ | ∃ S : Finset (ℕ × ℕ × ℕ), Admissible 3 S ∧ S.card = k} 6 := by
  sorry

end OMA.S_oeis_a157795_c2

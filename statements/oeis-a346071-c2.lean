-- corrects: oeis-a346071
import Mathlib

/-!
OEIS A346071, https://oeis.org/A346071
Existence of every term and the three explicit examples, including minimality.
-/
namespace OMA.S_oeis_a346071_c2

def Rep (m : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  0 < p.2.2 ∧ p.2.2 < p.2.1 ∧ p.2.1 < p.1 ∧
    m ^ 3 = p.1 ^ 3 + p.2.1 ^ 3 + p.2.2 ^ 3

def Has (n m : ℕ) : Prop :=
  ∃ s : Finset (ℕ × ℕ × ℕ), n ≤ s.card ∧ ∀ p ∈ s, Rep m p

theorem main :
    (∀ n : ℕ, 0 < n → ∃ m, IsLeast {k | Has n k} m) ∧
    IsLeast {k | Has 1 k} 6 ∧ IsLeast {k | Has 2 k} 18 ∧
    IsLeast {k | Has 3 k} 54 := by sorry

end OMA.S_oeis_a346071_c2

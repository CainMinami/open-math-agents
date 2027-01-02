-- corrects: oeis-a229159
import Mathlib

/-!
OEIS A229159 (https://oeis.org/A229159), indexed here by the prime itself.
We strengthen the existence conjecture to a finite characterization of the
minimum in the sequence title. Relabel the specified side first, leaving
both orders of the other two sides available. The search must capture every
minimizer, even though the comparison is over unrestricted side lengths.
-/

namespace OMA.S_oeis_a229159_c2

def Triangle (p b c A : ℕ) : Prop :=
  0 < p ∧ 0 < b ∧ 0 < c ∧ p < b + c ∧ b < p + c ∧ c < p + b ∧ 0 < A ∧
    16 * (A : ℤ)^2 =
      ((p : ℤ) + b + c) * (-(p : ℤ) + b + c) * ((p : ℤ) - b + c) * ((p : ℤ) + b - c)

def cap (p : ℕ) := p * ((p / 2) * (p / 2 + 1))

instance (p b c A : ℕ) : Decidable (Triangle p b c A) := by unfold Triangle; infer_instance

def areas (p : ℕ) : Finset ℕ :=
  let sides := Finset.range (p + 4 * cap p + 1)
  let triples := Finset.range (cap p + 1) ×ˢ (sides ×ˢ sides)
  (triples.filter fun t => decide (Triangle p t.2.1 t.2.2 t.1)).image Prod.fst

theorem main :
    ∀ p : ℕ, p.Prime → 2 < p →
      ∃ m : ℕ, (∃ b c : ℕ, Triangle p b c m) ∧
        IsLeast (↑(areas p) : Set ℕ) m ∧
        (∀ b c A : ℕ, Triangle p b c A → m ≤ A) ∧
        (∀ b c : ℕ, Triangle p b c m → b + c ≤ p + 4 * m) := by
  sorry

end OMA.S_oeis_a229159_c2

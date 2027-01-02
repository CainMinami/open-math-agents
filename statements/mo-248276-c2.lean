-- corrects: mo-248276
import Mathlib

/-!
# Some equalities involving prime powers
https://mathoverflow.net/questions/248276/some-equalities-involving-prime-powers

At some fixed b in {8, 8546}, both classes have solutions and the proposed
contrast (infinitely many for a > 1, finitely many for a = 1) fails at that b.
The proof does not specify which of these two exponents works.

More generally, infinitely many solutions with a > 1 at any fixed b imply
infinitely many with a = 1 at a single controlled exponent B, and at every
exponent B + 2n(B + 1).

The fixed-exponent finiteness question for a = 1 alone is equivalent to the
existence of a nondecreasing lower bound on b tending to infinity with p for
all solutions. This equivalence leaves open which alternative holds.
-/

namespace OMA.S_mo_248276_c2

open Filter

def IsSolution (p a b x y : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ 0 < a ∧ 0 < b ∧ 0 < x ∧ 0 < y ∧
  Odd x ∧ Odd y ∧ p.Coprime x ∧ p.Coprime y ∧ x.Coprime y ∧
  p ^ a * x * y = p ^ b + x + y

def higherSolutions (b : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | 1 < t.2.1 ∧ IsSolution t.1 t.2.1 b t.2.2.1 t.2.2.2}

def unitSolutions (b : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | IsSolution t.1 1 b t.2.1 t.2.2}

theorem main :
    (∃ b ∈ ({8, 8546} : Set ℕ),
      (higherSolutions b).Nonempty ∧ (unitSolutions b).Nonempty ∧
      ¬ ((higherSolutions b).Infinite ∧ (unitSolutions b).Finite)) ∧
    (∀ b : ℕ, (higherSolutions b).Infinite →
      ∃ B : ℕ, b < B ∧ B ≤ 8 * b ^ 2 ∧
        ∀ n : ℕ, (unitSolutions (B + 2 * n * (B + 1))).Infinite) ∧
    ((∀ b : ℕ, (unitSolutions b).Finite) ↔
      ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧
        ∀ p a b x y : ℕ, IsSolution p a b x y → f p ≤ b) := by
  sorry

end OMA.S_mo_248276_c2

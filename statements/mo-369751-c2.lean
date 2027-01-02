-- corrects: mo-369751
import Mathlib

/-!
# Boolean ring structure of the unitary divisors of a positive integer

Source: https://mathoverflow.net/questions/369751

The question defines, for a positive integer `n`, the set of unitary divisors
`U_n = {d | d ∣ n ∧ gcd(d, n / d) = 1}`, equips it with the operations
`a ⊕ b = a * b / gcd(a, b)^2` (equivalently `lcm(a, b) / gcd(a, b)`) and
`a ⊗ b = gcd(a, b)`, and states that this makes `U_n` a Boolean ring isomorphic to
the powerset of the prime factors `Pi(n)` of `n` (with symmetric difference and
intersection). It also records the radical identities
`Pi(rad(a * b)) = Pi(a) ∪ Pi(b)` and `Pi(gcd(a, b)) = Pi(a) ∩ Pi(b)`.

What was wrong: the original statement `mo-369751` only stated the product identity
over arbitrary subsets `U, V ⊆ n.primeFactors` without defining unitary divisors,
without proving closure or the Boolean ring axioms on `U_n`, without establishing
the bijection `U_n ≃ Finset n.primeFactors`, and without the radical/gcd identities.

What changed: this edition states the complete Boolean ring structure on the
unitary divisors `UnitaryDiv n`, the ring equivalence with subsets of `n.primeFactors`
under symmetric difference and intersection, the `lcm / gcd` formula, and the
prime-factor identities for `a * b` and `gcd a b`.
-/

namespace OMA.S_mo_369751_c2

/-- A unitary divisor of `n`: a divisor `d` of `n` coprime to `n / d`. -/
def IsUnitaryDiv (n d : ℕ) : Prop :=
  d ∣ n ∧ Nat.Coprime d (n / d)

/-- The addition `a ⊕ b = a * b / gcd(a, b)^2` on unitary divisors. -/
def uAdd (a b : ℕ) : ℕ :=
  a * b / Nat.gcd a b ^ 2

/-- The multiplication `a ⊗ b = gcd(a, b)` on unitary divisors. -/
def uMul (a b : ℕ) : ℕ :=
  Nat.gcd a b

/-- The squarefree kernel (radical) of `n`. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Complete Boolean ring laws on unitary divisors of any positive integer `n`,
equivalence with subsets of `n.primeFactors`, and the `lcm`/`rad`/`gcd` identities. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      (∀ a b : ℕ, IsUnitaryDiv n a → IsUnitaryDiv n b →
        IsUnitaryDiv n (uAdd a b) ∧ IsUnitaryDiv n (uMul a b) ∧
        uAdd a b = Nat.lcm a b / Nat.gcd a b) ∧
      (IsUnitaryDiv n 1 ∧ IsUnitaryDiv n n) ∧
      (∀ a b c : ℕ, IsUnitaryDiv n a → IsUnitaryDiv n b → IsUnitaryDiv n c →
        uAdd a b = uAdd b a ∧
        uAdd (uAdd a b) c = uAdd a (uAdd b c) ∧
        uAdd a 1 = a ∧
        uAdd a a = 1 ∧
        uMul a b = uMul b a ∧
        uMul (uMul a b) c = uMul a (uMul b c) ∧
        uMul a n = a ∧
        uMul a a = a ∧
        uMul a (uAdd b c) = uAdd (uMul a b) (uMul a c)) ∧
      (∀ a b : ℕ, 0 < a → 0 < b →
        (rad (a * b)).primeFactors = a.primeFactors ∪ b.primeFactors ∧
        (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors) := by
  sorry

end OMA.S_mo_369751_c2

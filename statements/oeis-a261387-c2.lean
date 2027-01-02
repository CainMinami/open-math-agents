-- corrects: oeis-a261387
import Mathlib

/-!
# Primes that are primitive roots modulo each other (OEIS A261387)

Source: OEIS A261387, name: "Number of ways to write n = k + m with 0 < k < m < n such that prime(k)
is a primitive root modulo prime(m) and also prime(m) is a primitive root modulo prime(k)."
Comments: "Conjecture: (i) a(n) > 0 except for n = 1, 2, 8. (ii) Any positive rational number r not
equal to 1 can be written as m/n, where m and n are positive integers such that prime(m) is a
primitive root modulo prime(n) and also prime(n) is a primitive root modulo prime(m)."

**What was wrong.** The earlier file stated part (i) for every natural number n, also for n = 0. The
entry starts at n = 1. For n = 0 there is no representation, and 0 is not among the exceptions, so
the file was false for this reason alone. The accepted disproof uses only n = 0.

**What changed.** Part (i) is stated for n >= 1. Part (ii) is unchanged.

Notes.
* prime(i) is the i-th prime, counted from 1, so prime(1) = 2.
* A prime p is a primitive root modulo a prime q when its class modulo q has multiplicative order q
  - 1. Modulo 2 every odd prime is a primitive root, as in the example for a(7) in the entry.
* Checked by computer: part (i) holds for n <= 3000, and part (ii) for all fractions r = s/t or t/s
  with 1 <= t < s <= 24.
-/

namespace OMA.S_oeis_a261387_c2

/-- The `i`-th prime, counted from `1`. -/
noncomputable def pr (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- The `i`-th and the `j`-th prime are primitive roots modulo each other. -/
def Mutual (i j : ℕ) : Prop :=
  IsPrimitiveRoot (pr i : ZMod (pr j)) (pr j - 1) ∧ IsPrimitiveRoot (pr j : ZMod (pr i)) (pr i - 1)

/-- **Conjecture (A261387), parts (i) and (ii).** -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ((∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧ Mutual k m) ↔
      n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 8)) ∧
    ∀ r : ℚ, 0 < r → r ≠ 1 →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / (n : ℚ) ∧ Mutual m n := by
  sorry

end OMA.S_oeis_a261387_c2

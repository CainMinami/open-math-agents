-- corrects: oeis-a238580
import Mathlib

/-!
# Chen primes prime(k)*prime(n) - 2 (OEIS A238580)

Source: OEIS A238580, name: "a(n) = |{0 < k <= n: 2*k + 1 and prime(k)*prime(n) - 2 are both
prime}|." Comments: "Conjecture: a(n) > 0 for all n > 0, and a(n) = 1 only for n = 1, 2, 4, 7, 8,
10, 28, 34,37, 77."

**What was wrong.** The printed list has lost the number 29. The data of the entry give a(28) = 1
and a(29) = 1, and 28 is in the list but 29 is not. For n = 29 only k = 8 works: 17 is prime, and
prime(8)*prime(29) - 2 = 19*109 - 2 = 2069 is prime. The accepted disproof uses only this slip.

**What changed.** The number 29 is added to the list. This is a repair of the printed list.

Notes.
* prime(k) is the k-th prime, counted from 1, so prime(1) = 2.
* The subtraction is safe, since prime(k)*prime(n) >= 4.
* "Only for" is stated as: if a(n) = 1, then n is in the list.
* Checked by computer for n <= 12000: a(n) > 0, and a(n) = 1 exactly for the eleven numbers of the
  list with 29 added.
-/

namespace OMA.S_oeis_a238580_c2

/-- The `n`-th prime, counted from `1`. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A238580. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => (2 * k + 1).Prime ∧ (pr k * pr n - 2).Prime).card

/-- **Conjecture (A238580), with 29 in the list.** -/
theorem main :
    (∀ n : ℕ, 0 < n → 0 < a n) ∧
      ∀ n : ℕ, a n = 1 → n ∈ ({1, 2, 4, 7, 8, 10, 28, 29, 34, 37, 77} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a238580_c2

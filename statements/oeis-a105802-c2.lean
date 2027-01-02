-- corrects: oeis-a105802
import Mathlib

/-!
# A105802 and A068499
https://oeis.org/A105802

We isolate Alexander Adamchuk's observation for every index in A068499.
The separate prime-index formula conflicts with the listed terms.
Fibonacci divisors are counted by value, so 1 occurs only once.
-/

namespace OMA.S_oeis_a105802_c2

noncomputable def c (m : ℕ) : ℕ :=
  Set.ncard {d : ℕ | d ∣ Nat.fib m ∧ ∃ j, Nat.fib j = d}

noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 ≤ m ∧ c m = n}

theorem main : ∀ k : ℕ, Nat.factorial k % (k + 1) ≠ 0 →
    a (2 * k + 1) = 3 * 2 ^ k := by sorry

end OMA.S_oeis_a105802_c2

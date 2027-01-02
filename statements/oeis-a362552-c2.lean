-- corrects: oeis-a362552
import Mathlib

/-!
# A permutation with the primes in natural order (OEIS A362552)

Source: OEIS A362552, "a(n) = n for n <= 2. For n > 2, a(n) is the least novel k (with rad(k) !=
rad(a(n-1))) such that k shares a nontrivial divisor with one of a(n-1), a(n-2), but not with the
other." Comment: "Conjectured to be a permutation of the positive integers in which the primes
appear in natural order."

**What was wrong.** The earlier statement asked only for a permutation. The second half of the
sentence, the order of the primes, was missing.

**What changed.** The order of the primes is added to `main`. The definition of the sequence is the
same.

Notes.
* rad(k) is the product of the primes that divide k, so rad(k) = rad(j) means that k and j have the
  same prime factors. Sharing a nontrivial divisor means gcd > 1.
* Here the indices start at 0: `a n` is the term a(n+1) of the entry.
* If a step had no candidate, the infimum would be 0, and `main` says that no term is 0.
* Checked by computer on 20000 terms: the listed terms agree, every number below 10529 appears, and
  the 1286 primes among the terms are the first ones in increasing order.
-/

namespace OMA.S_oeis_a362552_c2

/-- The term after the terms `l`, listed with the latest term first. -/
noncomputable def next (l : List ℕ) : ℕ :=
  match l with
  | x :: y :: _ =>
      sInf {k | 0 < k ∧ k ∉ l ∧ k.primeFactors ≠ x.primeFactors ∧
        (1 < Nat.gcd k x ↔ ¬ 1 < Nat.gcd k y)}
  | _ => l.length + 1

/-- The first `n` terms, with the latest term first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => next (terms n) :: terms n

/-- The sequence A362552, with the indices shifted to start at `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (terms n)

/-- The conjecture of OEIS A362552: a permutation of the positive integers, with the primes in
increasing order. -/
theorem main :
    ((∀ n : ℕ, 0 < a n) ∧ Function.Injective a ∧ ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m) ∧
    (∀ i j : ℕ, (a i).Prime → (a j).Prime → i < j → a i < a j) := by
  sorry

end OMA.S_oeis_a362552_c2

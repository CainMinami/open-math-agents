-- corrects: oeis-a361129
import Mathlib

/-!
# The middle parts of the terms of A360519 (OEIS A361129)

Source: OEIS A361129, comment: "Conjecture: All terms are odd, and every odd number eventually
appears." The entry is built on b = A360519, "the lexicographically earliest infinite sequence
{a(n)} of distinct elements of C such that, for n>2, a(n) has a common factor with a(n-1) but not
with a(n-2)", where C is 1 together with the numbers that have at least two distinct prime factors.

**What was wrong.** The earlier statement chose at each step the least candidate for the two
conditions on common factors. This runs into a dead end, and the sequence then became 0: a term all
of whose primes divide the term before it has no successor. The disproof used only that.

**What changed.** The third condition of the theorem in A360519 is added: "The set Ker(m) \
Ker(a(n-1)) is nonempty", that is, a new term has a prime that does not divide the term before it.
With it the sequence never stops. The conjecture is the same.

Notes.
* b(1) = 1, b(2) = 6, offset 1. A361129 starts at n = 2.
* M(n) is b(n) divided by the p-parts of b(n) for the primes p that b(n) shares with b(n-1) or with
  b(n+1). The p-part is the highest power of p that divides b(n).
* Checked by computer on 15000 terms: the listed values of both entries agree, every M(n) is odd,
  and every odd number below 195 appears.
-/

namespace OMA.S_oeis_a361129_c2

/-- `m` can follow the terms `l`, listed with the latest term first. -/
def Admissible (l : List ℕ) (m : ℕ) : Prop :=
  (m = 1 ∨ 2 ≤ m.primeFactors.card) ∧ m ∉ l ∧
  (match l with
   | x :: y :: _ =>
      1 < Nat.gcd m x ∧ Nat.gcd m y = 1 ∧ ∃ p ∈ m.primeFactors, p ∉ x.primeFactors
   | _ => True)

/-- The first `n` terms of A360519, with the latest term first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | n + 1 => sInf {m | Admissible (terms n) m} :: terms n

/-- A360519, with `b 1 = 1`. -/
noncomputable def b (n : ℕ) : ℕ := (terms n).headD 0

/-- The product of the `p`-parts of `n` over the primes `p` that divide `g`. -/
noncomputable def part (n g : ℕ) : ℕ := ∏ p ∈ g.primeFactors, p ^ n.factorization p

/-- A361129, for `n ≥ 2`. -/
noncomputable def M (n : ℕ) : ℕ :=
  b n / (part (b n) (Nat.gcd (b (n - 1)) (b n)) * part (b n) (Nat.gcd (b n) (b (n + 1))))

/-- The conjecture of OEIS A361129. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → Odd (M n)) ∧ (∀ k : ℕ, Odd k → ∃ n : ℕ, 2 ≤ n ∧ M n = k) := by
  sorry

end OMA.S_oeis_a361129_c2

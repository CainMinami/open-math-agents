-- corrects: mo-440463
import Mathlib

/-!
# Testing equivalence of primes by counting Fibonacci residues

For a common least period, count distinct residues for three moduli. Each
count can be computed separately, retaining only a set of residues, with
no indices or partition blocks. For distinct primes the third modulus is
their product. Using the lcm also covers equal primes.

Source: https://mathoverflow.net/questions/440463
-/

namespace OMA.S_mo_440463_c2

def IsPisano (m n : ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m} n

def Equivalent (p q : ℕ) : Prop :=
  ∃ n, IsPisano p n ∧ IsPisano q n ∧
    ∀ i < n, ∀ j < n, (Nat.fib i % p = Nat.fib j % p ↔ Nat.fib i % q = Nat.fib j % q)

def residueCount (m n : ℕ) : ℕ :=
  ((Finset.range n).image (fun i => Nat.fib i % m)).card

theorem main :
    ∀ p q : ℕ, p.Prime → q.Prime →
      (Equivalent p q ↔ ∃ n, IsPisano p n ∧ IsPisano q n ∧
        residueCount p n = residueCount (Nat.lcm p q) n ∧
        residueCount q n = residueCount (Nat.lcm p q) n) := by
  sorry

end OMA.S_mo_440463_c2

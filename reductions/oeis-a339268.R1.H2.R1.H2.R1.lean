import OMAReductions.R_oeis_a339268_R1_H2_R1
import Mathlib

/-!
The step asks for a prime among the candidates `2 ^ (j + 1) - c`, `c = 2 * p + 1`, from the
hypothesis that the candidates escape every bounded sieve: for each `B` some `j ≥ B` has no
prime factor `l ≤ B` in `2 ^ (j + 1) - c`.

Escaping the sieve at level `B ≤ j` is far weaker than primality: a candidate below `2 ^ (j + 1)`
with every prime factor above `B` can still carry about `j / log B` prime factors. Primality by
trial division needs the sieve at level `Nat.sqrt (2 ^ (j + 1) - c)`, which is exponential in `j`.

`H1` is exactly that upgrade of the sieve level, from `B ≤ j` to the square root of the
candidate, and is the part that the covering-congruence analysis leaves open. `H2` is the
trial-division step: a candidate with no prime factor up to its integer square root is prime.
-/

namespace OMA.R_oeis_a339268_R1_H2_R1_H2_R1

/-- Upgrade of the sieve level: escaping every sieve of level `B` at some exponent `j ≥ B`
produces an exponent whose candidate has no prime factor up to its integer square root. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∀ B : ℕ, ∃ j ≥ B, 2 * Nat.nth Nat.Prime (n - 1) + 1 ≤ 2 ^ j ∧
      ∀ l : ℕ, l.Prime → l ≤ B → ¬l ∣ 2 ^ (j + 1) - (2 * Nat.nth Nat.Prime (n - 1) + 1)) →
    ∃ j : ℕ, 2 * Nat.nth Nat.Prime (n - 1) + 1 ≤ 2 ^ j ∧
      ∀ l : ℕ, l.Prime →
        l ≤ Nat.sqrt (2 ^ (j + 1) - (2 * Nat.nth Nat.Prime (n - 1) + 1)) →
        ¬l ∣ 2 ^ (j + 1) - (2 * Nat.nth Nat.Prime (n - 1) + 1)

/-- Trial division: a candidate with no prime factor up to its integer square root is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∃ j : ℕ, 2 * Nat.nth Nat.Prime (n - 1) + 1 ≤ 2 ^ j ∧
      ∀ l : ℕ, l.Prime →
        l ≤ Nat.sqrt (2 ^ (j + 1) - (2 * Nat.nth Nat.Prime (n - 1) + 1)) →
        ¬l ∣ 2 ^ (j + 1) - (2 * Nat.nth Nat.Prime (n - 1) + 1)) →
    ∃ j : ℕ, 2 * Nat.nth Nat.Prime (n - 1) + 1 ≤ 2 ^ j ∧
      (2 ^ (j + 1) - (2 * Nat.nth Nat.Prime (n - 1) + 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a339268_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  dsimp only
  intro hyp
  exact h2 n hn (h1 n hn hyp)

end OMA.R_oeis_a339268_R1_H2_R1_H2_R1

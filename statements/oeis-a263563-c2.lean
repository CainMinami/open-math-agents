-- corrects: oeis-a263563
import Mathlib

/-!
# The self-describing sequence A263563 is a permutation of the positive integers

Source: https://oeis.org/A263563: "A self-describing sequence: when the sequence is read as a string
of decimal digits, a(n) can be read from position n (ignoring leading zeros). This sequence is the
lexicographically earliest sequence of distinct terms with this property." and, in the comments,
"This sequence is conjectured to be a permutation of natural numbers".

**What was wrong.** The digit string was the concatenation of the terms. The sequence of the entry
does not have that property: the concatenation 1, 2, ..., 9, 10, 11, 110, 100, ... has the digits 1,
1, 1 at the positions 12, 13, 14, and a(12) = 110. The table of the entry shows what is meant: the
terms overlap in one digit string, and each term a(n) is read in it from position n ("011" at 11,
"110" at 12, "100" at 13, "0012" at 14, "0120" at 15, ...).

**What changed.** The digit string D is no longer tied to the concatenation. The only condition is
the one of the table: from position n on, D has some zeros and then the digits of a(n).

Notes.
* b k is the term a(k + 1), and the positions in D start at 1. Terms are positive and distinct.
* "Lexicographically earliest" means that no other sequence with the property is smaller at the
  first place where the two differ.
* Numerical check: the greedy construction from this definition gives the 57 terms shown in the
  entry. In 60000 terms, all the numbers up to 1074 occur.
-/

namespace OMA.S_oeis_a263563_c2

/-- The decimal digits of m, the most significant one first. -/
def digs (m : ℕ) : List ℕ := (Nat.digits 10 m).reverse

/-- The terms b 0, b 1, ... are positive and distinct, and there is a digit string D in which each
b k can be read from position k + 1, after some zeros. -/
def SelfDescribing (b : ℕ → ℕ) : Prop :=
  (∀ k, 0 < b k) ∧ Function.Injective b ∧
    ∃ D : ℕ → ℕ, ∀ k, ∃ j, (∀ t < j, D (k + 1 + t) = 0) ∧
      ∀ i < (digs (b k)).length, D (k + 1 + j + i) = (digs (b k)).getD i 0

/-- The sequence c is smaller than b in the lexicographic order. -/
def LexLt (c b : ℕ → ℕ) : Prop := ∃ k, (∀ i < k, c i = b i) ∧ c k < b k

/-- **Conjecture (A263563).** The lexicographically earliest self-describing sequence contains all
the positive integers. -/
theorem main : ∀ b : ℕ → ℕ, SelfDescribing b → (∀ c, SelfDescribing c → ¬ LexLt c b) →
    ∀ m : ℕ, 0 < m → ∃ k, b k = m := by
  sorry

end OMA.S_oeis_a263563_c2

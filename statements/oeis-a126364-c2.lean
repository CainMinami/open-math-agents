-- corrects: oeis-a126364
import Mathlib

/-!
# A126364: the digit strings themselves, their number, and the refuted relation to A025565

Source: https://oeis.org/A126364
Auxiliary sequences: https://oeis.org/A025565 and https://oeis.org/A025564
Credit: the earlier edition of this problem is by @Heart-galaxy; this edition keeps its
definitions and its (refuted) statement of the proposed relation unchanged and adds the objects
the entry names.

## The entry

A126364 (offset 1, R. H. Hardin, Dec 26 2006) is named: number of base 10 n-digit numbers with
adjacent digits differing by one or less. Data 10, 28, 80, 230, 664, 1922, ... The entry's terms
count digit strings with leading zeros allowed: a(1) = 10 counts the digit 0, and a(2) = 28, whereas
forbidding a leading zero would give 26. Daniel Forgues conjectured (Aug 23 2011)
a(n) = 3*a(n-1) - A025565(n) for n >= 2; the earlier edition shows that this fails at n = 12.

## The objects

An n-digit string is a function `Fin n -> Fin 10`; it is `Smooth` when any two consecutive digits
differ by at most one. `N n` is the number of smooth strings of length n, the number the entry
names.

## Conventions

Leading zeros are allowed, as the entry's data require (see above). For n = 0 there is one string,
the empty one, and it is smooth, so N 0 = 1, the earlier edition's value a(0) = 1 below the
entry's offset.

## What is stated

`adjacency`, `row`, `a`, `T` and `a025565` are the earlier edition's definitions: `a n` is the sum
of the n-th row of a 10-state transfer recurrence. Part (i) says that the number of smooth digit
strings of length n is `a n`, for every n -- the clause the entry's name supplies and the earlier
edition left out (it asserts in prose that the recurrence counts these strings, but does not state
or prove it). Part (ii) is the negation of the earlier edition's statement of Forgues' relation,
which its proof on main establishes at n = 12; it is kept word for word inside the negation.

## Earlier work

The name, the data and the conjecture are the OEIS entry's (R. H. Hardin; Daniel Forgues). The
transfer definitions, A025565's array, the statement of the relation and its refutation at n = 12
are the earlier edition and its proof on main (which records that its first version came in
upstream PR 9939). The enumeration of the named strings and its identification with `a n` are this
edition's. No public Lean formalisation of part (i) was found.
-/

namespace OMA.S_oeis_a126364_c2

/-- Allowed adjacent decimal digits, including equality. -/
def adjacency : Matrix (Fin 10) (Fin 10) ℕ := fun i j =>
  if i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 then 1 else 0

/-- Counts of smooth decimal words of length k+1 by their final digit. -/
def row : ℕ → Fin 10 → ℕ
  | 0 => fun _ => 1
  | k + 1 => adjacency.mulVec (row k)

/-- The word-counting sequence, with the empty-word convention at zero. -/
def a (n : ℕ) : ℕ := if n = 0 then 1 else ∑ i : Fin 10, row (n - 1) i

/-- The zero-indexed triangular array given in A025564 and in the code for A025565. -/
def T : ℕ → ℤ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 ∨ k = 2 then 1 else if k = 1 then 2 else 0
  | n + 2, k => T (n + 1) (k - 2) + T (n + 1) (k - 1) + T (n + 1) k

/-- A025565, whose positive index n uses entry (n-1,n-1) of the zero-indexed array. -/
def a025565 (n : ℕ) : ℕ := T (n - 1) ((n - 1 : ℕ) : ℤ)

/-- A string of n decimal digits in which consecutive digits differ by at most one. -/
def Smooth {n : ℕ} (w : Fin n → Fin 10) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (w i : ℕ) ≤ w j + 1 ∧ (w j : ℕ) ≤ w i + 1

instance {n : ℕ} : DecidablePred (@Smooth n) := fun w => by unfold Smooth; infer_instance

/-- The number of smooth strings of n decimal digits (leading zeros allowed). -/
def N (n : ℕ) : ℕ := (Finset.univ.filter fun w : Fin n → Fin 10 => Smooth w).card

/-- (i) The count of the named strings is `a n`; (ii) Forgues' relation fails. -/
theorem main : (∀ n : ℕ, N n = a n) ∧
    ¬ (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) - (a025565 n : ℤ)) := by
  sorry

end OMA.S_oeis_a126364_c2

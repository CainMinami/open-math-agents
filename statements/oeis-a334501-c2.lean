-- corrects: oeis-a334501
import Mathlib

/-!
# OEIS A334501: Generating function for Rule 190 eventual periods on a finite ring

Source: https://oeis.org/A334501 (Conjecture by Colin Barker, May 9 2020)
Credit: parent oeis-a334501 (@garrytaulu) + @yhay81

The parent statement `oeis-a334501` conjoined Colin Barker's generating-function conjecture
with his recurrence `a(n) = 2*a(n-4) - a(n-8)` for `n > 8`. Because the generating function
has numerator coefficient `-2` at `x^11` (and `-1` at `x^10`), those two clauses directly
contradicted each other at `n = 11`, allowing a 5-line disproof without evaluating `a(n)`.

This corrected edition states Colin Barker's generating-function conjecture for `a(n)` alone
(which implies the recurrence `a(n) = 2*a(n-4) - a(n-8)` for `n > 11`).

Not covered: the false `n > 8` recurrence clause (which fails at `n = 10, 11`).
-/

namespace OMA.S_oeis_a334501_c2

def step (n s : Nat) : Nat :=
  let left := (2 * s) % (2^n) + s / (2^(n-1))
  let right := s / 2 + (s % 2) * (2^(n-1))
  (left ^^^ s) ||| right

def state (n : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => step n (state n t)

def bit (n t : Nat) : Nat := state n t % 2

def Eventual (n p : Nat) : Prop :=
  0 < p ∧ ∃ start, ∀ t, start ≤ t → bit n (t + p) = bit n t

def Fundamental (n p : Nat) : Prop :=
  Eventual n p ∧ ∀ q, Eventual n q → p ≤ q

/-- Offset one, with zero constant coefficient for the generating function. -/
noncomputable def a (n : Nat) : Nat := by
  classical
  exact if n = 0 then 0 else if h : ∃ p, Fundamental n p then Classical.choose h else 0

/-- Coefficients of the numerator as given in OEIS, including its leading x. -/
def numerator : Nat → Int
  | 1 | 2 | 3 => 1
  | 4 => 4
  | 5 => 3
  | 6 => 4
  | 7 => 5
  | 8 => -4
  | 10 => -1
  | 11 => -2
  | _ => 0

/-- Formal generating-series equality, expressed coefficient by coefficient.
The given denominator `(1-x)^2(1+x)^2(1+x^2)^2` equals `(1-x^4)^2`. -/
def generatingFunction : Prop :=
  ∀ n : Nat, (a n : Int) - 2 * (if 4 ≤ n then (a (n-4) : Int) else 0)
    + (if 8 ≤ n then (a (n-8) : Int) else 0) = numerator n

theorem main : generatingFunction := by
  sorry

end OMA.S_oeis_a334501_c2

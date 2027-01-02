-- corrects: oeis-a243515
import Mathlib

/-!
# A243515: length n+2 0..6 arrays avoiding aba and abb with new values in order, counted on the arrays

Source: https://oeis.org/A243515
Credit: completing edition by @pankajarm (former edition by @eliayousf).

**The entry.** A243515 (offset 1), by R. H. Hardin: Number of length n+2 0..6 arrays with no three
elements in a row with pattern aba or abb (with a!=b) and new values 0..6 introduced in 0..6
order. Data 3, 5, 10, 25, 77, 279, 1134, 4979, 22981, ... Formula section:
  Conjectures from Colin Barker, Nov 02 2018:
  G.f.: x*(3 - 31*x + 106*x^2 - 141*x^3 + 60*x^4) / ((1 - x)^2*(1 - 2*x)*(1 - 3*x)*(1 - 5*x)).
  a(n) = (147 + 2^(5+n) + 4*3^(1+n) + 5^n + 36*n) / 96.

**What is stated.** An array of length n + 2 with values in 0..6 is a list `l : List (Fin 7)` of
length n + 2. New values are introduced in order 0, 1, 2, ... when, reading from the left, each
entry is at most the number of distinct values seen before it (so the first entry is 0 and each
new value is one more than the largest earlier one); `Grows m l` says this when m values have been
seen before l, and `NewInOrder l` is `Grows 0 l`. Three elements in a row x, y, z have pattern aba
or abb with a != b when x ≠ y and z = x or z = y (`Bad x y z`); `NoBad l` says that no three
adjacent entries of l have such a pattern. a(n) is the number of lists of length n + 2 with both
properties. The theorem has two conjuncts, about this count: Barker's g.f. times its
denominator, for the series with coefficient a(n) at x^n for n >= 1 and 0 at x^0 (the entry's
g.f. starts at x), and Barker's closed form (times its denominator) for n >= 1, as in the former
edition.

**Earlier edition.** The former edition (statement by @eliayousf, site PR 2134; proof by @eliayousf, PR 25074; a shorter proof by @vubui, PR 63467) defines a(n), for n >= 1, as the length of a list of
suffixes built letter by letter from a state (largest letter, last two letters) after an initial
0, and proves Barker's two formulas for that number. This edition keeps those conjuncts and states them for the arrays
themselves.

**Earlier work.** No Lean proof of the count over the arrays was found (the site's issues and pull
requests for A243515, the public-repository lists); the former edition's Lean proofs are about the
enumeration of suffixes. New here is only the Lean proof that the enumeration counts the arrays.
-/

namespace OMA.S_oeis_a243515_c2

/-- `Grows m l`: reading `l` from the left, each entry is at most the number of distinct values
seen so far, starting with `m` values seen. -/
def Grows : ℕ → List (Fin 7) → Prop
  | _, [] => True
  | m, z :: t => z.val ≤ m ∧ Grows (max m (z.val + 1)) t

/-- New values are introduced in the order 0, 1, 2, ... -/
def NewInOrder (l : List (Fin 7)) : Prop := Grows 0 l

/-- Three elements in a row have pattern aba or abb with a ≠ b. -/
def Bad (x y z : Fin 7) : Prop := x ≠ y ∧ (z = x ∨ z = y)

/-- No three adjacent entries have pattern aba or abb with a ≠ b. -/
def NoBad : List (Fin 7) → Prop
  | x :: y :: z :: t => ¬ Bad x y z ∧ NoBad (y :: z :: t)
  | _ => True

/-- A243515: the number of length `n + 2` arrays with values in 0..6, no three elements in a row
with pattern aba or abb, and new values introduced in order. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {l : List (Fin 7) | l.length = n + 2 ∧ NewInOrder l ∧ NoBad l}

open PowerSeries in
/-- Barker's g.f. and closed form, for the number of arrays. -/
theorem main :
    ((1 - X) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 5 * X) * PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      X * (3 - 31 * X + 106 * X ^ 2 - 141 * X ^ 3 + 60 * X ^ 4)) ∧
    (∀ n : ℕ, 1 ≤ n → 96 * a n = 147 + 2 ^ (5 + n) + 4 * 3 ^ (1 + n) + 5 ^ n + 36 * n) := by
  sorry

end OMA.S_oeis_a243515_c2

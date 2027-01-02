-- corrects: oeis-a243516
import Mathlib

/-!
# A243516: length n+2 0..7 arrays avoiding aba and abb with new values in order, counted on the arrays

Source: https://oeis.org/A243516
Credit: completing edition by @pankajarm (former edition by @eliayousf and @1-13rm0d).

**The entry.** A243516 (offset 1), by R. H. Hardin: Number of length n+2 0..7 arrays with no three
elements in a row with pattern aba or abb (with a!=b) and new values 0..7 introduced in 0..7
order. Data 3, 5, 10, 25, 77, 280, 1156, 5267, 25915, ... Formula section:
  Conjectures from Colin Barker, Nov 02 2018:
  G.f.: x*(3 - 46*x + 258*x^2 - 655*x^3 + 739*x^4 - 288*x^5) / ((1 - x)^2*(1 - 2*x)*(1 - 3*x)*(1 - 4*x)*(1 - 6*x)).
  a(n) = (2722 + 675*2^n + 25*2^(1+2*n) + 50*3^(1+n) + 2^n*3^(1+n) + 660*n) / 1800.

**What is stated.** An array of length n + 2 with values in 0..7 is a list `l : List (Fin 8)` of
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

**Earlier edition.** The former edition (statement by @eliayousf, site PR 2229; proof by @eliayousf, PR 25133; later proofs by @1-13rm0d, PR 223700, and @andreafulcheri, PR 201681) defines a(n), for n >= 1, as the length of a list of
suffixes built letter by letter from a state (largest letter, last two letters) after an initial
0, and proves Barker's two formulas for that number. This edition keeps those conjuncts and states them for the arrays
themselves.

**Earlier work.** No Lean proof of the count over the arrays was found (the site's issues and pull
requests for A243516, the public-repository lists); the former edition's Lean proofs are about the
enumeration of suffixes. New here is only the Lean proof that the enumeration counts the arrays.
-/

namespace OMA.S_oeis_a243516_c2

/-- `Grows m l`: reading `l` from the left, each entry is at most the number of distinct values
seen so far, starting with `m` values seen. -/
def Grows : ℕ → List (Fin 8) → Prop
  | _, [] => True
  | m, z :: t => z.val ≤ m ∧ Grows (max m (z.val + 1)) t

/-- New values are introduced in the order 0, 1, 2, ... -/
def NewInOrder (l : List (Fin 8)) : Prop := Grows 0 l

/-- Three elements in a row have pattern aba or abb with a ≠ b. -/
def Bad (x y z : Fin 8) : Prop := x ≠ y ∧ (z = x ∨ z = y)

/-- No three adjacent entries have pattern aba or abb with a ≠ b. -/
def NoBad : List (Fin 8) → Prop
  | x :: y :: z :: t => ¬ Bad x y z ∧ NoBad (y :: z :: t)
  | _ => True

/-- A243516: the number of length `n + 2` arrays with values in 0..7, no three elements in a row
with pattern aba or abb, and new values introduced in order. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {l : List (Fin 8) | l.length = n + 2 ∧ NewInOrder l ∧ NoBad l}

open PowerSeries in
/-- Barker's g.f. and closed form, for the number of arrays. -/
theorem main :
    ((1 - X) ^ 2 * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 6 * X) * PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      X * (3 - 46 * X + 258 * X ^ 2 - 655 * X ^ 3 + 739 * X ^ 4 - 288 * X ^ 5)) ∧
    (∀ n : ℕ, 1 ≤ n → 1800 * a n = 2722 + 675 * 2 ^ n + 25 * 2 ^ (1 + 2 * n) +
      50 * 3 ^ (1 + n) + 2 ^ n * 3 ^ (1 + n) + 660 * n) := by
  sorry

end OMA.S_oeis_a243516_c2

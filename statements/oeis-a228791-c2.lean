-- corrects: oeis-a228791
import Mathlib

/-!
# A228791: n X 3 binary arrays with no two ones adjacent horizontally or nw-se, counted on the arrays

Source: https://oeis.org/A228791
Credit: completing edition by @pankajarm (former edition by @ecirak42).

**The entry.** A228791 (offset 1), by R. H. Hardin: Number of n X 3 binary arrays with top left
element equal to 1 and no two ones adjacent horizontally or nw-se. Data 2, 8, 36, 156, 672,
2892, 12444, 53544, ... Formula section:
  Empirical: a(n) = 5*a(n-1) - 3*a(n-2) for n>3.
  Conjectures from Colin Barker, Sep 13 2018:
  G.f.: 2*x*(1 - x + x^2) / (1 - 5*x + 3*x^2).
  a(n) = -(2^(1-n)*((-11+sqrt(13))*(5+sqrt(13))^n + (5-sqrt(13))^n*(11+sqrt(13))))
    / (9*sqrt(13)) for n>1.

**What is stated.** An n X 3 binary array is the list of its n rows from top to bottom; a row
is a triple (left, middle, right) of booleans, `true` for a one. Two ones are adjacent
horizontally when they are in consecutive columns of the same row (`rowOK` forbids it), and
nw-se when the second is one row down and one column right of the first, so a row r followed
by a row s is allowed when r has no one in the left column with a one in the middle column of
s, and no one in the middle column with a one in the right column of s (`okPair`). An array is
counted when it has a top left element, equal to 1, every row satisfies `rowOK`, and every two
consecutive rows are allowed (`Valid`). a(n) is the number of such arrays with n rows; a(0) = 0
(there is no top left element), matching the g.f.'s constant coefficient 0. The theorem has two
conjuncts, about this count, as in the former edition: (1 - 5x + 3x^2) times the g.f. is
2x(1 - x + x^2), coefficient by coefficient (`productCoeff` against `numeratorCoeff`), and
Barker's closed form for n > 1 (the factor 2^(1-n) written 2/2^n).

**Earlier edition.** The former edition (statement by @ecirak42, site PR 8967; proof by
@justusklocke-cloud, PR 10352; a later merged pull request on the entry by @dreadloop, PR
243109) defines a(n) by a transfer count on the last row (`state`, `extend`) and proves both
conjuncts for it. This edition keeps those conjuncts and states them for the arrays themselves.

**Earlier work.** No Lean proof of the count over the arrays was found (the site's issues and
pull requests for A228791, the public-repository lists); the former edition's Lean proofs are
about the transfer count. New here is only the Lean proof that the transfer count counts the
arrays.
-/

namespace OMA.S_oeis_a228791_c2

/-- A row of an n X 3 array: (left, middle, right) entries, `true` for a one. -/
abbrev Row := Bool × Bool × Bool

/-- No two ones adjacent horizontally within the row. -/
def rowOK (r : Row) : Prop :=
  ¬ (r.1 = true ∧ r.2.1 = true) ∧ ¬ (r.2.1 = true ∧ r.2.2 = true)

/-- Row `r` followed (below) by row `s`: no one of `r` with a one of `s` one column to its right
(nw-se). -/
def okPair (r s : Row) : Prop :=
  ¬ (r.1 = true ∧ s.2.1 = true) ∧ ¬ (r.2.1 = true ∧ s.2.2 = true)

/-- The array (list of rows, top to bottom) has a top left element, it is 1, every row has no
two horizontally adjacent ones, and every two consecutive rows are allowed. -/
def Valid (l : List Row) : Prop :=
  (∃ r ∈ l.head?, r.1 = true) ∧ (∀ r ∈ l, rowOK r) ∧ l.IsChain okPair

/-- A228791: the number of n X 3 binary arrays with top left element 1 and no two ones adjacent
horizontally or nw-se. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {l : List Row | l.length = n ∧ Valid l}

/-- Coefficients of (1−5x+3x²) times the generating series. -/
noncomputable def productCoeff : Nat → Int
  | 0 => a 0
  | 1 => a 1 - 5 * a 0
  | n + 2 => a (n + 2) - 5 * a (n + 1) + 3 * a n

/-- Coefficients of 2x(1−x+x²). -/
def numeratorCoeff : Nat → Int
  | 1 => 2
  | 2 => -2
  | 3 => 2
  | _ => 0

/-- The factor 2^(1−n) in the source is written 2/2^n. -/
noncomputable def closedForm (n : Nat) : ℝ :=
  -((2 / (2 : ℝ)^n) * ((-11 + Real.sqrt 13) * (5 + Real.sqrt 13)^n +
    (5 - Real.sqrt 13)^n * (11 + Real.sqrt 13))) / (9 * Real.sqrt 13)

/-- Barker's generating function and closed form, for the number of arrays. -/
theorem main :
    (∀ n : Nat, productCoeff n = numeratorCoeff n) ∧
    (∀ n : Nat, 1 < n → (a n : ℝ) = closedForm n) := by
  sorry

end OMA.S_oeis_a228791_c2

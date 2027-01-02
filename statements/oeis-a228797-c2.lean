-- corrects: oeis-a228797
import Mathlib

/-!
# A228797: two-row binary arrays with no two ones adjacent horizontally or nw-se, counted on the arrays

Source: https://oeis.org/A228797
Credit: completing edition by @pankajarm (former edition by @ecirak42).

**The entry.** A228797 (offset 1), by R. H. Hardin: Number of 2 X n binary arrays with top left
element equal to 1 and no two ones adjacent horizontally or nw-se. Data 2, 2, 8, 16, 42, 98,
240, 576, 1394, 3362, ... Formula section:
  Empirical: a(n) = a(n-1) + 3*a(n-2) + a(n-3).
  Conjectures from Colin Barker, Sep 13 2018:
  G.f.: 2*x / ((1 + x)*(1 - 2*x - x^2)).
  a(n) = (-2*(-1)^n + (1-sqrt(2))^n + (1+sqrt(2))^n) / 2.

**What is stated.** A 2 X n binary array is the list of its n columns from left to right; a
column is a pair (top entry, bottom entry) of booleans, `true` for a one. Two ones are adjacent
horizontally when they are in the same row and in consecutive columns, and nw-se when the first
is in the top row of a column and the second in the bottom row of the next column. So a column
c followed by a column d is allowed when c and d do not both have a one on top, do not both
have a one at the bottom, and do not have a one on top of c together with a one at the bottom of
d (`okPair`).
An array is counted when it has a top left element, equal to 1, and every pair of consecutive
columns is allowed (`Valid`). a(n) is the number of such arrays with n columns; a(0) = 0 (there
is no top left element), matching the g.f.'s constant coefficient 0. The theorem has two
conjuncts, about this count, as in the former edition: (1 + x)(1 - 2x - x^2) times the g.f. is
2x, coefficient by coefficient (`productCoeff`), and Barker's closed form for n ≥ 1.

**Earlier edition.** The former edition (statement by @ecirak42, site PR 8751; proof by
@justusklocke-cloud, PR 10021; a later merged pull request on the entry by @dreadloop, PR
243229) defines a(n) by a
transfer count on the last column (`state`, `extend`) and proves both conjuncts for it. This
edition keeps those conjuncts and states them for the arrays themselves.

**Earlier work.** No Lean proof of the count over the arrays was found (the site's issues and
pull requests for A228797, the public-repository lists); the former edition's Lean proofs are
about the transfer count. New here is only the Lean proof that the transfer count counts the
arrays.
-/

namespace OMA.S_oeis_a228797_c2

/-- A column of a two-row array: (top entry, bottom entry), `true` for a one. -/
abbrev Col := Bool × Bool

/-- Column `c` followed by column `d`: no two ones adjacent horizontally (top with top, bottom
with bottom) and no one on top of `c` with a one at the bottom of `d` (nw-se). -/
def okPair (c d : Col) : Prop :=
  ¬ (c.1 = true ∧ d.1 = true) ∧ ¬ (c.2 = true ∧ d.2 = true) ∧ ¬ (c.1 = true ∧ d.2 = true)

/-- The array (list of columns, left to right) has a top left element, it is 1, and every two
consecutive columns are allowed. -/
def Valid (l : List Col) : Prop :=
  (∃ c ∈ l.head?, c.1 = true) ∧ l.IsChain okPair

/-- A228797: the number of 2 X n binary arrays with top left element 1 and no two ones adjacent
horizontally or nw-se. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {l : List Col | l.length = n ∧ Valid l}

/-- Coefficients of (1+x)(1−2x−x²) A(x) = (1−x−3x²−x³) A(x). -/
noncomputable def productCoeff : Nat → Int
  | 0 => a 0
  | 1 => a 1 - a 0
  | 2 => a 2 - a 1 - 3 * a 0
  | n + 3 => a (n + 3) - a (n + 2) - 3 * a (n + 1) - a n

noncomputable def closedForm (n : Nat) : ℝ :=
  (-2 * (-1 : ℝ) ^ n + (1 - Real.sqrt 2) ^ n + (1 + Real.sqrt 2) ^ n) / 2

/-- Barker's generating function and closed form, for the number of arrays. -/
theorem main :
    (∀ n : Nat, productCoeff n = (if n = 1 then 2 else 0)) ∧
    (∀ n : Nat, 1 ≤ n → (a n : ℝ) = closedForm n) := by
  sorry

end OMA.S_oeis_a228797_c2

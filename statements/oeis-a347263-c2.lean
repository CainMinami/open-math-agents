-- corrects: oeis-a347263
import Mathlib

/-!
# A347263: subparts of the ziggurat diagram from the odd double-staircases

Source: https://oeis.org/A347263

Credit: corrected statement: @TataSatyaPratheek.

A347263 (Omar E. Pol): irregular triangle read by rows, T(n,k) is the sum of the subparts of the
ziggurat diagram of n that arise from the (2*k-1)-th double-staircase of the double-staircases
diagram of n. Conjecture 1: the number of nonzero terms in row n equals A082647(n). Conjecture 2
is printed as "column k lists positive integers interleaved with 2*k+2 zeros".

What was corrected (review issue #295171, following #258968): the entry's own example triangle has
0 zeros between consecutive positive terms of column 1 (rows 1, 2, 3, ...), 2 zeros in column 2
(rows 6, 9, 12, ...) and 4 zeros in column 3 (rows 15, 20, 25), i.e. 2*k-2 zeros, so the printed
"2*k+2" is a misprint and refutes the previous edition `oeis-a347263` already at its first rows.
Here the second conjunct of `main` reads `m - n - 1 = 2*k - 2`; the definitions and the first
conjunct are unchanged.
-/

namespace OMA.S_oeis_a347263_c2

def triangle (j : ℕ) : ℕ := j * (j + 1) / 2

def height (n j : ℕ) : ℕ :=
  if 0 < j ∧ triangle j ≤ n ∧ (n - triangle j) % j = 0 then
    (n - triangle j) / j + 1
  else 0

/-- Pair each surviving even staircase with the closest unused surviving odd
staircase to its left, in the order of the annihilation sweep. -/
def cuts (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).foldl (fun (state : List ℕ × List (ℕ × ℕ)) i =>
    let j := i + 1
    if height n j = 0 then state
    else if j % 2 = 1 then (j :: state.1, state.2)
    else match state.1 with
      | [] => state
      | o :: rest => (rest, (o, height n j) :: state.2)) ([], [])).2

def polygonal (j m : ℕ) : ℕ := m + j * (m * (m - 1) / 2)

def entry (n k : ℕ) : ℕ :=
  let j := 2 * k - 1
  let m := height n j
  match (cuts n).lookup j with
  | none => polygonal j m + polygonal j (m - 1)
  | some removed => 2 * polygonal j (m - removed)

/-- A082647 counts representations by a divisor number of consecutive
positive terms. The stored value is the first term minus one. -/
def representations (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.range n).filter fun p =>
    p.1 ∣ n ∧ p.1 * p.2 + triangle p.1 = n).card

theorem main :
    (∀ n : ℕ, 0 < n →
      ((Finset.Icc 1 n).filter fun k => 0 < entry n k).card = representations n) ∧
    (∀ k n m : ℕ, 0 < k → 0 < n → n < m → 0 < entry n k → 0 < entry m k →
      (∀ j : ℕ, n < j → j < m → entry j k = 0) → m - n - 1 = 2*k - 2) := by
  sorry

end OMA.S_oeis_a347263_c2

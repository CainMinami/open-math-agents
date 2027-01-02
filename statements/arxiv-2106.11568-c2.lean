-- corrects: arxiv-2106.11568
import Mathlib

/-!
Explicit bijection between alternating sign matrices and descending plane partitions,
https://arxiv.org/abs/2106.11568 (Florian Aigner, Ilse Fischer)
Credit: @pankajarm

This is a partial answer. It gives an explicit bijection on one natural class: `n × n` alternating
sign matrices (ASMs) without an entry `-1` correspond to descending plane partitions (DPPs) with
parts at most `n` and without special parts. The map `dppOf` is a procedure: row `k` of the matrix has
some number `rowInv A k` of inversions with earlier rows, write down that many copies of `k` in
decreasing order, and start a new row of the plane partition as soon as an entry would be special.
The map carries the row inversion numbers to the multiplicities of the parts, hence the inversion
number of the matrix to the number of parts. That this class can be matched by multiplicities is
known (work of Jessica Striker); matrices with an entry `-1` and DPPs with special parts, that is the
40-year-old problem itself, stay open here.

A DPP is the list of its rows. Row `i` starts in column `i`, so position `p` of a row lies directly
below position `p + 1` of the previous row, and `a_{ij}` is special when `a_{ij} ≤ j - i`, i.e. when
the entry at position `p` (counted from 0) is at most `p`.
-/

namespace OMA.S_arxiv_2106_11568_c2

/-- A line of a matrix: entries `0, 1, -1`, sum `1`, and the nonzero entries alternate in sign. -/
def AltLine {n : ℕ} (v : Fin n → ℤ) : Prop :=
  (∀ j, v j = 0 ∨ v j = 1 ∨ v j = -1) ∧ ∑ j, v j = 1 ∧
    ∀ j j', j < j' → v j ≠ 0 → v j' = v j → ∃ m, j < m ∧ m < j' ∧ v m = -v j

/-- Alternating sign matrices. -/
def IsASM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, AltLine fun j => A i j) ∧ ∀ j, AltLine fun i => A i j

/-- Descending plane partitions, given as the list of their rows. -/
def IsDPP (D : List (List ℕ)) : Prop :=
  (∀ r ∈ D, r ≠ [] ∧ (∀ x ∈ r, 0 < x) ∧ r.Pairwise (fun x y => y ≤ x) ∧ r.length < r.getD 0 0) ∧
    D.IsChain fun r s => s.getD 0 0 ≤ r.length ∧ ∀ p < s.length, s.getD p 0 < r.getD (p + 1) 0

/-- No part is special: the entry at position `p` of its row exceeds `p`. -/
def NoSpecial (D : List (List ℕ)) : Prop := ∀ r ∈ D, ∀ p < r.length, p < r.getD p 0

/-- The inversions of `A` whose lower row is `k`. -/
def rowInv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : ℤ :=
  ∑ i, ∑ j, ∑ j', if i < k ∧ j' < j then A i j * A k j' else 0

/-- Put `x` in front of the first row. -/
def consFirst (x : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[x]]
  | r :: rs => (x :: r) :: rs

/-- Cut a word into rows, the next letter going to position `p` of the current row: a letter
`x ≤ p` would be special there, so it opens a new row. -/
def cut : ℕ → List ℕ → List (List ℕ)
  | _, [] => [[]]
  | p, x :: w => if p < x then consFirst x (cut (p + 1) w) else [] :: consFirst x (cut 1 w)

/-- The word with `rowInv A k` copies of `k + 1` (rows being numbered from `0`), decreasing. -/
def word {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List ℕ :=
  (List.finRange n).reverse.flatMap fun k => List.replicate (rowInv A k).toNat (k.val + 1)

/-- The descending plane partition of a matrix. -/
def dppOf {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List (List ℕ) :=
  if word A = [] then [] else cut 0 (word A)

theorem main : ∀ n : ℕ,
    Set.BijOn (dppOf (n := n))
      {A | IsASM A ∧ ∀ i j, A i j ≠ -1}
      {D | IsDPP D ∧ (∀ r ∈ D, ∀ x ∈ r, x ≤ n) ∧ NoSpecial D} ∧
    ∀ A : Matrix (Fin n) (Fin n) ℤ, IsASM A → (∀ i j, A i j ≠ -1) →
      (∀ k : Fin n, ((dppOf A).flatten.count (k.val + 1) : ℤ) = rowInv A k) ∧
      ((dppOf A).flatten.length : ℤ) = ∑ k, rowInv A k := by sorry

end OMA.S_arxiv_2106_11568_c2

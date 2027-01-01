-- corrects: mo-288210
import Mathlib

/-!
# Collinearity in Enumerations of the Rationals
Source: https://mathoverflow.net/questions/288210

List the positive rationals without repetition by reading the Stern-Brocot tree or the Calkin-Wilf
tree breadth first, and turn the fraction `x_k / y_k` in place `k` into the lattice point
`(x_k, y_k)`. The source asks two things about such a sequence of points. First, which points
`(x_k, y_k)` are collinear with two earlier points `(x_i, y_i)` and `(x_j, y_j)`, where
`i < j < k`? Second, which points are collinear with exactly one such earlier pair?

The earlier statement mo-288210 answered only the first of the two questions, and only for the
Calkin-Wilf tree.

How `main` matches the source. Both trees named in the source are treated, and both questions are
answered for each of them by giving the complete set of places `k`. Places are counted from `0`, so
the root is in place `0`. In a breadth-first reading of a binary tree, each level from left to
right, the two children of the node in place `m` are in places `2 * m + 1` and `2 * m + 2`; the two
sequences are defined by this rule from the usual description of each tree. Collinearity is
Mathlib's `Collinear` over the real numbers, for the points in the plane `ℝ × ℝ`. An earlier pair
is a pair of places `(i, j)` with `i < j < k`, as in the source.

The answers in terms of points. In both sequences the only points that are not collinear with any
earlier pair are `(1,1)`, `(1,2)`, `(2,1)`, `(3,2)` and `(2,3)`. The points that are collinear with
exactly one earlier pair are `(1,3)`, `(3,1)`, `(5,2)` for the Calkin-Wilf tree, and `(1,3)`,
`(3,1)`, `(2,5)` for the Stern-Brocot tree.

Prior work: the earlier statement mo-288210 gave the answer to the first question for the
Calkin-Wilf tree. Nothing else was found on this question; the trees themselves are classical.
Statement and proof: @mjkang-estrella with Claude Opus 5.6.
-/

namespace OMA.S_mo_288210_c2

/-- The Calkin-Wilf tree read breadth first. The root is `1/1`, and the node `a/b` has the left
child `a/(a+b)` and the right child `(a+b)/b`. The value in place `k` is the pair
(numerator, denominator). The children of place `m` are in places `2 * m + 1` (left) and
`2 * m + 2` (right), so the parent of place `n + 1` is in place `n / 2`, and place `n + 1` is a left
child exactly when `n` is even. -/
def calkinWilf : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 =>
    let p := calkinWilf (n / 2)
    if n % 2 = 0 then (p.1, p.1 + p.2) else (p.1 + p.2, p.2)

/-- The mediant `(a+c)/(b+d)` of the fractions `a/b` and `c/d`, as pairs
(numerator, denominator). -/
def mediant (l r : ℤ × ℤ) : ℤ × ℤ := (l.1 + r.1, l.2 + r.2)

/-- The two bounding fractions of the node in place `k` of the Stern-Brocot tree read breadth first.
The root lies between `0/1` and `1/0`. If a node lies between `l` and `r`, its left child lies
between `l` and the mediant of `l` and `r`, and its right child lies between that mediant and `r`.
Places are numbered as in `calkinWilf`. -/
def sternBrocotBounds : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((0, 1), (1, 0))
  | n + 1 =>
    let b := sternBrocotBounds (n / 2)
    if n % 2 = 0 then (b.1, mediant b.1 b.2) else (mediant b.1 b.2, b.2)

/-- The Stern-Brocot tree read breadth first: the node in place `k` is the mediant of its two
bounding fractions, as the pair (numerator, denominator). -/
def sternBrocot (k : ℕ) : ℤ × ℤ :=
  mediant (sternBrocotBounds k).1 (sternBrocotBounds k).2

/-- A lattice point as a point of the real plane. -/
def toPlane (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

/-- `EarlierPair P k q` says that `q = (i, j)` is a pair of places with `i < j < k` such that the
points in places `i`, `j` and `k` of the sequence `P` are collinear. -/
def EarlierPair (P : ℕ → ℤ × ℤ) (k : ℕ) (q : ℕ × ℕ) : Prop :=
  q.1 < q.2 ∧ q.2 < k ∧
    Collinear ℝ ({toPlane (P q.1), toPlane (P q.2), toPlane (P k)} : Set (ℝ × ℝ))

/-- For the Calkin-Wilf sequence, the point in place `k` is collinear with some earlier pair of
points if and only if `k` is not one of `0, 1, 2, 4, 5`, and it is collinear with exactly one
earlier pair if and only if `k` is one of `3, 6, 10`. For the Stern-Brocot sequence, the point in
place `k` is collinear with some earlier pair if and only if `k` is not one of `0, 1, 2, 4, 5`, and
it is collinear with exactly one earlier pair if and only if `k` is one of `3, 6, 8`. -/
theorem main :
    ({k : ℕ | ∃ q, EarlierPair calkinWilf k q} = {0, 1, 2, 4, 5}ᶜ ∧
      {k : ℕ | ∃! q, EarlierPair calkinWilf k q} = {3, 6, 10}) ∧
    ({k : ℕ | ∃ q, EarlierPair sternBrocot k q} = {0, 1, 2, 4, 5}ᶜ ∧
      {k : ℕ | ∃! q, EarlierPair sternBrocot k q} = {3, 6, 8}) := by
  sorry

end OMA.S_mo_288210_c2

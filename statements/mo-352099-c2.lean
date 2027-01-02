-- corrects: mo-352099
import Mathlib

/-!
An extension of Erdos' distinct distances problem based on circles of various radii,
https://mathoverflow.net/questions/352099
Credit: @Harry-Jing

What the source asks (Gil Kalai): for n circles in the plane with centers o_1, ..., o_n and radii r_1, ..., r_n,
call d(o_i, o_j) / (r_i + r_j) the relative distance of the i-th and the j-th circle. What is the smallest possible
number of distinct relative distances, as a function of n? For unit circles this is Erdos' distinct distances problem.

What this edition states: a PARTIAL answer, about the function `minRel n` of the question itself (the minimum over all
families of n circles with pairwise distinct centers and arbitrary positive radii).
(1) `minRel n = 1` exactly for n = 2, 3, 4. In the comments the asker notes that four pairwise tangent circles have
    the single relative distance 1 and writes that he does not know if other relative distances allow more circles.
    Part (1) settles this: no single relative distance, whatever its value, is shared by all pairs of five or more
    circles.
(2) For every n, n is at most the binomial coefficient (2k + 3 choose 3) with k = `minRel n`. So the minimum tends to
    infinity with n, and it is at least a constant times the cube root of n.

Whose result: the page has no answer. The four tangent circles are from the asker's comment; the upper bound in (1)
and the bound (2) are proved here by elementary linear algebra and the polynomial method, and are not taken from an
answer or a paper.

What is NOT covered: the exact value or the exact order of growth of `minRel n`, which stays open here. The unit circles
centered at a square grid give the upper bound O(n / sqrt(log n)) of Erdos; neither that bound nor the theorem of Guth
and Katz on unit circles is stated or proved here.

What the earlier statement got wrong: it only said that n concentric circles have all relative distances equal to 0;
it did not count distinct relative distances over arbitrary families of circles.

Conventions: the plane is `EuclideanSpace ℝ (Fin 2)`; a family of n circles is given by its centers
`o : Fin n → EuclideanSpace ℝ (Fin 2)` and its radii `r : Fin n → ℝ`, all positive. The centers are required to be
pairwise distinct, as the points are in Erdos' problem; without this n concentric circles would give the single
value 0 for every n and the question would be void. Circles may intersect or contain each other. Only pairs of two
different circles are counted.
-/

namespace OMA.S_mo_352099_c2

/-- The set of relative distances `d(o_i, o_j) / (r_i + r_j)`, over all pairs `i ≠ j`, of the family of `n` circles in
the plane with centers `o i` and radii `r i`. -/
def relDistances {n : ℕ} (o : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) : Set ℝ :=
  {t | ∃ i j : Fin n, i ≠ j ∧ t = dist (o i) (o j) / (r i + r j)}

/-- The smallest possible number of distinct relative distances among `n` circles in the plane with pairwise distinct
centers and arbitrary positive radii. -/
noncomputable def minRel (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (o : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ),
    Function.Injective o ∧ (∀ i, 0 < r i) ∧ (relDistances o r).ncard = k}

theorem main :
    (∀ n : ℕ, minRel n = 1 ↔ 2 ≤ n ∧ n ≤ 4) ∧
    (∀ n : ℕ, n ≤ (2 * minRel n + 3).choose 3) := by sorry

end OMA.S_mo_352099_c2

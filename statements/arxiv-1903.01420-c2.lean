-- corrects: arxiv-1903.01420
import Mathlib

/-!
# Fibers of maps to totally nonnegative spaces: the fibers are regular cell complexes for words without interleaved neighbours

Source: https://arxiv.org/abs/1903.01420 (James F. Davis, Patricia Hersh, Ezra Miller, March 2019)
Credit: @pankajarm

## The question
Conjecture D of the paper: "For any word Q = (i_1, ..., i_d) and any p in U(δ(i_1, ..., i_d)), the cell stratification for
the fiber of f_(i_1, ..., i_d) over p in the nonnegative orthant, induced by the simplicial cell stratification of the
simplex, is a regular CW complex." Here f_Q(t) = x_{i_1}(t_1) ⋯ x_{i_d}(t_d), and a stratum consists of the points of the
fiber with a given set of positive coordinates. With Theorem B of the paper this gives the form in the abstract, that
the fiber is homeomorphic to the interior dual block complex of a subword complex. This statement does not settle it.

## What is stated
This is a PARTIAL result: Conjecture D in type A, for every n and every word, of any length and with any repetitions, in
which neighbouring letters are not interleaved, and for every matrix p. Not interleaved means that for all letters i
and i + 1, all occurrences of i in the word come before all occurrences of i + 1, or all come after. Letters that are
not neighbours may be mixed freely. Examples are (1,1,2,2,2) and (1,3,1,3,2,2). The clauses are
1. the fiber is the union of its strata (strata with different supports are disjoint by definition);
2. every nonempty stratum is an open cell whose closure is a closed ball: one closed embedding of a Euclidean space
   takes the open unit ball onto the stratum and the closed unit ball onto its closure. The dimension is the number of
   letters in the support minus the number of different letters in it;
3. the closure of a nonempty stratum is the union of the strata with smaller or equal support;
4. a nonempty stratum with strictly smaller support has strictly smaller dimension;
5. a nonempty fiber is the closure of one of its strata, so the whole fiber is a closed ball.
Since there are finitely many supports, clauses 1 to 4 say that the strata form a finite regular CW complex. It is
spelled out in these terms and not through a CW complex structure of the library.

Conventions: matrices have size n + 1, letters are numbered from 0, and x_j(t) = I + t E_{j,j+1}. The case p outside the
image is included and trivial.
Not covered: words in which i and i + 1 are interleaved, such as (1,2,1), that is, most words of the
conjecture; types other than A; the subword complex and its interior dual block complex, which are not formalized.

## How it is settled
For a word of this kind the matrix f_Q(t) depends only on the sums of the t_k over the occurrences of each letter, by an
explicit formula for its entries, and these sums are the entries next to the diagonal. So a nonempty fiber is cut out
of the orthant by prescribed block sums, that is, it is a product of simplices, and the strata are the relative
interiors of its faces. A dimension count and the theorem that a bounded convex set with interior points is
homeomorphic to a ball finish the proof. The argument is elementary.

## Earlier work
The parent statement for this id is the type A case of Lemma 3.7 of the paper (a fiber lies in a simplex of fixed
coordinate sum), which the paper proves. This was reported in review issue 198261 by LordMike and confirmed by
mradon1337, jwiedeman and CydeWeys. The definitions of x and f are taken over from the parent statement.
-/

namespace OMA.S_arxiv_1903_01420_c2

/-- The type A one-parameter subgroup `x_j(t) = I + t E_{j,j+1}` in `(n+1) × (n+1)` matrices. -/
noncomputable def x (n : ℕ) (j : Fin n) (t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 + Matrix.single j.castSucc j.succ t

/-- The map `f_Q(t_1, …, t_d) = x_{i_1}(t_1) ⋯ x_{i_d}(t_d)` for the word `Q = (i_1, …, i_d)`. -/
noncomputable def f (n d : ℕ) (Q : Fin d → Fin n) (t : Fin d → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (List.ofFn fun k => x n (Q k) (t k)).prod

/-- The fiber of `f_Q` over `p` in the closed nonnegative orthant. -/
def fiber {n d : ℕ} (Q : Fin d → Fin n) (p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Set (Fin d → ℝ) :=
  {t | (∀ k, 0 ≤ t k) ∧ f n d Q t = p}

/-- The stratum of the fiber with support `S`: exactly the coordinates in `S` are positive. -/
def stratum {n d : ℕ} (Q : Fin d → Fin n) (p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (S : Finset (Fin d)) : Set (Fin d → ℝ) :=
  {t | t ∈ fiber Q p ∧ ∀ k, 0 < t k ↔ k ∈ S}

/-- Neighbouring letters are not interleaved in the word: for letters `i` and `j = i + 1`, either
every occurrence of `i` is before every occurrence of `j`, or every occurrence of `i` is after
every occurrence of `j`. -/
def NotInterleaved {n d : ℕ} (Q : Fin d → Fin n) : Prop :=
  ∀ i j : Fin n, (i : ℕ) + 1 = j →
    (∀ k m, Q k = i → Q m = j → k < m) ∨ (∀ k m, Q k = i → Q m = j → m < k)

/-- The dimension of the stratum with support `S`: the number of letters of the subword, with
repetition, minus the number of different letters in it. -/
def cellDim {n d : ℕ} (Q : Fin d → Fin n) (S : Finset (Fin d)) : ℕ :=
  S.card - (S.image Q).card

theorem main : ∀ (n d : ℕ) (Q : Fin d → Fin n), NotInterleaved Q →
    ∀ p : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
    (fiber Q p = ⋃ S, stratum Q p S) ∧
    (∀ S, (stratum Q p S).Nonempty →
      ∃ φ : EuclideanSpace ℝ (Fin (cellDim Q S)) → (Fin d → ℝ), Topology.IsClosedEmbedding φ ∧
        φ '' Metric.ball 0 1 = stratum Q p S ∧
        φ '' Metric.closedBall 0 1 = closure (stratum Q p S)) ∧
    (∀ S, (stratum Q p S).Nonempty → closure (stratum Q p S) = ⋃ T ⊆ S, stratum Q p T) ∧
    (∀ S T, (stratum Q p S).Nonempty → (stratum Q p T).Nonempty → T ⊂ S →
      cellDim Q T < cellDim Q S) ∧
    ((fiber Q p).Nonempty → ∃ S, (stratum Q p S).Nonempty ∧ closure (stratum Q p S) = fiber Q p) := by
  sorry

end OMA.S_arxiv_1903_01420_c2

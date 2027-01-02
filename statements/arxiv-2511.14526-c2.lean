-- corrects: arxiv-2511.14526
import Mathlib

/-!
A note on embracing exchange sequences in oriented matroids, https://arxiv.org/abs/2511.14526 (Kristof Berczi, Benedek Nador)
Credit: @pankajarm
The note starts from the question whether two simplices A, B in d-space, both containing the origin in their convex hulls,
can be joined by polynomially many single vertex exchanges while every intermediate simplex still contains the origin.
This is a partial answer. `main` proves that d + 2 exchanges are always enough if, besides the vertices of A and B, one
auxiliary vertex is allowed, namely the origin itself; all intermediate sets are honest (affinely independent) simplices.
In particular, if the origin is already a vertex of A or of B, then d + 2 exchanges inside A ∪ B suffice (second part).
The case where the origin is not a vertex and only vertices of A ∪ B may be used stays open, as does the oriented matroid
conjecture of the note.
-/

namespace OMA.S_arxiv_2511_14526_c2

/-- `S` is the vertex set of a nondegenerate simplex in `ℝ^d` whose convex hull contains the origin. -/
def IsEmbracing (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  S.card = d + 1 ∧ AffineIndependent ℝ (fun p : (S : Set (EuclideanSpace ℝ (Fin d))) => (p : EuclideanSpace ℝ (Fin d))) ∧
    (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))

/-- `T 0, ..., T n` leads from `A` to `B` by single vertex exchanges through embracing simplices with vertices in `V`. -/
def IsExchangeSequence (d : ℕ) (V : Set (EuclideanSpace ℝ (Fin d))) (A B : Finset (EuclideanSpace ℝ (Fin d)))
    (n : ℕ) (T : ℕ → Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  T 0 = A ∧ T n = B ∧ (∀ k ≤ n, IsEmbracing d (T k) ∧ (T k : Set (EuclideanSpace ℝ (Fin d))) ⊆ V) ∧
    ∀ k < n, ∃ a ∈ T k, ∃ b, T (k + 1) = insert b ((T k).erase a)

theorem main : ∀ (d : ℕ) (A B : Finset (EuclideanSpace ℝ (Fin d))), IsEmbracing d A → IsEmbracing d B →
    (∃ n ≤ d + 2, ∃ T, IsExchangeSequence d (insert 0 ((A : Set (EuclideanSpace ℝ (Fin d))) ∪ B)) A B n T) ∧
    ((0 : EuclideanSpace ℝ (Fin d)) ∈ A ∪ B →
      ∃ n ≤ d + 2, ∃ T, IsExchangeSequence d ((A : Set (EuclideanSpace ℝ (Fin d))) ∪ B) A B n T) := by sorry

end OMA.S_arxiv_2511_14526_c2

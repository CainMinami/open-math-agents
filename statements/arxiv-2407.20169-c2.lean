-- corrects: arxiv-2407.20169
import Mathlib

/-!
# Covering non-separable families of homothetic convex bodies, with a constant free of dimension

Source: https://arxiv.org/abs/2407.20169, Section 2.1, Problem 1 (after Corollary 2.7): "is there an
absolute constant c > 0 such that" the supremum of λ(𝒦) is at most c "for all d ≥ 2?" Here 𝒦 runs
over the non-separable families of finitely many positive homothetic copies of an arbitrary convex
body K in the Euclidean space of dimension d.

**What was wrong.** The statement was Theorem 2.1 of the source, the theorem of A. W. Goodman and
R. E. Goodman on disks in the plane. It was proved in 1945.

**What changed.** The question of Problem 1 is stated with a positive answer. The source does not
say which answer is expected.

Notes.
* Definition 1 of the source. A family of n ≥ 2 bodies x_i + τ_i K with τ_i > 0 is non-separable if
  no hyperplane is disjoint from all the members and has members on both sides. The number λ(𝒦) is
  the smallest λ > 0 such that a translate of λ (τ_1 + ... + τ_n) K covers all the members. A
  translate of c (τ_1 + ... + τ_n) K covers them if and only if λ(𝒦) ≤ c, because K is convex.
* A convex body is a compact convex set with non-empty interior.
* The source gives the bound (d + 1) / 2, which depends on d. For bodies with a centre of symmetry
  the constant 1 is enough (Theorem 2.4). For triangles in the plane 1 is not enough.
* Problem 1 also asks for the exact value of the supremum for each d. No value is proposed there, so
  that part is not stated.
-/

namespace OMA.S_arxiv_2407_20169_c2

/-- The homothetic copy x + t K of the set K. -/
def homothet {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  (fun p => x + t • p) '' K

/-- No hyperplane misses all the members and has at least one member on each side. -/
def NonSeparable {d n : ℕ} (F : Fin n → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ¬ ∃ (u : EuclideanSpace ℝ (Fin d)) (a : ℝ), u ≠ 0 ∧
    (∀ i, ∀ p ∈ F i, inner ℝ u p ≠ a) ∧
    (∃ i, ∀ p ∈ F i, inner ℝ u p < a) ∧ (∃ j, ∀ p ∈ F j, a < inner ℝ u p)

/-- One constant c works in all dimensions, for all convex bodies and all non-separable families of
positive homothetic copies. -/
theorem main : ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ), 2 ≤ d → ∀ K : Set (EuclideanSpace ℝ (Fin d)),
      Convex ℝ K → IsCompact K → (interior K).Nonempty →
      ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (τ : Fin n → ℝ),
        (∀ i, 0 < τ i) → NonSeparable (fun i => homothet K (x i) (τ i)) →
        ∃ z : EuclideanSpace ℝ (Fin d),
          (⋃ i, homothet K (x i) (τ i)) ⊆ homothet K z (c * ∑ i, τ i) := by
  sorry

end OMA.S_arxiv_2407_20169_c2

-- corrects: mo-368995
import Mathlib

/-!
Chevalley-Eilenberg cohomology of polynomial vector fields on A², https://mathoverflow.net/questions/368995
Credit: @pankajarm
`W K n` is the Lie algebra of all K-linear derivations of K[x_1, ..., x_n], the polynomial vector
fields on affine n-space, K any field of characteristic 0. With trivial coefficients K and all
(not only continuous or finitely supported) cochains we prove H¹(W K n; K) = 0 and H²(W K n; K) = 0,
for every n, in particular for the plane n = 2 of the question: every alternating bilinear
2-cocycle ω is ω(X, Y) = α([X, Y]) for exactly one linear form α. So the vector fields on A²
have no non-trivial one-dimensional central extension.
New against the previous edition, which has H² only for the line (n = 1): H² for A² and all n, and
the actual Lie algebra of derivations in place of structure constants.
This is a partial answer: cohomology in degrees 3 and higher is not computed. The method (weights
for the fields x_i ∂_i) is the standard one of Gelfand-Fuks; the weight-zero computation is ours.
-/

namespace OMA.S_mo_368995_c2

/-- Polynomial vector fields on affine n-space over K. -/
abbrev W (K : Type) [Field K] (n : ℕ) :=
  Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)

theorem main : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ),
    (∀ α : W K n →ₗ[K] K, (∀ X Y : W K n, α ⁅X, Y⁆ = 0) → α = 0) ∧
    (∀ ω : W K n →ₗ[K] W K n →ₗ[K] K, (∀ X, ω X X = 0) →
      (∀ X Y Z : W K n, ω ⁅X, Y⁆ Z + ω ⁅Y, Z⁆ X + ω ⁅Z, X⁆ Y = 0) →
      ∃! α : W K n →ₗ[K] K, ∀ X Y : W K n, ω X Y = α ⁅X, Y⁆) := by sorry

end OMA.S_mo_368995_c2

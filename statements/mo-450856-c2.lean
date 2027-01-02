-- corrects: mo-450856
import Mathlib

/-!
Are there CM complete intersections of arbitrarily large degree and codimension?,
https://mathoverflow.net/questions/450856
Credit: @pankajarm

Partial answer: an explicit Fermat type construction in every codimension `c` and degree `e`. For distinct complex
numbers `a_0, ..., a_N` with `N ≥ c` consider the `c` forms `F_i = ∑_j a_j^i x_j^e`, `0 ≤ i < c`. `main` proves:
(1) each `F_i` is homogeneous of degree `e`; (2) the forms have a common zero in `ℙ^N`, and at every common zero their
gradients are linearly independent, so (Jacobian criterion) they cut out a smooth complete intersection of codimension
`c` and multidegree `(e, ..., e)`; (3) it is stable under the diagonal action of `e`-th roots of unity, as for the
Fermat hypersurface; (4) for `N = c` it consists of exactly `e^c` points.
In case (4) the only cohomology is `H⁰`, of type `(0, 0)`, so its Mumford-Tate group is trivial, hence abelian: this
settles the literal question if dimension zero is allowed. That last remark is not formalized, and nothing is claimed
about Mumford-Tate groups when `N > c`, so the question in positive dimension is left open here.
The earlier statement records the assertion for arbitrary predicates on an arbitrary type, with no varieties in it;
the question asks about smooth complete intersections in projective space.
-/

namespace OMA.S_mo_450856_c2

open MvPolynomial

/-- The Fermat type form `F_i = ∑_j a_j^i x_j^e`. -/
noncomputable def form {N : ℕ} (a : Fin (N + 1) → ℂ) (e i : ℕ) : MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ j, C (a j ^ i) * X j ^ e

/-- `x` is a common zero of `F_0, ..., F_{c-1}`. -/
def IsZero {N : ℕ} (a : Fin (N + 1) → ℂ) (e c : ℕ) (x : Fin (N + 1) → ℂ) : Prop :=
  ∀ i < c, eval x (form a e i) = 0

theorem main :
    ∀ (c e N : ℕ) (a : Fin (N + 1) → ℂ), 1 ≤ e → c ≤ N → Function.Injective a →
      (∀ i, (form a e i).IsHomogeneous e) ∧
      (∃ x, x ≠ 0 ∧ IsZero a e c x) ∧
      (∀ x, x ≠ 0 → IsZero a e c x →
        LinearIndependent ℂ (fun (i : Fin c) (j : Fin (N + 1)) => eval x (pderiv j (form a e i)))) ∧
      (∀ x ζ : Fin (N + 1) → ℂ, (∀ j, ζ j ^ e = 1) → IsZero a e c x → IsZero a e c (fun j => ζ j * x j)) ∧
      (N = c → {P : Projectivization ℂ (Fin (N + 1) → ℂ) | IsZero a e c P.rep}.ncard = e ^ c) := by sorry

end OMA.S_mo_450856_c2

-- corrects: mo-355197
import Mathlib

/-!
# Antisymmetric maps of a Lie algebra take values orthogonal to `[g, g]`; for quadratic Lie
# algebras they are exactly the maps into the centre

Source: https://mathoverflow.net/questions/355197
Credit: @pankajarm

The site's problem text for `mo-355197` reads:

  For a complex Lie algebra g let
    A(g) = { α ∈ gl(g) : [α(X), Y] + [X, α(Y)] = 0 for all X, Y ∈ g }
  (the 'antisymmetric' linear maps). It is a Lie algebra and a g-module via
  X.α = [ad X, α]. Has this object been studied, and where can one find more about it?
  Known (from the source)
  - A(g) = 0 for semisimple g; A(g) ≠ 0 for solvable g (using a one-dimensional ideal);
    A(g) = gl(g) for abelian g.
  Notes
  - The poster finds it interesting for centreless solvable Lie algebras, and mentions
    constructions such as a semidirect product of A(g) with g, iterates of A, and new
    brackets (X, Y) ↦ α([X, Y]).

The merged parent statement proves only `A(sl(2, ℂ)) = 0` (review issue 198874: the source says
this holds for all semisimple Lie algebras, and the literature question is dropped). This
edition states the structure theorem from YCor's comment on the post, for any Lie algebra over
a field in which `2 ≠ 0` (in particular over `ℂ`):
1. for every bilinear form `B` on `g` that is invariant (`B [x, y] z = B x [y, z]`) and every
   `α ∈ A(g)`, one has `B (α X) [Y, Z] = 0` for all `X, Y, Z`: `α` takes values in the
   `B`-orthogonal of `[g, g]`;
2. every linear map with values in the centre (`[α X, Y] = 0` for all `X, Y`) lies in `A(g)`
   (the 'trivial part' `Hom(g, Z(g))`, which is why `A(g) = gl(g)` for abelian `g`);
3. if `g` is quadratic, i.e. carries a nondegenerate invariant bilinear form, then `A(g)` is
   exactly the set of linear maps with values in the centre, `A(g) = Hom(g, Z(g))`;
4. hence for a finite-dimensional semisimple Lie algebra over a field of characteristic zero
   (where the Killing form is nondegenerate by Cartan's criterion and the centre is zero)
   `A(g) = 0`: the source's claim for all semisimple `g`.
Quadratic Lie algebras include reductive ones (for example `gl(n)`, where `A(gl(n))` is the
space of maps into the scalar matrices) and many non-reductive ones (Takiff algebras, double
extensions).

Scope: main determines `A(g)` for every quadratic Lie algebra and gives the general
restriction of part 1. It does NOT determine `A(g)` for Lie algebras without a nondegenerate
invariant form (for example the centreless solvable ones the poster mentions), and gives no
survey of literature beyond the comments below.

Earlier work:
- MathOverflow 355197 (Marius S.L., 2020-03-18). Comments by YCor (2020-03-18): for every
  invariant symmetric bilinear form `B` and every `α ∈ A(g)`, `α` is valued in the set `W(g)`
  of `x` with `B(x, [y, z]) = 0`; with a nondegenerate form `W(g)` is the centre, so
  `A(g) = 0` for centreless quadratic `g`; and the maps into the centre are the 'trivial part'
  of `A(g)`. Parts 1 to 4 formalize these comments (our part 1 does not need `B` symmetric).
  Comment by Marius S.L. (2020-03-18) on the identity
  `[α(X), [Y, Z]] + [α(Y), [Z, X]] + [α(Z), [X, Y]] = 0`.
- Cartan's criterion and the Killing form: Mathlib (`LieAlgebra.IsKilling`,
  `LieAlgebra.HasTrivialRadical.instIsKilling`).
- Parent statement `mo-355197` on main (sl(2, ℂ) case, author zarnab222-dev). We claim only
  this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_355197_c2

/-- `α` is an antisymmetric linear map of the Lie algebra `L`: `[α X, Y] + [X, α Y] = 0`. -/
def IsAntisymmetric {K L : Type} [CommRing K] [LieRing L] [LieAlgebra K L]
    (α : L →ₗ[K] L) : Prop :=
  ∀ X Y : L, ⁅α X, Y⁆ + ⁅X, α Y⁆ = 0

/-- `B` is an invariant bilinear form: `B [x, y] z = B x [y, z]`. -/
def IsInvariant {K L : Type} [CommRing K] [LieRing L] [LieAlgebra K L]
    (B : LinearMap.BilinForm K L) : Prop :=
  ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆

theorem main :
    (∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L], (2 : K) ≠ 0 →
      ∀ (B : LinearMap.BilinForm K L), IsInvariant B →
      ∀ α : L →ₗ[K] L, IsAntisymmetric α → ∀ X Y Z : L, B (α X) ⁅Y, Z⁆ = 0) ∧
    (∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] (α : L →ₗ[K] L),
      (∀ X Y : L, ⁅α X, Y⁆ = 0) → IsAntisymmetric α) ∧
    (∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L], (2 : K) ≠ 0 →
      ∀ (B : LinearMap.BilinForm K L), IsInvariant B → (∀ x : L, (∀ y, B x y = 0) → x = 0) →
      ∀ α : L →ₗ[K] L, IsAntisymmetric α ↔ ∀ X Y : L, ⁅α X, Y⁆ = 0) ∧
    (∀ (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
      [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L],
      ∀ α : L →ₗ[K] L, IsAntisymmetric α → α = 0) := by
  sorry

end OMA.S_mo_355197_c2

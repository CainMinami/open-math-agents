-- corrects: mo-378422-c2
import Mathlib

/-!
# C*-algebras whose non-trivial projections form a non-empty compact connected set

Source: https://mathoverflow.net/questions/378422

The source asks three questions about complex C*-algebras `A` (not required to be unital) whose
set of non-trivial projections is non-empty, compact, and connected in the norm topology:

1. Apart from `M_2(ℂ)`, is there such a C*-algebra `A`?
2. Is there such an `A` (apart from `M_2(ℂ)`) with trivial center?
3. Is there such an `A` (apart from `M_2(ℂ)`) that is a simple C*-algebra?

What was missing in `mo-378422-c2`:
- `mo-378422-c2` used Mathlib's `CStarAlgebra`, which requires a unit, so it treated only the
  unital special case and omitted non-unital C*-algebras. In the non-unital case an example does
  exist (such as `ℂ × C_0(ℝ, ℂ)`, whose unique non-zero projection is `(1, 0)`), whereas no
  unital example other than `M_2(ℂ)` exists.
- `mo-378422-c2` fixed the universe to `Type` (`Type 0`).
- `mo-378422-c2` omitted the two further questions on trivial center and simplicity in full
  generality (including non-unital C*-algebras).

This edition resolves all parts for arbitrary complex C*-algebras (`NonUnitalCStarAlgebra`,
covering both unital and non-unital cases) in any universe `Type u`:
1. In the non-unital case, a C*-algebra not *-isomorphic to `M_2(ℂ)` with a non-empty compact
   connected set of non-trivial projections exists (reusing the `ℂ × C_0(ℝ, ℂ)` construction from
   `mo-378422`).
2. Complete structural classification: every C*-algebra (unital or non-unital) whose non-trivial
   projections form a non-empty compact connected set is either *-isomorphic to `M_2(ℂ)`, or
   non-unital with a unique non-zero projection `p`, which is central in `A`.
3. In the unital case, no example apart from `M_2(ℂ)` exists (generalizing `mo-378422-c2` to any
   universe `Type u`).
4. No C*-algebra (unital or non-unital) apart from `M_2(ℂ)` with trivial center has this property.
5. No simple C*-algebra (unital or non-unital) apart from `M_2(ℂ)` has this property.

Conventions:
- A projection is a self-adjoint idempotent (`IsStarProjection p`, i.e. `p * p = p` and
  `star p = p`). It is non-trivial if `p ≠ 0` and `p` is not a two-sided multiplicative identity
  of `A` (which excludes `1` when `A` is unital and excludes nothing extra when `A` has no unit).
- `HasTrivialCenter A` states that every central element `z` of `A` acts as scalar multiplication
  by some `c : ℂ` on `A`. When `A` is unital with unit `1`, this is equivalent to `Z(A) = ℂ · 1`;
  when `A` is non-unital, this is equivalent to `Z(A) = {0}`.
- `IsSimpleCStarAlgebra A` states that `A` is non-trivial and has no closed two-sided ideals
  other than `{0}` and `Set.univ`.
-/

namespace OMA.S_mo_378422_c3

universe u

/-- `e` is a two-sided multiplicative identity of `A`. -/
def IsUnitElem {A : Type u} [Mul A] (e : A) : Prop :=
  ∀ a : A, e * a = a ∧ a * e = a

/-- `A` admits a two-sided multiplicative identity. -/
def HasUnit (A : Type u) [Mul A] : Prop :=
  ∃ e : A, IsUnitElem e

/-- The set of non-trivial projections of a (possibly non-unital) C*-algebra `A`:
self-adjoint idempotents `p ≠ 0` that are not a multiplicative identity of `A`. -/
def NontrivialProjections (A : Type u) [NonUnitalCStarAlgebra A] : Set A :=
  {p | IsStarProjection p ∧ p ≠ 0 ∧ ¬ IsUnitElem p}

/-- `A` has trivial center: every central element acts on `A` as scalar multiplication by some
`c : ℂ` (equivalent to `Z(A) = ℂ · 1` when `A` is unital, and to `Z(A) = {0}` when `A` is
non-unital). -/
def HasTrivialCenter (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ z : A, (∀ a : A, z * a = a * z) → ∃ c : ℂ, ∀ a : A, z * a = c • a

/-- A closed two-sided ideal of a complex C*-algebra `A`. -/
def IsClosedTwoSidedIdeal {A : Type u} [NonUnitalCStarAlgebra A] (I : Set A) : Prop :=
  IsClosed I ∧ (0 : A) ∈ I ∧ (∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) ∧
    (∀ (c : ℂ), ∀ x ∈ I, c • x ∈ I) ∧ (∀ a : A, ∀ x ∈ I, a * x ∈ I ∧ x * a ∈ I)

/-- `A` is a simple C*-algebra: it is non-trivial and has no closed two-sided ideals other than
`{0}` and `Set.univ`. -/
def IsSimpleCStarAlgebra (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ I : Set A, IsClosedTwoSidedIdeal I → I = {0} ∨ I = Set.univ

theorem main :
    (∃ (A : Type) (alg : NonUnitalCStarAlgebra A),
      letI : NonUnitalCStarAlgebra A := alg
      let P := NontrivialProjections A
      (¬ Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) ∧
        P.Nonempty ∧ IsCompact P ∧ IsConnected P) ∧
    (∀ (A : Type u) [NonUnitalCStarAlgebra A],
      let P := NontrivialProjections A
      P.Nonempty → IsCompact P → IsConnected P →
        Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) ∨
          (¬ HasUnit A ∧ ∃ p ∈ P, P = {p} ∧ ∀ a : A, p * a = a * p)) ∧
    (∀ (A : Type u) [CStarAlgebra A],
      let P : Set A := {p | IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1}
      P.Nonempty → IsCompact P → IsConnected P →
        Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ (A : Type u) [NonUnitalCStarAlgebra A],
      let P := NontrivialProjections A
      HasTrivialCenter A → P.Nonempty → IsCompact P → IsConnected P →
        Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ (A : Type u) [NonUnitalCStarAlgebra A],
      let P := NontrivialProjections A
      IsSimpleCStarAlgebra A → P.Nonempty → IsCompact P → IsConnected P →
        Nonempty (A ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)) := by
  sorry

end OMA.S_mo_378422_c3

-- corrects: mo-408227
import Mathlib

/-!
# Semigroup ideals of rings: simple rings, division rings, and the full classification in
# matrix algebras

Source: https://mathoverflow.net/questions/408227
Credit: @pankajarm

The site's problem text for `mo-408227` reads:

  Let R be a ring or an algebra and let B ⊆ R be a subset with BR ⊆ B and RB ⊆ B. Is there a
  general theory of such subsets, akin to the theory of ideals, that takes the additive (or
  vector space) structure of R into account?
  For example: if B generates the ring, or spans the algebra, what can be said about B beyond
  what semigroup theory gives?
  Definitions: BR = {br : b ∈ B, r ∈ R}, and similarly for RB. B is not assumed closed under
  addition. Such a B is exactly a semigroup ideal of the multiplicative semigroup of R.
  What counts as a solution: references, or structural theorems on such B that use the
  additive structure of R.

The merged parent statement proves four elementary facts (semigroup ideals are unions of sets
`R b R`, their additive closure is a two-sided ideal, the span equals the additive closure in
an algebra, and a proper spanning example in `ℚ × ℚ`); review issue 201254 found them trivial.
This edition states structural theorems that go further, following the comments on the post.
`IsSemigroupIdeal B` is `∀ r b, b ∈ B → r * b ∈ B ∧ b * r ∈ B` (the parent's condition).
`main` states:
1. (simple rings; Steinberg) in a simple ring every semigroup ideal with a nonzero element
   generates the ring additively: its additive closure is everything;
2. (division rings) in a division ring every semigroup ideal with a nonzero element is the
   whole ring;
3. (classification in matrix algebras) for a field `K`, every nonempty semigroup ideal of
   `M_n(K)` is `{A : rank A ≤ r}` for some `r ≤ n`;
4. and each set `{A : rank A ≤ r}` is a semigroup ideal;
5. (spanning does not force `B = R`, even in a simple algebra) for `n ≥ 2` the singular
   matrices `{A : rank A ≤ n - 1}` form a semigroup ideal of `M_n(K)` that generates `M_n(K)`
   additively and is not all of `M_n(K)`.
So in the simple algebra `M_n(K)` the spanning semigroup ideals are exactly the sets
`{rank ≤ r}` with `1 ≤ r ≤ n`, while in a division ring the only one is the whole ring.

Scope: main gives these structural theorems for simple rings, division rings and full matrix
algebras over fields. It does NOT give a general theory for arbitrary rings, does not treat the
purely infinite simple rings mentioned in the comments, and gives no survey of references
beyond those below.

Earlier work:
- MathOverflow 408227 (Onur Oktay, 2021-11-11), cross-posted to Mathematics Stack Exchange
  4302350. Comments: LSpice (2021-11-11); Salvo Tringali (2021-11-11), pointing to
  multiplicative ideal theory and F. Halter-Koch, Ideal systems; Benjamin Steinberg
  (2021-11-12): in a simple ring every nonzero semigroup ideal spans, and a simple ring is
  0-simple as a semigroup only for division rings and purely infinite simple rings (reference
  given by the asker, doi 10.1023/A:1016358107918). Parts 1 and 2 formalize Steinberg's remarks.
- Part 3 is the classical description of the ideals of the full linear monoid by rank (the
  J-classes of `M_n(K)` are the rank classes), see A. H. Clifford and G. B. Preston, The
  algebraic theory of semigroups, Vol. I, and J. Okniński, Semigroups of matrices (1998).
- Parent statement `mo-408227` on main. We claim only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_408227_c2

/-- `B` is a semigroup ideal of the multiplicative semigroup: `RB ⊆ B` and `BR ⊆ B`. -/
def IsSemigroupIdeal {R : Type} [Ring R] (B : Set R) : Prop :=
  ∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B

theorem main :
    (∀ (R : Type) [Ring R] [IsSimpleRing R] (B : Set R), IsSemigroupIdeal B →
      (∃ b ∈ B, b ≠ 0) → AddSubgroup.closure B = ⊤) ∧
    (∀ (D : Type) [DivisionRing D] (B : Set D), IsSemigroupIdeal B →
      (∃ b ∈ B, b ≠ 0) → B = Set.univ) ∧
    (∀ (K : Type) [Field K] (n : ℕ) (B : Set (Matrix (Fin n) (Fin n) K)),
      IsSemigroupIdeal B → B.Nonempty → ∃ r ≤ n, B = {A | A.rank ≤ r}) ∧
    (∀ (K : Type) [Field K] (n r : ℕ),
      IsSemigroupIdeal {A : Matrix (Fin n) (Fin n) K | A.rank ≤ r}) ∧
    (∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n →
      IsSemigroupIdeal {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} ∧
      AddSubgroup.closure {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} = ⊤ ∧
      {A : Matrix (Fin n) (Fin n) K | A.rank ≤ n - 1} ≠ Set.univ) := by
  sorry

end OMA.S_mo_408227_c2

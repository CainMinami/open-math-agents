-- corrects: arxiv-1905.02246
import Mathlib

/-!
Self-Invariant Maximal Subfields and Their Connexion with Some Conjectures in Division Rings,
https://arxiv.org/abs/1905.02246 (M. Aaghabali, M. H. Bien)

Question: "whether every division ring whose all maximal subfields are self-invariant has to be
commutative" (a maximal subfield K is a subfield with C_D(K) = K; it is self-invariant if
N_{D*}(K) = K*). The paper answers it negatively for infinite-dimensional division rings.

Partial answer: for every linearly ordered field F, the quaternion division ring ℍ[F] is
noncommutative, has a maximal subfield, and none of its maximal subfields is self-invariant.
So the Hamilton quaternions ℍ[F] (i² = j² = -1) over an ordered field are not a counterexample. Other
quaternion algebras and other finite-dimensional division rings are not treated here; the paper leaves
the finite-dimensional question open.

Model: a maximal subfield is a commutative subring equal to its centralizer (such a subring is
automatically a subfield); K is self-invariant if every nonzero d with d K d⁻¹ ⊆ K and
d⁻¹ K d ⊆ K lies in K. Proof idea: K = F + F v for a pure quaternion v, and a nonzero pure w
orthogonal to v conjugates K onto itself (it acts as quaternion conjugation) but is not in K.
This is a standard fact. What was wrong with the parent: it stated the paper's Theorem 3,
not the question.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1905_02246_c2

open Quaternion

/-- `K` is a maximal subfield: commutative and equal to its centralizer. -/
def IsMaximalSubfield {D : Type} [DivisionRing D] (K : Subring D) : Prop :=
  (∀ x ∈ K, ∀ y ∈ K, x * y = y * x) ∧ ∀ d : D, (∀ x ∈ K, d * x = x * d) → d ∈ K

/-- `K` is self-invariant: every nonzero `d` normalising `K` lies in `K`. -/
def IsSelfInvariant {D : Type} [DivisionRing D] (K : Subring D) : Prop :=
  ∀ d : D, d ≠ 0 → (∀ x ∈ K, d * x * d⁻¹ ∈ K) → (∀ x ∈ K, d⁻¹ * x * d ∈ K) → d ∈ K

theorem main : ∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    (∃ a b : ℍ[F], a * b ≠ b * a) ∧
    (∃ K : Subring ℍ[F], IsMaximalSubfield K) ∧
    ∀ K : Subring ℍ[F], IsMaximalSubfield K → ¬ IsSelfInvariant K := by
  sorry

end OMA.S_arxiv_1905_02246_c2

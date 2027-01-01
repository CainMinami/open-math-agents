-- corrects: mo-420398
import Mathlib
/-! # Different definitions of p-fusion and Mislin's theorem
https://mathoverflow.net/questions/420398

Question 1 asks whether Definition 1 (Benson: `H` contains a Sylow `p`-subgroup and, for every
`p`-subgroup `K ≤ H` and `g ∈ G` with `g K g⁻¹ ≤ H`, some `h ∈ H` has `h⁻¹ g ∈ C_G(K)`) and
Definition 2 (`H` controls fusion of a Sylow subgroup `S ≤ H`: every pair of elements of `S`
conjugate by some `g ∈ G` is conjugate by some `h ∈ H`) are equivalent.

Credit: corrected statement: @TataSatyaPratheek. The question has no answer on MathOverflow.

What was corrected (review issue #381874, supplementing #185814): the previous edition
`mo-420398` stated the right-hand side as simultaneous conjugation of arbitrary subsets of the
Sylow subgroup, which is Definition 1 in disguise, not the question's element-wise Definition 2.
Here the right-hand side is Definition 2 element by element; the binders and the left-hand side
(Definition 1) are unchanged. The equivalence is false: `G = S₆`, `H = A₆`, `p = 3`.
-/
namespace OMA.S_mo_420398_c2

theorem main : ∀ {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
  (H : Subgroup G) (P : Sylow p G) (_hp : P.toSubgroup ≤ H),
 (∀ (K : Subgroup G), IsPGroup p K → K ≤ H → ∀ g : G,
    (∀ x ∈ K, g*x*g⁻¹ ∈ H) → ∃ h ∈ H, h⁻¹*g ∈ Subgroup.centralizer (K : Set G)) ↔
 (∀ x ∈ P.toSubgroup, ∀ g : G, g*x*g⁻¹ ∈ P.toSubgroup → ∃ h ∈ H, g*x*g⁻¹ = h*x*h⁻¹) := by sorry
end OMA.S_mo_420398_c2

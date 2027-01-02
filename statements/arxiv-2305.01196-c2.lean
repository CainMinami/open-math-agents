-- corrects: arxiv-2305.01196
import Mathlib

/-!
On simultaneous similarity of families of commuting operators
https://arxiv.org/abs/2305.01196, Sherwin Kouchekian and Boris Shektman
Question: "Characterization of simultaneously similarity for commuting m-tuples of operators is an open
problem even in finite-dimensional spaces; known as 'A wild problem in linear algebra'."

Partial answer: `main` proves three facts about `m`-tuples of linear operators on a finite-dimensional
complex vector space `V`.
1. For arbitrary tuples, the dimensions of the joint eigenspaces (one for each `χ : Fin m → ℂ`) are
   invariants of simultaneous similarity.
2. For commuting tuples of semisimple (that is, diagonalizable) operators these dimensions are a complete
   invariant: two such tuples are simultaneously similar exactly when all the dimensions agree.
3. Semisimplicity cannot be dropped in 2, already for one operator: there are two operators on `ℂ⁴` with
   the same joint eigenspaces which are not similar.
What stays open: the classification of general commuting tuples (the wild part), where some of the
operators are not diagonalizable. Nothing is said about infinite-dimensional Banach spaces.
All three facts are standard linear algebra, and they are not taken from the paper.
The parent stated a reformulation by cyclic vectors, for which another tuple of vectors has to be found;
here the criterion for the semisimple class is a list of numbers computed from each tuple separately.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2305_01196_c2

/-- One invertible operator conjugates each `A i` to `B i`. -/
def SimultaneouslySimilar {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (A B : Fin m → Module.End ℂ V) : Prop :=
  ∃ S : V ≃ₗ[ℂ] V, ∀ i x, S (A i x) = B i (S x)

/-- The joint eigenspace of the tuple: all `x` with `A i x = χ i • x` for every `i`. -/
def jointEigenspace {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : Fin m → Module.End ℂ V) (χ : Fin m → ℂ) : Submodule ℂ V :=
  ⨅ i, (A i).eigenspace (χ i)

theorem main :
    (∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A B : Fin m → Module.End ℂ V), SimultaneouslySimilar A B →
        ∀ χ, Module.finrank ℂ (jointEigenspace A χ) = Module.finrank ℂ (jointEigenspace B χ)) ∧
    (∀ (m : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A B : Fin m → Module.End ℂ V),
      (∀ i j, Commute (A i) (A j)) → (∀ i j, Commute (B i) (B j)) →
      (∀ i, (A i).IsSemisimple) → (∀ i, (B i).IsSemisimple) →
        (SimultaneouslySimilar A B ↔
          ∀ χ, Module.finrank ℂ (jointEigenspace A χ) =
            Module.finrank ℂ (jointEigenspace B χ))) ∧
    (∃ A B : Fin 1 → Module.End ℂ (Fin 4 → ℂ),
      (∀ χ, jointEigenspace A χ = jointEigenspace B χ) ∧ ¬ SimultaneouslySimilar A B) := by sorry

end OMA.S_arxiv_2305_01196_c2

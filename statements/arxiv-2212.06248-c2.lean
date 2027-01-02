-- corrects: arxiv-2212.06248
import Mathlib

/-!
# The index bound behind the cubiquity obstruction, https://arxiv.org/abs/2212.06248
Credit: @pankajarm

Background result. Conjecture 2 of Greene and Owens (a cubiquitous chessboard lattice forces the branched
double cover to bound a rational homology ball) is not covered: links and branched covers are not
modelled. `main` proves, for a sublattice `L` of `ℤ^n` that is cubiquitous (meets every unit cube
`x + {0,1}^n`), the facts of their Section 1 and 2 that define the regime of their Theorem 3:
`[ℤ^n : L] ≤ 2^n` (so `det L ≤ 4^n`, normalized determinant at most 1), with equality exactly when every
unit cube contains a unique point of `L` (the 2-cube tiling lattices); and that `(2ℤ)^n` attains it.
-/

namespace OMA.S_arxiv_2212_06248_c2

/-- `u ∈ {0,1}^n`. -/
def InUnitCube {n : ℕ} (u : Fin n → ℤ) : Prop :=
  ∀ i, u i = 0 ∨ u i = 1

/-- `L` contains a point of every unit cube `x + {0,1}^n`. -/
def Cubiquitous {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) : Prop :=
  ∀ x : Fin n → ℤ, ∃ u, InUnitCube u ∧ x + u ∈ L

/-- The lattice `(2ℤ)^n`. -/
def evenLattice (n : ℕ) : AddSubgroup (Fin n → ℤ) :=
  AddSubgroup.pi Set.univ (fun _ => AddSubgroup.zmultiples (2 : ℤ))

theorem main :
    (∀ (n : ℕ) (L : AddSubgroup (Fin n → ℤ)), Cubiquitous L →
      L.index ≤ 2 ^ n ∧
      (L.index = 2 ^ n ↔ ∀ x : Fin n → ℤ, ∃! u, InUnitCube u ∧ x + u ∈ L)) ∧
    (∀ n : ℕ, Cubiquitous (evenLattice n) ∧ (evenLattice n).index = 2 ^ n) := by
  sorry

end OMA.S_arxiv_2212_06248_c2

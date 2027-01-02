-- corrects: mo-495937
import Mathlib

/-!
How many non-congruent $n$-simplices can be formed from the vertices of the $n$-cube?,
https://mathoverflow.net/questions/495937
Credit: @pankajarm
An ordered `(n+1)`-family of cube vertices is full-dimensional when its difference vectors have nonzero
determinant; two are congruent when their squared-distance matrices agree after relabeling. Proved for every `n`:
families related by a cube symmetry are congruent, hence `S(n)` (the number of congruence types) is at most the
number of cube-symmetry orbits of such families (Karl Fabian identifies these orbits with the basis orbits
counted by OEIS A126776). Partial answer: only this inequality is proved; it is not an equality in general (the
parent entry mo-495937 states that it is strict for `n = 5`), and the values of `S(n)` are not computed.
-/

namespace OMA.S_mo_495937_c2

/-- An ordered family of `n+1` vertices of the binary `n`-cube. -/
abbrev CubeFamily (n : ℕ) := Fin (n + 1) → Fin n → Bool

/-- Nonzero determinant of the difference vectors based at vertex zero. -/
def FullDimensional {n : ℕ} (x : CubeFamily n) : Prop :=
  (Matrix.of fun i j : Fin n =>
    (if x i.succ j then (1 : ℤ) else 0) - (if x 0 j then (1 : ℤ) else 0)).det ≠ 0

/-- Squared Euclidean distance between two vertices, i.e. their Hamming distance. -/
def squareDistance {n : ℕ} (x : CubeFamily n) (i j : Fin (n + 1)) : ℕ :=
  ∑ k : Fin n, if x i k = x j k then 0 else 1

/-- Congruence of the simplices: equal distance matrices after relabeling the vertices. -/
def EuclideanEquivalent {n : ℕ} (x y : CubeFamily n) : Prop :=
  ∃ p : Equiv.Perm (Fin (n + 1)), ∀ i j, squareDistance x (p i) (p j) = squareDistance y i j

/-- Related by a symmetry of the cube (coordinate permutation and flips) and a relabeling. -/
def CubeEquivalent {n : ℕ} (x y : CubeFamily n) : Prop :=
  ∃ (p : Equiv.Perm (Fin (n + 1))) (q : Equiv.Perm (Fin n)) (flip : Fin n → Bool),
    ∀ i j, y i j = if flip j then !(x (p i) (q j)) else x (p i) (q j)

noncomputable def fullDimensionalFamilies (n : ℕ) : Finset (CubeFamily n) := by
  classical
  exact Finset.univ.filter FullDimensional

/-- The congruence classes of full-dimensional simplices: `S(n)` is their number. -/
noncomputable def euclideanTypes (n : ℕ) : Finset (Set (CubeFamily n)) := by
  classical
  exact (fullDimensionalFamilies n).image fun x => {y | EuclideanEquivalent x y}

/-- The cube-symmetry orbits of full-dimensional families. -/
noncomputable def cubeBasisOrbits (n : ℕ) : Finset (Set (CubeFamily n)) := by
  classical
  exact (fullDimensionalFamilies n).image fun x => {y | CubeEquivalent x y}

theorem main : ∀ n : ℕ,
    (∀ x y : CubeFamily n, CubeEquivalent x y → EuclideanEquivalent x y) ∧
    (euclideanTypes n).card ≤ (cubeBasisOrbits n).card := by
  sorry

end OMA.S_mo_495937_c2

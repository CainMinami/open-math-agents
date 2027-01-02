-- corrects: mo-26365-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/26365

The question asks whether the standard Wikipedia convergence criteria for Gauss-Seidel iteration
(symmetric positive-definite, or strictly or irreducibly diagonally dominant) carry over to
projected Gauss-Seidel (which projects iterates to be coordinatewise nonnegative via `max · 0`),
and similarly whether the convergence criterion for Jacobi iteration (strictly or irreducibly
diagonally dominant) carries over to projected Jacobi.

What was corrected from `mo-26365-c2`: the previous edition `mo-26365-c2` formalized only the
projected Jacobi part (under strict or irreducible row diagonal dominance) and omitted both
projected Gauss-Seidel criteria (symmetric positive-definiteness and strict or irreducible
diagonal dominance). Here we retain the projected Jacobi definitions and diagonal dominance
predicates from `mo-26365-c2`, add sequential coordinatewise projected Gauss-Seidel
(`pgsStep`, `projectedGaussSeidel`) and the symmetric positive-definite hypothesis (`Matrix.PosDef`),
and drop the unnecessary nonnegativity restriction on the starting vector (since one projected step
already maps any starting vector into the nonnegative orthant).
-/

open Filter Topology

namespace OMA.S_mo_26365_c3

noncomputable def jacobi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) / A i i

def projection {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => max (x i) 0

/-- Single-coordinate update of projected Gauss-Seidel at index `i`: compute the Gauss-Seidel
update for coordinate `i` from the current iterate `x` and project it onto `[0, ∞)`. -/
noncomputable def pgsStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  Function.update x i (max ((b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) / A i i) 0)

/-- One full sweep of projected Gauss-Seidel, updating coordinates `0, 1, ..., n - 1` sequentially
and projecting each coordinate onto `[0, ∞)` as soon as it is updated. -/
noncomputable def projectedGaussSeidel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x : Fin n → ℝ) : Fin n → ℝ :=
  (List.finRange n).foldl (fun y i => pgsStep A b i y) x

def convergesFrom {n : ℕ} (step : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ y : Fin n → ℝ, Tendsto (fun k : ℕ => step^[k] x) atTop (𝓝 y)

/-- Strict diagonal dominance by rows. -/
def StrictlyDiagDominant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|

/-- Irreducible diagonal dominance: weak dominance in every row, strict dominance in some row,
and irreducibility of `A`. -/
def IrreduciblyDiagDominant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| ≤ |A i i|) ∧
  (∃ i, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) ∧
  (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, A i j ≠ 0)

/-- Both projected Gauss-Seidel (under symmetric positive-definiteness, strict diagonal dominance,
or irreducible diagonal dominance) and projected Jacobi (under strict or irreducible diagonal
dominance) converge from every initial vector. -/
theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
      (A.PosDef ∨ StrictlyDiagDominant A ∨ IrreduciblyDiagDominant A) →
      ∀ x, convergesFrom (projectedGaussSeidel A b) x) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
      (StrictlyDiagDominant A ∨ IrreduciblyDiagDominant A) →
      ∀ x, convergesFrom (projection ∘ jacobi A b) x) := by sorry

end OMA.S_mo_26365_c3

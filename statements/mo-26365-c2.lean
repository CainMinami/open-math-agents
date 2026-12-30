-- corrects: mo-26365
import Mathlib

/-! Source: https://mathoverflow.net/questions/26365

The question: Gauss-Seidel and Jacobi iteration for `A x = b` converge when `A` is strictly or
irreducibly diagonally dominant (Wikipedia, as quoted in the question). Does the convergence
criterion for Jacobi iteration also hold for projected Jacobi iteration, where every iterate is
made nonnegative by taking `max (·, 0)` coordinatewise?

Credit: corrected statement: @TataSatyaPratheek. The question has no answer on MathOverflow.

What was corrected (review issue #381967, supplementing #201112): the previous edition `mo-26365`
replaced the question's criterion (diagonal dominance) by the hypotheses "`A i i ≠ 0` and ordinary
Jacobi converges from every start", under which the claim is false. Here the hypothesis is the
criterion the question quotes: `A` is strictly diagonally dominant (by rows), or irreducibly
diagonally dominant (weakly dominant in every row, strictly in at least one, and irreducible:
no nonempty proper index set `S` with `A i j = 0` for all `i ∈ S`, `j ∉ S`). `jacobi`,
`projection`, `convergesFrom` and the conclusion are unchanged.
-/

open Filter Topology

namespace OMA.S_mo_26365_c2

noncomputable def jacobi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) / A i i

def projection {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => max (x i) 0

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

/-- Does the convergence criterion for Jacobi iteration (strict or irreducible diagonal
dominance) carry over to Jacobi iteration with a coordinatewise projection onto the orthant? -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    (StrictlyDiagDominant A ∨ IrreduciblyDiagDominant A) →
    ∀ x, (∀ i, 0 ≤ x i) → convergesFrom (projection ∘ jacobi A b) x := by sorry

end OMA.S_mo_26365_c2

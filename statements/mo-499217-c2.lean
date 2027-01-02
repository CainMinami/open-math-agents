-- corrects: mo-499217
import Mathlib

/-!
Solving an SDP with circulant and skew-circulant matrices, https://mathoverflow.net/questions/499217
Credit: @pankajarm
The program: minimise y = (1/n) sum_{i,j} A[i,j] over real n x n matrices with A >= B >= e0 e0^T (Loewner order),
A skew-circulant and B circulant. Partial answer about its optimal value:
* the trivial solution A = B = I is feasible with value 1, and 1 is the optimal value if and only if n <= 6
  (the post reports this threshold as a computation; here it is proved for every n);
* for every n, 1 is the optimal value if and only if the cosine polynomial
  1 + sum_{d=1}^{n-1} (1 - 2d/n) cos(d t) is nonnegative for all real t.
No closed form of the optimum for n >= 7 is given; there it is only shown that some feasible value is below 1.
-/

namespace OMA.S_mo_499217_c2

/-- Circulant: the entry depends only on `i - j` modulo `n`. -/
def IsCirculant {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ b : Fin n → ℝ, B = Matrix.circulant b

/-- Skew-circulant: as circulant, with a change of sign above the diagonal. -/
def IsSkewCirculant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ a : Fin n → ℝ, ∀ i j, A i j = if j ≤ i then a (i - j) else -a (i - j)

/-- The constraints `A ⪰ B ⪰ e₀ e₀ᵀ`, with `A` skew-circulant and `B` circulant. -/
def Feasible {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsSkewCirculant A ∧ IsCirculant B ∧ (A - B).PosSemidef ∧
    (B - Matrix.single 0 0 (1 : ℝ)).PosSemidef

noncomputable def objective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i, ∑ j, A i j) / n

/-- All objective values of feasible pairs. -/
def values (n : ℕ) [NeZero n] : Set ℝ :=
  {y | ∃ A B : Matrix (Fin n) (Fin n) ℝ, Feasible A B ∧ objective A = y}

theorem main : ∀ (n : ℕ) [NeZero n],
    (Feasible (1 : Matrix (Fin n) (Fin n) ℝ) 1 ∧ objective (1 : Matrix (Fin n) (Fin n) ℝ) = 1) ∧
    (IsLeast (values n) 1 ↔ n ≤ 6) ∧
    (IsLeast (values n) 1 ↔
      ∀ t : ℝ, 0 ≤ 1 + ∑ d ∈ Finset.Ico 1 n, (1 - 2 * (d : ℝ) / n) * Real.cos (d * t)) := by sorry

end OMA.S_mo_499217_c2

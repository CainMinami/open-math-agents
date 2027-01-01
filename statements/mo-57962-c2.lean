-- corrects: mo-57962
import Mathlib

/-!
For MathOverflow 57962, maximize the smallest row sum after normalizing
each column to mass 1/n. Every maximizer gives the desired scaling.
-/
namespace OMA.S_mo_57962_c2
open Finset
noncomputable section
variable {m n : ℕ}

def col (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (j : Fin n) : ℝ :=
  1 / ((n : ℝ) * ∑ i, x i * M i j)

def row (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j, x i * M i j * col M x j

def score [NeZero m] (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) : ℝ :=
  univ.inf' univ_nonempty (row M x)

theorem main :
    ∀ (m n : ℕ) [NeZero m] [NeZero n] (M : Matrix (Fin m) (Fin n) ℝ),
    (∀ i j, 0 < M i j) →
    (∃ x, IsMaxOn (score M) (stdSimplex ℝ (Fin m)) x ∧ x ∈ stdSimplex ℝ (Fin m)) ∧
    ∀ x ∈ stdSimplex ℝ (Fin m), IsMaxOn (score M) (stdSimplex ℝ (Fin m)) x →
      (∀ i, 0 < x i) ∧ (∀ j, 0 < col M x j) ∧
      (∀ i, row M x i = 1 / (m : ℝ)) ∧
      (∀ j, (∑ i, x i * M i j * col M x j) = 1 / (n : ℝ)) := by
  sorry
end
end OMA.S_mo_57962_c2

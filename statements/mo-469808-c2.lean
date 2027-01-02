-- corrects: mo-469808
import Mathlib

/-!
# Counting Machin-like formulas
Source: https://mathoverflow.net/questions/469808

We count up to permutation, collecting equal denominators, so each signed formula
has a unique decreasing list of positive denominators and its nonzero integer
coefficients. There is no independence requirement in the displayed question.
We also count the nondegenerate formulas separately. Independence over the
integers rules out any relation on a proper subset with a multiple of π/4,
by eliminating π/4 using the formula itself.

The general count is countably infinite from three terms on. The exponential
lower bound holds even for nondegenerate formulas with all coefficients one.
The finite upper bound for unit coefficients allows even repeated denominators.
The bounds concern growth, without asserting sharpness or classifying all pairs.
-/

namespace OMA.S_mo_469808_c2

open Real Cardinal

noncomputable def gregory (x : ℕ) : ℝ := arctan (1 / (x : ℝ))

def Independent (l : List ℕ) : Prop :=
  ∀ c : ℕ → ℤ, (l.map fun x => (c x : ℝ) * gregory x).sum = 0 →
    ∀ x ∈ l, c x = 0

def Signed (n : ℕ) :=
  {s : List ℕ × (ℕ → ℤ) //
    s.1.length = n ∧ s.1.Pairwise (· > ·) ∧ (∀ x ∈ s.1, 0 < x) ∧
    (∀ x, s.2 x ≠ 0 ↔ x ∈ s.1) ∧
    (s.1.map fun x => (s.2 x : ℝ) * gregory x).sum = π / 4}

def Nondegenerate (n : ℕ) := {s : Signed n // Independent s.val.1}

def Units (n : ℕ) :=
  {l : List ℕ // l.length = n ∧ l.Pairwise (· ≥ ·) ∧
    (∀ x ∈ l, 0 < x) ∧ (l.map gregory).sum = π / 4}

def IndependentUnits (n : ℕ) :=
  {l : Units n // l.val.Pairwise (· > ·) ∧ Independent l.val}

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (↑(2 ^ ((n - 2) / 2) : ℕ) : Cardinal) ≤ #(IndependentUnits n) ∧
      #(IndependentUnits n) ≤ #(Nondegenerate n) ∧
      #(Nondegenerate n) ≤ #(Signed n) ∧ #(Signed n) ≤ ℵ₀ ∧
      #(IndependentUnits n) ≤ #(Units n) ∧
      #(Units n) ≤ ↑(((2 * n + 1) ^ (2 ^ n) + 1) ^ n : ℕ)) ∧
    #(Signed 1) = 1 ∧ 4 ≤ #(Signed 2) ∧
    ∀ n : ℕ, 3 ≤ n → #(Signed n) = ℵ₀ := by
  sorry

end OMA.S_mo_469808_c2

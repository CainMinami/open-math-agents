-- corrects: oeis-a181480
import Mathlib

namespace OMA.S_oeis_a181480_c2

/-!
A181480 at degree n, with Schur terms counted with multiplicity.
Use the horizontal-strip model of semistandard Young tableaux.
The chain lists the shapes of the subtableaux on letters ≤ i, for
i = 8, 7, ..., 1. The implicit shape at i = 0 is empty.
Each row length is padded with zeros. Interlacing forces the shape
at stage i to be a partition with at most i rows. The new boxes at
stage i are precisely those filled with i. Equal stages are allowed.
-/

abbrev Shape := ℕ → ℕ

def outer (t : List Shape) : Shape := t.headD 0

def Strip (a b : Shape) : Prop :=
  ∀ i, b (i+1) ≤ a i ∧ a i ≤ b i

def Tableau : List Shape → Prop
  | [] => True
  | b :: t => Strip (outer t) b ∧ Tableau t

def area (k : ℕ) (b : Shape) : ℕ := ∑ i ∈ Finset.range k, b i

/-- A choice of one term from each geometric series in
(1-x)⁻⁸ (1-x²)⁻²⁸ contributing to the coefficient of x^n. -/
def Expansion (n : ℕ) := {p : List ℕ × List ℕ //
  p.1.length = 8 ∧ p.2.length = 28 ∧ p.1.sum + 2 * p.2.sum = n}

theorem main : ∀ n : ℕ, Nonempty
    ({t : List Shape // Tableau t ∧ t.length = 8 ∧ area 8 (outer t) = n} ≃
      Expansion n) := by
  sorry

end OMA.S_oeis_a181480_c2

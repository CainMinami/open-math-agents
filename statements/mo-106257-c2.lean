-- corrects: mo-106257
import Mathlib

open scoped ENNReal

namespace OMA.S_mo_106257_c2

abbrev Lattice (n : ℕ) := Fin n → ℤ

def step {n : ℕ} (i : Fin n) : Lattice n := fun j => if j = i then 1 else 0

/-- Arbitrary unions of affine hyperplanes restricted to the integer lattice. -/
def planes {n : ℕ} (H : Set ((Fin n → ℝ) × ℝ)) : Set (Lattice n) :=
  {x | ∃ p ∈ H, p.1 ≠ 0 ∧ ∑ i, p.1 i * (x i : ℝ) = p.2}

/-- First-step recursion for E_x[min(T_A,k)]. At a non-target site the walk
spends one step and then starts afresh at one of the 2n equiprobable neighbors. -/
noncomputable def truncated {n : ℕ} (A : Set (Lattice n)) : ℕ → Lattice n → ℝ
  | 0, _ => 0
  | k + 1, x => by
    classical
    exact if x ∈ A then 0 else
      1 + (∑ i : Fin n, (truncated A k (x + step i) + truncated A k (x - step i))) /
        (2 * (n : ℝ))

/-- Extended expectation by monotone truncation, starting at the origin. -/
noncomputable def expected {n : ℕ} (A : Set (Lattice n)) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal (truncated A k 0)

/-- A discrete Poisson supersolution on a region containing the stopped walk
bounds the mean hitting time for any target. For a union containing the two
planes x_j = -a and x_j = b this gives an explicit bound without any tail
hypothesis. Additional planes may have arbitrary orientations. -/
theorem main : ∀ (n : ℕ), 0 < n →
    (∀ (A D : Set (Lattice n)) (V : Lattice n → ℝ), (0 : Lattice n) ∈ D →
      (∀ x ∈ D, 0 ≤ V x) →
      (∀ x ∈ D, x ∉ A → ∀ i, x + step i ∈ D ∧ x - step i ∈ D) →
      (∀ x ∈ D, x ∉ A →
        (∑ i : Fin n, (V (x + step i) + V (x - step i))) ≤
          2 * (n : ℝ) * (V x - 1)) →
      expected A ≤ ENNReal.ofReal (V 0)) ∧
    (∀ (H : Set ((Fin n → ℝ) × ℝ)) (j : Fin n) (a b : ℤ), 0 < a → 0 < b →
      {x : Lattice n | x j = -a ∨ x j = b} ⊆ planes H →
      expected (planes H) ≤ ENNReal.ofReal ((n : ℝ) * a * b)) := by sorry

end OMA.S_mo_106257_c2

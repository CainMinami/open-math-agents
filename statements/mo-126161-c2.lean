-- corrects: mo-126161
import Mathlib

/-!
MathOverflow 126161. In dimension n+1 use positive real intercepts aᵢ and b
(reflect negative axes first). Write a lattice point as (x,y) in positive
integer coordinates. Summing the positive part of the remaining vertical
height minus one gives a lower bound with no rounding of the heights.
It is attained whenever b and all b/aᵢ are integral, including every
equal-intercept integral simplex. We also give the exact rounded formula.
-/

namespace OMA.S_mo_126161_c2

open Finset

noncomputable def base {n : ℕ} (a : Fin n → ℝ) :=
  Fintype.piFinset (fun i => Icc 1 ⌈a i⌉₊)

noncomputable def height {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℕ) :=
  b - ∑ i, b / a i * x i

def interior {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set ((Fin n → ℕ) × ℕ) :=
  {p | (∀ i, 0 < p.1 i) ∧ 0 < p.2 ∧ (∑ i, (p.1 i : ℝ) / a i) + p.2 / b < 1}

noncomputable def lower {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :=
  ∑ x ∈ base a, max 0 (height a b x - 1)

theorem main : ∀ (n : ℕ) (a : Fin n → ℝ) (b : ℝ), (∀ i, 0 < a i) → 0 < b →
    (interior a b).Finite ∧
    (interior a b).ncard = (∑ x ∈ base a, (⌈height a b x⌉₊ - 1)) ∧
    lower a b ≤ ((interior a b).ncard : ℝ) ∧
    ((∃ k : ℤ, b = k) → (∀ i, ∃ k : ℤ, b / a i = k) →
      lower a b = ((interior a b).ncard : ℝ)) := by sorry

end OMA.S_mo_126161_c2

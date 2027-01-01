-- corrects: mo-129276
import Mathlib

/-!
MathOverflow 129276 asks for classes with surface-order dyadic counts.
We give two-sided bounds for compact coordinatewise solid sets with interior
(including closed Euclidean balls centered at zero). No smoothness is needed.
In dimension d+1, at levels k+n, division by the grid volume factor
2^((k+n)*(d+1)) gives decay of order 2^(-(k+n)).
The shift k records an inscribed positive box, B bounds the scaled radius.
-/
namespace OMA.S_mo_129276_c2

def cube {d : ℕ} (m : ℕ) (i : Fin (d+1) → ℤ) : Set (Fin (d+1) → ℝ) :=
  {x | ∀ j, (i j : ℝ) ≤ x j * m ∧ x j * m < (i j : ℝ) + 1}

noncomputable def gap {d : ℕ} (E : Set (Fin (d+1) → ℝ)) (l : ℕ) : ℕ :=
  {i | (cube (2^l) i ∩ E).Nonempty}.ncard -
  {i | cube (2^l) i ⊆ E}.ncard

theorem main : ∀ (d k B : ℕ) (E : Set (Fin (d+1) → ℝ)),
    IsCompact E →
    (∀ x ∈ E, ∀ y, (∀ j, |y j| ≤ |x j|) → y ∈ E) →
    (∀ x : Fin (d+1) → ℝ, (∀ j, 0 ≤ x j ∧ x j * 2^k ≤ 1) → x ∈ E) →
    (∀ x ∈ E, ∀ j, |x j| * 2^k ≤ (B : ℝ)) →
    ∀ n : ℕ, (2^n)^d ≤ gap E (k+n) ∧
      gap E (k+n) ≤ 2^(d+1) * (2*B+3)^d * (2^n)^d := by sorry

end OMA.S_mo_129276_c2

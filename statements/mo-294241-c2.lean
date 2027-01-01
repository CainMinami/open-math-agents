-- corrects: mo-294241
import Mathlib

/-!
# Homogeneous linear and quadratic inequalities
https://mathoverflow.net/questions/294241

A finite obstruction criterion. At resolution k only integer coordinates
between -2k and 2k need be tested. The norm is the maximum absolute
coordinate. The result includes indefinite matrices without sign restrictions.
-/

namespace OMA.S_mo_294241_c2

noncomputable section
variable {n : ℕ}

def lin (b x : Fin n → ℝ) : ℝ := ∑ i, b i * x i

def quad (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * (x i * x j)

def grid (k : ℕ) (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ) / k

def passes {N M : ℕ} (b : Fin N → Fin n → ℝ)
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (z : Fin n → ℤ) : Prop :=
  1/2 ≤ ‖grid k z‖ ∧ ‖grid k z‖ ≤ 2 ∧
  (∀ r, 0 ≤ lin (b r) (grid k z) + (∑ i, |b r i|) * (1 / (k : ℝ))) ∧
  (∀ s, 0 ≤ quad (A s) (grid k z) + (∑ i, ∑ j, |A s i j|) * (3 / (k : ℝ)))

theorem main : ∀ (n N M : ℕ) (b : Fin N → Fin n → ℝ)
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ),
    (∃ x : Fin n → ℝ, x ≠ 0 ∧ (∀ r, 0 ≤ lin (b r) x) ∧
      (∀ s, 0 ≤ quad (A s) x)) ↔
    ∀ k : ℕ, 2 ≤ k → ∃ z : Fin n → ℤ, passes b A k z := by sorry

end
end OMA.S_mo_294241_c2

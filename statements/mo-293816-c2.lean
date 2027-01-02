-- corrects: mo-293816
import Mathlib

/-!
https://mathoverflow.net/questions/293816

We characterize uniformity in the right hand sides, as the constant may depend
only on G. We use integer lifts of unit residues and multiply equation j by x_j.
The second test says that no primitive tangent vector is killed by the Jacobian
modulo a prime power larger than B. Thus only first-level point counts and
linear congruences at unit points need to be controlled.
-/
namespace OMA.S_mo_293816_c2
open MvPolynomial

noncomputable def system {n : ℕ} (G : Fin n → MvPolynomial (Fin n) ℤ) (j : Fin n) :=
  X j * G j

def fiber {n : ℕ} (G : Fin n → MvPolynomial (Fin n) ℤ)
    (p k : ℕ) [Fact p.Prime] (u : Fin n → ℤ_[p]) : Set (Fin n → ZMod (p ^ k)) :=
  {a | ∃ x : Fin n → ℤ, (∀ i, ¬ (p : ℤ) ∣ x i) ∧ (∀ i, a i = ↑(x i)) ∧
    ∀ j, (↑(eval x (system G j)) : ZMod (p ^ k)) = PadicInt.toZModPow k (u j)}

noncomputable def tangent {n : ℕ} (x h : Fin n → ℤ) (f : MvPolynomial (Fin n) ℤ) : ℤ :=
  ∑ i, eval x (pderiv i f) * h i

theorem main : ∀ (n : ℕ) (G : Fin n → MvPolynomial (Fin n) ℤ),
    (∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 0 < k →
      ∀ u : Fin n → ℤ_[p], (fiber G p k u).ncard ≤ C) ↔
    (∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      (∀ u : Fin n → ℤ_[p], (fiber G p 1 u).ncard ≤ B) ∧
      ∀ (r : ℕ), B < p ^ r → 0 < r →
      ∀ x h : Fin n → ℤ, (∀ i, ¬ (p : ℤ) ∣ x i) →
      (∀ j, (p : ℤ) ^ r ∣ tangent x h (system G j)) →
      ∀ i, (p : ℤ) ∣ h i) := by sorry

end OMA.S_mo_293816_c2

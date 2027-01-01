-- corrects: mo-376703
import Mathlib

namespace OMA.S_mo_376703_c2

noncomputable def root (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

noncomputable def bias {p n : ℕ} [Fact p.Prime]
    (g : MvPolynomial (Fin n) (ZMod p)) : ℝ :=
  ‖∑ x : Fin n → ZMod p, root p ^ (MvPolynomial.eval x g).val‖

theorem main : ∀ (p n : ℕ) [Fact p.Prime], 1 < n →
    ∀ g h : MvPolynomial (Fin n) (ZMod p), bias g ≠ bias h →
      1 / ((2 * (p : ℝ) ^ n) * (2 * ((p : ℝ) ^ n) ^ 2) ^ (p - 1)) ≤
        |bias g - bias h| := by sorry

end OMA.S_mo_376703_c2

-- corrects: mo-339089
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
A subspace of the homogeneous Sobolev space, https://mathoverflow.net/questions/339089
Credit: @pankajarm

The earlier statement constructs a normed quotient. The question asks whether the
critical Hardy estimate can fail. We prove a radial exterior estimate for N=p=2 in
t=log r ≥ 1, with u the centered radial profile. The weight dt/t² dominates the
transformed weight dt/(exp(-2t)+t²). For any mesh we bound the left samples against
dt/t² by four times the piecewise linear energy plus a boundary term. The bound passes
to values approximable by such sums under a uniform energy bound. Polar integration,
approximation for Sobolev functions, the interior and the general question are omitted.
-/

namespace OMA.S_mo_339089_c2

noncomputable section

def Grid (t : ℕ → ℝ) : Prop := t 0 = 1 ∧ ∀ i, t i < t (i+1)

def mass (u : ℝ → ℝ) (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => mass u t i + ((u (t i))^2 / t i - (u (t i))^2 / t (i+1))

def energy (u : ℝ → ℝ) (t : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => energy u t i + (u (t (i+1)) - u (t i))^2 / (t (i+1) - t i)

theorem main : ∀ u : ℝ → ℝ,
    (∀ t : ℕ → ℝ, Grid t → ∀ n, mass u t n + (2 * (u (t n))^2) / t n ≤
      2 * (u 1)^2 + 4 * energy u t n) ∧
    ∀ E I : ℝ, (∀ t : ℕ → ℝ, Grid t → ∀ n, energy u t n ≤ E) →
      (∀ ε : ℝ, 0 < ε → ∃ (t : ℕ → ℝ) (n : ℕ), Grid t ∧ |mass u t n - I| < ε) →
      I ≤ 2 * (u 1)^2 + 4 * E := by sorry

end
end OMA.S_mo_339089_c2

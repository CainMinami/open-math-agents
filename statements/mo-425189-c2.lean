-- corrects: mo-425189
import Mathlib

/-!
MathOverflow 425189. The proposed convergence at the critical exponent is false.
We use planar step-two coordinates (increment, signed area). The symmetric
tensor is determined by the increment. The pure-area target has additive
area (t-s)/2, hence terminal area π. We test the squared first-level and
absolute area errors on all partitions, using the equivalent max norm.
-/
namespace OMA.S_mo_425189_c2
open Real Filter
noncomputable section

def X (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  (cos ((n : ℝ)^2 * t) / n, sin ((n : ℝ)^2 * t) / n)

def area (f : ℝ → ℝ × ℝ) (s t : ℝ) : ℝ :=
  (∫ u in s..t, ((f u).1 - (f s).1) * deriv (fun v => (f v).2) u -
    ((f u).2 - (f s).2) * deriv (fun v => (f v).1) u) / 2

def convergesToPureArea (f : ℕ → ℝ → ℝ × ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (m : ℕ) (τ : ℕ → ℝ),
    τ 0 = 0 → τ m = 2 * π → StrictMono τ →
    (∑ i ∈ Finset.range m, ‖f n (τ (i+1)) - f n (τ i)‖ ^ 2) < ε ∧
    (∑ i ∈ Finset.range m, |area (f n) (τ i) (τ (i+1)) -
      (τ (i+1) - τ i) / 2|) < ε

theorem main :
    (∀ n : ℕ, n ≠ 0 → area (X n) 0 (2 * π) = π) ∧
    ¬ convergesToPureArea X := by sorry

end
end OMA.S_mo_425189_c2

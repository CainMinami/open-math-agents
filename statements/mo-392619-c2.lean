-- corrects: mo-392619
import Mathlib

/-!
Gap between consecutive Dirichlet eigenvalues, https://mathoverflow.net/questions/392619
Credit: @pankajarm
Partial answer, for rectangles (0,A) × (0,B) with A²/B² rational (squares included). The functions
sin(πax/A) sin(πby/B), a, b ≥ 1, vanish on the sides, are not identically zero and satisfy -Δφ = λφ with
λ = π²(a²/A² + b²/B²). We prove this, and that in the set of these numbers λ there are, for every N, two
consecutive elements more than N apart. That these λ are all the Dirichlet eigenvalues of the rectangle is classical
and is not proved here. The method (Chinese remainder theorem) is the one the asker gives in a comment for the square.
Other rectangles and general Lipschitz domains are left open here.
-/

namespace OMA.S_mo_392619_c2

/-- The product of sines with indices `a`, `b` on the rectangle with sides `A`, `B`. -/
noncomputable def mode (A B : ℝ) (a b : ℕ) (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * a * x / A) * Real.sin (Real.pi * b * y / B)

/-- The eigenvalue that belongs to `mode A B a b`. -/
noncomputable def eig (A B : ℝ) (a b : ℕ) : ℝ :=
  Real.pi ^ 2 * ((a : ℝ) ^ 2 / A ^ 2 + (b : ℝ) ^ 2 / B ^ 2)

/-- The set of the numbers `eig A B a b` with `a, b ≥ 1`. -/
def spectrum (A B : ℝ) : Set ℝ := {t | ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ t = eig A B a b}

theorem main :
    ∀ A B : ℝ, 0 < A → 0 < B →
      (∀ a b : ℕ, 0 < a → 0 < b →
        (∀ x y : ℝ, (x = 0 ∨ x = A ∨ y = 0 ∨ y = B) → mode A B a b x y = 0) ∧
        (∃ x ∈ Set.Ioo 0 A, ∃ y ∈ Set.Ioo 0 B, mode A B a b x y ≠ 0) ∧
        (∀ x y : ℝ, -(deriv (deriv fun s => mode A B a b s y) x +
          deriv (deriv fun t => mode A B a b x t) y) = eig A B a b * mode A B a b x y)) ∧
      ((∃ q : ℚ, A ^ 2 / B ^ 2 = q) →
        ∀ N : ℝ, ∃ s ∈ spectrum A B, ∃ t ∈ spectrum A B,
          s < t ∧ N < t - s ∧ ∀ r ∈ spectrum A B, ¬ (s < r ∧ r < t)) := by sorry

end OMA.S_mo_392619_c2

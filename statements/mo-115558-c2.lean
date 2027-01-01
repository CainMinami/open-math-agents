-- corrects: mo-115558
import Mathlib

namespace OMA.S_mo_115558_c2

/-! We minimize the uniform additive gap on the full strip. Repeated planes
allow any positive budget. The search uses one scalar per plane plus the gap.
The parameters x,y below are in the original units. -/

def Fits (c e : ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ c → 0 ≤ y →
    x / (c + y) ≤ g x y ∧ g x y ≤ x / (c + y) + e

def Pieces (k : ℕ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b d : Fin k → ℝ, ∀ x y : ℝ,
    IsGreatest (Set.range fun i => a i * x + b i * y + d i) (g x y)

noncomputable def plane (c e r x y : ℝ) : ℝ :=
  (2*r - r^2) / c * x + (-r^2 / c) * y + e

def Covers (c e : ℝ) {k : ℕ} (r : Fin k → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ c → 0 ≤ y →
    ∃ i, x / (c + y) ≤ plane c e (r i) x y

/-- A compact optimization prescription. At each tolerance the covering
test is necessary and sufficient. At the minimum the displayed planes
produce an optimal convex piecewise affine majorant. -/
theorem main : ∀ c : ℝ, 0 < c → ∀ k : ℕ, 0 < k →
    (∀ e : ℝ, (∃ g, Pieces k g ∧ Fits c e g) ↔
      ∃ r : Fin k → ℝ, r ∈ Set.Icc 0 1 ∧ Covers c e r) ∧
    ∃ (e : ℝ) (r : Fin k → ℝ) (g : ℝ → ℝ → ℝ),
      e ∈ Set.Icc (0 : ℝ) 1 ∧ r ∈ Set.Icc 0 1 ∧
      (∀ x y, IsGreatest (Set.range fun i => plane c e (r i) x y) (g x y)) ∧
      Pieces k g ∧ Fits c e g ∧
      (∀ t : ℝ, ∀ h, Pieces k h → Fits c t h → e ≤ t) := by sorry

end OMA.S_mo_115558_c2

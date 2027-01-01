-- corrects: mo-333932
import Mathlib

/-!
MathOverflow 333932. No estimate from the listed parameters alone can be
uniformly accurate even up to a constant factor. The obstruction already
occurs at L = 1. We also give an exact one-layer formula with the missing
location and breakpoint data. For continuous piecewise affine functions,
interior points without an affine neighborhood separate maximal pieces.
-/
namespace OMA.S_mo_333932_c2
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

def LocallyLinear (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, f y = a * y + b

def knots (f : ℝ → ℝ) : Set ℝ := {x | ¬ LocallyLinear f x}

def pieces (f : ℝ → ℝ) (l r : ℝ) : ℝ :=
  1 + ((Ioo l r ∩ knots f).ncard : ℝ)

def law (v w : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 v).prod (gaussianReal 0 w)

def count (φ : ℝ → ℝ) (l r : ℝ) (p : ℝ × ℝ) : ℝ :=
  pieces (fun x => φ (p.1 * x + p.2)) l r

def mean (φ : ℝ → ℝ) (v w : ℝ≥0) (l r : ℝ) : ℝ :=
  ∫ p, count φ l r p ∂law v w

def crossing (l r t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ≠ 0 ∧ (t - p.2) / p.1 ∈ Ioo l r}

def network (φ : ℝ → ℝ) (L : ℕ) (p : Fin L → ℝ × ℝ) (x : ℝ) : ℝ :=
  (List.finRange L).foldl (fun z i => φ ((p i).1 * z + (p i).2)) x

def average (φ : ℝ → ℝ) (L : ℕ) (v w : ℝ≥0) (l r : ℝ) : ℝ :=
  ∫ p, pieces (network φ L p) l r ∂Measure.pi (fun _ : Fin L => law v w)

def UniformEstimate (K : ℝ) (E : ℕ → ℕ → ℝ≥0 → ℝ≥0 → ℝ → ℝ) : Prop :=
  ∀ (T L : ℕ) (v w : ℝ≥0) (l r : ℝ) (φ : ℝ → ℝ),
    2 ≤ T → 1 ≤ L → 0 < v → 0 < w → l ≤ r → Continuous φ →
    (knots φ).Finite → (knots φ).ncard + 1 = T →
    E T L v w (r-l) ≤ K * average φ L v w l r ∧
    average φ L v w l r ≤ K * E T L v w (r-l)

theorem main :
    (∀ (φ : ℝ → ℝ) (s : Finset ℝ), Continuous φ → knots φ = ↑s →
      ∀ (v w : ℝ≥0) (l r : ℝ), l ≤ r →
        Integrable (count φ l r) (law v w) ∧
        mean φ v w l r = 1 + ∑ t ∈ s, (law v w).real (crossing l r t)) ∧
    (∀ C : ℝ, 1 ≤ C →
      ∃ (T : ℕ) (φ : ℝ → ℝ) (n : ℕ), 2 ≤ T ∧ Continuous φ ∧
        (knots φ).Finite ∧ (knots φ).ncard + 1 = T ∧
        C * mean φ 1 1 n (n + 1) < mean φ 1 1 0 1) ∧
    ¬ (∃ K : ℝ, 1 ≤ K ∧ ∃ E, UniformEstimate K E) := by
  sorry

end
end OMA.S_mo_333932_c2

-- corrects: mo-47559
import Mathlib

/-!
MathOverflow 47559. Importance sampling for the graph of the given integral.

Draw independent triples (y,t,u) with y normal of mean b and tunable variance s,
t standard normal and u uniform on (0,1). Give nonpositive t zero weight.
Reuse each triple across the plotting grid. The running averages converge almost
surely on the whole grid, including divergence to infinity where the original
nonnegative integral is infinite. No assumption of finite variance is needed.
-/
namespace OMA.S_mo_47559_c2
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def T (α κ b y t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (t ^ α * Real.exp (-t^2 / 2 + κ * (b-y) * t))

def U (β γ b x y u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (u ^ β / Real.sqrt (1-u^2) *
    Real.exp (-γ * ((x-b)*u + (b-y))^2 / (1-u^2)))

def value (α κ b β γ x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y : ℝ, (∫⁻ t in Ioi 0, T α κ b y t) *
    (∫⁻ u in Ioo 0 1, U β γ b x y u)

def density (b : ℝ) (s : ℝ≥0) (p : Point) : ℝ≥0∞ :=
  gaussianPDF b s p.1 * gaussianPDF 0 1 p.2.1

def base : Measure Point :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume.restrict (Ioo 0 1)))

def proposal (b : ℝ) (s : ℝ≥0) := base.withDensity (density b s)

def weight (α κ b β γ x : ℝ) (s : ℝ≥0) (p : Point) : ℝ≥0∞ :=
  ((Ioi 0).indicator (T α κ b p.1) p.2.1 * U β γ b x p.1 p.2.2) / density b s p

def estimate (α κ b β γ x : ℝ) (s : ℝ≥0) (ω : ℕ → Point) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, (weight α κ b β γ x s (ω i)).toReal) / n

theorem main : ∀ (α κ b β γ : ℝ), 0 < κ → 0 < b → 0 < β → 0 < γ →
    ∀ (s : ℝ≥0), s ≠ 0 → ∀ grid : ℕ → ℝ,
    ∃ h : IsProbabilityMeasure (proposal b s),
      letI := h
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => proposal b s), ∀ j : ℕ,
        Tendsto (fun n => ENNReal.ofReal (estimate α κ b β γ (grid j) s ω n))
          atTop (𝓝 (value α κ b β γ (grid j))) := by sorry

end
end OMA.S_mo_47559_c2

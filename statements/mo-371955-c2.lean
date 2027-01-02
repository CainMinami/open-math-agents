-- corrects: mo-371955
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_mo_371955_c2

/-!
MathOverflow 371955. We use the convex, two-limit definition of an N-function,
extended by Φ(∞) = ∞. Such functions are increasing homeomorphisms of [0,∞].
All integrals ignore the extension of the functions outside the positive ray.
The condition at infinity on the weight means infinite total mass.
-/

noncomputable section

abbrev Young := ℝ≥0∞ ≃o ℝ≥0∞

def IsNFunction (Φ : Young) : Prop :=
  let F := fun x : ℝ => (Φ (ENNReal.ofReal x)).toReal
  ConvexOn ℝ (Ici 0) F ∧
  Tendsto (fun x => F x / x) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun x => F x / x) atTop atTop

def Doubling (Φ : Young) : Prop :=
  ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ᶠ t : ℝ in atTop,
    Φ (ENNReal.ofReal (2*t)) ≤ K * Φ (ENNReal.ofReal t)

def ray : Measure ℝ := volume.restrict (Ioi 0)

def weighted (u : ℝ → ℝ≥0∞) : Measure ℝ := ray.withDensity u

def Weight (u : ℝ → ℝ≥0∞) : Prop :=
  Measurable u ∧ (∀ b : ℝ, weighted u (Iic b) < ∞) ∧ weighted u univ = ∞

/-- A decreasing representative with the same distribution as f. -/
def Rearrangement (f g : ℝ → ℝ≥0∞) : Prop :=
  Measurable g ∧ AntitoneOn g (Ioi 0) ∧
  ∀ a : ℝ≥0∞, ray {x | a < g x} = ray {x | a < f x}

def hardy (g : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  (∫⁻ x in Ioc 0 t, g x) / ENNReal.ofReal t

def modular (Φ : Young) (u g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, Φ (g x) ∂weighted u

def gauge (Φ : Young) (u g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ r : {r : ℝ≥0∞ // 0 < r ∧ r < ∞ ∧ modular Φ u (fun x => g x / r) ≤ 1}, r.val

def BoundedHardy (Φ : Young) (u : ℝ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
    ∀ f g, Measurable f → Rearrangement f g →
      gauge Φ u (hardy g) ≤ C * gauge Φ u g

/-- A test using only finite partitions into level intervals on the ray.
The nonzero levels have bounded support. The input budget uses their weighted
masses, and the output uses the lengths of their intersections with (0,t]. -/
def StaircaseTest (Φ : Young) (u : ℝ → ℝ≥0∞) : Prop :=
  ∃ D : ℝ≥0∞, 0 < D ∧ D < ∞ ∧
    ∀ s : SimpleFunc ℝ ℝ≥0∞, AntitoneOn s (Ioi 0) →
      (∀ x, s x < ∞) → (∃ b : ℝ, ∀ x > b, s x = 0) →
      (∑ a ∈ s.range, Φ a * weighted u (s ⁻¹' {a})) ≤ 1 →
      (∫⁻ t, Φ (((∑ a ∈ s.range, a * (volume.restrict (Ioc 0 t)) (s ⁻¹' {a})) /
        ENNReal.ofReal t) / D) ∂weighted u) ≤ 1

theorem main :
    ∀ (Φ : Young) (u : ℝ → ℝ≥0∞), IsNFunction Φ → Doubling Φ → Weight u →
      (BoundedHardy Φ u ↔ StaircaseTest Φ u) := by sorry

end
end OMA.S_mo_371955_c2

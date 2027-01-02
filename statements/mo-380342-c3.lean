-- corrects: mo-380342-c2
import Mathlib

/-!
Boundary-layer volume estimates from https://mathoverflow.net/questions/380342.

The source asks whether, for a bounded domain `Ω ⊂ ℝ^d` and its inner boundary layer
`Ω_r = {x ∈ Ω : dist(x, ∂Ω) < r}`, an estimate `H^d(Ω_r) ≤ c · r · H^{d-1}(∂Ω)` for
some `c ≥ 1` and all sufficiently small `r > 0` holds beyond `C^1` domains, specifically:
1. for Lipschitz domains;
2. when `Ω` is a sublevel set of a function `f ∈ BV(U)`, with the boundary measure
   suitably reinterpreted.

The previous edition `mo-380342-c2` settled item (1) via ambient bi-Lipschitz charts
(which include Lipschitz graphs after rigid motion and Lipschitz extension), but omitted
item (2) for sublevel sets of `BV(U)` functions and the dimension-dependent dichotomy.
We reuse the `Space`, `Model`, and `HasLipschitzCharts` formulation of item (1) from
`mo-380342-c2` and complete the answer:
- Item (1) holds in every dimension `d = n + 1 ≥ 1` for bounded domains with local
  bi-Lipschitz boundary charts.
- In dimension `d = 1`, every bounded domain is an open interval, so the estimate holds
  with `c = 1` for all `r > 0` without additional boundary regularity.
- In every dimension `d = n + 2 ≥ 2`, item (2) fails: there exist a bounded open set `U`,
  a function `f ∈ BV(U)` (integrable on `U` with finite distributional total variation),
  and a nonempty open interval `(a, b)` of levels such that every sublevel set
  `Ω = {x ∈ U : f x < t}` (`t ∈ (a, b)`) is a bounded domain with `closure Ω ⊆ U`,
  finite `H^{d-1}(∂Ω)`, and finite perimeter `P(Ω; U)`, yet for every finite boundary
  measure `M < ∞` (in particular `H^{d-1}(∂Ω)`, `H^{d-1}(∂^M Ω)`, or `P(Ω; U)`) no
  estimate `H^d(Ω_r) ≤ C · r · M` holds for small `r > 0`, even when `∂Ω` in `Ω_r` is
  replaced by the measure-theoretic essential boundary `∂^M Ω ⊆ ∂Ω`.
-/

namespace OMA.S_mo_380342_c3

open MeasureTheory Metric
open scoped NNReal ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Model (n : ℕ) := (Fin n → ℝ) × ℝ

def HasLipschitzCharts {n : ℕ} (Ω : Set (Space n)) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (e : Space n ≃ Model n) (K L : ℝ≥0) (U : Set (Space n)),
    LipschitzWith K e ∧ LipschitzWith L e.symm ∧ IsOpen U ∧ p ∈ U ∧
    ∀ x ∈ U, (x ∈ frontier Ω ↔ (e x).2 = 0) ∧ (x ∈ Ω ↔ 0 < (e x).2)

noncomputable def divergence {n : ℕ} (φ : Space n → Space n) (x : Space n) : ℝ :=
  ∑ i : Fin (n + 1), fderiv ℝ φ x (EuclideanSpace.single i 1) i

noncomputable def bvTotalVariation {n : ℕ} (f : Space n → ℝ) (U : Set (Space n)) : ℝ≥0∞ :=
  ⨆ (φ : Space n → Space n) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ)
    (_ : tsupport φ ⊆ U) (_ : ∀ x, ‖φ x‖ ≤ 1),
    ENNReal.ofReal |∫ x in U, f x * divergence φ x|

def InBV {n : ℕ} (f : Space n → ℝ) (U : Set (Space n)) : Prop :=
  IntegrableOn f U volume ∧ bvTotalVariation f U < ⊤

noncomputable def perimeter {n : ℕ} (Ω U : Set (Space n)) : ℝ≥0∞ :=
  bvTotalVariation (Ω.indicator 1) U

def essentialBoundary {n : ℕ} (Ω : Set (Space n)) : Set (Space n) :=
  {x | (∃ c : ℝ≥0, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
          (c : ℝ≥0∞) * volume (Metric.ball x r) ≤ volume (Ω ∩ Metric.ball x r)) ∧
       (∃ c : ℝ≥0, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
          (c : ℝ≥0∞) * volume (Metric.ball x r) ≤ volume (Ωᶜ ∩ Metric.ball x r))}

theorem main :
    (∀ (n : ℕ) (Ω : Set (Space n)), IsOpen Ω → IsConnected Ω →
      Bornology.IsBounded Ω → HasLipschitzCharts Ω →
      ∃ C : ℝ≥0, 1 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
        μH[(↑(n + 1) : ℝ)] (Ω ∩ thickening r (frontier Ω)) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal r * μH[(n : ℝ)] (frontier Ω)) ∧
    (∀ (Ω : Set (Space 0)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      ∀ r : ℝ, 0 < r →
        μH[(1 : ℝ)] (Ω ∩ thickening r (frontier Ω)) ≤
          ENNReal.ofReal r * μH[(0 : ℝ)] (frontier Ω)) ∧
    (∀ n : ℕ, ∃ (U : Set (Space (n + 1))) (f : Space (n + 1) → ℝ) (a b : ℝ),
      IsOpen U ∧ Bornology.IsBounded U ∧ InBV f U ∧ a < b ∧
      ∀ t ∈ Set.Ioo a b,
        let Ω := {x ∈ U | f x < t}
        IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ closure Ω ⊆ U ∧
        μH[(↑(n + 1) : ℝ)] (frontier Ω) < ⊤ ∧
        perimeter Ω U < ⊤ ∧
        essentialBoundary Ω ⊆ frontier Ω ∧
        ∀ M : ℝ≥0∞, M < ⊤ →
          ∀ C : ℝ≥0, ∀ δ : ℝ, 0 < δ →
            ∃ r : ℝ, 0 < r ∧ r < δ ∧
              (C : ℝ≥0∞) * ENNReal.ofReal r * M <
                μH[(↑(n + 2) : ℝ)] (Ω ∩ thickening r (essentialBoundary Ω))) := by sorry

end OMA.S_mo_380342_c3

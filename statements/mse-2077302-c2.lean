-- corrects: mse-2077302
import Mathlib

/-!
For MSE 2077302 we ask for existence of a simultaneous solution of the proposed
shape, with explicit participation thresholds. To rule out arbitrary selections
from flat objectives, require positive payoffs and strict optimality whenever
there is room inside the trading thresholds. At the marginal type the original
weak feasibility inequalities still apply. If v₀ < h no trade is possible.
The value none represents negative infinity and contributes zero to payoffs.
-/

namespace OMA.S_mse_2077302_c2
open Set MeasureTheory

noncomputable def Gs (V p h : ℝ) (Y : ℝ → Option ℝ) (x w : ℝ) : ℝ :=
  (1 / V) * ∫ v in Icc 0 V,
    match Y v with
    | none => 0
    | some y => if 0 ≤ v + x - p - y then max (y + p - h - x - w) 0 else 0

noncomputable def Gc (W p h : ℝ) (X : ℝ → Option ℝ) (y v : ℝ) : ℝ :=
  (1 / W) * ∫ w in Icc 0 W,
    match X w with
    | none => 0
    | some x => if 0 ≤ y + p - h - x - w then max (x + v - p - y) 0 else 0

def FeasibleX (V p h : ℝ) (Y : ℝ → Option ℝ) (w : ℝ) : Prop :=
  ∃ x ≥ 0, ∃ v ∈ Icc 0 V, ∃ y, Y v = some y ∧ y + p - v ≤ x ∧ x ≤ y + p - h - w

def FeasibleY (W p h : ℝ) (X : ℝ → Option ℝ) (v : ℝ) : Prop :=
  ∃ y ≥ 0, ∃ w ∈ Icc 0 W, ∃ x, X w = some x ∧ x - p + h + w ≤ y ∧ y ≤ x - p + v

def Optimal (F : ℝ → ℝ) (z : ℝ) (interior : Prop) : Prop :=
  0 ≤ z ∧ (∀ t ≥ 0, F t ≤ F z) ∧
    (interior → 0 < F z ∧ ∀ t ≥ 0, t ≠ z → F t < F z)

theorem main :
    ∀ V W p h : ℝ, 0 < W → W < V → 0 < h → h < p →
    ∃ (X Y : ℝ → Option ℝ) (a b c d : ℝ),
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
      (∀ w ∈ Icc 0 W,
        (FeasibleX V p h Y w ↔ w ≤ min (V - h) (p - h)) ∧
        (¬ FeasibleX V p h Y w → X w = none) ∧
        (FeasibleX V p h Y w → ∃ x, X w = some x ∧ x = max (c - d*w) 0 ∧
          Optimal (fun t => Gs V p h Y t w) x (w < min (V - h) (p - h)))) ∧
      (∀ v ∈ Icc 0 V,
        (FeasibleY W p h X v ↔ min p ((V+h)/2) ≤ v) ∧
        (¬ FeasibleY W p h X v → Y v = none) ∧
        (FeasibleY W p h X v → ∃ y, Y v = some y ∧ y = max (a + b*v) 0 ∧
          Optimal (fun t => Gc W p h X t v) y (min p ((V+h)/2) < v))) := by
  sorry

end OMA.S_mse_2077302_c2

-- corrects: mse-2077302-c2
import Mathlib

/-!
Piecewise-linearity conjecture for two coupled integral optimization problems
from https://math.stackexchange.com/questions/2077302
(Property of Solutions to Two Correlated Optimization Problems).

Given constants `V > W > 0` and `p > h > 0`, a simultaneous solution `(X, Y)`
assigns to each `w ∈ [0, W]` either `none` (representing `-∞`) when `FeasibleX`
fails or `some x` maximizing `Gs V p h Y · w` over `x ≥ 0`, and to each
`v ∈ [0, V]` either `none` when `FeasibleY` fails or `some y` maximizing
`Gc W p h X · v` over `y ≥ 0`. The definitions `Gs`, `Gc`, `FeasibleX`, and
`FeasibleY`, as well as the interior strict-optimality condition, are adapted
from `mse-2077302-c2`.

What was missing in `mse-2077302-c2`:
1. `mse-2077302-c2` only asked for the existence of one solution of the
   piecewise-linear form (with hardcoded thresholds corresponding to `Y ≡ 0`),
   rather than asking whether all non-degenerate simultaneous solutions have
   the conjectured form `x = max (c - d * w) 0` and `y = max (a + b * v) 0`.
2. `mse-2077302-c2` restricted `a, b, c, d` to be non-negative, whereas a
   truncation point `-a / b > 0` for `y = max (a + b * v) 0` requires `a < 0`.

To prevent the degenerate zero-objective loophole of `mse-2077302` without
weakening the universal claim to an existential one, `IsRegularSolution`
requires:
- exact feasibility equivalence and `none` outside the feasible domains;
- `StrictOptimal` at every feasible type (unique strict global maximizer
  whenever positive payoff is achievable);
- strictly positive payoff at every interior feasible type (every feasible `w`
  strictly below another feasible `w'`, and every feasible `v` strictly above
  another feasible `v'`), together with non-empty positive-payoff sets on both
  sides;
- weak monotonicity (`X` weakly decreasing in `w`, `Y` weakly increasing in `v`,
  as noted in the source) and continuity on the feasible domains (which fixes
  any marginal boundary point uniquely by continuity).

The theorem `main` asks whether every such regular simultaneous solution has
the conjectured truncated-linear form for some real constants `a, b, c, d`.
-/

namespace OMA.S_mse_2077302_c3

open Set MeasureTheory

/-- Seller objective `G^s(x; w)`. The value `none` represents `-∞` and contributes `0`. -/
noncomputable def Gs (V p h : ℝ) (Y : ℝ → Option ℝ) (x w : ℝ) : ℝ :=
  (1 / V) * ∫ v in Icc (0 : ℝ) V,
    match Y v with
    | none => 0
    | some y => if 0 ≤ v + x - p - y then max (y + p - h - x - w) 0 else 0

/-- Buyer objective `G^c(y; v)`. The value `none` represents `-∞` and contributes `0`. -/
noncomputable def Gc (W p h : ℝ) (X : ℝ → Option ℝ) (y v : ℝ) : ℝ :=
  (1 / W) * ∫ w in Icc (0 : ℝ) W,
    match X w with
    | none => 0
    | some x => if 0 ≤ y + p - h - x - w then max (x + v - p - y) 0 else 0

/-- Feasibility condition for `x*_w`. -/
def FeasibleX (V p h : ℝ) (Y : ℝ → Option ℝ) (w : ℝ) : Prop :=
  ∃ x ≥ 0, ∃ v ∈ Icc (0 : ℝ) V, ∃ y,
    Y v = some y ∧ y + p - v ≤ x ∧ x ≤ y + p - h - w

/-- Feasibility condition for `y*_v`. -/
def FeasibleY (W p h : ℝ) (X : ℝ → Option ℝ) (v : ℝ) : Prop :=
  ∃ y ≥ 0, ∃ w ∈ Icc (0 : ℝ) W, ∃ x,
    X w = some x ∧ x - p + h + w ≤ y ∧ y ≤ x - p + v

/-- `z ≥ 0` maximizes `F` on `[0, ∞)`, and whenever `F` takes a strictly positive
value on `[0, ∞)`, `z` is the unique strict global maximizer. -/
def StrictOptimal (F : ℝ → ℝ) (z : ℝ) : Prop :=
  0 ≤ z ∧ (∀ t ≥ 0, F t ≤ F z) ∧
    ((∃ t ≥ 0, 0 < F t) → ∀ t ≥ 0, t ≠ z → F t < F z)

/-- A non-degenerate, interior-strictly-optimal, monotone, continuous simultaneous
solution `(X, Y)` of the coupled optimization system. -/
def IsRegularSolution (V W p h : ℝ) (X Y : ℝ → Option ℝ) : Prop :=
  (∀ w ∈ Icc (0 : ℝ) W,
    (¬ FeasibleX V p h Y w → X w = none) ∧
    (FeasibleX V p h Y w →
      ∃ x, X w = some x ∧ StrictOptimal (fun t => Gs V p h Y t w) x ∧
        ((∃ w' ∈ Icc (0 : ℝ) W, w < w' ∧ FeasibleX V p h Y w') →
          0 < Gs V p h Y x w))) ∧
  (∀ v ∈ Icc (0 : ℝ) V,
    (¬ FeasibleY W p h X v → Y v = none) ∧
    (FeasibleY W p h X v →
      ∃ y, Y v = some y ∧ StrictOptimal (fun t => Gc W p h X t v) y ∧
        ((∃ v' ∈ Icc (0 : ℝ) V, v' < v ∧ FeasibleY W p h X v') →
          0 < Gc W p h X y v))) ∧
  (∃ w ∈ Icc (0 : ℝ) W, ∃ x, X w = some x ∧ 0 < Gs V p h Y x w) ∧
  (∃ v ∈ Icc (0 : ℝ) V, ∃ y, Y v = some y ∧ 0 < Gc W p h X y v) ∧
  (∀ w₁ ∈ Icc (0 : ℝ) W, ∀ w₂ ∈ Icc (0 : ℝ) W, w₁ ≤ w₂ →
    ∀ x₁ x₂, X w₁ = some x₁ → X w₂ = some x₂ → x₂ ≤ x₁) ∧
  (∀ v₁ ∈ Icc (0 : ℝ) V, ∀ v₂ ∈ Icc (0 : ℝ) V, v₁ ≤ v₂ →
    ∀ y₁ y₂, Y v₁ = some y₁ → Y v₂ = some y₂ → y₁ ≤ y₂) ∧
  (∃ fx : ℝ → ℝ, Continuous fx ∧
    ∀ w ∈ Icc (0 : ℝ) W, ∀ x, X w = some x → x = fx w) ∧
  (∃ fy : ℝ → ℝ, Continuous fy ∧
    ∀ v ∈ Icc (0 : ℝ) V, ∀ y, Y v = some y → y = fy v)

/-- Conjecture from MSE 2077302: every regular simultaneous solution `(X, Y)` is
truncated-linear of the form `max (c - d * w) 0` and `max (a + b * v) 0` on its
non-negative domain. -/
theorem main :
    ∀ V W p h : ℝ, 0 < W → W < V → 0 < h → h < p →
    ∀ X Y : ℝ → Option ℝ, IsRegularSolution V W p h X Y →
      ∃ a b c d : ℝ,
        (∀ w ∈ Icc (0 : ℝ) W, ∀ x, X w = some x → x = max (c - d * w) 0) ∧
        (∀ v ∈ Icc (0 : ℝ) V, ∀ y, Y v = some y → y = max (a + b * v) 0) := by
  sorry

end OMA.S_mse_2077302_c3

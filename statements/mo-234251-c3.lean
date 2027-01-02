-- corrects: mo-234251-c2
import Mathlib

/-!
# Metric analogues of bounded variation

https://mathoverflow.net/questions/234251

The source asks for metric-space analogues of classical bounded variation on `[a, b]` and
proposes three main candidate definitions for `f : X → ℝ` on a bounded metric space `(X, d)`,
together with a fourth restriction to `ε`-net Voronoi partitions in the comments:

1. All finite partitions of `X`, summing `sup_A f - inf_A f` over blocks `A`.
2. Finite partitions of `X` into blocks of diameter at most `ε`, taking the supremum over `ε > 0`.
3. Finite Voronoi partitions of `X` induced by `n > 0` distinct sites (over all tie-breaking rules),
   asking specifically whether this definition agrees with classical bounded variation on `[a, b]`
   and whether it behaves well on general bounded metric spaces.
4. Voronoi partitions induced by maximal `ε`-packings (`ε`-nets).

`mo-234251-c2` addressed the failure of Candidate 2 at `ε = 1` on `[0, 1]` and the failure of
Candidate 3 on `[0, 1]^2` for the 1-Lipschitz coordinate projection (whose site construction is
adapted here), but left open the main question of whether Candidate 3 agrees with classical
bounded variation on `[a, b]`, did not show Candidate 2 fails for every `ε > 0`, and did not
address the `ε`-net Voronoi restriction.

This statement gives the complete answer in `ℝ≥0∞` (using `Metric.ediam (f '' A)` for block
oscillation, so unbounded oscillations evaluate to `⊤`):
- Candidate 2 (and hence Candidate 1) assigns variation `⊤` to `x ↦ x` on `[0, 1]` for every
  `ε > 0`, even though `x ↦ x` has classical bounded variation on `[0, 1]`.
- Candidate 3 agrees with classical bounded variation on every closed interval `[a, b]` (`a ≤ b`):
  for every `f : ℝ → ℝ`, `voronoiVariation f ≤ eVariationOn f [a, b] ≤ 2 * voronoiVariation f`,
  hence `voronoiVariation f ≠ ⊤ ↔ BoundedVariationOn f [a, b]`. Moreover, both constants `1` and
  `2` are sharp on every nondegenerate interval `a < b` (attained by `x ↦ x` and by the indicator
  of `(a + b) / 2`).
- Candidate 3 fails on the Euclidean unit square `[0, 1]^2` for the 1-Lipschitz first-coordinate
  projection: for every `n > 0` there are `n` sites whose every Voronoi partition has variation
  `n` (as in `mo-234251-c2`), giving `voronoiVariation = ⊤`; and even restricting to maximal
  `(1 / k)`-packings (`ε`-nets), for every `k > 0` there is a maximal `(1 / k)`-packing whose
  every Voronoi partition has variation `k + 1`.
-/

open scoped ENNReal

namespace OMA.S_mo_234251_c3

/-- The total oscillation `∑ i, (sup_{A_i} f - inf_{A_i} f)` of `f` over the fibers of `c`,
valued in `ℝ≥0∞` via `Metric.ediam` so unbounded oscillations evaluate to `⊤`. -/
noncomputable def partitionOsc {X : Type*} {n : ℕ} (f : X → ℝ) (c : X → Fin n) : ℝ≥0∞ :=
  ∑ i : Fin n, Metric.ediam (f '' {x : X | c x = i})

/-- `c : X → Fin n` encodes a finite partition of `X` into `n` nonempty blocks, each of
diameter at most `ε`. -/
def IsDiameterPartition {X : Type*} [MetricSpace X] {n : ℕ} (c : X → Fin n) (ε : ℝ) : Prop :=
  Function.Surjective c ∧ ∀ x y : X, c x = c y → dist x y ≤ ε

/-- Total variation of `f` with respect to finite partitions into blocks of diameter at most `ε`
(the inner supremum in Candidate 2). -/
noncomputable def diameterVariation {X : Type*} [MetricSpace X] (f : X → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 0 < n) (c : X → Fin n) (_ : IsDiameterPartition c ε), partitionOsc f c

/-- `c : X → Fin n` is a Voronoi partition of `X` induced by `n` distinct sites `s : Fin n → X`,
allowing arbitrary tie-breaking. -/
def IsVoronoiPartition {X : Type*} [MetricSpace X] {n : ℕ}
    (s : Fin n → X) (c : X → Fin n) : Prop :=
  Function.Injective s ∧ Function.Surjective c ∧
    ∀ x : X, ∀ j : Fin n, dist x (s (c x)) ≤ dist x (s j)

/-- Voronoi variation of `f : X → ℝ` (Candidate 3): supremum of `partitionOsc f c` over all
`n > 0`, all `n`-tuples of distinct sites `s`, and all Voronoi partitions `c` induced by `s`. -/
noncomputable def voronoiVariation {X : Type*} [MetricSpace X] (f : X → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (_ : 0 < n) (s : Fin n → X) (c : X → Fin n) (_ : IsVoronoiPartition s c),
    partitionOsc f c

/-- `s : Fin n → X` is a maximal `ε`-packing (an `ε`-separated `ε`-net): distinct sites are at
distance at least `ε`, and every point of `X` is at distance strictly less than `ε` from some
site. -/
def IsMaximalEpsPacking {X : Type*} [MetricSpace X] {n : ℕ} (ε : ℝ) (s : Fin n → X) : Prop :=
  (∀ i j : Fin n, i ≠ j → ε ≤ dist (s i) (s j)) ∧ ∀ x : X, ∃ i : Fin n, dist x (s i) < ε

/-- The Euclidean unit square `[0, 1]^2` inside `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}

/-- First-coordinate projection on the Euclidean unit square. -/
def proj₁ (p : unitSquare) : ℝ := p.1 0

/-- Complete resolution of the candidate metric analogues of bounded variation:
1. Candidate 2 (and hence Candidate 1) assigns variation `⊤` to `x ↦ x` on `[0, 1]` for every
   `ε > 0`, despite `x ↦ x` being classically of bounded variation.
2. Candidate 3 agrees with classical bounded variation on every closed interval `[a, b]` (`a ≤ b`),
   with quantitative bounds `voronoiVariation ≤ eVariationOn ≤ 2 * voronoiVariation`.
3. Both constants `1` and `2` are sharp on every nondegenerate interval `[a, b]` (`a < b`).
4. Candidate 3 fails on the Euclidean unit square `[0, 1]^2` for the 1-Lipschitz projection
   `proj₁`, both over arbitrary Voronoi partitions and over Voronoi partitions of maximal
   `(1 / k)`-packings (`ε`-nets). -/
theorem main :
    BoundedVariationOn (fun x : ℝ => x) (Set.Icc 0 1) ∧
    (∀ ε : ℝ, 0 < ε → diameterVariation (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) ε = ⊤) ∧
    (∀ (a b : ℝ) (_ : a ≤ b) (f : ℝ → ℝ),
      voronoiVariation (fun x : Set.Icc a b => f x) ≤ eVariationOn f (Set.Icc a b) ∧
      eVariationOn f (Set.Icc a b) ≤ 2 * voronoiVariation (fun x : Set.Icc a b => f x) ∧
      (voronoiVariation (fun x : Set.Icc a b => f x) ≠ ⊤ ↔ BoundedVariationOn f (Set.Icc a b))) ∧
    (∀ (a b : ℝ) (_ : a < b),
      voronoiVariation (fun x : Set.Icc a b => (x : ℝ)) =
        eVariationOn (fun x : ℝ => x) (Set.Icc a b) ∧
      let g : ℝ → ℝ := fun x => if x = (a + b) / 2 then 1 else 0
      voronoiVariation (fun x : Set.Icc a b => g x) = 1 ∧
      eVariationOn g (Set.Icc a b) = 2) ∧
    LipschitzWith 1 proj₁ ∧
    (∀ n : ℕ, 0 < n → ∃ s : Fin n → unitSquare,
      (∃ c, IsVoronoiPartition s c) ∧
      ∀ c, IsVoronoiPartition s c → partitionOsc proj₁ c = (n : ℝ≥0∞)) ∧
    voronoiVariation proj₁ = ⊤ ∧
    (∀ k : ℕ, 0 < k → ∃ (n : ℕ) (s : Fin n → unitSquare),
      0 < n ∧ IsMaximalEpsPacking (1 / (k : ℝ)) s ∧
      (∃ c, IsVoronoiPartition s c) ∧
      ∀ c, IsVoronoiPartition s c → partitionOsc proj₁ c = ((k + 1 : ℕ) : ℝ≥0∞)) := by
  sorry

end OMA.S_mo_234251_c3

-- corrects: arxiv-2412.02666
import Mathlib

/-!
Gromov-Hausdorff limits of trees of coalescing flows, https://arxiv.org/abs/2412.02666
(Emmanuel Kammerer, *Scaling limit of first passage percolation geodesics on planar maps*)
Credit: @pankajarm

Background result: a deterministic criterion for metric spaces built from coalescing flows to be scaling limits.
Two points of a flow are at distance twice the first time at which their trajectories have merged (the
distance between two leaves in the tree of coalescing trajectories). `main` proves that this is always a pseudo-ultrametric,
that two compact spaces of this kind are at Gromov-Hausdorff distance at most `ε + 2 δ` when a map between them changes
coalescence times by at most `ε` and has image within coalescence time `δ` of every point, and the resulting convergence
theorem for sequences. Still open and not treated: planar maps themselves, the verification of the hypotheses for them, and
the more general spaces of the paper in which the branches of the tree are glued or shortened.
-/

namespace OMA.S_arxiv_2412_02666_c2

/-- `F t x` is the position at time `t` of the trajectory labelled `x`. Trajectories that have met stay together,
and any two trajectories meet. -/
structure IsCoalescing {X S : Type} (F : ℝ → X → S) : Prop where
  stay : ∀ x y s t, 0 ≤ s → s ≤ t → F s x = F s y → F t x = F t y
  meet : ∀ x y, ∃ t, 0 ≤ t ∧ F t x = F t y

/-- Coalescence time of two trajectories. -/
noncomputable def coal {X S : Type} (F : ℝ → X → S) (x y : X) : ℝ :=
  sInf {t | 0 ≤ t ∧ F t x = F t y}

theorem main :
    (∀ (X S : Type) (F : ℝ → X → S), IsCoalescing F → ∀ x y z : X,
      0 ≤ coal F x y ∧ coal F x x = 0 ∧ coal F x y = coal F y x ∧
        coal F x z ≤ max (coal F x y) (coal F y z)) ∧
    (∀ (X Y S T : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
      [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (F : ℝ → X → S) (G : ℝ → Y → T),
      (∀ x x', dist x x' = 2 * coal F x x') → (∀ y y', dist y y' = 2 * coal G y y') →
      ∀ (Φ : X → Y) (ε δ : ℝ), (∀ x x', |coal F x x' - coal G (Φ x) (Φ x')| ≤ ε) →
        (∀ y, ∃ x, coal G y (Φ x) ≤ δ) → GromovHausdorff.ghDist X Y ≤ ε + 2 * δ) ∧
    (∀ (X : ℕ → Type) (Y : Type) (S : ℕ → Type) (T : Type)
      [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)]
      [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (F : ∀ n, ℝ → X n → S n) (G : ℝ → Y → T),
      (∀ n x x', dist x x' = 2 * coal (F n) x x') → (∀ y y', dist y y' = 2 * coal G y y') →
      ∀ Φ : ∀ n, X n → Y,
        (∀ ε > 0, ∀ᶠ n in Filter.atTop, (∀ x x', |coal (F n) x x' - coal G (Φ n x) (Φ n x')| ≤ ε) ∧
          ∀ y, ∃ x, coal G y (Φ n x) ≤ ε) →
        Filter.Tendsto (fun n => GromovHausdorff.toGHSpace (X n)) Filter.atTop
          (nhds (GromovHausdorff.toGHSpace Y))) := by sorry

end OMA.S_arxiv_2412_02666_c2

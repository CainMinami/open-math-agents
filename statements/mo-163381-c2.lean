-- corrects: mo-163381
import Mathlib

/-!
MathOverflow 163381, comment 417362 and answer 163511.
BUC refers to the entire indicated domain. For a time-dependent solution
the finite-horizon assertion uses all of space on each [0,T]. We formalize
the functional-analytic step of the answer for arbitrary trajectories,
independently of how the solution semigroup is constructed.
-/

namespace OMA.S_mo_163381_c2

open Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def BUCOn {X : Type} [MetricSpace X] (u : X → ℝ) (D : Set X) : Prop :=
  (∃ M : ℝ, ∀ p ∈ D, |u p| ≤ M) ∧ UniformContinuousOn u D

def StripBUC {n : ℕ} (u : Space n × ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → BUCOn u (univ ×ˢ Icc 0 T)

def CompactBUC {n : ℕ} (u : Space n × ℝ → ℝ) : Prop :=
  ∀ K ⊆ (univ ×ˢ Ici 0 : Set (Space n × ℝ)), IsCompact K → BUCOn u K

/-- Continuity in the spatial sup norm, written with uniform pointwise estimates. -/
def StrongTrajectory {n : ℕ} (u : Space n × ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → BUCOn (fun x => u (x,t)) univ ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → dist s t < δ →
      ∀ x, dist (u (x,s)) (u (x,t)) < ε

/-- Test-function formulation of u_t + ‖D_x u‖ = 1 with zero initial data.
The spatial covector has the dual Euclidean norm. -/
def ViscosityExample {n : ℕ} (u : Space n × ℝ → ℝ) : Prop :=
  ContinuousOn u (univ ×ˢ Ici 0) ∧ (∀ x, u (x,0) = 0) ∧
  ∀ p : Space n × ℝ, 0 < p.2 →
    ∀ φ : Space n × ℝ → ℝ, ContDiff ℝ 1 φ →
    ∀ L : (Space n × ℝ) →L[ℝ] ℝ, HasFDerivAt φ L p →
      let H := L (0,1) + ‖L.comp (ContinuousLinearMap.inl ℝ (Space n) ℝ)‖
      (IsLocalMax (u - φ) p → H ≤ 1) ∧ (IsLocalMin (u - φ) p → 1 ≤ H)

theorem main : ∀ n : ℕ,
    (∀ u : Space n × ℝ → ℝ, (StripBUC u ↔ StrongTrajectory u) ∧
      (BUCOn u (univ ×ˢ Ici 0) → StripBUC u) ∧ (StripBUC u → CompactBUC u)) ∧
    (let u : Space n × ℝ → ℝ := Prod.snd
     ViscosityExample u ∧ LipschitzWith 1 u ∧ StripBUC u ∧ ¬ BUCOn u (univ ×ˢ Ici 0)) ∧
    (0 < n → ∃ v : Space n × ℝ → ℝ, (∀ x, v (x,0) = 0) ∧ CompactBUC v ∧ ¬ StripBUC v) := by sorry

end OMA.S_mo_163381_c2

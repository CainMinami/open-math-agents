-- corrects: mo-164353
import Mathlib

namespace OMA.S_mo_164353_c2

open Polynomial

/-- Mesh condition for an arbitrary finite sampling grid. -/
def Mesh {a b : ℝ} (S : Finset (Set.Icc a b)) (δ : ℝ) : Prop :=
  ∀ x : Set.Icc a b, ∃ y ∈ S, dist x y < δ

/-- The finite linear program minimizes r subject to two inequalities per node. -/
def Fit {a b : ℝ} (f : ℝ → ℝ) (d : ℕ) (S : Finset (Set.Icc a b))
    (p : ℝ[X]) (r : ℝ) : Prop :=
  p.natDegree ≤ d ∧ 0 ≤ r ∧ (∀ x ∈ S, |f x - p.eval (x : ℝ)| ≤ r) ∧
  ∀ q : ℝ[X], q.natDegree ≤ d → ∀ t : ℝ, 0 ≤ t →
    (∀ x ∈ S, |f x - q.eval (x : ℝ)| ≤ t) → r ≤ t

/-- Each output competes separately with every weak one-sided bound. -/
def OptimalWithin (f : ℝ → ℝ) (a b : ℝ) (d : ℕ) (ε : ℝ) (l u : ℝ[X]) : Prop :=
  l.natDegree ≤ d ∧ u.natDegree ≤ d ∧
  (∀ x ∈ Set.Icc a b, l.eval x < f x ∧ f x < u.eval x) ∧
  ∀ q : ℝ[X], q.natDegree ≤ d → ∀ E : ℝ, 0 ≤ E →
    ((∀ x ∈ Set.Icc a b, q.eval x ≤ f x ∧ f x - q.eval x ≤ E) →
      ∀ x ∈ Set.Icc a b, f x - l.eval x ≤ E + ε) ∧
    ((∀ x ∈ Set.Icc a b, f x ≤ q.eval x ∧ q.eval x - f x ≤ E) →
      ∀ x ∈ Set.Icc a b, u.eval x - f x ≤ E + ε)

/-- Solve the sampled minimax LP and shift by its value plus half the tolerance.
Continuity suffices, including smooth inputs with bounded kth derivative. -/
theorem main :
    ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn f (Set.Icc a b) →
    ∀ (d : ℕ) (ε : ℝ), 0 < ε →
    ∃ δ > 0, (∃ S : Finset (Set.Icc a b), Mesh S δ) ∧
      ∀ S : Finset (Set.Icc a b), Mesh S δ →
        (∃ p r, Fit f d S p r) ∧
        ∀ p r, Fit f d S p r →
          OptimalWithin f a b d ε (p - C (r + ε / 2)) (p + C (r + ε / 2)) := by sorry

end OMA.S_mo_164353_c2

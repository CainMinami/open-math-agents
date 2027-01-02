-- corrects: mo-144709
import Mathlib

/-!
MathOverflow 144709, https://mathoverflow.net/questions/144709
Weights are interpreted as nonnegative, as for a distribution.
The two proposed distributions are required to attain the maximum explicitly.
-/
namespace OMA.S_mo_144709_c2

def feasible {V : Type} [Fintype V] (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ (∑ v, w v) ≤ 1 ∧
  ∀ s : Finset V, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) → (∑ v ∈ s, w v) ≤ 1 / 2

noncomputable def half {V : Type} [DecidableEq V] (x v : V) : ℝ :=
  if v = x then 1 / 2 else 0

def optimal {V : Type} [Fintype V] (G : SimpleGraph V) (f w : V → ℝ) : Prop :=
  feasible G w ∧ ∀ u, feasible G u → (∑ v, f v * u v) ≤ ∑ v, f v * w v

theorem main :
    ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
      (G : SimpleGraph V) (f : V → ℝ), (∀ v, 0 < f v) →
      (∃ x y, G.Adj x y ∧ optimal G f (half x + half y)) ∨
      (∃ x, optimal G f (half x)) := by sorry

end OMA.S_mo_144709_c2

-- corrects: mo-128985
import Mathlib

/-!
# What is a symmetric triangle function with positive self-distances?

https://mathoverflow.net/questions/128985

With coincidence dropped altogether the term is **diffuse metric**
(Castro et al., MICo, §4.2, https://www.cs.mcgill.ca/~prakash/Pubs/mico.pdf).
With zero implying equality one has a **dislocated metric**, also called
a **metric-like** distance (Amini-Harandi, 2012, Definition 2.1,
https://doi.org/10.1186/1687-1812-2012-204).
See also https://doi.org/10.3390/math10173109 for the two names.

The literature supplies the terminology. The theorem identifies the exact
classes under those definitions. In particular the asker's functions are
precisely the metric-like distances with no zero self-distance. The bound
on self-distance explains why this diagonal condition suffices.
-/

namespace OMA.S_mo_128985_c2

def DiffuseMetric {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z)

def MetricLike {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 → x = y) ∧
  (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z)

theorem main : ∀ (X : Type) [Nonempty X] (d : X → X → ℝ),
    (∀ x y, d x y = d y x) →
    (∀ x y z, d x z ≤ d x y + d y z) →
    DiffuseMetric d ∧
    (∀ x y, d x x ≤ 2 * d x y) ∧
    ((∀ x y, 0 < d x y) ↔ MetricLike d ∧ ∀ x, d x x ≠ 0) ∧
    ((∀ x y, 0 < d x y) ↔ ∀ x, 0 < d x x) ∧
    ((∀ x y, 0 < d x y) → ¬ (∀ x y, d x y = 0 ↔ x = y)) := by sorry

end OMA.S_mo_128985_c2

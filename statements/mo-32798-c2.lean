-- corrects: mo-32798
import Mathlib

/-!
An example answering https://mathoverflow.net/questions/32798

Approximate homogeneity by isometric self-embeddings follows from centered
metric dilations alone. No compatibility, completeness or surjectivity is needed.

We interpret non-consequence semantically over convex affine domains with
their induced norm metric. The closed positive quadrant of the sup plane
satisfies even the contraction composition law quoted in the question,
and full signed Menelaus on every triangle, yet fails approximate homogeneity.
The comparison drops availability of arbitrary expansions, since retaining
all dilation hypotheses would already imply the conclusion independently
of any incidence axiom.

For the three points on AB, BC, CA with affine parameters r,s,t, the
directed ratios are r/(1-r), s/(1-s), t/(1-t). We use the denominator-free
product condition and twice signed area for collinearity. The identity
is tested even for intersections on the extended sides outside the domain.
-/

namespace OMA.S_mo_32798_c2

def HasDilations (X : Type) [MetricSpace X] : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r → ∃ f : X → X, f x = x ∧
    ∀ a b, dist (f a) (f b) = r * dist a b

def ApproxHomogeneous (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ f : X → X, Isometry f ∧ dist (f x) y < ε

abbrev Plane := ℝ × ℝ

def quadrant : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

def dil (a : Plane) (r : ℝ) (b : Plane) : Plane :=
  ((1-r)*a.1 + r*b.1, (1-r)*a.2 + r*b.2)

def area2 (a b c : Plane) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def Menelaus (D : Set Plane) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, area2 a b c ≠ 0 → ∀ r s t : ℝ,
    area2 (dil a r b) (dil b s c) (dil c t a) = 0 ↔
      r*s*t + (1-r)*(1-s)*(1-t) = 0

def ContractionLaw (D : Set Plane) : Prop :=
  (∀ a ∈ D, ∀ r ∈ Set.Ioo (0 : ℝ) 1, Set.MapsTo (dil a r) D D ∧
    dil a r a = a ∧ ∀ p ∈ D, ∀ q ∈ D, dist (dil a r p) (dil a r q) = r * dist p q) ∧
  (∀ a ∈ D, ∀ b ∈ D, ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
    ∃ c ∈ D, ∀ p ∈ D, dil a r (dil b s p) = dil c (r*s) p)

theorem main :
    (∀ (X : Type) [MetricSpace X], HasDilations X → ApproxHomogeneous X) ∧
    Menelaus quadrant ∧ ContractionLaw quadrant ∧ ¬ ApproxHomogeneous quadrant := by
  sorry

end OMA.S_mo_32798_c2

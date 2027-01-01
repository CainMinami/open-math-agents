-- corrects: mo-409283
import Mathlib

/-!
Work in a smooth chart centered at the point (an open coordinate ball can
be reparametrized by the whole model space). Γ is the Christoffel map of
the metric g, with ∇ = d + Γ. The curvature convention is [∇u, ∇v] on
constant coordinate fields. We ask about oriented infinitesimal loops.
-/
namespace OMA.S_mo_409283_c2
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

structure ChartData (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  Γ : E → E →L[ℝ] Op E
  smoothMetric : ContDiff ℝ ⊤ g
  smoothConnection : ContDiff ℝ ⊤ Γ
  symm : ∀ x a b, g x a b = g x b a
  pos : ∀ x a, a ≠ 0 → 0 < g x a a
  torsionFree : ∀ x a b, Γ x a b = Γ x b a
  compatible : ∀ x a b c, fderiv ℝ g x a b c =
    g x (Γ x a b) c + g x b (Γ x a c)

def point (u v : E) (s t : ℝ) := s • u + t • v

/-- Horizontal and vertical parallel transport from the two axes to
(s,t), and the return along the horizontal edge then the vertical axis. -/
structure Rectangle (C : ChartData E) (u v : E) where
  P : ℝ × ℝ → Op E
  Q : ℝ × ℝ → Op E
  back : ℝ × ℝ → Op E
  regP : ContDiff ℝ 2 P
  regQ : ContDiff ℝ 2 Q
  regBack : ContDiff ℝ 2 back
  startP : ∀ t, P (0,t) = 1
  startQ : ∀ s, Q (s,0) = 1
  horizontal : ∀ s t, HasDerivAt (fun r => P (r,t))
    (-(C.Γ (point u v s t) u) * P (s,t)) s
  vertical : ∀ s t, HasDerivAt (fun r => Q (s,r))
    (-(C.Γ (point u v s t) v) * Q (s,t)) t
  inversePath : ∀ s t, back (s,t) * (P (s,t) * Q (0,t)) = 1

def riemann (C : ChartData E) (u v : E) : Op E :=
  deriv (fun s => C.Γ (point u v s 0) v) 0 -
  deriv (fun t => C.Γ (point u v 0 t) u) 0 +
  C.Γ 0 u * C.Γ 0 v - C.Γ 0 v * C.Γ 0 u

/-- Identity minus the holonomy around 0 → su → su+tv → tv → 0. -/
def defect {C : ChartData E} {u v : E} (T : Rectangle C u v) (s t : ℝ) : Op E :=
  1 - T.back (s,t) * (T.Q (s,t) * T.P (s,0))

def infinitesimal {C : ChartData E} {u v : E} (T : Rectangle C u v) : Op E :=
  deriv (fun s => deriv (defect T s) 0) 0

/-- Recover the full curvature operator and, for an orthonormal pair,
both signs of sectional curvature from the directed defect. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (C : ChartData E) (u v : E) (T : Rectangle C u v),
    infinitesimal T = riemann C u v ∧
    (C.g 0 u u = 1 → C.g 0 v v = 1 → C.g 0 u v = 0 →
      (0 < C.g 0 (riemann C u v v) u ↔ 0 < C.g 0 (infinitesimal T v) u) ∧
      (C.g 0 (riemann C u v v) u < 0 ↔ C.g 0 (infinitesimal T v) u < 0)) := by sorry
end
end OMA.S_mo_409283_c2

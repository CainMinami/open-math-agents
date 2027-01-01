-- corrects: mo-207423
import Mathlib

/-!
# Pfeiffer's minimal lines and Schwarz reflection
https://mathoverflow.net/questions/207423

Use isotropic coordinates (u,v) = (x + i y, x - i y) on the complexified
Euclidean plane. The bilinear squared length is du dv. Thus the two
families have slopes i and -i in Cartesian coordinates. The original
axis y = 0 becomes the diagonal and reflection in it swaps u and v.

An arbitrary analytic parametrization has components f,g in this basis.
Its conformal extension T acts separately on the two coordinates, scaling
du dv by f'(u) g'(v). Interchanging the input coordinates gives the other
orientation and commutes with the axis reflection.
-/

namespace OMA.S_mo_207423_c2

open Set Filter
open scoped Topology

def lineU (p : ℂ × ℂ) : Set (ℂ × ℂ) := {r | r.1 = p.1}
def lineV (p : ℂ × ℂ) : Set (ℂ × ℂ) := {r | r.2 = p.2}

def chart (f g : ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (f p.1, g p.2)

def arc (f g : ℂ → ℂ) (U : Set ℂ) : Set (ℂ × ℂ) :=
  (fun t => (f t, g t)) '' U

/-- The two cross-intersections, allowing coincidence on the arc. -/
def crosses (C : Set (ℂ × ℂ)) (p q : ℂ × ℂ) : Prop :=
  (C ∩ lineU p ∩ lineV q).Nonempty ∧ (C ∩ lineU q ∩ lineV p).Nonempty

theorem main :
    (∀ x y : ℂ, x ^ 2 + y ^ 2 = 0 ↔
      x + Complex.I * y = 0 ∨ x - Complex.I * y = 0) ∧
    (∀ p d : ℂ × ℂ, d ≠ (0, 0) →
      (d.1 * d.2 = 0 ↔
        (range (fun t : ℂ => (p.1 + t*d.1, p.2 + t*d.2)) = lineU p ∨
         range (fun t : ℂ => (p.1 + t*d.1, p.2 + t*d.2)) = lineV p))) ∧
    ∀ (f g : ℂ → ℂ) (D : Set ℂ) (a : ℂ), D ∈ 𝓝 a →
      AnalyticOnNhd ℂ f D → AnalyticOnNhd ℂ g D →
      deriv f a * deriv g a ≠ 0 →
      ∃ (U : Set ℂ) (S : ℂ × ℂ → ℂ × ℂ), IsOpen U ∧ a ∈ U ∧ U ⊆ D ∧
        (chart f g '' (U ×ˢ U)) ∈ 𝓝 (f a, g a) ∧
        InvOn S (chart f g) (U ×ˢ U) (chart f g '' (U ×ˢ U)) ∧
        ∀ p ∈ chart f g '' (U ×ˢ U), ∀ q ∈ chart f g '' (U ×ˢ U),
          q = (chart f g ∘ Prod.swap ∘ S) p ↔ crosses (arc f g U) p q := by
  sorry

end OMA.S_mo_207423_c2

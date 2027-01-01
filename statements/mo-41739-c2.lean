-- corrects: mo-41739
import Mathlib

/-!
# Why the Fubini–Study angle doubles on the round sphere

Source https://mathoverflow.net/questions/41739

We use unit representatives of complex lines. In the affine chart z = y/x,
the Hopf map below is inverse stereographic projection (2z, |z|² - 1)/(1 + |z|²),
with x = 0 giving the north pole. The horizontal plane is written as ℂ.

The geometric explanation is a simultaneous change of frame. Move any chosen
lift to (1,0) by a unitary symmetry covering an orthogonal symmetry of space.
The entire Hopf map intertwines the two. In this frame every real meridian
upstairs, in any horizontal direction u, traces a great circle downstairs
at twice the angular speed. The distance assertion includes both poles.
-/

namespace OMA.S_mo_41739_c2

noncomputable section

def herm (v w : ℂ × ℂ) : ℂ := star v.1 * w.1 + star v.2 * w.2

def unitLift (v : ℂ × ℂ) : Prop := Complex.normSq v.1 + Complex.normSq v.2 = 1

def hopf (v : ℂ × ℂ) : ℂ × ℝ :=
  (2 * star v.1 * v.2, Complex.normSq v.2 - Complex.normSq v.1)

def dot (p q : ℂ × ℝ) : ℝ := (star p.1 * q.1).re + p.2 * q.2

def roundDist (p q : ℂ × ℝ) : ℝ := Real.arccos (dot p q)

def dFS (v w : ℂ × ℂ) : ℝ := 2 * Real.arccos ‖herm v w‖

def Frame (U : (ℂ × ℂ) ≃ (ℂ × ℂ)) (R : (ℂ × ℝ) ≃ (ℂ × ℝ)) : Prop :=
  (∀ v w, herm (U v) (U w) = herm v w) ∧
  (∀ p q, dot (R p) (R q) = dot p q) ∧
  (∀ w, hopf (U w) = R (hopf w))

theorem main :
    (∀ v, unitLift v → dot (hopf v) (hopf v) = 1) ∧
    (∀ v, unitLift v → ∃ U R, Frame U R ∧ U v = (1, 0)) ∧
    (∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ,
      hopf ((Real.cos t : ℂ), (Real.sin t : ℂ) * u) =
        ((Real.sin (2 * t) : ℂ) * u, -Real.cos (2 * t))) ∧
    (∀ v w, unitLift v → unitLift w → roundDist (hopf v) (hopf w) = dFS v w) := by
  sorry

end
end OMA.S_mo_41739_c2

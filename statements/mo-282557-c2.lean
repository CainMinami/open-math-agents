-- corrects: mo-282557
import Mathlib

/-!
# Stability versus controllability of a PDE
https://mathoverflow.net/questions/282557

Following Denis Serre's distinction between the free generator and the actuator,
consider transport on the periodic cylinder (x,y) ∈ (ℝ/ℤ) × [0,1],
  ∂ₜu + ∂ₓu = a u + b(x,y) f(t,x,y).
We use continuous mild solutions given by characteristics, with the uniform
state norm. Controls are continuous, with effective forcing confined by b.
For each positive horizon the geometric criterion tests every backward ray.
The two witnesses both confine forcing to the same proper angular strip.
Polynomial decay below is a uniform order-one estimate.
-/
namespace OMA.S_mo_282557_c2
noncomputable section
abbrev X := AddCircle (1 : ℝ)
abbrev D := X × Set.Icc (0 : ℝ) 1
abbrev State := C(D, ℝ)
abbrev Input := C(ℝ × D, ℝ)

def flow (z : D) (r : ℝ) : D := (z.1 + (r : X), z.2)

def sol (a : ℝ) (b u : State) (f : Input) (t : ℝ) (z : D) : ℝ :=
  Real.exp (a*t) * u (flow z (-t)) +
    ∫ s in (0 : ℝ)..t, Real.exp (a*(t-s)) * b (flow z (s-t)) * f (s, flow z (s-t))

def Hits (b : State) (T : ℝ) : Prop :=
  ∀ z : D, ∃ s ∈ Set.Icc (0 : ℝ) T, b (flow z (s-T)) ≠ 0

def Exact (a : ℝ) (b : State) (T : ℝ) : Prop :=
  ∀ u v : State, ∃ f : Input, ∀ z, sol a b u f T z = v z

def Approx (a : ℝ) (b : State) (T : ℝ) : Prop :=
  ∀ (u v : State) (ε : ℝ), 0 < ε → ∃ f : Input, ∀ z, |sol a b u f T z - v z| < ε

def NullCtrl (a : ℝ) (b : State) (T : ℝ) : Prop :=
  ∀ u : State, ∃ f : Input, ∀ z, sol a b u f T z = 0

def Strong (a : ℝ) (b : State) : Prop :=
  ∀ (u : State) (ε : ℝ), 0 < ε → ∃ R : ℝ, ∀ t ≥ R, ∀ z, |sol a b u 0 t z| < ε

def Localized (b : State) : Prop :=
  (∃ z, b z ≠ 0) ∧ ∀ z : D, 1/4 ≤ ‖z.1‖ → b z = 0

theorem main :
    (∀ (a : ℝ) (b : State) (T : ℝ), 0 < T →
      (Exact a b T ↔ Hits b T) ∧ (Approx a b T ↔ Hits b T) ∧
      (NullCtrl a b T ↔ Hits b T)) ∧
    (∀ (a : ℝ) (b : State), Strong a b ↔ a < 0) ∧
    (∃ b : State, Localized b ∧
      (∀ (u : State) (t : ℝ), 0 ≤ t → ∀ z,
        |sol (-1) b u 0 t z| ≤ Real.exp (-t) * ‖u‖ ∧
        |sol (-1) b u 0 t z| ≤ ‖u‖ / (1+t)) ∧
      ∀ T : ℝ, 0 < T → ¬ Approx (-1) b T ∧ ¬ NullCtrl (-1) b T) ∧
    (∃ b : State, Localized b ∧ ¬ Strong 0 b ∧
      ∀ T : ℝ, 1 ≤ T → Exact 0 b T) := by sorry
end
end OMA.S_mo_282557_c2

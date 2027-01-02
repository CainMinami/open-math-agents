-- corrects: mo-248372
import Mathlib

/-! Free terminal point for the affine SU(n) system of MathOverflow 248372.
The variation parameter is s, the control is w + s h, and V is the
first variation solving the linearized state equation.
Generation means every real subspace containing A and B and closed under
commutators contains all traceless skew-Hermitian matrices. -/
namespace OMA.S_mo_248372_c2
open MeasureTheory Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

def su (X : M n) : Prop := Xᴴ = -X ∧ X.trace = 0

def grad (G U : M n) : M n :=
  (Gᴴ * U).trace • G - (G * Uᴴ).trace • (U * Gᴴ * U)

def L (G U v : M n) : ℝ := (vᴴ * grad G U).trace.re

def action (G : M n) (a b : ℝ) (X : ℝ → M n) : ℝ :=
  ∫ t in a..b, L G (X t) (deriv X t)

def switching (G B : M n) (U : ℝ → M n) (b t : ℝ) : ℝ :=
  L G (U b) (U b * ((U t)ᴴ * B * U t))

theorem main : ∀ (n : ℕ) (G A B : M n) (a b : ℝ) (w : ℝ → ℝ) (U : ℝ → M n)
    (X : C(ℝ, ℝ) → ℝ → ℝ → M n) (V : C(ℝ, ℝ) → ℝ → M n),
    a < b → G ∈ specialUnitaryGroup (Fin n) ℂ → su A → su B →
    (∀ S : Submodule ℝ (M n), A ∈ S → B ∈ S →
      (∀ P ∈ S, ∀ Q ∈ S, P * Q - Q * P ∈ S) → ∀ Y, su Y → Y ∈ S) →
    Continuous w →
    (∀ h s t, X h s t ∈ specialUnitaryGroup (Fin n) ℂ) →
    (∀ h, X h 0 = U) → (∀ h s, X h s a = U a) →
    (∀ h s t, HasDerivAt (X h s) ((A + (w t + s * h t) • B) * X h s t) t) →
    (∀ h t, HasDerivAt (fun s => X h s t) (V h t) 0) →
    (∀ h t, HasDerivAt (V h) ((A + w t • B) * V h t + h t • (B * U t)) t) →
    ((∀ h, HasDerivAt (fun s => action G a b (X h s)) 0 0) ↔
      ∀ t ∈ Set.Icc a b, switching G B U b t = 0) := by sorry
end
end OMA.S_mo_248372_c2

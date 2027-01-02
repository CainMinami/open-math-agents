-- corrects: mo-105250
import Mathlib

/-!
# Contact of two regular surface germs in real three-space
https://mathoverflow.net/questions/105250

Translate the common point to zero. For any proposed normal form H the
equation test uses only ambient functions, a full rank test at zero and
an identity on the common domain where F vanishes. It requires no map
from the plane into the surface. The theorem identifies this test with
smooth source and target equivalence of the usual contact function in
every system of straightening coordinates, and ensures such coordinates
exist. This concerns the given defining functions, without quotienting
by multiplication by arbitrary units.
-/
namespace OMA.S_mo_105250_c2
open Filter Topology
open scoped ContDiff

abbrev Plane := ℝ × ℝ
abbrev Space := Plane × ℝ

def Regular (F : Space → ℝ) : Prop :=
  F 0 = 0 ∧ ContDiffAt ℝ ∞ F 0 ∧ fderiv ℝ F 0 ≠ 0

def InverseGerms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → E) : Prop :=
  f 0 = 0 ∧ g 0 = 0 ∧ ContDiffAt ℝ ∞ f 0 ∧ ContDiffAt ℝ ∞ g 0 ∧
  (∀ᶠ x in 𝓝 0, g (f x) = x) ∧ (∀ᶠ y in 𝓝 0, f (g y) = y)

def Chart (F : Space → ℝ) (u : Space → Plane) (p : Space → Space) : Prop :=
  InverseGerms (fun x => (u x, F x)) p

def AEquivalent (k H : Plane → ℝ) : Prop :=
  ∃ (a ai : Plane → Plane) (b bi : ℝ → ℝ),
    InverseGerms a ai ∧ InverseGerms b bi ∧
    ∀ᶠ s in 𝓝 0, b (k s) = H (a s)

def EquationTest (F G : Space → ℝ) (H : Plane → ℝ) : Prop :=
  ∃ (w : Space → Plane) (b bi : ℝ → ℝ),
    w 0 = 0 ∧ ContDiffAt ℝ ∞ w 0 ∧
    Function.Injective (fderiv ℝ (fun x => (w x, F x)) 0) ∧
    InverseGerms b bi ∧ ∀ᶠ x in 𝓝 0, F x = 0 → b (G x) = H (w x)

theorem main : ∀ F G : Space → ℝ, Regular F → Regular G →
    (∃ u p, Chart F u p) ∧
    ∀ u p, Chart F u p → ∀ H : Plane → ℝ, H 0 = 0 → ContDiffAt ℝ ∞ H 0 →
      (AEquivalent (fun s => G (p (s, 0))) H ↔ EquationTest F G H) := by sorry

end OMA.S_mo_105250_c2

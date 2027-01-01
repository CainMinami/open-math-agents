-- corrects: arxiv-2610.12228
import Mathlib

namespace OMA.S_arxiv_2610_12228_c2
open scoped ComplexConjugate

abbrev M := Matrix (Fin 3) (Fin 3) ℂ

def topCore (a : ℂ) (b : ℝ) : M :=
  !![a, -(b : ℂ), 0; (b : ℂ), conj a, 0; 0, 0, 1]

def botCore (a : ℂ) (b : ℝ) : M :=
  !![1, 0, 0; 0, a, -(b : ℂ); 0, (b : ℂ), conj a]

def topPartner (r g a : ℂ) (b : ℝ) : M :=
  !![-conj r * g * a, conj r * b, 0; -r * b, -r * conj (g * a), 0; 0, 0, 1]

def botPartner (r g a : ℂ) (b : ℝ) : M :=
  !![1, 0, 0; 0, -conj r * g * a, conj r * b; 0, -r * b, -r * conj (g * a)]

def normalized (a : ℂ) (b : ℝ) : Prop :=
  0 ≤ b ∧ a * conj a + (b : ℂ)^2 = 1

/-- Equation (2.1) generates the paired cores with phase 1. Theorem 2.1
preserves the pairing with an updated phase, including the singular case. -/
theorem main : ∀ r : ℂ, r * conj r = 1 →
    (∀ (u : ℂ) (v : ℝ), normalized u v →
      let d := Real.sqrt (‖u - r‖^2 + v^2)
      d ≠ 0 →
      let c := (u - r) / (d : ℂ)
      let s := v / d
      normalized c s ∧
        (topCore c s).conjTranspose * topCore u v = topPartner r 1 c s) ∧
    (∀ (g u c : ℂ) (v s : ℝ), g * conj g = 1 →
      normalized u v → normalized c s →
      let p := -r * (c + conj g * conj c * u)
      let n := Real.sqrt (‖p‖^2 + v^2)
      let C := if n = 0 then 0 else p / (n : ℂ)
      let S := if n = 0 then 1 else v / n
      let U := if n = 0 then conj r * u else conj r * ((s : ℂ)^2 * u - g * c^2)
      let V := if n = 0 then 0 else s * n
      let G := -conj r * g
      G * conj G = 1 ∧ normalized C S ∧ normalized U V ∧
        topPartner r g c s * botCore u v * topCore c s =
          botCore C S * topCore U V * botPartner r G C S) := by sorry

end OMA.S_arxiv_2610_12228_c2

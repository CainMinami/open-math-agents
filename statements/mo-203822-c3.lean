-- corrects: mo-203822-c2
import Mathlib

/-!
MathOverflow 203822 asks for the positive solution of the Gaussian integral equation
and its behavior when the shift tends to zero or the real exponent tends to infinity.
Source: https://mathoverflow.net/questions/203822

The Gaussian normalization, rescaling, and positive root construction are from
mo-203822-c2. The zero-shift threshold is given by a Gaussian moment. Below the
threshold the root is asymptotic to the absolute shift divided by a positive
constant determined by that moment with a shift. At the threshold the root is
of order the inverse square root of the logarithm of the inverse absolute shift,
with an explicit leading coefficient. For fixed nonzero shift the large-exponent
formula is asymptotic to the absolute shift divided by the square root of
`(Rp - 1) log p`.
-/

namespace OMA.S_mo_203822_c3

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

def erfc (z : ℝ) : ℝ :=
  1 - (2 / Real.sqrt Real.pi) * ∫ y in (0 : ℝ)..z, Real.exp (-(y ^ 2))

def scale (p R : ℝ) : ℝ := Real.sqrt (2 * (R * p - 1))

def Solves (p R B σ : ℝ) : Prop :=
  σ ≠ 0 ∧ σ ^ 2 = ∫ x in (0 : ℝ)..1,
    ((1/2 : ℝ) * erfc ((x+B)/(scale p R * σ)) +
     (1/2 : ℝ) * erfc ((x-B)/(scale p R * σ))) ^ (p-1) * x

def kernel (n d x b : ℝ) : ℝ :=
  ((1/2 : ℝ) * erfc (d * (x+b)) + (1/2 : ℝ) * erfc (d * (x-b))) ^ n

def J (n d t b : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, kernel n d x b * x

def magnitude (n d B : ℝ) : ℝ :=
  (sInf {t : ℝ | 0 ≤ t ∧ 1 ≤ J n d t (|B| * t)})⁻¹

def moment (n d b : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), kernel n d x b * x

theorem main :
    (∀ p R : ℝ, 1 < R*p →
      let n := p-1
      let d := 1/scale p R
      (∀ B : ℝ, (∃ σ : ℝ, 0 < σ ∧ Solves p R B σ) ↔
        B ≠ 0 ∨ p ≤ 1 ∨ 1 < moment n d 0) ∧
      (∀ B : ℝ, (p ≥ 1 ∨ B = 0) → ∀ σ : ℝ, 0 < σ →
        (Solves p R B σ ↔ 0 < magnitude n d B ∧ σ = magnitude n d B)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in 𝓝 0, ∀ σ : ℝ, 0 < σ →
        Solves p R B σ → |σ - magnitude n d 0| < ε) ∧
      (1 < p → moment n d 0 < 1 →
        ∃! β : ℝ, 0 < β ∧ moment n d β = 1 ∧
          Tendsto (fun B : ℝ => |B| / magnitude n d B) (𝓝[≠] 0) (𝓝 β)) ∧
      (1 < p → moment n d 0 = 1 →
        Tendsto (fun B : ℝ => magnitude n d B * Real.sqrt (Real.log (|B|⁻¹)))
          (𝓝[≠] 0) (𝓝 (d * Real.sqrt (n/2))))) ∧
    (∀ R B : ℝ, 0 < R →
      (∀ᶠ p : ℝ in atTop, 1 < R*p ∧
        ((∃! σ : ℝ, 0 < σ ∧ Solves p R B σ) ↔ B ≠ 0)) ∧
      (B ≠ 0 →
        Tendsto (fun p : ℝ => magnitude (p-1) (1/scale p R) B *
          Real.sqrt ((R*p-1) * Real.log p)) atTop (𝓝 |B|))) := by
  sorry

end

end OMA.S_mo_203822_c3

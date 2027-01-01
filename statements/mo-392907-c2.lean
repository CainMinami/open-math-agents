-- corrects: mo-392907
import Mathlib

/-!
https://mathoverflow.net/questions/392907
We work on the real line with complex-valued functions and Lebesgue measure.
The homogeneous Littlewood–Paley multipliers are successive differences
of smooth low-pass cutoffs. Convolution with their inverse transforms
also defines the projections on bounded functions outside L².
-/
namespace OMA.S_mo_392907_c2

open MeasureTheory
open scoped FourierTransform SchwartzMap ENNReal ContDiff
noncomputable section

def cutoff (k : ℤ) : ContDiffBump (0 : ℝ) :=
  ⟨2 ^ k / 2, 2 ^ k, by positivity, by
    have h : (0 : ℝ) < 2 ^ k := by positivity
    linarith⟩

def low (k : ℤ) : 𝓢(ℝ, ℂ) :=
  let hc : HasCompactSupport (fun x => ((cutoff k x : ℝ) : ℂ)) :=
    (cutoff k).hasCompactSupport.comp_left Complex.ofReal_zero
  hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (cutoff k).contDiff)

def band (k : ℤ) : 𝓢(ℝ, ℂ) := low (k + 1) - low k

def proj (k : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, (𝓕⁻ (band k)) y * f (x - y)

def Zygmund (f : ℝ → ℂ) : Prop :=
  MemLp f ⊤ volume ∧ ∃ C : ℝ, ∀ x h : ℝ,
    ‖f (x - h) + f (x + h) - 2 * f x‖ ≤ C * |h|

/-- Uniform boundedness over the indicated scales, including L² membership. -/
def weightedBound (s : Set ℤ) (f : ℝ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ k ∈ s, MemLp (proj k f) 2 volume ∧
    (2 : ℝ) ^ k * (eLpNorm (proj k f) 2 volume).toReal ≤ B

theorem main :
    (∀ f : ℝ → ℂ, Zygmund f → weightedBound (Set.Ici 0) f) ∧
    (∀ f : 𝓢(ℝ, ℂ), weightedBound Set.univ f → Zygmund f) := by sorry

end
end OMA.S_mo_392907_c2

-- corrects: mo-514757
import Mathlib

/-!
MathOverflow 514757, the risk of remaining stuck from the supplied start.
One iteration includes a fresh direction even when the chord is a singleton.
We give an exponential worst-case lower bound in total variation. This does
not address asymptotic convergence or a walk conditioned on successful moves.

A spherical direction is represented up to scale by independent standard
Gaussian magnitudes and independent fair signs. Replacing a zero magnitude
by one only changes the sampler on a null set. Linear interpolation between
the extremal line parameters samples the chord uniformly. Open endpoints
have zero probability.
-/

namespace OMA.S_mo_514757_c2
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

abbrev Point (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def cube (x : Point n) : Prop := ∀ i, x i ∈ Set.Icc (0 : ℝ) 1

def cmp (ε d : ℝ) : ℤ :=
  if d < -ε then -1 else if ε < d then 1 else 0

def cell (ε : ℝ) (x : Point n) : Set (Point n) :=
  {y | cube y ∧ ∀ i j, cmp ε (y i - y j) = cmp ε (x i - x j)}

def direction (s : Fin n → Bool) (g : Point n) : Point n :=
  fun i => let a := if g i = 0 then 1 else |g i|
           if s i then a else -a

def move (K : Set (Point n)) (z v : Point n) (u : ℝ) : Point n :=
  let I := {r : ℝ | z + r • v ∈ K}
  z + ((1 - u) * sInf I + u * sSup I) • v

def gaussians (n : ℕ) : Measure (Point n) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

def unitDraw : Measure ℝ := volume.restrict (Set.Icc 0 1)

open Classical in
def walk (K A : Set (Point n)) : ℕ → Point n → ℝ≥0∞
  | 0, z => if z ∈ A then 1 else 0
  | k + 1, z =>
    (∑ s : Fin n → Bool, ∫⁻ g, ∫⁻ u,
      walk K A k (move K z (direction s g) u) ∂unitDraw ∂gaussians n) / 2 ^ n

def uniformMass (K A : Set (Point n)) : ℝ≥0∞ := volume (K ∩ A) / volume K

/-- For every positive dimension there is a valid input and a measurable
event witnessing TV distance at least 1/2 throughout the first 2^n/4 steps. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ (ε : ℝ) (x : Point n), 0 < ε ∧ cube x ∧
      0 < volume (cell ε x) ∧ volume (cell ε x) < ∞ ∧
      ∃ A : Set (Point n), MeasurableSet A ∧
        ∀ t : ℕ, 4 * t ≤ 2 ^ n →
          uniformMass (cell ε x) A + 1 / 2 ≤ walk (cell ε x) A t x := by sorry

end
end OMA.S_mo_514757_c2

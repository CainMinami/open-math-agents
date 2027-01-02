-- corrects: mo-324016
import Mathlib

/-!
https://mathoverflow.net/questions/324016

Uniform surface probability is realized by the direction of a standard Gaussian.
The value at the null event of a zero vector is fixed to the first basis vector.
For every finite p ≥ 1 we sandwich geodesic GW between half the p-Wasserstein
distance of the two pairwise distance laws (SLB) and a Gaussian integral
using shared coordinates (equatorial coupling). Both bounds are exact on
the diagonal. See Arya et al., arXiv 2306.10586, for the coupling and hierarchy.
-/

namespace OMA.S_mo_324016_c2
open MeasureTheory ProbabilityTheory Metric
noncomputable section

abbrev Noise := ℕ → ℝ
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev S (d : ℕ) := sphere (0 : Space d) 1

def gaussian : Measure Noise :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

def firstCoords (d : ℕ) (z : Noise) : Space d :=
  WithLp.toLp 2 (fun i : Fin (d+1) => z i.val)

def direction (d : ℕ) (z : Noise) : S d :=
  let x := firstCoords d z
  ⟨if x = 0 then EuclideanSpace.single 0 (1 : ℝ) else ‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm]
    split
    · simp
    · rename_i h
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

def uniform (d : ℕ) : Measure (S d) := gaussian.map (direction d)

def angle {d : ℕ} (w : S d × S d) : ℝ :=
  Real.arccos (inner ℝ (w.1 : Space d) (w.2 : Space d))

def law (d : ℕ) : Measure ℝ := ((uniform d).prod (uniform d)).map angle

def Coupling {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (γ : Measure (X × Y)) : Prop :=
  IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν

def cost (p : ℝ) (t : ℝ × ℝ) := |t.1 - t.2| ^ p

def distances {m n : ℕ} (w : (S m × S n) × (S m × S n)) : ℝ × ℝ :=
  (angle (w.1.1, w.2.1), angle (w.1.2, w.2.2))

def gw (p : ℝ) (m n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ γ, Coupling (uniform m) (uniform n) γ ∧
    v = (∫ w, cost p (distances w) ∂γ.prod γ) ^ p⁻¹ / 2}

def slb (p : ℝ) (m n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ ρ, Coupling (law m) (law n) ρ ∧
    v = (∫ t, cost p t ∂ρ) ^ p⁻¹ / 2}

def sampleAngle (d : ℕ) (w : Noise × Noise) : ℝ :=
  angle (direction d w.1, direction d w.2)

def equatorial (p : ℝ) (m n : ℕ) : ℝ :=
  (∫ w, |sampleAngle m w - sampleAngle n w| ^ p ∂gaussian.prod gaussian) ^ p⁻¹ / 2

theorem main : ∀ (m n : ℕ) (p : ℝ), 1 ≤ p →
    slb p m n ≤ gw p m n ∧ gw p m n ≤ equatorial p m n ∧
    (m = n → slb p m n = 0 ∧ gw p m n = 0 ∧ equatorial p m n = 0) := by
  sorry

end
end OMA.S_mo_324016_c2

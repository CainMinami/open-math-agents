-- corrects: mo-250304
import Mathlib

/-!
MathOverflow 250304. Uniform orthonormal frames and conditional overlap.

Write P(U) = U Uᵀ in Euclidean coordinates. Enumerate a dense sequence of
coefficient arrays, for instance all rational d × d matrices. Starting at
zero, retain each strict improvement in profile. Take any subsequential
limit A of the retained sequence and select the top p mass by the quadratic
score ⟪A,P(U)⟫. Break ties using a fixed Borel ordering of the entries.
The comparison is against all Borel sets of mass p.

The law on the Stiefel manifold is specified by orthogonal invariance.
The two integrations use independent copies of this law.
https://mathoverflow.net/questions/250304
-/

open MeasureTheory Set Matrix Filter
open scoped InnerProductSpace Matrix Topology

namespace OMA.S_mo_250304_c2

noncomputable section

abbrev Entries (d k : ℕ) := Fin d → Fin k → ℝ

abbrev Frame (d k : ℕ) :=
  {u : Entries d k // (Matrix.of u)ᵀ * Matrix.of u = 1}

abbrev Coeff (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

variable {d k : ℕ}

def mat (u : Frame d k) : Matrix (Fin d) (Fin k) ℝ := Matrix.of u.val

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cols (u : Frame d k) (j : Fin k) : Vec d :=
  WithLp.toLp 2 fun i => u.val i j

def uniform (μ : Measure (Frame d k)) : Prop :=
  ∀ Q : Vec d ≃ₗᵢ[ℝ] Vec d, ∀ B : Set (Fin k → Vec d), MeasurableSet B →
    μ {u | (fun j => Q (cols u j)) ∈ B} = μ {u | cols u ∈ B}

def proj (u : Frame d k) : Coeff d :=
  WithLp.toLp 2 fun ij => (mat u * (mat u)ᵀ) ij.1 ij.2

def score (a : Coeff d) (u : Frame d k) : ℝ := ⟪a, proj u⟫_ℝ

def profile (μ : Measure (Frame d k)) (p : ℝ) (a : Coeff d) : ℝ :=
  ⨅ t : ℝ, 2 * (p * t + ∫ u, max (score a u - t) 0 ∂μ) - ‖a‖ ^ 2

def runningBest (μ : Measure (Frame d k)) (p : ℝ) (D : ℕ → Coeff d) : ℕ → Coeff d
  | 0 => 0
  | n + 1 =>
    let a := runningBest μ p D n
    if profile μ p a < profile μ p (D n) then D n else a

def limitOfSearch (μ : Measure (Frame d k)) (p : ℝ) (D : ℕ → Coeff d) (a : Coeff d) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (runningBest μ p D ∘ φ) atTop (𝓝 a)

def code (u : Frame d k) : ℝ := Real.arctan (embeddingReal (Entries d k) u.val)

def cap (a : Coeff d) (t c : ℝ) : Set (Frame d k) :=
  {u | t < score a u} ∪ ({u | score a u = t} ∩ {u | code u < c})

def conditionalOverlap (μ : Measure (Frame d k)) (s : Set (Frame d k)) : ℝ :=
  (∫ u in s, ∫ v in s, ∑ i : Fin k, ∑ j : Fin k, ((mat u)ᵀ * mat v) i j ^ 2 ∂μ ∂μ)
    / μ.real s ^ 2

theorem main : ∀ (d k : ℕ), 0 < k → k < d →
    ∀ (μ : Measure (Frame d k)), IsProbabilityMeasure μ →
    uniform μ → ∀ p : ℝ, 0 < p → p < 1 →
    (∀ D : ℕ → Coeff d, DenseRange D →
      (∃ a, limitOfSearch μ p D a) ∧
      ∀ a, limitOfSearch μ p D a → IsMaxOn (profile μ p) univ a) ∧
    (∃ a, IsMaxOn (profile μ p) univ a) ∧
    ∀ a, IsMaxOn (profile μ p) univ a →
      (∃ t c, μ.real (cap a t c) = p) ∧
      ∀ t c, μ.real (cap a t c) = p →
        MeasurableSet (cap (k := k) a t c) ∧
        ∀ s, MeasurableSet s → μ.real s = p →
          conditionalOverlap μ s ≤ conditionalOverlap μ (cap a t c) := by
  sorry

end

end OMA.S_mo_250304_c2

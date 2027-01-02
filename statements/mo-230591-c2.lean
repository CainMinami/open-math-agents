-- corrects: mo-230591
import Mathlib

/-!
MathOverflow 230591. Anchor curves at zero to remove the constant kernel.
Use locally absolutely continuous representatives in the finite-energy Hilbert
completion, requiring the parametrized curves themselves to be C^k. The
parameter map is C² in energy norm, with independent coordinate velocities.
Only its restriction to the open chart matters.
-/

namespace OMA.S_mo_230591_c2
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : ℕ}

def density (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x * deriv g x * Real.exp (-x)

def energy (f g : ℝ → ℝ) : ℝ := ∫ x, density f g x

structure EnergyModel (R : H →ₗ[ℝ] (ℝ → ℝ)) : Prop where
  anchor : ∀ v, R v 0 = 0
  regular : ∀ v a b, AbsolutelyContinuousOnInterval (R v) a b
  finite : ∀ v w, MeasureTheory.Integrable (density (R v) (R w))
  pairing : ∀ v w, energy (R v) (R w) = inner ℝ v w

abbrev Param (d : ℕ) := Fin d → ℝ

def frame (F : Param d → H) (p : Param d) (i : Fin d) : H :=
  fderiv ℝ F p (Pi.single i 1)

def second (F : Param d → H) (p : Param d) (i j : Fin d) : H :=
  fderiv ℝ (fderiv ℝ F) p (Pi.single i 1) (Pi.single j 1)

def metric (R : H →ₗ[ℝ] (ℝ → ℝ)) (F : Param d → H) (p : Param d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => energy (R (frame F p i)) (R (frame F p j))

/-- Torsion freeness and metric compatibility in the commuting coordinate frame.
The last index of Γ is the upper index. -/
def IsChristoffel (g : Param d → Matrix (Fin d) (Fin d) ℝ) (p : Param d)
    (Γ : Fin d → Fin d → Param d) : Prop :=
  (∀ i j, Γ i j = Γ j i) ∧
  ∀ i j l, fderiv ℝ (fun q => g q j l) p (Pi.single i 1) =
    (g p).mulVec (Γ i j) l + (g p).mulVec (Γ i l) j

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (R : H →ₗ[ℝ] (ℝ → ℝ)), EnergyModel R →
    ∀ (k : ℕ∞) (_ : 1 ≤ k) (d : ℕ) (U : Set (Param d)), IsOpen U → IsSimplyConnected U →
    ∀ (F : Param d → H), Topology.IsEmbedding (U.domRestrict F) →
      (∀ p ∈ U, ContDiff ℝ k (R (F p))) → ContDiffOn ℝ 2 F U →
      (∀ p ∈ U, LinearIndependent ℝ (frame F p)) →
    ∀ p ∈ U, (metric R F p).PosDef ∧
      ∀ Γ, IsChristoffel (metric R F) p Γ ↔
        ∀ i j, Γ i j = ((metric R F p)⁻¹).mulVec
          (fun l => energy (R (frame F p l)) (R (second F p i j))) := by
  sorry

end
end OMA.S_mo_230591_c2

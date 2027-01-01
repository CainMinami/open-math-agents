-- corrects: mo-238520
import Mathlib

/-!
MathOverflow 238520 asks for a physical model explaining the common cubic term.
We exhibit the classical field equations of the conformally coupled, massless
quartic scalar. The same Lagrangian density is used in both signatures.
The flat spacetime convention is □ = ∂₀² − ∑ₐ ∂ₐ². In the Riemannian theory
Δ is nonnegative and prescribing curvature κ sets the coupling to −κ/6.

The metric is a smooth inner product on the tangent bundle. Use orthonormal
normal charts at their centers. In particular, these charts need not be
normal for the rescaled metric. Curvature below uses the coordinate Riemann
tensor, independently of the field equation. The equivalence concerns the
classical Euler–Lagrange equations of the model, with no quantization claim.

https://mathoverflow.net/questions/238520
Lee and Parker, The Yamabe Problem, equation (1.2).
See also https://doi.org/10.1140/epjc/s10052-024-12685-x
-/

namespace OMA.S_mo_238520_c2

open Manifold
open scoped ContDiff

noncomputable section

abbrev Idx := Fin 4
abbrev Space := Idx → ℝ
abbrev Coeff := Space → Matrix Idx Idx ℝ

def d (i : Idx) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def grad (f : Space → ℝ) (x : Space) : Space := fun i => d i f x

def wave (f : Space → ℝ) (x : Space) : ℝ :=
  d 0 (d 0 f) x - d 1 (d 1 f) x - d 2 (d 2 f) x - d 3 (d 3 f) x

def minkowski : Coeff :=
  fun _ => Matrix.diagonal (fun i => if i = 0 then -1 else 1)

/-- A is the inverse metric multiplied by the volume density v. -/
def lagrangian (A : Matrix Idx Idx ℝ) (v R q u : ℝ) (p : Space) : ℝ :=
  (∑ i, ∑ j, A i j * p i * p j) / 2 + v * (R / 12 * u^2 + q / 4 * u^4)

/-- The Euler–Lagrange density, including differentiation of the metric weights. -/
def euler (A : Coeff) (v R : Space → ℝ) (q : ℝ) (f : Space → ℝ) (x : Space) : ℝ :=
  deriv (fun u => lagrangian (A x) (v x) (R x) q u (grad f x)) (f x) -
    ∑ i, d i (fun y => deriv (fun t =>
      lagrangian (A y) (v y) (R y) q (f y)
        (fun j => grad f y j + t * (if j = i then 1 else 0))) 0) x

def volume (g : Coeff) (x : Space) : ℝ := Real.sqrt (g x).det

def weight (g : Coeff) : Coeff := fun x => volume g x • (g x)⁻¹

def rescale (g : Coeff) (f : Space → ℝ) : Coeff := fun y => (f y)^2 • g y

def christoffel (g : Coeff) (x : Space) (i j m : Idx) : ℝ :=
  (d i (fun y => g y j m) x + d j (fun y => g y i m) x -
    d m (fun y => g y i j) x) / 2

/-- All indices lowered, with positive sectional curvature on a round sphere. -/
def riemann (g : Coeff) (x : Space) (i j k l : Idx) : ℝ :=
  (d i (d l (fun y => g y j k)) x + d j (d k (fun y => g y i l)) x -
   d i (d k (fun y => g y j l)) x - d j (d l (fun y => g y i k)) x) / 2 +
  ∑ m, ∑ n, (g x)⁻¹ m n *
    (christoffel g x i l m * christoffel g x j k n -
     christoffel g x i k m * christoffel g x j l n)

def scalar (g : Coeff) (x : Space) : ℝ :=
  ∑ i, ∑ k, (g x)⁻¹ i k * ∑ j, ∑ l, (g x)⁻¹ j l * riemann g x i j k l

def NormalAt (g : Coeff) (x : Space) : Prop :=
  g x = 1 ∧ ∀ i j, ContDiffAt ℝ 2 (fun y => g y i j) x ∧
    HasFDerivAt (fun y => g y i j) (0 : Space →L[ℝ] ℝ) x

section Charts

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M]
  [IsManifold 𝓘(ℝ, Space) ∞ M]

abbrev Metric4 (M : Type) [TopologicalSpace M] [ChartedSpace Space M]
    [IsManifold 𝓘(ℝ, Space) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Space) ∞ Space
    (fun p : M => TangentSpace 𝓘(ℝ, Space) p)

def center (p : M) : Space := chartAt Space p p

def field (φ : M → ℝ) (p : M) : Space → ℝ := fun x => φ ((chartAt Space p).symm x)

def metric (g : Metric4 M) (p : M) : Coeff := fun x =>
  Matrix.of fun i j =>
    g.inner ((chartAt Space p).symm x)
      (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (chartAt Space p).symm x (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) (chartAt Space p).symm x (Pi.single j 1))

/-- Positive-spectrum Laplacian in normal coordinates at p. -/
def lap (φ : M → ℝ) (p : M) : ℝ :=
  -(∑ i, d i (d i (field φ p)) (center p))

def curvature (g : Metric4 M) (p : M) : ℝ := scalar (metric g p) (center p)

def conformalCurvature (g : Metric4 M) (φ : M → ℝ) (p : M) : ℝ :=
  scalar (rescale (metric g p) (field φ p)) (center p)

def euclideanEL (g : Metric4 M) (q : ℝ) (φ : M → ℝ) (p : M) : ℝ :=
  euler (weight (metric g p)) (volume (metric g p)) (scalar (metric g p))
    q (field φ p) (center p)

end Charts

theorem main :
    (∀ (q : ℝ) (f : Space → ℝ) (x : Space), ContDiffAt ℝ 2 f x →
      euler minkowski (fun _ => 1) (fun _ => 0) q f x = wave f x + q * (f x)^3) ∧
    (∀ (M : Type) [TopologicalSpace M] [ChartedSpace Space M]
      [IsManifold 𝓘(ℝ, Space) ∞ M] (g : Metric4 M) (φ : M → ℝ) (κ : ℝ),
      (∀ p, NormalAt (metric g p) (center p)) →
      (∀ p, ContDiffAt ℝ 2 (field φ p) (center p)) → (∀ p, 0 < φ p) →
      ((∀ p, euclideanEL g (-κ / 6) φ p = 0) ↔
        ∀ p, 6 * lap φ p + curvature g p * φ p = κ * (φ p)^3) ∧
      ((∀ p, 6 * lap φ p + curvature g p * φ p = κ * (φ p)^3) ↔
        ∀ p, conformalCurvature g φ p = κ)) := by sorry

end
end OMA.S_mo_238520_c2

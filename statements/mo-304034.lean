import Mathlib

/-!
# Kähler manifold with a global potential

Source: https://mathoverflow.net/questions/304034
Credit: @SirMacke

We use reduced L² Dolbeault cohomology, the harmonic-form convention in
the sublinear vanishing theorem cited in the question. On a complete
Kähler manifold its representatives are exactly the smooth square
integrable forms of type (p,q) killed by d and its formal adjoint.
Here coclosedness is tested against exterior derivatives of compactly
supported smooth forms. The metric, volume and completeness below all
refer to the form i∂∂̄f itself, as clarified in the author's comment.
-/

namespace OMA.S_mo_304034

open MeasureTheory Filter
open scoped ContDiff Manifold Topology

abbrev V (n : ℕ) := Fin n → ℂ
abbrev Axis (n : ℕ) := Fin n × Bool
abbrev Alt (n k : ℕ) := ContinuousAlternatingMap ℝ (V n) ℂ (Fin k)
abbrev Form (X : Type) (n k : ℕ) := X → Alt n k

variable {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (V n) X]

noncomputable def axis (i : Axis n) : V n :=
  Pi.single i.1 (if i.2 then Complex.I else 1)

/-- The real metric ω(v,Jw) from the complex Hessian of the potential. -/
noncomputable def metricAt (f : X → ℝ) (a : X) (z v w : V n) : ℝ :=
  let H := iteratedFDeriv ℝ 2 (f ∘ (chartAt (V n) a).symm) z
  (H ![v, w] + H ![Complex.I • v, Complex.I • w]) / 2

noncomputable def gram (f : X → ℝ) (a : X) (z : V n) :
    Matrix (Axis n) (Axis n) ℝ :=
  Matrix.of fun i j => metricAt f a z (axis i) (axis j)

def Potential (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (V n) X]
    (f : X → ℝ) : Prop :=
  ∀ a : X, let e := chartAt (V n) a
           ContDiffOn ℝ ∞ (f ∘ e.symm) e.target ∧
           ∀ z ∈ e.target, (gram f a z).PosDef

/-- The Riemannian volume in every coordinate patch. -/
def IsVolume (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (V n) X]
    [MeasurableSpace X] (f : X → ℝ) (μ : Measure X) : Prop :=
  ∀ a : X, let e := chartAt (V n) a
           ∀ s : Set (V n), MeasurableSet s → s ⊆ e.target →
             μ (e.symm '' s) =
               ∫⁻ z in s, ENNReal.ofReal (Real.sqrt (gram f a z).det)

noncomputable def speed (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (V n) X]
    (f : X → ℝ) (γ : ℝ → X) (t : ℝ) : ℝ :=
  let e := chartAt (V n) (γ t)
  let v := deriv (e ∘ γ) t
  Real.sqrt (metricAt f (γ t) (e (γ t)) v v)

/-- Completeness by the finite-length curve criterion. A smooth ray
of finite length must converge in the manifold. -/
def CompleteMetric (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (V n) X]
    (f : X → ℝ) : Prop :=
  ∀ γ : ℝ → X, Continuous γ →
    (∀ t : ℝ, ContDiffAt ℝ ∞ ((chartAt (V n) (γ t)) ∘ γ) t) →
    IntegrableOn (speed n f γ) (Set.Ici 0) →
    ∃ x : X, Tendsto γ atTop (𝓝 x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/92899a75162ce1db450d1b43fbf884174655018d/statements/mo-207546.lean (via LTS Wiki)
-- Adapted coordinate representation and bidegree test.
/-- Values stored in the preferred chart at each point, transported
to a single chart for differentiation. -/
noncomputable def localForm (u : Form X n k) (a : X) (z : V n) : Alt n k :=
  let e := chartAt (V n) a
  let x := e.symm z
  (u x).compContinuousLinearMap
    ((fderiv ℂ ((chartAt (V n) x) ∘ e.symm) z).restrictScalars ℝ)

def SmoothForm (u : Form X n k) : Prop :=
  ∀ a : X, ContDiffOn ℝ ∞ (localForm u a) (chartAt (V n) a).target

def Bidegree (p q : ℕ) (u : Form X n (p + q)) : Prop :=
  ∀ (x : X) (v : Fin (p + q) → V n),
    (∑ i, u x (Function.update v i (Complex.I • v i))) =
      ((p : ℂ) - q) * Complex.I * u x v

noncomputable def exterior (u : Form X n k) : Form X n (k + 1) :=
  fun x => extDeriv (localForm u x) (chartAt (V n) x x)

/-- Hermitian contraction with the real inverse metric in all slots.
The ordered sum gives k! times the usual pairing in degree k. -/
noncomputable def pairing (f : X → ℝ) (u v : Form X n k) (x : X) : ℂ :=
  let G := (gram f x (chartAt (V n) x x))⁻¹
  ∑ i : Fin k → Axis n, ∑ j : Fin k → Axis n,
    (∏ r, (G (i r) (j r) : ℂ)) * star (u x (axis ∘ i)) * v x (axis ∘ j)

variable [MeasurableSpace X]

def SquareIntegrable (f : X → ℝ) (μ : Measure X) (u : Form X n k) : Prop :=
  Integrable (pairing f u u) μ

def Coclosed (f : X → ℝ) (μ : Measure X) : ∀ {r : ℕ}, Form X n r → Prop
  | 0, _ => True
  | r + 1, u => ∀ v : Form X n r, SmoothForm v → HasCompactSupport v →
      (∫ x, pairing f u (exterior v) x ∂μ) = 0

def Harmonic (f : X → ℝ) (μ : Measure X) (u : Form X n k) : Prop :=
  SmoothForm u ∧ SquareIntegrable f μ u ∧ exterior u = 0 ∧ Coclosed f μ u

theorem main :
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [ChartedSpace (V n) X] [IsManifold 𝓘(ℂ, V n) ω X]
      [MeasurableSpace X] [BorelSpace X] (f : X → ℝ) (μ : Measure X),
      Potential n f → IsVolume n f μ → CompleteMetric n f →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∀ p q : ℕ, p ≤ n → q ≤ n → p + q ≠ n →
      ∀ u : Form X n (p + q), Bidegree p q u → Harmonic f μ u → u = 0 := by
  sorry

end OMA.S_mo_304034

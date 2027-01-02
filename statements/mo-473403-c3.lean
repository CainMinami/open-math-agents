-- corrects: mo-473403-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/473403

The sign-reversal construction of mo-473403-c2 gives the hyperbolic Rademacher
case on a finite cube. What was missing from mo-473403-c2 was the spherical
characteristic-function geometry, the derivation of the normal/Euclidean case
from the same general kernel and flat covariance pairing (plus its scaling
limit from curved steps), and a law-level rigidity theorem showing which
distributions produce these geometries.

The common framework uses two pairings on a symmetric probability space: the
sign-reversal pairing with exp gives the hyperbolic MGF kernel, while the
positive expectation pairing with cos + sin gives the spherical cosine kernel;
without symmetry, the Hermitian pairing gives the characteristic-function
kernel. On the cube, both models share a single predictable sign frame, normal
unit-speed geodesic steps, pairwise tail pairings, and radial limits. For
independent standard Gaussian variables, the same kernels evaluate directly as
exp of plus or minus half the squared covariance distance, which is also the
scaling limit of subdivided Rademacher steps and whose infinitesimal tangent
pairing is covariance. Law-level rigidity shows that the 2D geodesic-step
identity or the cosine/cosh transform identity characterizes constant magnitude
|X| = c almost surely, while the exact MGF or characteristic-function kernels
single out the symmetric two-point law (Rademacher at c = 1) and the centered
Gaussian law. Finally, square-summable weighted sums converge in L2 and almost
surely, with exact MGF, characteristic function, and variance formulas.
-/

namespace OMA.S_mo_473403_c3

open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology NNReal ProbabilityTheory

noncomputable section

inductive Model
  | hyperbolic
  | spherical

def Model.c : Model → ℝ → ℝ
  | .hyperbolic => cosh
  | .spherical => cos

def Model.s : Model → ℝ → ℝ
  | .hyperbolic => sinh
  | .spherical => sin

def Model.sign : Model → ℝ
  | .hyperbolic => -1
  | .spherical => 1

def feature : Model → ℝ → ℝ
  | .hyperbolic => exp
  | .spherical => fun x => cos x + sin x

def velocity : Model → ℝ → ℝ
  | .hyperbolic => exp
  | .spherical => fun x => cos x - sin x

def Model.reflect {Ω : Type} : Model → (Ω → Ω) → Ω → Ω
  | .hyperbolic, r => r
  | .spherical, _ => id

def kernel {Ω : Type} [MeasurableSpace Ω] (m : Model) (μ : Measure Ω)
    (r : Ω → Ω) (U V : Ω → ℝ) : ℝ :=
  ∫ x, feature m (U x) * feature m (V (m.reflect r x)) ∂μ

abbrev Cube (N : ℕ) := Fin N → Bool

def signAt {N : ℕ} (i : ℕ) (s : Cube N) : ℝ :=
  if h : i < N then (if s ⟨i, h⟩ then 1 else -1) else 0

def revSigns {N : ℕ} (s : Cube N) : Cube N := fun i => !(s i)

def mean {N : ℕ} (f : Cube N → ℝ) : ℝ := (∑ s, f s) / (2 : ℝ)^N

def pairing {N : ℕ} (m : Model) (f g : Cube N → ℝ) : ℝ :=
  mean fun s => f s * g (m.reflect revSigns s)

def signedSum (a : ℕ → ℝ) (n : ℕ) {N : ℕ} (s : Cube N) : ℝ :=
  ∑ i ∈ range n, a i * signAt i s

def point (m : Model) (a : ℕ → ℝ) (n : ℕ) {N : ℕ} (s : Cube N) : ℝ :=
  feature m (signedSum a n s)

def axis (m : Model) (a : ℕ → ℝ) (i : ℕ) {N : ℕ} (s : Cube N) : ℝ :=
  velocity m (signedSum a i s) * signAt i s

def frame (m : Model) (a : ℕ → ℝ) {N : ℕ} (t : ℝ) (x : Fin N → ℝ) (s : Cube N) : ℝ :=
  t + ∑ i : Fin N, x i * axis m a i s

def arc (m : Model) (a : ℕ → ℝ) (i : ℕ) (u : ℝ) {N : ℕ} (s : Cube N) : ℝ :=
  feature m (signedSum a i s + u * signAt i s)

def moment (m : Model) (a : ℕ → ℝ) (n : ℕ) : ℝ := mean (N := n) (point m a n)

def symBernoulli (c : ℝ) : Measure ℝ :=
  bernoulliMeasure c (-c) ⟨1/2, by constructor <;> norm_num⟩

def fairSign : Measure ℝ := symBernoulli 1

def complexMoment (a : ℕ → ℝ) (n : ℕ) : ℂ :=
  (∑ s : Cube n, Complex.exp ((signedSum a n s : ℂ) * Complex.I)) / (2 : ℂ)^n

def weighted {Ω : Type} {ι : Type} (X : ι → Ω → ℝ) (s : Finset ι)
    (a : ι → ℝ) : Ω → ℝ := fun ω => ∑ i ∈ s, a i * X i ω

theorem main :
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (r : Ω → Ω) (U V : Ω → ℝ),
      MeasurePreserving r μ μ → Measurable U → Measurable V →
      (∀ x, U (r x) = -U x) → (∀ x, V (r x) = -V x) →
      kernel .hyperbolic μ r U V = mgf (U - V) μ 1 ∧
      kernel .spherical μ r U V = ∫ x, cos (U x - V x) ∂μ) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (U V : Ω → ℝ), Measurable U → Measurable V →
      (∫ x, Complex.exp ((U x : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((V x : ℂ) * Complex.I)) ∂μ) =
        charFun (μ.map (U - V)) 1) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), Measurable X → ∀ c ≥ (0 : ℝ),
      (∀ m : Model,
        (∀ t : ℝ, ∀ᵐ ω ∂μ, feature m (t * X ω) = m.c (t * c) + (X ω / c) * m.s (t * c)) ↔
          (∀ᵐ ω ∂μ, |X ω| = c)) ∧
      (((∀ t : ℝ, Integrable (fun ω => cosh (t * X ω)) μ) ∧
          (∀ t : ℝ, (∫ ω, cosh (t * X ω) ∂μ) = cosh (t * c))) ↔
        (∀ᵐ ω ∂μ, |X ω| = c)) ∧
      ((∀ t : ℝ, (∫ ω, cos (t * X ω) ∂μ) = cos (t * c)) ↔
        (∀ᵐ ω ∂μ, |X ω| = c)) ∧
      ((∀ t : ℝ, mgf X μ t = cosh (t * c)) ↔ μ.map X = symBernoulli c) ∧
      ((∀ t : ℝ, charFun (μ.map X) t = Complex.ofReal (cos (t * c))) ↔
        μ.map X = symBernoulli c) ∧
      ((∀ t : ℝ, mgf X μ t = exp ((t * c)^2 / 2)) ↔
        μ.map X = gaussianReal 0 ⟨c^2, sq_nonneg c⟩) ∧
      ((∀ t : ℝ, charFun (μ.map X) t = Complex.ofReal (exp (-(t * c)^2 / 2))) ↔
        μ.map X = gaussianReal 0 ⟨c^2, sq_nonneg c⟩)) ∧
    (∀ (m : Model) (a : ℕ → ℝ),
      (∀ N : ℕ,
        (∀ t u : ℝ, ∀ x y : Fin N → ℝ,
          pairing m (frame m a t x) (frame m a u y) =
            t * u + m.sign * ∑ i, x i * y i) ∧
        (∀ n ≤ N, (∃ (t : ℝ) (x : Fin N → ℝ), (∀ j : Fin N, n ≤ j.val → x j = 0) ∧
          point m a n = frame m a t x) ∧
          pairing (N := N) m (point m a n) (point m a n) = 1 ∧
          pairing (N := N) m (point m a n) (fun _ => 1) =
            moment m a n ∧ moment m a n = ∏ i ∈ range n, m.c (a i)) ∧
        (∀ i < N,
          (∀ f : Cube N → ℝ, (∀ s t, (∀ j : Fin N, j.val < i → s j = t j) → f s = f t) →
            pairing m f (axis m a i) = 0) ∧
          (∀ u v : ℝ, pairing (N := N) m (arc m a i u) (arc m a i v) = m.c (u - v)) ∧
          (∀ u : ℝ, ∀ s : Cube N, arc m a i u s =
            m.c u * point m a i s + m.s u * axis m a i s) ∧
          (∀ s : Cube N, point m a (i + 1) s = arc m a i (a i) s))) ∧
      (Summable (fun i => (a i)^2) →
        ∃ r : ℝ, 0 ≤ r ∧ (m = .spherical → r ≤ π) ∧
          Tendsto (moment m a) atTop (𝓝 (m.c r)))) ∧
    (∀ (m : Model) (a : ℕ → ℝ),
      (∀ (N n j : ℕ), n ≤ j → j ≤ N →
        pairing (N := N) m (point m a n) (point m a j) = ∏ i ∈ Ico n j, m.c (a i)) ∧
      (Summable (fun i => (a i)^2) → ∀ ε > (0 : ℝ), ∃ K : ℕ,
        ∀ (N n j : ℕ), K ≤ n → n ≤ j → j ≤ N →
          |pairing (N := N) m (point m a n) (point m a j) - 1| < ε)) ∧
    (∀ (a : ℕ → ℝ) (n : ℕ),
      complexMoment a n = (moment .spherical a n : ℂ) ∧ 1 ≤ moment .hyperbolic a n) ∧
    (∀ {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ι → Ω → ℝ) (s : Finset ι) (a b : ι → ℝ),
      iIndepFun X μ → (∀ i, MemLp (X i) 2 μ) →
      ∀ m : Model,
      cov[fun x => deriv (fun t => feature m (t * weighted X s a x)) 0,
          fun x => deriv (fun t => feature m (t * weighted X s b x)) 0; μ] =
        ∑ i ∈ s, a i * b i * Var[X i; μ]) ∧
    (∀ {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ι → Ω → ℝ) (s : Finset ι) (a b : ι → ℝ),
      iIndepFun X μ → (∀ i, Measurable (X i)) →
      (∀ i, μ.map (X i) = gaussianReal 0 1) →
      cov[weighted X s a, weighted X s b; μ] = ∑ i ∈ s, a i * b i ∧
      Var[weighted X s a - weighted X s b; μ] = ∑ i ∈ s, (a i - b i)^2 ∧
      mgf (weighted X s a - weighted X s b) μ 1 =
        exp (Var[weighted X s a - weighted X s b; μ] / 2) ∧
      (∫ ω, cos (weighted X s a ω - weighted X s b ω) ∂μ) =
        exp (-Var[weighted X s a - weighted X s b; μ] / 2) ∧
      (∫ ω, Complex.exp ((weighted X s a ω : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((weighted X s b ω : ℂ) * Complex.I)) ∂μ) =
        Complex.ofReal (exp (-Var[weighted X s a - weighted X s b; μ] / 2)) ∧
      (∀ r : Ω → Ω, MeasurePreserving r μ μ →
        (∀ i ∈ s, ∀ ω, X i (r ω) = -X i ω) →
        kernel .hyperbolic μ r (weighted X s a) (weighted X s b) =
          exp (Var[weighted X s a - weighted X s b; μ] / 2) ∧
        kernel .spherical μ r (weighted X s a) (weighted X s b) =
          exp (-Var[weighted X s a - weighted X s b; μ] / 2))) ∧
    (∀ (m : Model) {ι : Type} (s : Finset ι) (a b : ι → ℝ),
      Tendsto (fun k : ℕ => ∏ i ∈ s, moment m (fun _ => (a i - b i) / Real.sqrt k) k)
        atTop (𝓝 (exp (-m.sign * (∑ i ∈ s, (a i - b i)^2) / 2)))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ) (a : ℕ → ℝ),
      Summable (fun i => (a i)^2) → iIndepFun X μ → (∀ i, Measurable (X i)) →
      ((∀ i, μ.map (X i) = fairSign) ∨ (∀ i, μ.map (X i) = gaussianReal 0 1)) →
      ∃ S : Ω → ℝ, MemLp S 2 μ ∧
        Tendsto (fun n => eLpNorm (weighted X (range n) a - S) 2 μ) atTop (𝓝 0) ∧
        (∀ᵐ x ∂μ, Tendsto (fun n => weighted X (range n) a x) atTop (𝓝 (S x))) ∧
        Var[S; μ] = ∑' i, (a i)^2 ∧
        (∀ t, Integrable (fun x => exp (t * S x)) μ) ∧
        ((∀ i, μ.map (X i) = fairSign) → ∀ t,
          mgf S μ t = ∏' i, cosh (t * a i) ∧
          charFun (μ.map S) t = Complex.ofReal (∏' i, cos (t * a i))) ∧
        ((∀ i, μ.map (X i) = gaussianReal 0 1) → ∀ t,
          mgf S μ t = exp (t^2 * Var[S; μ] / 2) ∧
          charFun (μ.map S) t = Complex.ofReal (exp (-(t^2 * Var[S; μ]) / 2)))) := by
  sorry

end
end OMA.S_mo_473403_c3

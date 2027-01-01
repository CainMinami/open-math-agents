-- corrects: mo-146193
import Mathlib

/-!
# Distribution of the sum of singular values of a real Gaussian matrix

For a matrix Q the inequality 2 |aᵀ Q b| ≤ ‖a‖² + ‖b‖² for all a,b
is equivalent to contractivity (take a = Q b for necessity of the norm bound).
The entry bound is redundant. By nuclear/operator norm duality the maximum
absolute Frobenius pairing with such Q is the sum of singular values.
Indeed each singular vector pair contributes at most its singular value,
and the orthogonal polar factor attains the sum.

The CDF is an angular mixture of one-dimensional radial integrals.
At zero mean the radial kernel is proportional to the chi density with n²
degrees of freedom, with the upper endpoint divided by the nuclear norm
of a Frobenius-unit direction. The angular measure is surface area.
-/

namespace OMA.S_mo_146193_c2
open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

def contractions (n : ℕ) : Set (Fin n × Fin n → ℝ) :=
  {q | (∀ i, |q i| ≤ 1) ∧ ∀ a b : Fin n → ℝ,
    2 * |∑ i, q i * (a i.1 * b i.2)| ≤ (∑ j, a j ^ 2) + ∑ j, b j ^ 2}

def singularSum {n : ℕ} (x : E n) : ℝ :=
  ⨆ q : contractions n, |∑ i, q.val i * x i|

def center (n : ℕ) (μ : ℝ) : E n := WithLp.toLp 2 (fun _ => μ)

def normalizer (n : ℕ) (v : ℝ≥0) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ ^ (n * n)

/-- Joint Lebesgue density of n² independent N(μ,v) entries. -/
def density {n : ℕ} (μ : ℝ) (v : ℝ≥0) (x : E n) : ℝ≥0∞ :=
  ENNReal.ofReal (normalizer n v * Real.exp (- (‖x - center n μ‖ ^ 2) / (2 * v)))

def law (n : ℕ) (μ : ℝ) (v : ℝ≥0) : Measure (E n) :=
  if v = 0 then Measure.dirac (center n μ) else volume.withDensity (density μ v)

def radial (d : ℕ) (v : ℝ≥0) (p c z : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioc 0 z, ENNReal.ofReal (r ^ (d - 1)) *
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ d *
      Real.exp (- (r ^ 2 - 2 * (r * p) + c) / (2 * v)))

def cdf (n : ℕ) (μ : ℝ) (v : ℝ≥0) (t : ℝ) : ℝ≥0∞ :=
  if v = 0 then (if (n : ℝ) * |μ| ≤ t then 1 else 0)
  else ∫⁻ u : sphere (0 : E n) 1,
    radial (n * n) v (inner ℝ u.val (center n μ)) (‖center n μ‖ ^ 2)
      (t / singularSum u.val) ∂(volume : Measure (E n)).toSphere

theorem main :
    ∀ (n : ℕ) [NeZero n] (μ : ℝ) (v : ℝ≥0) (t : ℝ),
      ((law n μ v).map singularSum) (Iic t) = cdf n μ v t := by sorry

end
end OMA.S_mo_146193_c2

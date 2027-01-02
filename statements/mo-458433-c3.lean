-- corrects: mo-458433-c2
import Mathlib

/-!
https://mathoverflow.net/questions/458433

Independent exponential jobs alternate between A and B, starting with A, and a job counts
if its completion time is at most the deterministic deadline. The finite matrix formula
gives the total count mass. The marginal masses follow by grouping the only possible
total counts. The matrix formula includes equal rates. The count moments use the scalar
formulas from mo-458433-c2.

The continuous-time laws missing from mo-458433-c2 are specified by finite products of
exponential measures. For the first n jobs to be complete, their durations must sum to
at most the deadline. Requiring the next job to be incomplete adds an exponential
survival weight at the remaining time. The formulas give each completed duration's
conditional density, either given completion of the first n jobs or given the exact counts.
They also give the full duration of the first incomplete job given the exact counts.
Jobs strictly after that one have their independent exponential laws. The formulas use
only conditioning events of positive probability. A fixed deadline alone does not
change the laws of the latent durations. Durations are indexed from zero in the model.
-/

namespace OMA.S_mo_458433_c3

open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Operator

noncomputable def kernel (r : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..t, r * exp (-(r * x)) * f (t - x)

noncomputable def mass : (n : ℕ) → (Fin n → ℝ) → ℝ → ℝ → ℝ
  | 0, _, s, t => exp (-(s * t))
  | n + 1, r, s, t => kernel (r 0) (mass n (r ∘ Fin.succ) s) t

noncomputable def matrixMass {n : ℕ} (r : Fin n → ℝ) (s t : ℝ) : ℝ :=
  let rate (i : Fin (n + 1)) := if h : i.val < n then r ⟨i.val, h⟩ else s
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun i j => if i = j then -rate i else if i.val + 1 = j.val then rate i else 0
  NormedSpace.exp (t • Q) 0 (Fin.last n)

def rate (a b : ℝ) (i : ℕ) : ℝ := if i % 2 = 0 then a else b

noncomputable def countMass (a b t : ℝ) (k : ℕ) : ℝ :=
  mass k (fun i => rate a b i.val) (rate a b k) t

def countA (k : ℕ) : ℕ := (k + 1) / 2
def countB (k : ℕ) : ℕ := k / 2

noncomputable def pmfA (a b t : ℝ) (n : ℕ) : ℝ :=
  countMass a b t (2 * n) + if n = 0 then 0 else countMass a b t (2 * n - 1)

noncomputable def pmfB (a b t : ℝ) (n : ℕ) : ℝ :=
  countMass a b t (2 * n) + countMass a b t (2 * n + 1)

noncomputable def meanA (a b t : ℝ) : ℝ :=
  a * b * t / (a + b) + a^2 * (1 - exp (-((a + b) * t))) / (a + b)^2

noncomputable def meanB (a b t : ℝ) : ℝ :=
  a * b * t / (a + b) - a * b * (1 - exp (-((a + b) * t))) / (a + b)^2

noncomputable def varA (a b t : ℝ) : ℝ :=
  let e := exp (-((a + b) * t))
  (a * b * (a + b) * (a^2 + b^2) * t + 4 * a^3 * b * (a + b) * t * e - a^4 * e^2
    + a^2 * (a - b) * (a + 3 * b) * e + a^2 * b * (3 * b - 2 * a)) / (a + b)^4

noncomputable def varB (a b t : ℝ) : ℝ :=
  let e := exp (-((a + b) * t))
  (a * b * (a + b) * (a^2 + b^2) * t - 4 * a^2 * b^2 * (a + b) * t * e - a^2 * b^2 * e^2
    + a * b * (a - b)^2 * e - a * b * (a^2 - 3 * a * b + b^2)) / (a + b)^4

noncomputable def firstJobs {n : ℕ} (r : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => expMeasure (r i)

noncomputable def completed {n : ℕ} (r : Fin n → ℝ) (s t : ℝ) : Measure (Fin n → ℝ) :=
  (firstJobs r).withDensity fun x =>
    let u := ∑ i, x i
    if u ≤ t then ENNReal.ofReal (exp (-(s * (t - u)))) else 0

noncomputable def censored {n : ℕ} (r : Fin n → ℝ) (s t : ℝ) :
    Measure ((Fin n → ℝ) × ℝ) :=
  ((firstJobs r).prod (expMeasure s)).restrict
    {z | (∑ i, z.1 i) ≤ t ∧ t < (∑ i, z.1 i) + z.2}

noncomputable def cdfMass {n : ℕ} (r : Fin n → ℝ) (t : ℝ) : ℝ≥0∞ :=
  if 0 ≤ t then ENNReal.ofReal (matrixMass r 0 t) else 0

theorem main :
    (∀ (n : ℕ) (r : Fin n → ℝ) (s t : ℝ),
      mass n r s t = matrixMass r s t) ∧
    (∀ (a b t : ℝ) (n : ℕ),
      (∑' k, if countA k = n then countMass a b t k else 0) = pmfA a b t n ∧
      (∑' k, if countB k = n then countMass a b t k else 0) = pmfB a b t n) ∧
    (∀ a b t : ℝ, 0 < a → 0 < b → 0 ≤ t →
      (∀ k, 0 ≤ countMass a b t k) ∧
      HasSum (countMass a b t) 1 ∧
      HasSum (fun k => (countA k : ℝ) * countMass a b t k) (meanA a b t) ∧
      HasSum (fun k => (countB k : ℝ) * countMass a b t k) (meanB a b t) ∧
      HasSum (fun k => ((countA k : ℝ) - meanA a b t)^2 * countMass a b t k)
        (varA a b t) ∧
      HasSum (fun k => ((countB k : ℝ) - meanB a b t)^2 * countMass a b t k)
        (varB a b t)) ∧
    (∀ (n : ℕ) (r : Fin n → ℝ) (s t : ℝ), (∀ i, 0 < r i) → 0 < s →
      Measure.map Prod.fst (censored r s t) = completed r s t) ∧
    (∀ (n : ℕ) (r : Fin n → ℝ) (s t : ℝ), (∀ i, 0 < r i) → 0 ≤ s →
      completed r s t univ =
        if 0 ≤ t then ENNReal.ofReal (matrixMass r s t) else 0) ∧
    (∀ (n : ℕ) (r : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (s t : ℝ),
      (∀ i, 0 < r i) → 0 ≤ s → completed r s t univ ≠ 0 →
      ∀ U : Set ℝ, MeasurableSet U →
      completed r s t {x | x j ∈ U} / completed r s t univ =
        (∫⁻ x in U, exponentialPDF (r j) x *
          (if 0 ≤ t - x then ENNReal.ofReal (matrixMass (r ∘ j.succAbove) s (t - x))
           else 0)) / ENNReal.ofReal (matrixMass r s t)) ∧
    (∀ (n : ℕ) (r : Fin n → ℝ) (s t : ℝ), (∀ i, 0 < r i) → 0 < s →
      censored r s t univ ≠ 0 →
      ∀ U : Set ℝ, MeasurableSet U →
      censored r s t {z | z.2 ∈ U} / censored r s t univ =
        (∫⁻ x in U, exponentialPDF s x * (cdfMass r t - cdfMass r (t - x))) /
          ENNReal.ofReal (matrixMass r s t)) ∧
    (∀ (n : ℕ) (r : Fin n → ℝ) (s t q : ℝ), (∀ i, 0 < r i) → 0 < s → 0 < q →
      censored r s t univ ≠ 0 →
      ∀ U : Set ℝ,
      ((censored r s t).prod (expMeasure q)) (univ ×ˢ U) / censored r s t univ =
        expMeasure q U) := by
  sorry

end OMA.S_mo_458433_c3

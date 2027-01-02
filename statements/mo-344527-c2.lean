-- corrects: mo-344527
import Mathlib

/-!
Berry–Esseen bound for operator norm of matrix averages, https://mathoverflow.net/questions/344527
Credit: @Harry-Jing

The question asks: if A_1, ..., A_n are independent random matrices with mean the identity matrix I, is there
a Berry-Esseen bound for the properly normalized operator norm of (average of the A_i) - I?

This edition states the question itself with the answer yes. For every dimension d there is a constant C, depending
on d only, such that for every n and all independent (not necessarily identically distributed) real d x d random
matrices A_1, ..., A_n with mean I, finite third moments and nondegenerate average covariance V, the distribution
function of √n ‖Ā - I‖_op is within (C / √n) * (average of E ‖V^(-1/2) (A_i - I)‖³) of the distribution function of
‖G‖_op, uniformly in the threshold t, where G is the centred Gaussian random matrix whose entries have covariance V.
This is the classical n^(-1/2) rate with the usual Lyapunov ratio, and nothing in the bound is left unestimated.

Whose result: the thread (answer by TOM, https://mathoverflow.net/a/344601) points to V. Bentkus, On the dependence of the
Berry-Esseen bound on dimension, J. Statist. Plann. Inference 113 (2003), a multivariate Berry-Esseen theorem for
convex sets; balls of the operator norm are convex, which gives the bound stated here. Bentkus treats sums of
identically distributed vectors with an explicit constant; the version for independent summands is V. Bentkus,
A Lyapunov-type bound in R^d, Theory Probab. Appl. 49 (2005).

What the earlier statement got wrong: it was only a smoothing inequality with free parameters and an unestimated
Gaussian shell term, with no rate in n; it did not give a Berry-Esseen bound.

Not covered: how C depends on d (Bentkus has the explicit factor (d²)^(1/4) for d² entries), degenerate covariance V
(for example random symmetric matrices, seen in the space of all matrices), and infinite third moments.

Conventions: `opNorm` is the operator norm induced by the Euclidean norm on column vectors; a matrix is identified
with the vector of its entries, indexed by pairs (row, column); `covMatrix` is the covariance matrix of the entries of
√n (Ā - I), that is the average of the covariance matrices of the A_i; `whitenedNorm V M` is the Euclidean norm of
V^(-1/2) applied to the vector of entries of M.
-/

namespace OMA.S_mo_344527_c2

open MeasureTheory ProbabilityTheory Matrix

/-- Matrices carry the product sigma-algebra of their entries. -/
instance instMeasurableSpaceMatrix (d : ℕ) : MeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))

/-- The operator norm of a real square matrix, induced by the Euclidean norm on column vectors. -/
noncomputable def opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖

/-- The average `(A_1 + ... + A_n) / n` of `n` random matrices. -/
noncomputable def average {d n : ℕ} {Ω : Type*} (A : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, A i ω

/-- The covariance matrix of the entries of `√n (Ā - I)` for independent `A_i` with mean `I`: the average over `i` of
the covariance matrices of the entries of `A_i`. Entries are indexed by pairs (row, column). -/
noncomputable def covMatrix {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  Matrix.of fun p q => (n : ℝ)⁻¹ * ∑ i, ∫ ω,
    (A i ω p.1 p.2 - (1 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2) *
      (A i ω q.1 q.2 - (1 : Matrix (Fin d) (Fin d) ℝ) q.1 q.2) ∂P

/-- The Euclidean norm of `V^(-1/2) m`, where `m` is the vector of entries of `M`, written as `√(mᵀ V⁻¹ m)`. -/
noncomputable def whitenedNorm {d : ℕ} (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  √((fun p : Fin d × Fin d => M p.1 p.2) ⬝ᵥ V⁻¹ *ᵥ (fun p : Fin d × Fin d => M p.1 p.2))

/-- The matrix with a given vector of entries. -/
def ofEntries {d : ℕ} (g : EuclideanSpace ℝ (Fin d × Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => g (i, j)

/-- Berry-Esseen bound, uniform in the threshold `t` and with rate `n^(-1/2)`, for the operator norm of the normalized
centred average of independent random matrices with mean the identity. -/
theorem main :
    ∀ d : ℕ, 0 < d → ∃ C : ℝ, ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (A : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, Measurable (A i)) → iIndepFun A P →
      (∀ i p q, MemLp (fun ω => A i ω p q) 3 P) →
      (∀ i p q, ∫ ω, A i ω p q ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) p q) →
      (covMatrix P A).PosDef →
      ∀ t : ℝ,
        |P.real {ω | √(n : ℝ) * opNorm (average A ω - 1) ≤ t} -
          (multivariateGaussian 0 (covMatrix P A)).real {g | opNorm (ofEntries g) ≤ t}| ≤
        C / √(n : ℝ) *
          ((n : ℝ)⁻¹ * ∑ i, ∫ ω, whitenedNorm (covMatrix P A) (A i ω - 1) ^ 3 ∂P) := by sorry

end OMA.S_mo_344527_c2

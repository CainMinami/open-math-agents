-- corrects: arxiv-2505.22556
import Mathlib

/-!
# Two Lorentzian continued fraction systems are convergent and ergodic

Source: https://arxiv.org/abs/2505.22556 (version 1; Brandon G. Barreto-Rosa, Jean-Philippe Burelle,
Anton Lukyanenko and Martha Richey, "Products of exact dynamical systems and Lorentzian continued
fractions"). Abstract: "we describe new CF systems in ℝ^{1,1} and ℝ^{2,1} ≅ Sym_2(ℝ) that, based on
experimental evidence, we conjecture to be convergent and ergodic with respect to a finite invariant
measure." The systems are in Section 6.1.1 (square CFs: "convergent with respect to both Q and the
Euclidean metric, and ergodic with respect to a probability measure equivalent to Lebesgue measure")
and in Section 6.2 ("Experimental evidence suggests this CF is convergent and ergodic with respect
to a finite invariant measure").

**What was wrong.** The statement was Lemma 2 and Corollary 1, which are proved in the source. They
are identities for the inversion, without continued fractions.

**What changed.** The conjecture for both systems is stated.

Notes.
* Square CFs: the space is ℝ² with Q(x) = x_1² - x_2², the inversion is ι(x) = x / Q(x), the digits
  are in ℤ², and K = [-1/2, 1/2]².
* The system in Sym_2(ℝ): a symmetric matrix with the rows (a, b) and (b, c) is the point (a, b, c).
  Formula (4) of the source, ι(x_1, x_2, x_3) = (x_1, x_2, -x_3) / (x_1² + x_2² - x_3²) with
  a = x_1 + x_3, b = x_2, c = -x_1 + x_3, is the inverse of the matrix. The digits are the integer
  symmetric matrices, and K = [-1/2, 1/2]³.
* T(x) = ι(x) - [ι(x)], where [y] rounds every coordinate to the nearest integer. The choice at the
  half-integers and the value of ι for Q = 0 (here 0) concern only null sets.
* By Section 3.1 of the source a system is ergodic if T is ergodic for an invariant probability
  measure on K that is equivalent to Lebesgue measure. A finite measure that is singular, such as a
  point mass at a fixed point, does not count.
* Convergent: the finite continued fractions with the first n digits of x tend to x. The limit is in
  the Euclidean topology, which is the stronger one. It is stated for almost every x. The source
  writes "for any x ∈ K", but a point with Q(T^n x) = 0 and T^n x ≠ 0 has only finitely many digits,
  and they do not give x.
-/

namespace OMA.S_arxiv_2505_22556_c2

open MeasureTheory Filter Topology

/-- The cube [-1/2, 1/2]^d. -/
def cube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, |x i| ≤ 1 / 2}

/-- The Gauss map of the system with the inversion ι. -/
noncomputable def gauss {d : ℕ} (ι : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ι x i - (round (ι x i) : ℝ)

/-- The digits of x. The first digit has the index 0. -/
noncomputable def digit {d : ℕ} (ι : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (n : ℕ) :
    Fin d → ℤ :=
  fun i => round (ι ((gauss ι)^[n] x) i)

/-- The finite continued fraction ι(a_0 + ι(a_1 + ... + ι(a_(n-1)))). -/
noncomputable def value {d : ℕ} (ι : (Fin d → ℝ) → Fin d → ℝ) :
    ℕ → (ℕ → Fin d → ℤ) → Fin d → ℝ
  | 0, _ => 0
  | n + 1, a => ι (fun i => (a 0 i : ℝ) + value ι n (fun m => a (m + 1)) i)

/-- For almost every x the continued fraction of x converges to x. -/
def IsConvergent {d : ℕ} (ι : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∀ᵐ x ∂(volume.restrict (cube d)),
    Tendsto (fun n : ℕ => value ι n (digit ι x)) atTop (𝓝 x)

/-- The Gauss map is ergodic for a probability measure equivalent to Lebesgue measure on K. -/
def IsErgodicSystem {d : ℕ} (ι : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  ∃ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ ∧ μ ≪ volume.restrict (cube d) ∧
    volume.restrict (cube d) ≪ μ ∧ Ergodic (gauss ι) μ

/-- The inversion x / Q(x) of ℝ^{1,1}. -/
noncomputable def inversionPlane (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => x i / (x 0 ^ 2 - x 1 ^ 2)

/-- The inverse of the symmetric matrix with the rows (x 0, x 1) and (x 1, x 2). -/
noncomputable def inversionSym (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 2 / (x 0 * x 2 - x 1 ^ 2), -x 1 / (x 0 * x 2 - x 1 ^ 2), x 0 / (x 0 * x 2 - x 1 ^ 2)]

/-- Both systems are convergent and ergodic. -/
theorem main : (IsConvergent inversionPlane ∧ IsErgodicSystem inversionPlane) ∧
    (IsConvergent inversionSym ∧ IsErgodicSystem inversionSym) := by
  sorry

end OMA.S_arxiv_2505_22556_c2

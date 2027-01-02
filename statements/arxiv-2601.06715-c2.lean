-- corrects: arxiv-2601.06715
import Mathlib

/-!
Diffusion Models with Heavy-Tailed Targets: Score Estimation and Sampling Guarantees, https://arxiv.org/abs/2601.06715
Yifeng Yu, Lu Yu

Question: for targets with polynomial tails the paper bounds the expected total variation error of the sampler by a power
of n that depends on the tail index (Theorem 4). "Whether the latter sampling rate is minimax optimal remains an open
question", and closing the gap "would require either matching minimax lower bounds for the sampling problem" or a sharper
analysis.

Partial answer: a first lower bound for the sampling problem itself, over the density class of the paper (Assumptions 2
and 3: tail bound C (1 + |x|^2)^(-(1+g+d)/2) and Sobolev ball of integer order b and radius L). If the class contains two
different laws, there is c > 0 such that for every n >= 1 and every sampling procedure using n independent observations
(any Markov kernel from data sets to laws, so in particular every diffusion sampler) some p in the class has expected
total variation error at least c / sqrt n.

What stays open: the question itself. The exponent in the paper's upper bound is smaller than 1/2, so this parametric
rate does not match it; we do not decide which of the two can be improved. c depends on the class and is not explicit.

Model: the Fourier transform is Mathlib's, with exp(-2 pi i x.w), so the Sobolev condition is the paper's after the change
of variable w -> 2 pi w. `tv` is the supremum over measurable sets of the difference of probabilities.
The parent stated a variance bound for the kernel density estimator, not a statement about optimality of sampling.
The proof is the standard two-point method of Le Cam, using that the class is convex.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2601_06715_c2

open MeasureTheory

/-- Densities on `R^d` with polynomial tail index `g`, constant `C`, and Sobolev order `b`, radius `L`. -/
def Cls (d b : ℕ) (g C L : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {p | Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫⁻ x, ENNReal.ofReal (p x) = 1 ∧
    (∀ x, p x ≤ C / (1 + ‖x‖ ^ 2) ^ ((1 + g + d) / 2)) ∧
    ∀ a : Fin d → ℕ, ∑ i, a i = b →
      ∫⁻ w, ENNReal.ofReal ((∏ i, (2 * Real.pi * w i) ^ a i) ^ 2 * ‖FourierTransform.fourier (fun x => (p x : ℂ)) w‖ ^ 2)
        ≤ ENNReal.ofReal (L ^ 2)}

/-- The law with density `p`. -/
noncomputable def law {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x => ENNReal.ofReal (p x)

/-- Total variation distance. -/
noncomputable def tv {X : Type} [MeasurableSpace X] (m n : Measure X) : ENNReal :=
  ⨆ (A : Set X) (_ : MeasurableSet A), ENNReal.ofReal |m.real A - n.real A|

theorem main : ∀ (d b : ℕ) (g C L : ℝ), (∃ p ∈ Cls d b g C L, ∃ q ∈ Cls d b g C L, law p ≠ law q) →
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ Q : ProbabilityTheory.Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
        ProbabilityTheory.IsMarkovKernel Q →
        ∃ p ∈ Cls d b g C L, ENNReal.ofReal (c / √n) ≤ ∫⁻ x, tv (Q x) (law p) ∂(Measure.pi fun _ => law p) := by sorry

end OMA.S_arxiv_2601_06715_c2

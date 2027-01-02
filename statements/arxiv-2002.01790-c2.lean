-- corrects: arxiv-2002.01790
import Mathlib

/-!
Moments of Gaussian chaoses in Banach spaces, https://arxiv.org/abs/2002.01790
(Radosław Adamczak, Rafał Latała, Rafał Meller).

Question (Conjecture 2.2): is the `p`-th moment (`p ≥ 1`) of a decoupled Gaussian chaos of order `d` with coefficients
`a_{i_1,...,i_d}` in a normed space `F` at most `C(d) ∑_{J ⊂ [d]} ∑_{P ∈ P(J)} p^(|P|/2) |||A|||_P`?
"We formulate a conjecture regarding two-sided estimates" (the lower bound is proved in the paper).

Partial answer: `main` proves the conjectured upper bound for order `d = 2` and real coefficients, `F = ℝ`, with one
constant for all sizes `n`, all matrices and all real `p ≥ 1`. In this case two of the five terms are enough:
the moment is at most `C (√p sup_{|x|≤1} |∑ a_ij x_ij| + p sup_{|x|,|y|≤1} |∑ a_ij x_i y_j|)`. Other spaces `F`
and orders `d ≥ 3` are not treated. This case is known (it is the decoupled form of the Hanson-Wright
inequality; Latała proved all orders for real coefficients, and the paper covers `L_q` spaces).

Model: `g`, `g'` are independent standard Gaussian vectors in `ℝ^n`; the five definitions `term...` are the
quantities `|||A|||_P` of the paper for `d = 2`: `P = ∅`, `{{1}}`, `{{2}}`, `{{1,2}}`, `{{1},{2}}`. "Moment" means the
`L_p` norm, that is, with the `p`-th root.

The parent stated only a lower bound for the constant in an auxiliary property of Banach spaces.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2002_01790_c2

open MeasureTheory ProbabilityTheory

/-- The law of a standard Gaussian vector in `ℝ^n`. -/
noncomputable def gauss (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- `∑ x_i y_j a_ij`. -/
def form (a : Fin n → Fin n → F) (x y : Fin n → ℝ) : F := ∑ i, ∑ j, (x i * y j) • a i j

/-- The `p`-th moment `(E ‖∑ a_ij g_i g'_j‖^p)^(1/p)`. -/
noncomputable def chaosMoment (a : Fin n → Fin n → F) (p : ℝ) : ℝ :=
  (∫ z, ‖form a z.1 z.2‖ ^ p ∂((gauss n).prod (gauss n))) ^ (1 / p)

/-- `P = ∅`: the mean of the norm. -/
noncomputable def termMean (a : Fin n → Fin n → F) : ℝ :=
  ∫ z, ‖form a z.1 z.2‖ ∂((gauss n).prod (gauss n))

/-- `P = {{1}}`. -/
noncomputable def termFirst (a : Fin n → Fin n → F) : ℝ :=
  sSup {r | ∃ x : Fin n → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧ r = ∫ g, ‖form a x g‖ ∂(gauss n)}

/-- `P = {{2}}`. -/
noncomputable def termSecond (a : Fin n → Fin n → F) : ℝ :=
  sSup {r | ∃ y : Fin n → ℝ, ∑ i, y i ^ 2 ≤ 1 ∧ r = ∫ g, ‖form a g y‖ ∂(gauss n)}

/-- `P = {{1,2}}`. -/
noncomputable def termJoint (a : Fin n → Fin n → F) : ℝ :=
  sSup {r | ∃ x : Fin n → Fin n → ℝ, ∑ i, ∑ j, x i j ^ 2 ≤ 1 ∧ r = ‖∑ i, ∑ j, x i j • a i j‖}

/-- `P = {{1},{2}}`. -/
noncomputable def termSplit (a : Fin n → Fin n → F) : ℝ :=
  sSup {r | ∃ x y : Fin n → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧ ∑ i, y i ^ 2 ≤ 1 ∧ r = ‖form a x y‖}

end

/-- Conjecture 2.2 for `d = 2` in the space `F`, with constant `C`. -/
def ConjectureOrderTwo (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → Fin n → F) (p : ℝ), 1 ≤ p →
    chaosMoment a p ≤ C * (termMean a + √p * (termFirst a + termSecond a + termJoint a) + p * termSplit a)

theorem main : ∃ C : ℝ, ConjectureOrderTwo ℝ C ∧
    ∀ (n : ℕ) (a : Fin n → Fin n → ℝ) (p : ℝ), 1 ≤ p →
      chaosMoment a p ≤ C * (√p * termJoint a + p * termSplit a) := by sorry

end OMA.S_arxiv_2002_01790_c2

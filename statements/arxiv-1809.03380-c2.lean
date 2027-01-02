-- corrects: arxiv-1809.03380
import Mathlib

/-!
Optimal Stochastic Vehicle Path Planning Using Covariance Steering, https://arxiv.org/abs/1809.03380
Credit: @pankajarm
K. Okamoto and P. Tsiotras conjecture that a planner which takes the closed-loop uncertainty into account finds less conservative
paths that are still feasible. Partial answer: this is proved for a scalar linear system `x_{k+1} = a_k x_k + b_k u_k + d_k w_k` with Gaussian noise, `b_k ≠ 0`,
and the chance constraints `P(x_k ∈ S_k) ≥ 1 - p`, `k = 1, ..., N`. A plan is an open-loop control `v` with its mean path, which has to lie in the
intervals `S_k`; the applied control is `v_k + K_k (x_k - mean_k)`. The gains `K_k = -a_k / b_k` admit every plan that some other gains admit, in particular every plan feasible
without feedback (`K = 0`); and with a corridor constraint at a time `k ≥ 2` there are plans and risk levels feasible only with feedback.
Not covered: state dimension above one, constraints or costs on the control, and the terminal covariance constraint.
-/

namespace OMA.S_arxiv_1809_03380_c2

open MeasureTheory ProbabilityTheory

/-- The scalar system: coefficients, mean and standard deviation of the initial state. -/
structure Sys where
  a : ℕ → ℝ
  b : ℕ → ℝ
  d : ℕ → ℝ
  mean₀ : ℝ
  sd₀ : ℝ

/-- The nominal (mean) path of the open-loop control `v`. -/
def Sys.mean (s : Sys) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => s.mean₀
  | k + 1 => s.a k * s.mean v k + s.b k * v k

/-- The state under the control `v_k + K_k (x_k - mean_k)`; `ξ 0` is the normalised initial error and `ξ (k + 1)` the noise `w_k`. -/
def Sys.state (s : Sys) {Ω : Type} (ξ : ℕ → Ω → ℝ) (K v : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0, ω => s.mean₀ + s.sd₀ * ξ 0 ω
  | k + 1, ω => s.a k * s.state ξ K v k ω + s.b k * (v k + K k * (s.state ξ K v k ω - s.mean v k)) + s.d k * ξ (k + 1) ω

/-- The state variance under the gains `K`. -/
def Sys.var (s : Sys) (K : ℕ → ℝ) : ℕ → ℝ
  | 0 => s.sd₀ ^ 2
  | k + 1 => (s.a k + s.b k * K k) ^ 2 * s.var K k + s.d k ^ 2

/-- The plan `v` with gains `K` satisfies the chance constraints at risk level `p` up to time `N`. -/
def Sys.Feasible (s : Sys) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → ℝ) (S : ℕ → Set ℝ) (p : ℝ) (N : ℕ)
    (K v : ℕ → ℝ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ N → 1 - p ≤ P.real {ω | s.state ξ K v k ω ∈ S k}

/-- With independent standard Gaussian `ξ`: (1) the state is Gaussian with the stated mean and variance; (2) at times `k ≥ 1` the gains
`-a_k / b_k` give the variance `d_{k-1}²`, the least possible; (3) a plan feasible for any gains, with nominal path in the intervals `S_k`,
is feasible for these; (4) for one corridor constraint `|x_k - mean_k| ≤ r` at the time `k = j + 2 ≤ N`, if `a_{j+1}`, `d_j`, `d_{j+1}` are nonzero,
there is a risk level `p` in `(0, 1)` at which the plan is feasible with these gains but not without feedback. -/
theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ),
    (∀ k, Measurable (ξ k)) → iIndepFun ξ P → (∀ k, P.map (ξ k) = gaussianReal 0 1) →
    ∀ s : Sys, (∀ k, s.b k ≠ 0) →
      (∀ K v k, P.map (s.state ξ K v k) = gaussianReal (s.mean v k) (s.var K k).toNNReal) ∧
      (∀ K k, s.var (fun k => -s.a k / s.b k) (k + 1) = s.d k ^ 2 ∧ s.d k ^ 2 ≤ s.var K (k + 1)) ∧
      (∀ (S : ℕ → Set ℝ) (p : ℝ) (N : ℕ) (K v : ℕ → ℝ), (∀ k, (S k).OrdConnected ∧ s.mean v k ∈ S k) →
        s.Feasible P ξ S p N K v → s.Feasible P ξ S p N (fun k => -s.a k / s.b k) v) ∧
      ∀ (v : ℕ → ℝ) (r : ℝ) (j N : ℕ), 0 < r → j + 2 ≤ N → s.a (j + 1) ≠ 0 → s.d j ≠ 0 → s.d (j + 1) ≠ 0 →
        ∃ p : ℝ, 0 < p ∧ p < 1 ∧
          s.Feasible P ξ (fun k => {x | k = j + 2 → |x - s.mean v k| ≤ r}) p N (fun k => -s.a k / s.b k) v ∧
          ¬ s.Feasible P ξ (fun k => {x | k = j + 2 → |x - s.mean v k| ≤ r}) p N 0 v := by sorry

end OMA.S_arxiv_1809_03380_c2

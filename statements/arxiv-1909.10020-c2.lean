-- corrects: arxiv-1909.10020
import Mathlib

/-!
Critical counterexamples for linear wave equations with time-dependent propagation speed (Ghisi, Gobbino),
https://arxiv.org/abs/1909.10020

The question: for u'' + 2 delta A^sigma u' + c(t) A u = 0 with c strictly hyperbolic and Hoelder of order alpha, what
happens in the critical cases "left open by the previous literature", in particular for data in the critical Gevrey class
of order s = 1/(1 - alpha)? The paper answers it: if 2 sigma < 1 - alpha, then for data of Gevrey radius r there are
speeds c with severe derivative loss at all times after 32 upper^((1 + alpha)/2) r / H (its Theorem 3.2).

Background result: the positive half of this picture, with explicit constants. `main` says that for EVERY admissible speed
c, every delta >= 0 and every sigma, a solution whose initial energy has critical Gevrey radius r has at time t critical
Gevrey radius r - K t / 2, where K = H (1/sqrt(lower) + 1/lower). Hence up to the time 2 r / K, which is also a constant
times r / H, no derivative is lost: the energy stays finite. So in the critical class a loss can only
occur after a waiting time of order r / H, which is the order of the time in the paper's theorem.
What is not proved here: the counterexamples of the paper (loss after that time), and any statement on the exact time.
This is the classical local well-posedness in the critical class (Colombini, De Giorgi, Spagnolo; with damping Ghisi, Gobbino,
Haraux), which the paper recalls as Theorem B without constants; the proof is their approximated energy argument.

Model: A is diagonal with eigenvalues (freq i)^2, and a solution is the sequence of its modes u i with velocities v i.
The parent stated Theorem 3.2 itself, which the paper proves, as if it were open.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1909_10020_c2

open Filter

/-- Strictly hyperbolic and Hoelder continuous propagation speeds on `[0, ∞)`. -/
def Admissible (lower upper α H : ℝ) (c : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → lower ≤ c t ∧ c t ≤ upper) ∧
  ∀ s t, 0 ≤ s → 0 ≤ t → |c s - c t| ≤ H * |s - t| ^ α

/-- The modes: `u i' = v i` and `v i' = -2 δ λ^(2σ) v i - c λ^2 u i` on `[0, ∞)`, with `λ = freq i`. -/
def Solves (freq : ℕ → ℝ) (c : ℝ → ℝ) (δ σ : ℝ) (u v : ℕ → ℝ → ℝ) : Prop :=
  ∀ i t, 0 ≤ t →
    HasDerivWithinAt (u i) (v i t) (Set.Ici 0) t ∧
    HasDerivWithinAt (v i)
      (-(2 * δ * freq i ^ (2 * σ) * v i t) - c t * freq i ^ 2 * u i t) (Set.Ici 0) t

/-- The energy of the mode `i` at time `t`. -/
def modeEnergy (freq : ℕ → ℝ) (u v : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  (1 + freq i) ^ 2 * u i t ^ 2 + v i t ^ 2

/-- At time `t` the energy lies in the critical Gevrey class (order `1/(1-α)`) with radius `ρ`. -/
def HasCriticalRadius (freq : ℕ → ℝ) (α : ℝ) (u v : ℕ → ℝ → ℝ) (t ρ : ℝ) : Prop :=
  Summable fun i => modeEnergy freq u v i t * Real.exp (2 * ρ * freq i ^ (1 - α))

/-- The rate at which the critical Gevrey radius can shrink. -/
noncomputable def rate (lower H : ℝ) : ℝ := H * (1 / Real.sqrt lower + 1 / lower)

theorem main :
    ∀ (freq : ℕ → ℝ), (∀ i, 0 ≤ freq i) → Tendsto freq atTop atTop →
    ∀ lower upper α H δ σ r : ℝ, 0 < lower → lower ≤ upper → 0 < α → α < 1 → 0 < H → 0 ≤ δ → 0 < r →
    ∀ c : ℝ → ℝ, Admissible lower upper α H c →
    ∀ u v : ℕ → ℝ → ℝ, Solves freq c δ σ u v → HasCriticalRadius freq α u v 0 r →
      (∀ t, 0 ≤ t → HasCriticalRadius freq α u v t (r - rate lower H * t / 2)) ∧
      (∀ t, 0 ≤ t → t ≤ 2 * r / rate lower H → Summable fun i => modeEnergy freq u v i t) := by sorry

end OMA.S_arxiv_1909_10020_c2

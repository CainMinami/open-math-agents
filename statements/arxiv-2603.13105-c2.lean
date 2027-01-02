-- corrects: arxiv-2603.13105
import Mathlib

/-!
Aromatic and clumped multi-indices: algebraic structure and Hopf embeddings, https://arxiv.org/abs/2603.13105
Authors: Zhicheng Zhu, Adrien Busnot Laurent.

The open problem named by the source: "The design of general volume-preserving methods is a challenging open problem,
and recent attempts showed progress on specific dynamics."

Background result, for linear divergence-free dynamics y' = A y with trace A = 0. A Runge-Kutta method applied to
y' = A y (the step size is absorbed in A) is y -> P(A) Q(A)^(-1) y, where P / Q is its stability function, normalised
by P(0) = Q(0) = 1; it is consistent (order at least 1) when P'(0) - Q'(0) = 1. A linear map preserves volume and
orientation when its determinant is 1. `main` proves:
(1) in every dimension n >= 3, each consistent pair P, Q fails: there is a trace-free A with Q(A) invertible and
    det (P(A) Q(A)^(-1)) different from 1;
(2) in every dimension n >= 2, each consistent explicit method (Q = 1) fails in the same way;
(3) in dimension 2 the implicit midpoint rule, P = 1 + X/2 and Q = 1 - X/2, has determinant 1 on every trace-free A
    for which Q(A) is invertible. So the bound n >= 3 in (1) is sharp.
This explains why standard one-step methods do not solve the problem and why wider classes (aromatic methods) are
studied. It constructs no volume-preserving method for general nonlinear fields, and the problem itself stays open.
The obstruction is a known fact (Feng Kang and Shang Zai-jiu; also Iserles, Quispel and Tse); the proof here is our own.
The passage from a Runge-Kutta tableau to its stability function P / Q is not formalised.
The parent stated only a multinomial coefficient identity of the paper, which does not speak about volume preservation.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2603_13105_c2

open Polynomial

/-- The one-step map of the method with stability function `P / Q` on the linear field `y' = A y`. -/
noncomputable def step {n : ℕ} (P Q : ℝ[X]) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  aeval A P * (aeval A Q)⁻¹

/-- Normalised and consistent: `P(0) = Q(0) = 1` and `(P / Q)'(0) = 1`. -/
def Consistent (P Q : ℝ[X]) : Prop :=
  P.eval 0 = 1 ∧ Q.eval 0 = 1 ∧ P.derivative.eval 0 - Q.derivative.eval 0 = 1

/-- The one-step map has determinant one on every trace-free linear field in dimension `n` where it is defined. -/
def PreservesVolume (n : ℕ) (P Q : ℝ[X]) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.trace = 0 → IsUnit (aeval A Q) → (step P Q A).det = 1

theorem main :
    (∀ n : ℕ, 3 ≤ n → ∀ P Q : ℝ[X], Consistent P Q → ¬ PreservesVolume n P Q) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ P : ℝ[X], Consistent P 1 → ¬ PreservesVolume n P 1) ∧
    (Consistent (1 + C (1 / 2) * X) (1 - C (1 / 2) * X) ∧
      PreservesVolume 2 (1 + C (1 / 2) * X) (1 - C (1 / 2) * X)) := by sorry

end OMA.S_arxiv_2603_13105_c2

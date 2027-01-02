-- corrects: arxiv-2312.17577
import Mathlib

/-!
Exact Controllability of Discrete-Time Stochastic System with Multiplicative Noise (Juanjuan Xu, Huanshui Zhang),
https://arxiv.org/abs/2312.17577

The question: find verifiable necessary and sufficient criteria for exact controllability of
  `x(k+1) = A x(k) + B u(k) + w(k) (Ā x(k) + B̄ u(k))`, with controls `u(k)` adapted to `w(0), …, w(k-1)`.

Partial answer: a complete criterion when the noise `w(k)` is i.i.d. with values `±1`, each with probability `1/2` (zero
mean, unit variance, as in the paper). Define subspaces `Null 0 = 0` and
`Null (j+1) = {x : ∃ u, A x + B u ∈ Null j and Ā x + B̄ u ∈ Null j}`. Then
(1) `x₀` can be steered to `0` in exactly `N` steps iff `x₀ ∈ Null N`;
(2) every `x₀` can be steered in exactly `N + 1` steps to every terminal value that depends on `w(0), …, w(N)` iff
    `{(B u, B̄ u)} + Null N × Null N` is the whole space and, for all `j < N`,
    `{(A x + B u, Ā x + B̄ u)} + Null j × Null j` is the whole space.
Only subspaces computed from `A, B, Ā, B̄` occur, so both conditions can be checked by finitely many rank computations. Neither
`rank B̄ = n` nor the invertibility of `A - LĀ`, which the paper assumes, is needed.
What is not covered: other noise laws. For noise with at least three values not every terminal value has the form
`a + w(N) b` (Remark 2 of the paper), and the paper restricts the terminal values to a set `S`; that case is not treated.
The horizon is fixed here, while in the paper it may depend on `x₀` and the target. We did not check whether this criterion is
in the literature.

Model: a history is the list of the noise signs so far, oldest first. As the probability space of `N` signs is finite, an
adapted control is any function `u` of the history and a terminal random variable is any function `ξ` of the histories of
length `N`. The parent stated only the change of variables of Lemma 1.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2312_17577_c2

variable {X U : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]

/-- The value of the noise. -/
def sgn (w : Bool) : ℝ := if w then 1 else -1

/-- One step of the system from the state `x` with control `v` and noise `w`. -/
def step (A A' : X →ₗ[ℝ] X) (B B' : U →ₗ[ℝ] X) (x : X) (v : U) (w : Bool) : X :=
  A x + B v + sgn w • (A' x + B' v)

/-- The state reached from `x` along a history (oldest sign first); `u h` is the control used after the history `h`. -/
def run (A A' : X →ₗ[ℝ] X) (B B' : U →ₗ[ℝ] X) : X → (List Bool → U) → List Bool → X
  | x, _, [] => x
  | x, u, w :: h => run A A' B B' (step A A' B B' x (u []) w) (fun h' => u (w :: h')) h

/-- Some adapted control steers `x` to the terminal value `ξ` in exactly `N` steps, for every outcome of the noise. -/
def Steers (A A' : X →ₗ[ℝ] X) (B B' : U →ₗ[ℝ] X) (N : ℕ) (x : X) (ξ : List Bool → X) : Prop :=
  ∃ u : List Bool → U, ∀ h : List Bool, h.length = N → run A A' B B' x u h = ξ h

/-- The subspaces `Null j`. -/
def Null (A A' : X →ₗ[ℝ] X) (B B' : U →ₗ[ℝ] X) : ℕ → Submodule ℝ X
  | 0 => ⊥
  | j + 1 => ((Null A A' B B' j).comap (A.coprod B) ⊓ (Null A A' B B' j).comap (A'.coprod B')).map
      (LinearMap.fst ℝ X U)

theorem main : ∀ (n m : ℕ) (A A' : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (B B' : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (N : ℕ),
    (∀ x, Steers A A' B B' N x (fun _ => 0) ↔ x ∈ Null A A' B B' N) ∧
    ((∀ x ξ, Steers A A' B B' (N + 1) x ξ) ↔
      LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) = ⊤ ∧
      ∀ j < N, LinearMap.range ((A.coprod B).prod (A'.coprod B')) ⊔
        (Null A A' B B' j).prod (Null A A' B B' j) = ⊤) := by sorry

end OMA.S_arxiv_2312_17577_c2

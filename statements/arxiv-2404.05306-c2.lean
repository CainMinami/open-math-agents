-- corrects: arxiv-2404.05306
import Mathlib

/-!
Faithlessness in Gaussian graphical models, https://arxiv.org/abs/2404.05306
Authors: Mathias Drton, Leonard Henckel, Benjamin Hollering, Pratik Misra.

The question: in a Gaussian DAG model with one additional conditional independence (CI), which further CI statements
follow? And in approximate form: "whether small values of one additional partial correlation entail small values for yet
a further partial correlation".

Partial answer: both versions for the directed path 0 -> 1 -> ... -> n-1 and marginal (unconditional) statements.
For nodes i < j and k < l, `main` says that the following are equivalent:
(1) exact: in every covariance matrix of the model, "X_i independent of X_j" implies "X_k independent of X_l";
(2) approximate: for each eps > 0 there is one delta > 0, valid for every covariance matrix of the model at once, such
    that |corr(X_i, X_j)| <= delta implies |corr(X_k, X_l)| <= eps;
(3) graphical: the segment from i to j lies inside the segment from k to l, that is k <= i and j <= l.
Other DAGs and partial correlations with a non-empty conditioning set are not covered.

Model: the covariance matrix S is positive definite and satisfies the local Markov property of the path, which for a
Gaussian vector is the vanishing of the partial covariance of X_(j+1) and X_i given X_j for all i < j, written without
division. The Gaussian distribution itself is not formalised, only its covariance matrix.
The paper treats general DAGs; for the path this is an easy consequence of multiplying correlations along edges. We did
not check whether this exact statement is in the literature.
The parent stated only that a product of factors vanishes if and only if one factor does.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2404_05306_c2

/-- `S` is the covariance matrix of a regular Gaussian vector in the DAG model of the path `0 → 1 → ⋯ → n-1`:
each `X_(j+1)` is independent of every `X_i`, `i < j`, given its parent `X_j`. -/
def PathModel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  S.PosDef ∧ ∀ i j k : Fin n, i < j → (k : ℕ) = j + 1 → S i k * S j j - S i j * S j k = 0

/-- The correlation of `X_i` and `X_j`. -/
noncomputable def corr {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  S i j / √(S i i * S j j)

/-- In the path model, `X_i ⫫ X_j` implies `X_k ⫫ X_l`. -/
def ExactImplication {n : ℕ} (i j k l : Fin n) : Prop :=
  ∀ S : Matrix (Fin n) (Fin n) ℝ, PathModel S → corr S i j = 0 → corr S k l = 0

/-- In the path model, a small correlation of `X_i, X_j` forces a small correlation of `X_k, X_l`, uniformly. -/
def ApproxImplication {n : ℕ} (i j k l : Fin n) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ S : Matrix (Fin n) (Fin n) ℝ, PathModel S → |corr S i j| ≤ δ → |corr S k l| ≤ ε

theorem main : ∀ (n : ℕ) (i j k l : Fin n), i < j → k < l →
    (ExactImplication i j k l ↔ k ≤ i ∧ j ≤ l) ∧ (ApproxImplication i j k l ↔ k ≤ i ∧ j ≤ l) := by sorry

end OMA.S_arxiv_2404_05306_c2

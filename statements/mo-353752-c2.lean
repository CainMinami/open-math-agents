-- corrects: mo-353752
import Mathlib

/-!
# Upper semicontinuity of mu_E, and the triangle inequality

Source: https://mathoverflow.net/questions/353752

The question (user429197, MathOverflow 353752, 28 February 2020) reads:
  Let E be a linear subspace of C^(n×n). Define the function mu_E : C^(n×n) → R_+ as
  mu_E(A) = 1/inf{‖X‖ : X ∈ E and det(I_n - AX) = 0}, A ∈ C^(n×n). Where ‖.‖ denotes the
  operator norm. Can anyone help me in showing that mu_E is upper semicontinuous? ...
  Also does mu_E satisfy the triangular inequality?

What is stated: both questions. First, mu_E is upper semicontinuous for every n and every
subspace E. This is the one answer on the page (Fedor Petrov), which proves it by compactness.
Second, mu_E does not satisfy the triangle inequality in general. This is the earlier edition
mo-353752, whose merged disproof (xor2k, pull request 74659) uses scalar matrices, where mu_E is
the spectral radius, as a comment by Fedor Petrov on the page already notes.

Reading choices:
* The definitions of `opNorm` and `mu` are those of the earlier edition mo-353752, unchanged.
* ‖X‖ is the operator norm induced by the Euclidean norm on C^n (the norm of
  `Matrix.toEuclideanCLM X`).
* The matrices carry Mathlib's default topology on `Matrix (Fin n) (Fin n) ℂ`, the product
  topology on the entries; on this finite-dimensional space it is the topology of every norm,
  in particular of the operator norm.
* If no X ∈ E satisfies det(I - AX) = 0, the infimum is +∞ and mu_E(A) = 0; in Lean sInf of the
  empty set is 0 and 1/0 = 0, which gives the same value 0.
-/

namespace OMA.S_mo_353752_c2

/-- The operator norm of an n×n complex matrix, as an operator on Euclidean C^n. -/
noncomputable def opNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) X‖

/-- mu_E(A) = 1 / inf {‖X‖ : X ∈ E, det(I - A X) = 0}. -/
noncomputable def mu {n : ℕ} (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  1 / sInf {r : ℝ | ∃ X ∈ E, opNorm X = r ∧ (1 - A * X).det = 0}

/-- mu_E is upper semicontinuous, and it does not satisfy the triangle inequality in general. -/
theorem main :
    (∀ (n : ℕ) (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)), UpperSemicontinuous (mu E)) ∧
    ¬ ∀ (n : ℕ) (E : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
        (A B : Matrix (Fin n) (Fin n) ℂ), mu E (A + B) ≤ mu E A + mu E B := by
  sorry

end OMA.S_mo_353752_c2

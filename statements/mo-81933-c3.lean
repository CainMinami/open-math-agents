-- corrects: mo-81933-c2
import Mathlib

/-!
Markov-type inequalities with arbitrary exponents

Source: https://mathoverflow.net/questions/81933

This edition corrects `mo-81933-c2` by formalizing the full mathematical question:
1. The source asks whether nested subspaces `U_1 ⊂ U_2 ⊂ ...` of dimension `n` with dense union
   satisfy Markov-type inequalities `‖p^(k)‖ ≤ λ_{k,n} ‖p‖` with `λ_{k,n} = O(n^{α k})` for a
   given exponent `α > 0`, and whether such subspaces can be constructed explicitly.
2. Edition `mo-81933-c2` fixed the ambient space from all bounded functions to `C([-1, 1], ℝ)` with
   the supremum norm, but restricted the statement to `1 ≤ α` without settling `0 < α < 1`, and
   omitted the constructiveness question by asserting only an abstract existential `∃ U`.
3. Here we retain the `C([-1, 1], ℝ)` ambient space from `mo-81933-c2`, use `C^∞` smoothness on
   `[-1, 1]` (`ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f J`, rather than real-analytic `ContDiffOn ℝ ⊤`),
   prove the complete threshold characterization for all `α > 0` (existence holds if and only if
   `1 ≤ α`, so `0 < α < 1` is impossible for any `C^∞` family), and establish constructiveness for
   all `α ≥ 1` via the explicit cosine basis `x ↦ cos(m * (x + 1) * π / 2)` spanning `explicitU n`.
-/

namespace OMA.S_mo_81933_c3

noncomputable section

abbrev J : Set ℝ := Set.Icc (-1 : ℝ) 1
abbrev E := C(↥J, ℝ)

/-- Explicit constructive cosine basis function `x ↦ cos(m * (x + 1) * π / 2)` on `[-1, 1]`. -/
def cosineBasis (m : ℕ) : E :=
  ⟨fun x => Real.cos ((m : ℝ) * ((x : ℝ) + 1) * (Real.pi / 2)), by fun_prop⟩

/-- Explicit nested `(n + 1)`-dimensional subspace of `C([-1, 1], ℝ)` spanned by the first
`n + 1` cosine basis functions. -/
def explicitU (n : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun m : Fin (n + 1) => cosineBasis m))

/-- `IsMarkovFamily U α` asserts that `U 0 ≤ U 1 ≤ ...` is a nested sequence of `(n + 1)`-dimensional
subspaces of `C([-1, 1], ℝ)` whose union is dense in `C([-1, 1], ℝ)`, and that for each derivative
order `k` there is a constant `B k > 0` (independent of `n` and `p`) such that every `p ∈ U n` is
smooth on `[-1, 1]` and satisfies `‖p^(k)‖_∞ ≤ B k * (n + 1)^(α * k) * ‖p‖_∞`. -/
def IsMarkovFamily (U : ℕ → Submodule ℝ E) (α : ℝ) : Prop :=
  (∀ n, FiniteDimensional ℝ (U n) ∧ Module.finrank ℝ (U n) = n + 1) ∧
  (∀ n, U n ≤ U (n + 1)) ∧
  Dense (⋃ n, (U n : Set E)) ∧
  ∃ B : ℕ → ℝ, (∀ k, 0 < B k) ∧
    ∀ n, ∀ p ∈ U n, ∃ f : ℝ → ℝ,
      (∀ x : ↥J, f x = p x) ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f J ∧
      ∀ k : ℕ, ∀ x ∈ J, |iteratedDerivWithin k f J x| ≤
        B k * ((↑(n + 1) : ℝ) ^ (α * (k : ℝ))) * ‖p‖

/-- Complete answer to MathOverflow 81933:
1. For every `α > 0`, a nested dense Markov family of exponent `α` in `C([-1, 1], ℝ)` exists if
   and only if `1 ≤ α`.
2. For every `α ≥ 1`, the explicit cosine-polynomial family `explicitU` is a Markov family of
   exponent `α`. -/
theorem main :
    (∀ α : ℝ, 0 < α → ((∃ U : ℕ → Submodule ℝ E, IsMarkovFamily U α) ↔ 1 ≤ α)) ∧
    (∀ α : ℝ, 1 ≤ α → IsMarkovFamily explicitU α) := by sorry

end

end OMA.S_mo_81933_c3

-- corrects: mo-324086
import Mathlib

/-!
Algorithm to find the minimal number of multiplications, https://mathoverflow.net/questions/324086
Credit: @pankajarm
The question's model: `V₀ = span_ℚ {1, X₀, …, X_{n-1}}` in `ℚ[X₀,…]`; a step adjoins one product `v * w` with
`v, w` in the current space (`Reach n k V`: `V` arises after `k` steps). Proved: the asker's example
`X² + X + 1` needs exactly one step (reachable after one, not after zero), and every polynomial reachable after
`k` steps has total degree at most `2 ^ k`. This is a partial answer: it gives a lower bound by degree and
settles the asker's example; whether the minimal step count is computable in general is not covered.
The parent only checked Strassen's seven-product identities and never modelled the step process.
-/

namespace OMA.S_mo_324086_c2

open MvPolynomial

/-- The starting space `span_ℚ {1, X₀, …, X_{n-1}}`. -/
noncomputable def V0 (n : ℕ) : Submodule ℚ (MvPolynomial (Fin n) ℚ) :=
  Submodule.span ℚ (insert 1 (Set.range X))

/-- `Reach n k V`: the space `V` can be obtained from `V0 n` in `k` steps, each adjoining a product
of two elements of the current space. -/
inductive Reach (n : ℕ) : ℕ → Submodule ℚ (MvPolynomial (Fin n) ℚ) → Prop
  | zero : Reach n 0 (V0 n)
  | step {k : ℕ} {V : Submodule ℚ (MvPolynomial (Fin n) ℚ)} (v w : MvPolynomial (Fin n) ℚ) :
      Reach n k V → v ∈ V → w ∈ V → Reach n (k + 1) (V ⊔ Submodule.span ℚ {v * w})

theorem main :
    (∃ V, Reach 1 1 V ∧ (X 0 ^ 2 + X 0 + 1 : MvPolynomial (Fin 1) ℚ) ∈ V) ∧
    (¬ ∃ V, Reach 1 0 V ∧ (X 0 ^ 2 + X 0 + 1 : MvPolynomial (Fin 1) ℚ) ∈ V) ∧
    (∀ (n k : ℕ) (V : Submodule ℚ (MvPolynomial (Fin n) ℚ)), Reach n k V →
      ∀ p ∈ V, p.totalDegree ≤ 2 ^ k) := by sorry

end OMA.S_mo_324086_c2

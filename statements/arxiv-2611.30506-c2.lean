-- corrects: arxiv-2611.30506
import Mathlib

/-!
# Functionals commuting with reparametrizations (truncated case `n = 2` and `n = 3`)

Source: https://arxiv.org/abs/2611.30506
Authors: Pierre-Emmanuel Chaput, David Dos Santos Ferreira, Valentin Féray
Parent `statements/arxiv-2611.30506.lean` (no `Credit:` header in parent file; flagged 2026-11-30)
used the strict bound `∑ i, (x.val i).val < ell` from the displayed definition of `Ω^n_ℓ` in
Section 5 of `parametrages.tex`, which is an off-by-one discrepancy with the paper's own proofs of
Propositions `prop:n2` and `prop:n3` (and the `n = 4` discussion), where `ℓ = 3` gives `3` variables
(`{(1,1),(1,2),(2,1)}`), `ℓ = 6` gives `20` variables, and `ℓ = 10` gives `210` variables — i.e.,
the closed bound `∑ i, (x.val i).val ≤ ell`.
Credit: @yhay81

This edition states:
1. The closed-bound index set `Index n ell` (`∑ i, (x i).val ≤ ell`, `0 < (x i).val`) and linear
   solution space `solutionSpace n ell` of (38) (`eq:recurrence_truncated`).
2. The explicit iterated semi-product rational functions `cSigma σ` (Definition `d:c-sigma`) belong
   to `solutionSpace n ell` for all `n, ell : ℕ` and all permutations `σ : Equiv.Perm (Fin n)`.
3. Proposition `prop:n2`: for all `ell ≥ 3`, `Module.finrank ℂ (solutionSpace 2 ell) = 2!`.
4. Proposition `prop:n3`: for all `ell ≥ 6`, `Module.finrank ℂ (solutionSpace 3 ell) = 3!`.
5. Sanity check on the parent strict-bound space `solutionSpaceStrict 2 3` (`∑ x_i < 3`):
   its dimension is `1`, distinct from `2! = 2`, confirming the `2026-11-30` off-by-one flag.

Not covered: Conjecture 5.1 (`conj:truncated_solutions`) for general `n ≥ 4`, which remains open
in arXiv:2611.30506.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2611_30506_c2

/-- Positive multi-indices of total degree at most the truncation `ell`. -/
abbrev Index (n ell : ℕ) :=
  {x : Fin n → Fin (ell + 1) // (∀ i, 0 < (x i).val) ∧ ∑ i, (x i).val ≤ ell}

/-- The linear solution space of (38) on `Index n ell`. -/
def solutionSpace (n ell : ℕ) : Submodule ℂ (Index n ell → ℂ) where
  carrier := {c | ∀ (x : Index n ell) (k : ℕ), 0 < k →
    ∀ y : Fin n → Index n ell,
      (∀ i j, ((y i).val j).val = (x.val j).val + if i = j then k else 0) →
      (∑ i, ((x.val i).val : ℂ)) * c x = ∑ i, ((x.val i).val : ℂ) * c (y i)}
  zero_mem' := by simp
  add_mem' := by
    intro c d hc hd x k hk y hy
    change _ * (c x + d x) = ∑ i, ((x.val i).val : ℂ) * (c (y i) + d (y i))
    simp only [mul_add, Finset.sum_add_distrib, hc x k hk y hy, hd x k hk y hy]
  smul_mem' := by
    intro a c hc x k hk y hy
    change _ * (a * c x) = ∑ i, ((x.val i).val : ℂ) * (a * c (y i))
    simp_rw [mul_left_comm _ a, ← Finset.mul_sum, hc x k hk y hy]

/-- The strict-bound index set from parent `statements/arxiv-2611.30506.lean`. -/
abbrev IndexStrict (n ell : ℕ) :=
  {x : Fin n → Fin ell // (∀ i, 0 < (x i).val) ∧ ∑ i, (x i).val < ell}

/-- The strict-bound solution space from parent `statements/arxiv-2611.30506.lean`. -/
def solutionSpaceStrict (n ell : ℕ) : Submodule ℂ (IndexStrict n ell → ℂ) where
  carrier := {c | ∀ (x : IndexStrict n ell) (k : ℕ), 0 < k →
    ∀ y : Fin n → IndexStrict n ell,
      (∀ i j, ((y i).val j).val = (x.val j).val + if i = j then k else 0) →
      (∑ i, ((x.val i).val : ℂ)) * c x = ∑ i, ((x.val i).val : ℂ) * c (y i)}
  zero_mem' := by simp
  add_mem' := by
    intro c d hc hd x k hk y hy
    change _ * (c x + d x) = ∑ i, ((x.val i).val : ℂ) * (c (y i) + d (y i))
    simp only [mul_add, Finset.sum_add_distrib, hc x k hk y hy, hd x k hk y hy]
  smul_mem' := by
    intro a c hc x k hk y hy
    change _ * (a * c x) = ∑ i, ((x.val i).val : ℂ) * (a * c (y i))
    simp_rw [mul_left_comm _ a, ← Finset.mul_sum, hc x k hk y hy]

/-- Iterated semi-product coefficient `c_σ` (Definition `d:c-sigma`). -/
noncomputable def cSigma {n ell : ℕ} (σ : Equiv.Perm (Fin n)) (x : Index n ell) : ℂ :=
  ∏ r : Fin n, ((x.val (σ r)).val : ℂ) /
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => r ≤ j), ((x.val (σ j)).val : ℂ))

/-- Every `cSigma σ` lies in `solutionSpace n ell`, Propositions `prop:n2` (`n = 2, ell ≥ 3`) and
`prop:n3` (`n = 3, ell ≥ 6`) hold with dimension `n!`, and the parent strict-bound space at
`n = 2, ell = 3` has dimension `1 ≠ 2`. -/
theorem main :
    (∀ (n ell : ℕ) (σ : Equiv.Perm (Fin n)), cSigma σ ∈ solutionSpace n ell) ∧
    (∀ ell : ℕ, 3 ≤ ell → Module.finrank ℂ (solutionSpace 2 ell) = (2 : ℕ).factorial) ∧
    (∀ ell : ℕ, 6 ≤ ell → Module.finrank ℂ (solutionSpace 3 ell) = (3 : ℕ).factorial) ∧
    (Module.finrank ℂ (solutionSpaceStrict 2 3) = 1 ∧
      Module.finrank ℂ (solutionSpaceStrict 2 3) ≠ (2 : ℕ).factorial) := by
  sorry

end OMA.S_arxiv_2611_30506_c2

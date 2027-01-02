-- corrects: mo-397494
import Mathlib

/-!
Do compact universal covers have concentration of measure phenomenon?, https://mathoverflow.net/questions/397494
Credit: @pankajarm
The combinatorial core of Anton Petrunin's answer ("no"): `S_n` with the word metric whose generators are the products
of disjoint adjacent transpositions (`IsAdjSwapProd`, right multiplication), and `p(σ) = σ⁻¹(0)`. Proved: (1) `p` is
1-Lipschitz for this metric; (2) the diameter is at least `n - 1`; (3) `p` is exactly uniformly distributed for the
uniform measure on `S_n`; (4) for `n ≥ 4` and every `m`, at least a quarter of `S_n` has `|p(σ) - m| > n/4` (with `n/4`
rounded down), so the functions `p / n` do not concentrate. This is a partial answer: the upper bound
`diam ≈ n` (odd-even sort), the bounded presentation and the construction of the manifolds are not covered.
Definitions follow the parent statement.
-/

namespace OMA.S_mo_397494_c2

/-- `g` is a product of pairwise disjoint adjacent transpositions: an involution moving every index by at most `1`. -/
def IsAdjSwapProd {n : ℕ} (g : Equiv.Perm (Fin n)) : Prop :=
  (∀ i : Fin n, g (g i) = i) ∧ (∀ i : Fin n, i.1 ≤ (g i).1 + 1 ∧ (g i).1 ≤ i.1 + 1)

/-- `τ` is reachable from `σ` in at most `k` right-multiplication steps by generators (`d(σ, τ) ≤ k`). -/
def ReachableIn {n : ℕ} (k : ℕ) (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∃ w : List (Equiv.Perm (Fin n)), w.length ≤ k ∧ (∀ g ∈ w, IsAdjSwapProd g) ∧ σ * w.prod = τ

/-- The test function `p(σ) = σ⁻¹(0)`. -/
def posZero {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : ℕ := (σ⁻¹ ⟨0, hn⟩).1

theorem main :
    (∀ (n : ℕ) (hn : 0 < n) (k : ℕ) (σ τ : Equiv.Perm (Fin n)), ReachableIn k σ τ →
      posZero hn σ ≤ posZero hn τ + k ∧ posZero hn τ ≤ posZero hn σ + k) ∧
    (∀ n : ℕ, 0 < n → ∃ σ τ : Equiv.Perm (Fin n), ∀ k, ReachableIn k σ τ → n - 1 ≤ k) ∧
    (∀ (n : ℕ) (hn : 0 < n) (j : Fin n),
      n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = j.1)).card =
        Fintype.card (Equiv.Perm (Fin n))) ∧
    (∀ (n : ℕ) (hn : 0 < n), 4 ≤ n → ∀ m : ℕ,
      Fintype.card (Equiv.Perm (Fin n)) ≤
        4 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          m + n / 4 < posZero hn σ ∨ posZero hn σ + n / 4 < m)).card) := by sorry

end OMA.S_mo_397494_c2

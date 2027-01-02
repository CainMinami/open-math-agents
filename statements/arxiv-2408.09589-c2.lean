-- corrects: arxiv-2408.09589
import Mathlib

/-!
The minimum degree threshold for perfect matchings in the graph case, https://arxiv.org/abs/2408.09589
Credit: @pankajarm
A `k`-uniform hypergraph on `Fin n` is a finset `H` of `k`-element vertex sets; `codeg H S` is the number of
edges containing `S`, and `m d k n` is the least `m` such that every `k`-uniform `H` with `codeg H S ≥ m` for
all `d`-sets `S` has a perfect matching (the paper's `m_d(k,n)`). `main` proves `m 1 2 n = n / 2` for every even
`n ≥ 2`: minimum degree `n / 2` forces a perfect matching (the consequence of Dirac's theorem the abstract
cites), and some graph with minimum degree `n / 2 - 1` has no perfect matching. This is a partial answer: it
settles the graph case `k = 2, d = 1` exactly; the thresholds `m_d(k,n)` for `k ≥ 3` are not covered.
-/

namespace OMA.S_arxiv_2408_09589_c2

/-- Every edge of `H` has exactly `k` vertices. -/
def IsUniform {n : ℕ} (k : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ H, e.card = k

/-- The number of edges of `H` containing the vertex set `S` (the `|S|`-degree of `S`). -/
def codeg {n : ℕ} (H : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (H.filter fun e => S ⊆ e).card

/-- `H` has a perfect matching: pairwise disjoint edges of `H` covering every vertex. -/
def HasPerfectMatching {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ ∀ v : Fin n, ∃ e ∈ M, v ∈ e

/-- `m_d(k,n)`: the least minimum `d`-degree forcing a perfect matching in every `n`-vertex
`k`-uniform hypergraph. -/
noncomputable def m (d k n : ℕ) : ℕ :=
  sInf {t : ℕ | ∀ H : Finset (Finset (Fin n)), IsUniform k H →
    (∀ S : Finset (Fin n), S.card = d → t ≤ codeg H S) → HasPerfectMatching H}

theorem main : ∀ n : ℕ, 2 ≤ n → Even n → m 1 2 n = n / 2 := by
  sorry

end OMA.S_arxiv_2408_09589_c2

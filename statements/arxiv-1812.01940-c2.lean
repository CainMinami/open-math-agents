-- corrects: arxiv-1812.01940
import Mathlib

/-!
The Turán problem for a family of tight linear forests, https://arxiv.org/abs/1812.01940
(Jian Wang, Weihua Yang).

Question (Conjecture 1.3): "Let L_{n,k}^{(r)} be the family of all tight linear forests of order n with k edges. For k > r
and k ≡ 1 (mod r), ex_r(n; L_{n,k}^{(r)}) = max { binom(k+r-2, r), binom(n, r) - binom(n - (k-1)/r, r) }."

Partial answer: for all r ≥ 2, all k ≡ 1 (mod r) and all n ≥ k + r - 1,
(1) ex_r(n; L_{n,k}^{(r)}) ≥ max { binom(k+r-2, r), binom(n, r) - binom(n - (k-1)/r, r) }, the lower bound half of the conjecture;
(2) ex_r(n; L_{n,k}^{(r)}) ≤ binom(n, r) - binom(n - r(k-1), r), an upper bound of the same shape with r(k-1) in place
    of (k-1)/r, so that for fixed r and k the conjectured value has the right order of magnitude n^(r-1).
    Here n - r(k-1) is read as 0 when n < r(k-1), and then (2) is the trivial bound binom(n, r).
The matching upper bound max{...} for large n is not proved here (the paper says it is known for r = 2, by Ning and Wang). Both parts are routine: (1) uses the two constructions of
the Erdős Matching Conjecture named in the paper (the complete r-graph on k+r-2 vertices, and all edges meeting a
fixed set of (k-1)/r vertices), (2) uses that k disjoint edges form a tight linear forest with k edges.

Modelling: an r-graph on n vertices is a finset of r-element subsets of `Fin n`; a tight linear forest is a list of
vertex-disjoint vertex sequences of length ≥ r, whose edges are the windows of r consecutive vertices; isolated vertices
need not be listed.
The parent claimed equality for every n ≥ k + r - 1, which fails at r = 3, k = 4, n = 6 (a small n, where the lower bound
(1) is not sharp).
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1812_01940_c2

/-- The edges of the tight path with vertex sequence `l`: its windows of `r` consecutive vertices. -/
def windows {n : ℕ} (r : ℕ) (l : List (Fin n)) : List (Finset (Fin n)) :=
  (List.range (l.length + 1 - r)).map (fun i => ((l.drop i).take r).toFinset)

/-- `H` contains a tight linear forest with exactly `k` edges. -/
def ContainsForest {n : ℕ} (r k : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∃ P : List (List (Fin n)), P.flatten.Nodup ∧ (∀ p ∈ P, r ≤ p.length) ∧
    (P.map (fun p => p.length + 1 - r)).sum = k ∧ ∀ p ∈ P, ∀ e ∈ windows r p, e ∈ H

/-- The Turán number of the family of tight linear forests with `k` edges. -/
noncomputable def ex (r n k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) ∧
    ¬ ContainsForest r k H ∧ H.card = m}

theorem main : ∀ r k n : ℕ, 2 ≤ r → r < k → k % r = 1 → k + r - 1 ≤ n →
    max ((k + r - 2).choose r) (n.choose r - (n - (k - 1) / r).choose r) ≤ ex r n k ∧
      ex r n k ≤ n.choose r - (n - r * (k - 1)).choose r := by sorry

end OMA.S_arxiv_1812_01940_c2

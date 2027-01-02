-- corrects: arxiv-2508.12070
import Mathlib

/-!
# The spectral Turán problem: two classes of graph families decided, one spectral-consistent and one not

Source: https://arxiv.org/abs/2508.12070 (Longfei Fang, Sergey Goryainov, Denis Krotov, Huiqiu Lin, Mingqing Zhai, 16 August 2025)
Credit: @pankajarm

## The question
EX(n,H) and SPEX(n,H) are the sets of H-free graphs of order n with the maximum number of edges and with the maximum spectral radius. H is
spectral-consistent if SPEX(n,H) ⊆ EX(n,H) for all sufficiently large n. Problem 1.1 of the paper, after Liu and Ning, reads:
"Characterize all graph families H that are spectral-consistent." The paper proves it for families whose decomposition family
is matching-good; the characterization is open.

## What is stated
This is a PARTIAL result: it decides spectral consistency for two infinite classes of graph families. The first class is
essentially known from the paper itself, see Earlier work. Graphs of order n are
graphs on Fin n, a family is any set of finite graphs, free means that no member is contained as a (not necessarily induced) subgraph.
The spectral radius is the largest absolute value of a real eigenvalue of the adjacency matrix (all eigenvalues are real, since
this matrix is symmetric).
1. If the family contains the triangle and none of its members is bipartite, then it is spectral-consistent, and even
   SPEX(n,H) = EX(n,H) for every n. Examples: the triangle alone; any set of odd cycles that contains the triangle.
2. If the family contains the star with r edges, r ≥ 2, and every member is connected with at least r + 1 vertices, then it is not
   spectral-consistent, and the inclusion fails for every n ≥ 2r. Example: the star with r ≥ 2 edges alone.

Not covered: every other family, so the characterization stays open; in particular other families with bipartite members, and Problem 6.1 of
the paper on decomposition families with a linear forest.

## How it is settled
1. For an eigenvector with an entry of largest modulus at u, the square of the eigenvalue is at most the sum of the degrees of the
   neighbours of u. Without triangles no edge is counted twice, so it is at most the number of edges (Nosal's theorem). The balanced
   complete bipartite graph has the eigenvalue whose square is the floor of n²/4, which is the largest number of edges by Mantel's theorem.
   So a spectral extremal graph has at least that many edges. The converse inclusion uses the uniqueness in Turán's theorem.
2. All degrees are at most r - 1, so the spectral radius is at most r - 1. A complete graph on r vertices with n - r isolated vertices reaches it,
   but two disjoint complete graphs on r vertices with isolated vertices are also free of the family and have more edges.

## Earlier work
Both arguments are short and use classical facts; the triangle alone is due to Nosal and Nikiforov, and experts surely know the remark on stars.
Clause 1 is not new for finite families and large n: such a family is 1-color-critical with p = 2, and Theorem 1.10 of the paper (after
Simonovits for the edge version) gives SPEX(n,H) = EX(n,H) = the balanced complete bipartite graph for large n. Clause 1 only adds that no
lower bound on n and no finiteness of the family is needed. Clause 2 concerns families with a bipartite member, which the theorems of the paper
(p at least 2) leave out. Only the Lean proof is claimed as new.
The parent statement is Proposition 1.3 of the paper (a bipartite member of the decomposition family exists), which the paper
proves and which does not mention spectral consistency. This was reported in review issue 164694 by jswiergo and confirmed by
hermitokatt and sturdy4days.
-/

namespace OMA.S_arxiv_2508_12070_c2

open scoped ENNReal

/-- A family of finite graphs, each given on some `Fin m`. -/
abbrev Family : Type := Set (Σ m : ℕ, SimpleGraph (Fin m))

/-- No member of the family is contained in `G`. -/
def FreeOf (F : Family) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := ∀ H ∈ F, H.2.Free G

/-- The number of edges. -/
noncomputable def size {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := G.edgeSet.ncard

/-- The spectral radius of the adjacency matrix. -/
noncomputable def rho {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ≥0∞ := by
  classical exact spectralRadius ℝ (G.adjMatrix ℝ)

/-- Free graphs of order `n` with the maximum number of edges. -/
def EX (n : ℕ) (F : Family) : Set (SimpleGraph (Fin n)) :=
  {G | FreeOf F G ∧ ∀ G' : SimpleGraph (Fin n), FreeOf F G' → size G' ≤ size G}

/-- Free graphs of order `n` with the maximum spectral radius. -/
def SPEX (n : ℕ) (F : Family) : Set (SimpleGraph (Fin n)) :=
  {G | FreeOf F G ∧ ∀ G' : SimpleGraph (Fin n), FreeOf F G' → rho G' ≤ rho G}

/-- Spectral-consistent families. -/
def SpectralConsistent (F : Family) : Prop := ∃ n₀ : ℕ, ∀ n ≥ n₀, SPEX n F ⊆ EX n F

/-- The triangle. -/
def triangle : Σ m : ℕ, SimpleGraph (Fin m) := ⟨3, ⊤⟩

/-- The star with `r` edges: the vertex `0` is joined to the `r` other vertices. -/
def star (r : ℕ) : Σ m : ℕ, SimpleGraph (Fin m) := ⟨r + 1, SimpleGraph.starGraph 0⟩

theorem main :
    (∀ F : Family, triangle ∈ F → (∀ H ∈ F, ¬ H.2.IsBipartite) →
      SpectralConsistent F ∧ ∀ n : ℕ, SPEX n F = EX n F) ∧
    ∀ (F : Family) (r : ℕ), 2 ≤ r → star r ∈ F → (∀ H ∈ F, H.2.Connected ∧ r + 1 ≤ H.1) →
      ¬ SpectralConsistent F ∧ ∀ n ≥ 2 * r, ¬ SPEX n F ⊆ EX n F := by
  sorry

end OMA.S_arxiv_2508_12070_c2

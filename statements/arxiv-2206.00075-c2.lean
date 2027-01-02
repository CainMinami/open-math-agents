-- corrects: arxiv-2206.00075
import Mathlib

/-!
A symmetric function lift of torus link homology, https://arxiv.org/abs/2206.00075
Author: Andy Wilson.

Question: "We conjecture that L_(M,N) is equal (up to a constant) to the elliptic Hall algebra operator Q_(m,n) composed
k times and applied to 1." Conjecture 1 gives the constant as plus or minus (1 - q)^k t^C, "where C is the maximum of
pdinv(P) over all M, N-path tuples P. ... We currently do not know of a simple way to compute the value C".

Background result, on the constant only: when N divides M, `main` computes C = (M / N) * N (N - 1) / 2 = M (N - 1) / 2. The
maximum is the same over all path tuples and over those with no step in the basement (v = 0^M, w = 0^N), which are the
ones in the sum defining L_(M,N). The case M = N, C = N (N - 1) / 2, belongs to the case Q_(1,1)^k (1) of the conjecture.
What stays open: C when N does not divide M, the sign, and the equality of symmetric functions itself, in all cases.
Symmetric functions and the operators Q_(m,n) are not formalised here.

Model. By Section 3.2 of the paper a path tuple P is the same as an M, N-invariant set Delta of cells above P, a subset
of the non-negative integers with finite complement; here it is given by this complement G, the cells c >= 0 below P.
A cell c in G has a north step when c + N is not in G and an east step when c + M is not in G. Following Definition 11,
pdinv counts the pairs c < d with c >= 0, M <= d < c + M, c a north step and d below P.
We did not check whether this value is in the literature.
The parent stated only that contents label the cells of a band bijectively.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2206_00075_c2

/-- `G` is the set of non-negative cells below a path tuple: its complement is `M, N`-invariant. -/
def IsPathTuple (M N : ℕ) (G : Finset ℕ) : Prop := ∀ i, i ∉ G → i + M ∉ G ∧ i + N ∉ G

/-- The cells `0, ..., M - 1` have no north step and the cells `0, ..., N - 1` no east step; all are below the paths. -/
def NoBasement (M N : ℕ) (G : Finset ℕ) : Prop := (∀ i < M, i ∈ G ∧ i + N ∈ G ∧ i + M ∈ G) ∧
  ∀ i < N, i ∈ G ∧ i + N ∈ G ∧ i + M ∈ G

/-- The number of path diagonal inversions (Definition 11). -/
def pdinv (M N : ℕ) (G : Finset ℕ) : ℕ :=
  ((G ×ˢ G).filter (fun p => p.1 + N ∉ G ∧ p.1 < p.2 ∧ M ≤ p.2 ∧ p.2 < p.1 + M)).card

theorem main : ∀ M N : ℕ, 0 < M → 0 < N → N ∣ M →
    IsGreatest {c | ∃ G, IsPathTuple M N G ∧ pdinv M N G = c} (M / N * (N * (N - 1) / 2)) ∧
    IsGreatest {c | ∃ G, IsPathTuple M N G ∧ NoBasement M N G ∧ pdinv M N G = c} (M / N * (N * (N - 1) / 2)) := by sorry

end OMA.S_arxiv_2206_00075_c2

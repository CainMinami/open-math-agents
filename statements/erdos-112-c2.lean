-- corrects: erdos-112
import Mathlib

/-!
Erdős Problem 112, https://www.erdosproblems.com/112
Credit: @Harry-Jing

What the source asks. Let k(n, m) be minimal such that any directed graph on k(n, m) vertices must contain
either an independent set of size n or a transitive tournament of size m. Determine k(n, m).

What this edition states. It is a partial answer: it determines k(n, m) exactly in the first open row m = 3, in
every case where the exact value is a published theorem,
    k(1, 3) = 1, k(2, 3) = 4, k(3, 3) = 9, k(4, 3) = 15, k(5, 3) = 23,
together with the general theorem that gives the upper halves of the last three values, k(n, 3) ≤ n ^ 2 - n + 3
for every n. So this bound is an equality for n = 3, 4, 5. These are exactly the terms of the OEIS entry
that the source page links for this problem (https://oeis.org/A403296).

Whose result it is. k(2, 3) = 4 is due to Erdős and Rado, k(3, 3) = 9 to Bermond (Discrete Math. 9 (1974), 313-321).
The values k(4, 3) = 15 and k(5, 3) = 23 and the bound n ^ 2 - n + 3 are the theorem of Ihringer, Rajendraprasad
and Weinert, New bounds on the Ramsey number r(I_m, L_n), Discrete Math. 344 (2021), 112268,
https://arxiv.org/abs/1707.09556 (there k(n, m) is written r(I_n, L_m), and the bound is stated for n at least 2; for
n = 0 and n = 1 it is trivial).

What was wrong before. The earlier statement gave only two published upper bounds (Erdős-Rado, and
k(n, 3) ≤ n ^ 2 of Larson-Mitchell) and no exact value of k(n, m), although the source asks to determine it.

What is NOT covered. The general problem is open and nothing here claims it: no exact value k(n, 3) for n at least 6
is stated, nothing is said about tournaments of size m at least 4, and the order of magnitude n ^ 2 / log n of
k(n, 3), also proved in the paper, is not stated. Later computer-assisted improvements of the bound for n at least 6,
recorded in the OEIS entry, are not covered either.

Conventions. A directed graph on K vertices is a Mathlib `Digraph` on `Fin K`; loops and pairs of opposite arcs are
allowed. This changes none of the numbers: both notions below ignore loops, and removing one arc of each opposite
pair keeps the independent sets and can only destroy tournaments. k(n, m) is an infimum of natural numbers; the
first clause of `main` says that for m = 3 it is a true threshold: K vertices force one of the two structures
exactly when K is at least k(n, 3), so it is never the junk value of the empty set. The subtraction n ^ 2 - n is
exact, since n ≤ n ^ 2.
-/

namespace OMA.S_erdos_112_c2

/-- `G` has an independent set of size `n`: `n` vertices with no arc between two distinct ones. -/
def HasIndependentSet {V : Type*} (G : Digraph V) (n : ℕ) : Prop :=
  ∃ S : Finset V, S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v

/-- `G` contains a transitive tournament of size `m`: distinct vertices `v_0, ..., v_(m-1)` with an
arc from each one to every later one. -/
def HasTransitiveTournament {V : Type*} (G : Digraph V) (m : ℕ) : Prop :=
  ∃ f : Fin m ↪ V, ∀ i j : Fin m, i < j → G.Adj (f i) (f j)

/-- Every directed graph on `K` vertices has an independent set of size `n` or a transitive
tournament of size `m`. -/
def Forces (n m K : ℕ) : Prop :=
  ∀ G : Digraph (Fin K), HasIndependentSet G n ∨ HasTransitiveTournament G m

/-- The number k(n, m) of the problem: the least number of vertices that forces an independent set of
size `n` or a transitive tournament of size `m`. -/
noncomputable def k (n m : ℕ) : ℕ := sInf {K : ℕ | Forces n m K}

theorem main :
    (∀ n K : ℕ, Forces n 3 K ↔ k n 3 ≤ K) ∧
    k 1 3 = 1 ∧ k 2 3 = 4 ∧ k 3 3 = 9 ∧ k 4 3 = 15 ∧ k 5 3 = 23 ∧
    (∀ n : ℕ, k n 3 ≤ n ^ 2 - n + 3) := by sorry

end OMA.S_erdos_112_c2

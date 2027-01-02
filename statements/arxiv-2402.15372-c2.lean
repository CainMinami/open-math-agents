-- corrects: arxiv-2402.15372
import Mathlib

/-!
# The q,t-CTI and q,t-ITC polynomials of the complete split graph are equal

Source: https://arxiv.org/abs/2402.15372 (version 3), Section 6, Conjecture 6.1: F^CTI_{n,d}(q, t) =
F^ITC_{n,d}(q, t). It is the same as Conjecture 6.3: there is a bijection of the sorted recurrent
configurations that carries the pair (height, wtopple^CTI) to the pair (height, wtopple^ITC).

**What was wrong.** The statement was Proposition 5.7(b) of the source, a short fact on integer
division. The sandpile model did not appear.

**What changed.** Conjecture 6.1 is stated, by comparison of the coefficients of the two
polynomials: for each height h and each weight w, the two toppling rules have the same number of
sorted recurrent configurations.

Notes.
* The complete split graph has n + 1 clique vertices, one of which is the sink, and d independent
  vertices joined to all the clique vertices. So a clique vertex has degree n + d and an independent
  vertex has degree n + 1.
* The sink topples first and gives one grain to every other vertex. Then the unstable clique
  vertices topple together, then the unstable independent vertices, and so on (CTI). In ITC the
  independent vertices come first. Every vertex topples once if the configuration is recurrent, and
  a stable configuration is recurrent if and only if this happens (Proposition 2.1 of the source).
* `state` gives the numbers P and Q of clique and independent vertices that have toppled after r
  rounds. A clique vertex with a grains has toppled if a + 1 + P + Q ≥ n + d, and an independent
  vertex with b grains if b + 1 + P ≥ n + 1. For a vertex that has toppled before, this remains
  true, so the counts are cumulative.
* wtopple is the sum over r of r times the number of vertices that topple in the round r. There are
  at most n + d rounds, since some vertex topples in each round.
* The powers of q and t in the source are the height and wtopple minus constants that depend on n
  and d only.
* A program with these definitions gives values of Example 2.3 of the source, and the two counts
  agree for n ≤ 5, d ≤ 4 with n + d ≤ 8. If n = 0 or d = 0 the statement is true in these cases.
-/

namespace OMA.S_arxiv_2402_15372_c2

/-- Grains on the n clique vertices (without the sink) and on the d independent vertices. -/
abbrev Conf (n d : ℕ) := (Fin n → ℕ) × (Fin d → ℕ)

/-- The number of clique vertices that have toppled, if P clique vertices and Q independent ones
toppled before. -/
def cliqueCount {n d : ℕ} (c : Conf n d) (P Q : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => n + d ≤ c.1 i + 1 + P + Q).card

/-- The number of independent vertices that have toppled, if P clique vertices toppled before. -/
def indepCount {n d : ℕ} (c : Conf n d) (P : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin d => n + 1 ≤ c.2 j + 1 + P).card

/-- One round of the CTI rule: clique vertices first. -/
def roundCTI {n d : ℕ} (c : Conf n d) (s : ℕ × ℕ) : ℕ × ℕ :=
  (cliqueCount c s.1 s.2, indepCount c (cliqueCount c s.1 s.2))

/-- One round of the ITC rule: independent vertices first. -/
def roundITC {n d : ℕ} (c : Conf n d) (s : ℕ × ℕ) : ℕ × ℕ :=
  (cliqueCount c s.1 (indepCount c s.1), indepCount c s.1)

/-- The numbers of toppled vertices after r rounds. -/
def state {n d : ℕ} (round : Conf n d → ℕ × ℕ → ℕ × ℕ) (c : Conf n d) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | r + 1 => round c (state round c r)

/-- The sum over the rounds r of r times the number of vertices that topple in the round r. -/
def wtopple {n d : ℕ} (round : Conf n d → ℕ × ℕ → ℕ × ℕ) (c : Conf n d) : ℕ :=
  ∑ r ∈ Finset.range (n + d), (r + 1) *
    (((state round c (r + 1)).1 + (state round c (r + 1)).2) -
      ((state round c r).1 + (state round c r).2))

/-- Sorted recurrent configurations: stable, weakly decreasing on both parts, and every vertex
topples after the sink. -/
def SortedRec {n d : ℕ} (c : Conf n d) : Prop :=
  Antitone c.1 ∧ Antitone c.2 ∧ (∀ i, c.1 i < n + d) ∧ (∀ j, c.2 j < n + 1) ∧
    state roundCTI c (n + d) = (n, d)

/-- The total number of grains. -/
def height {n d : ℕ} (c : Conf n d) : ℕ := (∑ i, c.1 i) + ∑ j, c.2 j

/-- The pairs (height, CTI weight) and (height, ITC weight) have the same distribution on the
sorted recurrent configurations. -/
theorem main : ∀ n d h w : ℕ,
    Set.ncard {c : Conf n d | SortedRec c ∧ height c = h ∧ wtopple roundCTI c = w} =
      Set.ncard {c : Conf n d | SortedRec c ∧ height c = h ∧ wtopple roundITC c = w} := by
  sorry

end OMA.S_arxiv_2402_15372_c2

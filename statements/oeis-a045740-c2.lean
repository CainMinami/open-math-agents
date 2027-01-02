-- corrects: oeis-a045740
import Mathlib

/-!
# A045740: the number of components in all forests on n nodes on a circle equals the entry's formula, and Mathar's recurrence

Source: https://oeis.org/A045740 (OEIS Foundation, CC BY-SA 4.0).
Credit: completing edition by @pankajarm (former edition by @jleguina).

**The entry** (Emeric Deutsch), offset 1, word for word: "Number of components in all forests
on nodes on a circle." Data 1, 3, 12, 62, 370, 2397, 16345, 115376, ... Formula section, word
for word:
  Sum(k*binomial(n, k-1)*binomial(3*n-2*k-1, n-k)/(2*n-k), k=1..n)
  Conjecture D-finite with recurrence -2*(n-1)*(2*n-1) *(7912210314*n^2 +24034951267*n
  -109031255382)*a(n) +2*(-15824420628*n^4 +759853283620*n^3 -1653756416501*n^2
  -3170366114943*n +6074871939666) *a(n-1) +2*(1171007126472*n^4 -5580539787848*n^3
  -21281457754861*n^2 +151349953543323*n -205322404158756) *a(n-2) +(530118091038*n^4
  -3085109917817*n^3 -8408054715093*n^2 +76142928591932*n -101713943817720) *a(n-3)
  -15*(n-3)*(n-6) *(23736630942*n^2 +73277266499*n-235582184233)*a(n-4)=0. - R. J. Mathar,
  Jul 22 2022

**The objects.** A forest on n nodes on a circle is drawn with the nodes 0, 1, ..., n-1 in
this order around the circle and its edges as straight chords; no two edges cross (the usual
meaning in this family of entries, e.g. A054727, and in Flajolet and Noy, Analytic
combinatorics of non-crossing configurations, Discrete Math. 204 (1999), where the forests
with k components are counted; the formula's k-th term is that count). Here a chord is a pair
(i, j) of naturals with i < j < n (`chords n`); two chords (a, b), (c, d) cross iff
a < c < b < d or c < a < d < b (`NonCrossing`, which quantifies over both orders); the edge
set S gives the simple graph `graph n S` on `Fin n`; `forests n` is the finite set of chord
sets S that are noncrossing and whose graph is acyclic (Mathlib's `IsAcyclic`).
`components n` is the sum, over these forests, of the number of connected components of the
graph (Mathlib's `ConnectedComponent`, counted with `Nat.card`; an isolated node is a
component). For n = 1, ..., 6 an independent enumeration of all edge sets gives 1, 3, 12, 62,
370, 2397, the data.

**What is stated.** `a n` is the former edition's definition, word for word: the formula line
in ℚ. `main` is the conjunction of
(i) for every n ≥ 1, `components n = a n`: the named count equals the entry's formula;
(ii) Mathar's recurrence for every n ≥ 5, word for word the former edition's statement.

**What changed.** The former edition defines a(n) by the formula line and states only the
recurrence; the entry's name, the number of components in all forests on n nodes on a
circle, is not stated there. (i) adds it, so the name, the formula and the recurrence are all
stated.

**Earlier work.** (ii) is the former edition's statement; its proof (upstream main,
proofs/oeis-a045740.lean, a creative-telescoping certificate; proofs by @jleguina, PR 42638,
and @Pascallisch, PR 64002) is reused. The count behind (i)
is due to Flajolet and Noy (1999), by Lagrange inversion. The proof here is new: a recursive
decomposition of the forests at the node 0 (by its largest neighbour), the algebraic
generating functions that it gives, and a check that the series of (i) satisfies the linear
differential equation of Mathar's recurrence; no Lean proof of (i) was found (the entry has
no Lean link).
-/

namespace OMA.S_oeis_a045740_c2

open Classical

/-- The chords between the nodes 0, 1, ..., n-1 of the circle: the pairs (i, j) with i < j < n. -/
def chords (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2)

/-- No two chords of `S` cross: there are no chords (a, b), (c, d) in `S` with a < c < b < d. -/
def NonCrossing (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

/-- The simple graph on the n nodes whose edges are the chords in `S`. -/
def graph (n : ℕ) (S : Finset (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => ((u : ℕ), (v : ℕ)) ∈ S)

/-- The forests on n nodes on a circle: sets of pairwise noncrossing chords with an acyclic graph. -/
noncomputable def forests (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (chords n).powerset.filter (fun S => NonCrossing S ∧ (graph n S).IsAcyclic)

/-- The number of components in all forests on n nodes on a circle. -/
noncomputable def components (n : ℕ) : ℕ :=
  ∑ S ∈ forests n, Nat.card (graph n S).ConnectedComponent

/-- A045740(n), by the entry's formula: Sum_{k=1..n} k C(n, k-1) C(3n-2k-1, n-k) / (2n-k). -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n,
    (k : ℚ) * (n.choose (k - 1) : ℚ) * ((3 * n - 2 * k - 1).choose (n - k) : ℚ) / (2 * (n : ℚ) - k)

/-- (i) The count equals the formula for n ≥ 1; (ii) Mathar's recurrence for n ≥ 5. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (components n : ℚ) = a n) ∧
    ∀ n : ℕ, 5 ≤ n →
    -2 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) *
        (7912210314 * (n : ℚ) ^ 2 + 24034951267 * (n : ℚ) - 109031255382) * a n +
      2 * (-15824420628 * (n : ℚ) ^ 4 + 759853283620 * (n : ℚ) ^ 3 - 1653756416501 * (n : ℚ) ^ 2 -
        3170366114943 * (n : ℚ) + 6074871939666) * a (n - 1) +
      2 * (1171007126472 * (n : ℚ) ^ 4 - 5580539787848 * (n : ℚ) ^ 3 - 21281457754861 * (n : ℚ) ^ 2 +
        151349953543323 * (n : ℚ) - 205322404158756) * a (n - 2) +
      (530118091038 * (n : ℚ) ^ 4 - 3085109917817 * (n : ℚ) ^ 3 - 8408054715093 * (n : ℚ) ^ 2 +
        76142928591932 * (n : ℚ) - 101713943817720) * a (n - 3) -
      15 * ((n : ℚ) - 3) * ((n : ℚ) - 6) *
        (23736630942 * (n : ℚ) ^ 2 + 73277266499 * (n : ℚ) - 235582184233) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a045740_c2

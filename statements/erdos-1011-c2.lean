-- corrects: erdos-1011
import Mathlib

/-!
# Erdős Problem 1011: the value f_2(n) = ⌊n²/4⌋ + 1 and the lower bound f_3(n) ≥ ⌊(n-1)²/4⌋ + 2

Source: https://www.erdosproblems.com/1011 (original: [Er71], p. 98, item 3)
Credit: corrected version by @pankajarm (former edition by @neoKMS0).

The page, word for word: Let f_r(n) be minimal such that every graph on n vertices with ≥ f_r(n)
edges and chromatic number ≥ r contains a triangle. Determine f_r(n).

The slip. The former edition asked only for some f with IsLeast (forcingThresholds r n) (f r n); the
set is never empty, so f := sInf proves it and no value is determined (issue 64380, @ThomasRbr).
Here the values are explicit.

What main proves. This is a partial answer: it settles r = 2, f_2(n) = ⌊n²/4⌋ + 1 for n ≥ 2 (the
page: "Turán's theorem implies" it; upper half from Mathlib's Turán bound, lower half from the
complete bipartite Turán graph), and it proves the lower half of the Erdős–Gallai value
f_3(n) = ⌊(n-1)²/4⌋ + 2 for n ≥ 5: a triangle-free graph on n vertices with chromatic number ≥ 3
and at least ⌊(n-1)²/4⌋ + 1 edges (the complete bipartite graph on n - 1 vertices with one edge uv removed
and a new vertex joined to u and v). The upper half for r = 3 (Erdős–Gallai [Er62d]) and all
r ≥ 4 (Simonovits; Ren, Wang, Wang and Yang for f_4) are not covered.

Earlier work: the former edition's merged proof (sInf, no value); the page's credits above.
Conventions as in the former edition: simple graphs on Fin n, Set.ncard of the edge set,
SimpleGraph.chromaticNumber in ℕ∞, a triangle is a 3-clique (¬ CliqueFree 3).
-/

namespace OMA.S_erdos_1011_c2

/-- The edge counts at or above which a graph with chromatic number at least `r`
must contain a triangle. -/
def forcingThresholds (r n : ℕ) : Set ℕ :=
  {m | ∀ G : SimpleGraph (Fin n), m ≤ G.edgeSet.ncard →
    (r : ℕ∞) ≤ G.chromaticNumber → ¬ G.CliqueFree 3}

theorem main :
    (∀ n : ℕ, 2 ≤ n → IsLeast (forcingThresholds 2 n) (n ^ 2 / 4 + 1)) ∧
    (∀ n : ℕ, 5 ≤ n → ∀ m ∈ forcingThresholds 3 n, (n - 1) ^ 2 / 4 + 2 ≤ m) := by
  sorry

end OMA.S_erdos_1011_c2

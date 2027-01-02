-- corrects: mo-335606
import Mathlib

/-!
Expander graphs with many 4-cycles, https://mathoverflow.net/questions/335606
Credit: @pankajarm
This is a partial answer to "could the relation be bounded?": a sharp upper bound for the number of 4-cycles in terms of
the spectral expansion, at fixed degree. Let `G` be a `d`-regular graph on `N ≥ 1` vertices whose adjacency matrix has
norm at most `l` on the vectors of sum zero (every eigenvalue other than the trivial one `d` is at most `l` in absolute
value). Then the number of labelled 4-cycles, which is 8 times the number of 4-cycles, is at most
`d⁴ + (N - 1) l⁴ - N (2 d² - d)`.
So in a family of fixed degree with `N → ∞`, `l⁴` is at least `2 d² - d` plus the average number of labelled 4-cycles per
vertex, up to `d⁴ / N`: many 4-cycles cost expansion. Equality holds for every complete graph, where `l = 1`.
Not covered: constructions of families close to this bound. The earlier formal version used complete bipartite
graphs, whose degree is unbounded, and gave no relation between expansion and 4-cycles.
-/

namespace OMA.S_mo_335606_c2

open Finset

/-- `G` has nontrivial eigenvalues at most `l` in absolute value: `‖A x‖² ≤ l² ‖x‖²` whenever `∑ x = 0`. -/
def SpectralBound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℝ) : Prop :=
  ∀ x : V → ℝ, ∑ v, x v = 0 → ∑ v, (G.adjMatrix ℝ).mulVec x v ^ 2 ≤ l ^ 2 * ∑ v, x v ^ 2

/-- Labelled 4-cycles `(a, b, c, e)`: `a ~ b ~ c ~ e ~ a` with `a ≠ c` and `b ≠ e`. -/
def labelledFourCycles {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (V × V × V × V) :=
  univ.filter fun p => G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2.1 ∧ G.Adj p.2.2.1 p.2.2.2 ∧
    G.Adj p.2.2.2 p.1 ∧ p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ) (l : ℝ), G.IsRegularOfDegree d → SpectralBound G l →
      ((labelledFourCycles G).card : ℝ) ≤
        (d : ℝ) ^ 4 + ((Fintype.card V : ℝ) - 1) * l ^ 4 -
          (Fintype.card V : ℝ) * (2 * (d : ℝ) ^ 2 - d)) ∧
    (∀ d : ℕ, (⊤ : SimpleGraph (Fin (d + 1))).IsRegularOfDegree d ∧
      SpectralBound (⊤ : SimpleGraph (Fin (d + 1))) 1 ∧
      ((labelledFourCycles (⊤ : SimpleGraph (Fin (d + 1)))).card : ℝ) =
        (d : ℝ) ^ 4 + (((d + 1 : ℕ) : ℝ) - 1) * 1 ^ 4 - ((d + 1 : ℕ) : ℝ) * (2 * (d : ℝ) ^ 2 - d)) := by sorry

end OMA.S_mo_335606_c2

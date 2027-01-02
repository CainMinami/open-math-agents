-- corrects: arxiv-2407.02179
import Mathlib

/-!
# Local obstructions to graceful 4-colorings, https://arxiv.org/abs/2407.02179
Credit: @pankajarm

This is a partial answer: it proves a necessary local condition for a graph (planar or not) to have a
graceful 4-coloring; the complexity of deciding graceful 4-colorability of planar graphs (the open
question of Antony, Laavanya and Devi Yamini) is not covered. Definitions as in the paper (after Bi et
al.): a graceful `k`-coloring is a proper coloring `f` with colors in `{1, ..., k}` whose difference
labelling `|f u - f v|` is a proper edge coloring. `main` proves: every vertex has degree at most 3; a
vertex of degree 3 has color 1 or 4 and its neighbours carry exactly the other three colors; so the
planar graph `K_4` (all degrees 3) has no graceful 4-coloring, while the claw `K_{1,3}` has one
(colors 1, 2, 3, 4), so the degree bound is attained. Hence the problem reduces to subcubic graphs.
-/

namespace OMA.S_arxiv_2407_02179_c2

/-- `f` is a graceful `k`-coloring of `G`. -/
def IsGracefulColoring {V : Type} (G : SimpleGraph V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ v, 1 ≤ f v ∧ f v ≤ k) ∧
  (∀ u v, G.Adj u v → f u ≠ f v) ∧
  (∀ u w v, G.Adj u w → G.Adj w v → u ≠ v →
    |(f u : ℤ) - f w| ≠ |(f v : ℤ) - f w|)

theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (f : V → ℕ), IsGracefulColoring G 4 f → ∀ v : V,
        G.degree v ≤ 3 ∧
        (G.degree v = 3 → (f v = 1 ∨ f v = 4) ∧
          (G.neighborFinset v).image f = Finset.Icc 1 4 \ {f v})) ∧
    (¬ ∃ f : Fin 4 → ℕ, IsGracefulColoring (⊤ : SimpleGraph (Fin 4)) 4 f) ∧
    IsGracefulColoring (SimpleGraph.starGraph (0 : Fin 4)) 4 ![1, 2, 3, 4] := by
  sorry

end OMA.S_arxiv_2407_02179_c2

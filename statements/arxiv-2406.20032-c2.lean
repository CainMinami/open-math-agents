-- corrects: arxiv-2406.20032
import Mathlib

/-!
# A degree lower bound for the graceful chromatic number, https://arxiv.org/abs/2406.20032
Credit: @pankajarm

Partial answer: for every graph `G` on `Fin n`, a graceful `k`-colouring forces
`deg w + 1 ≤ k` at every vertex `w`; so an `r`-regular graph on at least one vertex has `χ_g(G) ≥ r + 1`
(when some graceful colouring exists). This settles only the basic lower bound `Δ + 1`; the exact value of
`χ_g` for regular graphs, the lower bound of reference [3] of Laavanya D. and Devi Yamini S.
(arXiv:2406.20032), and their complete-graph result are not covered. The colouring is modelled as
in the parent statement: colours in `{1, ..., k}`, proper, and the labels `|f u - f w|` of two
edges `uw`, `wv` with `u ≠ v` differ. The argument (labels at `w` are distinct values in
`{1, ..., k-1}`) is the standard one.
-/

namespace OMA.S_arxiv_2406_20032_c2

/-- `f` is a graceful `k`-colouring of `G` (as in the parent statement). -/
def IsGracefulColoring {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (f : Fin n → ℕ) : Prop :=
  (∀ v, 1 ≤ f v ∧ f v ≤ k) ∧
  (∀ u v, G.Adj u v → f u ≠ f v) ∧
  (∀ u w v, G.Adj u w → G.Adj w v → u ≠ v →
    |(f u : ℤ) - f w| ≠ |(f v : ℤ) - f w|)

/-- The graceful chromatic number `χ_g(G)`. -/
noncomputable def gracefulChromaticNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ f : Fin n → ℕ, IsGracefulColoring G k f}

theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (f : Fin n → ℕ),
      IsGracefulColoring G k f → ∀ w, G.degree w + 1 ≤ k) ∧
    (∀ (n r : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 0 < n →
      G.IsRegularOfDegree r → (∃ k f, IsGracefulColoring G k f) →
      r + 1 ≤ gracefulChromaticNumber G) := by
  sorry

end OMA.S_arxiv_2406_20032_c2

-- corrects: arxiv-2008.09754
import Mathlib

/-!
# Local antimagic chromatic number of spider graphs

Source: Gee-Choon Lau, Wai-Chee Shiu, and Chee-Xian Soo, *On Local Antimagic Chromatic Number of
Spider Graphs*, https://arxiv.org/abs/2008.09754v1:
- Theorem 1.2 (`\label{thm-pendant}`, specialized to spiders): every `d`-leg spider (`d ≥ 3`,
  all leg lengths `≥ 1`) satisfies `χ_{la}(G) ≥ d + 1`.
- Theorem 2.3 (`\label{thm-leglen1}`): every `d`-leg spider (`d ≥ 3`) with at least one leg of
  length `1` satisfies `χ_{la}(G) = d + 1`.
- Corollary 2.4 (`\label{cor-spider}`): every `d`-leg spider (`d ≥ 3`, all leg lengths `≥ 1`)
  satisfies `d + 1 ≤ χ_{la}(G) ≤ d + 2`.
- Theorem 2.5 (`\label{thm-legnum}`): every `d`-leg spider (`d ≥ 3`, all leg lengths `y_i ≥ 2`)
  satisfying `d(d + 1) > 2(2q - 1)` (where `q = ∑ y_i`) satisfies `χ_{la}(G) = d + 2`.

Parent formalization: `statements/arxiv-2008.09754.lean` (flagged on 2026-11-30 by the night
audit because it encoded the open conjecture that "almost all `d`-leg spiders with
`d(d+1) ≤ 2(2q-1)` have `χ_{la} = d + 1`" as "all spiders except 13").
Credit: @yhay81.

Why `arxiv-2008.09754` was flagged: it misrepresented the open conjecture in Section 5 as an
exact classification excluding 13 spiders instead of stating the paper's proved bounds and
characterizations.

This corrected edition keeps the parent's exact spider encoding (`edges`, `size`, `center`,
`endpoint`, `colors`, `labeling`, `admissible`, where edge `(i, j)` is the `(j + 1)`-st edge out
from the center on leg `i`), fixes the domain to all `d ≥ 3` spiders with leg lengths `y i ≥ 1`,
and states the four main structural theorems of Sections 1–2 (lower bound `d + 1`, exact value
`d + 1` when some leg has length `1`, general bounds `d + 1 ≤ χ_{la} ≤ d + 2`, and exact value
`d + 2` when all legs have length `≥ 2` and `d(d + 1) > 2(2q - 1)`).

Not covered: the Section 5 open conjecture, the `(2^[n], 3^[m])` spider classification (Theorem 2.7), the 3-leg spider classifications
(Sections 3–5), and the general-graph versions of Theorems 1.2 and 2.2
(for arbitrary graphs with `d` pendants / maximum degree `Δ`).
-/

namespace OMA.S_arxiv_2008_09754_c2

open scoped BigOperators

abbrev Lab (d : ℕ) := Fin d × ℕ → ℕ

def edges {d : ℕ} (y : Fin d → ℕ) : Finset (Fin d × ℕ) :=
  Finset.univ.biUnion fun i => (Finset.range (y i)).image fun j => (i, j)

def size {d : ℕ} (y : Fin d → ℕ) : ℕ := ∑ i, y i

def center {d : ℕ} (f : Lab d) : ℕ := ∑ i, f (i, 0)

def endpoint {d : ℕ} (y : Fin d → ℕ) (f : Lab d) (e : Fin d × ℕ) : ℕ :=
  if e.2 + 1 < y e.1 then f e + f (e.1, e.2 + 1) else f e

def colors {d : ℕ} (y : Fin d → ℕ) (f : Lab d) : Finset ℕ :=
  insert (center f) ((edges y).image (endpoint y f))

def labeling {d : ℕ} (y : Fin d → ℕ) (f : Lab d) : Prop :=
  Set.BijOn f (edges y : Set (Fin d × ℕ)) (Finset.Icc 1 (size y) : Finset ℕ)

def admissible {d : ℕ} (y : Fin d → ℕ) (f : Lab d) : Prop :=
  labeling y f ∧ ∀ e ∈ edges y, endpoint y f e ≠
    (if e.2 = 0 then center f else endpoint y f (e.1, e.2 - 1))

/-- Theorems 1.2 (for spiders), 2.3, Corollary 2.4, and Theorem 2.5 of arXiv:2008.09754v1. -/
theorem main :
    ∀ (d : ℕ) (y : Fin d → ℕ), 3 ≤ d → (∀ i, 1 ≤ y i) →
      (∀ f, admissible y f → d + 1 ≤ (colors y f).card) ∧
      (∃ f, admissible y f ∧ (colors y f).card ≤ d + 2) ∧
      ((∃ i, y i = 1) → ∃ f, admissible y f ∧ (colors y f).card = d + 1) ∧
      ((∀ i, 2 ≤ y i) → 2 * (2 * size y - 1) < d * (d + 1) →
        ∀ f, admissible y f → d + 2 ≤ (colors y f).card) := by
  sorry

end OMA.S_arxiv_2008_09754_c2

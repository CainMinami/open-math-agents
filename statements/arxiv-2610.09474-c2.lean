-- corrects: arxiv-2610.09474
import Mathlib

/-!
# Chromatic numbers of the monomial Cayley graphs for q of order 1, 2, 3, 4 or 6

Source: https://arxiv.org/abs/2610.09474 (*Coloring Monomial Cayley Graphs: The One-Parameter Case*).
The site asks for the paper's two conjectures: (1) `G_q` is 3-colorable for every algebraic noninteger
direction parameter `q`; (2) `G_q` is 4-colorable for every direction parameter `q`.
Credit: @pankajarm

`monCay q` is the graph of the site text: vertices are all complex numbers, and `z ∼ z'` iff
`z' - z = ± q ^ k` for some integer `k`. A root of unity has modulus one, so it is a direction parameter.

This is a background result (a known case, a partial check of conjecture 2): `main` computes the
chromatic number of `G_q` exactly when `q ^ 4 = 1` (it is 2: color `z` by the parity of
`⌊Re z⌋ + ⌊Im z⌋`) and when `q ^ 6 = 1` with `q ^ 2 ≠ 1` (it is 3: color by `⌊x⌋ + 2⌊y⌋ mod 3` in
the coordinates `z = x + y e^{iπ/3}`, and the steps contain a triangle). So conjecture 2 holds for these
eight roots of unity (those of order 1, 2, 3, 4 and 6). The paper determines the chromatic number
for every root of unity; other roots of unity are not covered here, nor is conjecture 1 (roots of unity are algebraic integers), nor conjecture 2
for any other `q`.

Earlier edition. The edition arxiv-2610.09474 (flagged 2026-11-30) states Theorem 3.1 of the paper:
transcendental `q` give bipartite graphs.
Earlier work. The paper settles all roots of unity; the colorings here are the classical ones of the square
and triangular lattices. No earlier Lean proof found (no GitHub search run: project rule for this pool).
-/

namespace OMA.S_arxiv_2610_09474_c2

/-- The monomial Cayley graph `G_q` on `(ℂ, +)`: `z ∼ z'` iff `z' - z = ± q ^ k` for some `k : ℤ`. -/
def monCay (q : ℂ) : SimpleGraph ℂ :=
  SimpleGraph.fromRel fun z z' => ∃ k : ℤ, z' - z = q ^ k ∨ z' - z = -q ^ k

theorem main : ∀ q : ℂ,
    (q ^ 4 = 1 → (monCay q).chromaticNumber = 2) ∧
    (q ^ 6 = 1 → q ^ 2 ≠ 1 → (monCay q).chromaticNumber = 3) := by
  sorry

end OMA.S_arxiv_2610_09474_c2

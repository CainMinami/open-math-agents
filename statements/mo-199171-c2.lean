-- corrects: mo-199171
import Mathlib

/-!
# Good covering of a sphere
Source: https://mathoverflow.net/questions/199171, asked by Alexey Milovanov.

The source covers the Hamming sphere `S_r(0)` of `{0,1}^n` by Hamming balls of radius `ρ < r`.
It calls a covering `S_r(0) ⊆ B_ρ(x_1) ∪ ... ∪ B_ρ(x_k)` optimal when
`|B_r| · Poly(n) ≥ k · |B_ρ|`, and, following Cohen and Frankl ("Good coverings of Hamming spaces
with spheres", Discrete Math. 56 (1985) 125-131), good when its set of centres is
`X = S_r(0) ∩ L` for a linear subspace `L` of `{0,1}^n` (over `𝔽₂`, as the asker confirms in a
comment). It asks: is there a good optimal covering of `S_r(0)`?

The earlier statement mo-199171 replaced the source's polynomial-factor notion of "optimal" by
exact minimality of the number of balls.

How `main` matches the question.
* `{0,1}^n` is `Fin n → ZMod 2` with Mathlib's `hammingDist`; linear subspaces are
  `Submodule (ZMod 2)`. `S_r(0)` is `hamSphere n r`, `B_ρ(x)` is `hamBall ρ x`, and `|B_ρ|` is
  `ballSize n ρ`, the number of points of a radius-`ρ` ball in `{0,1}^n` (the source writes
  `|B_r|`, `|B_ρ|` with no centre; all balls of one radius have the same size).
* The centre set is `X` with `x ∈ X ↔ x ∈ S_r(0) ∧ x ∈ L`; the covering condition is the source's
  `S_r(0) ⊆ ⋃_{x ∈ X} B_ρ(x)`, and `k = |X|`.
* `Poly(n)` is a function of `n` alone, so one polynomial must serve every `n`, `r`, `ρ`; it is
  written `C * n ^ c` with `C c : ℕ`. Since `1 ≤ n` whenever `ρ < r ≤ n`, a bound by some real
  polynomial in `n` is the same as a bound by some `C * n ^ c`.
* The question is read as: for every sphere (`ρ < r ≤ n`) there is a good covering that is
  optimal in this sense. `r ≤ n` only says the sphere is a sphere of `{0,1}^n`; for `r > n` it is
  empty and the claim holds trivially with `X = ∅`.

Prior work: none found for this exact question; it has no answers on MathOverflow. Related:
G. Cohen and P. Frankl, Good coverings of Hamming spaces with spheres, Discrete Math. 56 (1985)
125-131.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_199171_c2

/-- The Hamming cube `{0,1}^n`, as the `𝔽₂`-vector space `(ZMod 2)^n`. -/
abbrev Cube (n : ℕ) := Fin n → ZMod 2

/-- The Hamming sphere `S_r(0) = {u : d(u, 0) = r}` of `{0,1}^n`. -/
def hamSphere (n r : ℕ) : Finset (Cube n) :=
  Finset.univ.filter (fun u => hammingDist u 0 = r)

/-- The closed Hamming ball `B_ρ(x) = {u : d(u, x) ≤ ρ}`. -/
def hamBall {n : ℕ} (ρ : ℕ) (x : Cube n) : Finset (Cube n) :=
  Finset.univ.filter (fun u => hammingDist u x ≤ ρ)

/-- `|B_ρ|`: the number of points of a Hamming ball of radius `ρ` in `{0,1}^n` (the ball
centred at `0`; every ball of radius `ρ` has this size). -/
def ballSize (n ρ : ℕ) : ℕ := (hamBall ρ (0 : Cube n)).card

/-- There is one polynomial bound `C * n ^ c` such that for every `n` and every `ρ < r ≤ n` some
linear subspace `L` of `{0,1}^n` makes `X = S_r(0) ∩ L` the centre set of a covering of `S_r(0)`
by radius-`ρ` balls with `|X| · |B_ρ| ≤ C * n ^ c · |B_r|` (a good optimal covering). -/
theorem main : ∃ C c : ℕ, ∀ n r ρ : ℕ, ρ < r → r ≤ n →
    ∃ (L : Submodule (ZMod 2) (Cube n)) (X : Finset (Cube n)),
      (∀ x, x ∈ X ↔ x ∈ hamSphere n r ∧ x ∈ L) ∧
      hamSphere n r ⊆ X.biUnion (hamBall ρ) ∧
      X.card * ballSize n ρ ≤ C * n ^ c * ballSize n r := by
  sorry

end OMA.S_mo_199171_c2

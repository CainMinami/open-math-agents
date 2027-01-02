-- corrects: mo-414031
import Mathlib

/-!
# Parity of the Hilbert polynomial of projective hypersurfaces in arbitrary dimension

Source: https://mathoverflow.net/questions/414031
Credit: @Kay0k1, @yhay81

For a degree-`d` hypersurface `X ⊂ ℙ^N` (`N ≥ 2`), the ambient Hilbert polynomial of `ℙ^N`
is `A_N(x) = (∏_{i=1}^N (x + i)) / N!`, and the hypersurface Hilbert polynomial is
`P_{N, d}(x) = A_N(x) - A_N(x - d)`.

Whereas the parent statement `mo-414031` hardcoded only `N = 4` (threefolds in `ℙ^4`,
testing `5 - d = 0`), this corrected edition states the exact Serre-duality parity
characterization for every ambient dimension `N ≥ 2` and every `d : ℚ` with `0 < d`:
1. `N + 1 - d = 0` (the Calabi–Yau / trivial canonical bundle condition `d = N + 1`)
   holds if and only if `∀ x : ℚ, P_{N, d}(-x) = (-1)^(N - 1) * P_{N, d}(x)`.
2. In the threefold case `N = 4`, `5 - d = 0` implies `P_{4, d}(x) = (5 * x^3 + 25 * x) / 6`.

Not covered: the adjunction formula, the ideal sheaf exact sequence, or Riemannian/Calabi–Yau
metrics.
-/

namespace OMA.S_mo_414031_c2

/-- Ambient Hilbert polynomial of `ℙ^N` evaluated at `x : ℚ`. -/
def ambientHilbert (N : ℕ) (x : ℚ) : ℚ :=
  (∏ i : Fin N, (x + (i.1 + 1 : ℚ))) / (N.factorial : ℚ)

/-- Hilbert polynomial of a degree-`d` hypersurface in `ℙ^N` evaluated at `x : ℚ`. -/
def hypersurfaceHilbert (N : ℕ) (d x : ℚ) : ℚ :=
  ambientHilbert N x - ambientHilbert N (x - d)

theorem main :
    (∀ (N : ℕ), 2 ≤ N → ∀ d : ℚ, 0 < d →
      ((N + 1 : ℚ) - d = 0 ↔
        ∀ x : ℚ, hypersurfaceHilbert N d (-x) =
          (-1 : ℚ) ^ (N - 1) * hypersurfaceHilbert N d x)) ∧
    (∀ d : ℚ, (5 : ℚ) - d = 0 →
      ∀ x : ℚ, hypersurfaceHilbert 4 d x = (5 * x ^ 3 + 25 * x) / 6) := by
  sorry

end OMA.S_mo_414031_c2

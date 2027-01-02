-- corrects: mo-381019
import Mathlib

/-!
Harmonic analysis on reductive groups over ℝ, https://mathoverflow.net/questions/381019
Credit: @pankajarm

Partial answer to the claim that for split `G` the groups `G(ℝ)/Z_G(ℝ)` and `Ḡ(ℝ)` agree, tested on `G = SL_n`:
an invertible real `n × n` matrix `g` (`n ≥ 1`) is a nonzero scalar times a determinant-one matrix exactly when
`n` is odd or `det g > 0`. So for even `n` the image of `SL_n(ℝ)` in `PGL_n(ℝ) = GL_n(ℝ)/ℝ^×` is the set of
classes with positive determinant, which misses the class of `diag(1, -1, 1, ..., 1)`, although `SL_n` is split.
The other comparisons asked about (Iwasawa data, Lie algebras, root data) are not covered.
-/

namespace OMA.S_mo_381019_c2

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ g : Matrix (Fin n) (Fin n) ℝ, g.det ≠ 0 →
    ((∃ s : Matrix (Fin n) (Fin n) ℝ, s.det = 1 ∧ ∃ c : ℝ, c ≠ 0 ∧ g = c • s) ↔
      (Odd n ∨ 0 < g.det)) := by sorry

end OMA.S_mo_381019_c2

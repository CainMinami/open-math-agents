-- corrects: arxiv-1801.08071
import Mathlib

/-!
# The top cell of a polygonal decomposition of a closed surface, mod 2 and over the integers

Source: https://arxiv.org/abs/1801.08071
Credit: @pankajarm; the construction is due to Quinn Minnich and Ronald Umble.

The source builds an A-infinity-coalgebra on `H_*(X_g; Z_2)` from a polygonal decomposition
`q : P_g → X_g` and asks whether it is independent of the decomposition. Background result: for
any single-polygon decomposition, given by a word `w` in which every edge class occurs exactly
twice, the cellular boundary of the 2-cell is zero with `Z_2` coefficients (so the fundamental
class survives to `H_2(X_g; Z_2)` whatever the word); over `Z` it is zero exactly when the word is
orientable. The A-infinity operations and the invariance question itself are not covered.
-/

namespace OMA.S_arxiv_1801_08071_c2

/-- A polygon word: edge `i` of the `m`-gon is glued to edge class `(w i).1`, with orientation
`(w i).2` (`true` = along the boundary direction). -/
def IsSurfaceWord {m k : ℕ} (w : Fin m → Fin k × Bool) : Prop :=
  ∀ j : Fin k, (Finset.univ.filter fun i => (w i).1 = j).card = 2

/-- Orientable word: the two edges of each class carry opposite orientations. -/
def IsOrientableWord {m k : ℕ} (w : Fin m → Fin k × Bool) : Prop :=
  ∀ i i' : Fin m, i ≠ i' → (w i).1 = (w i').1 → (w i).2 ≠ (w i').2

/-- The cellular boundary of the single 2-cell of the quotient, with coefficients in `R`:
the signed count of the edges of each class. -/
def faceBoundary (R : Type) [Ring R] {m k : ℕ} (w : Fin m → Fin k × Bool) : Fin k → R :=
  fun j => ∑ i, if (w i).1 = j then (if (w i).2 then (1 : R) else -1) else 0

theorem main : ∀ (m k : ℕ) (w : Fin m → Fin k × Bool), IsSurfaceWord w →
    faceBoundary (ZMod 2) w = 0 ∧ (faceBoundary ℤ w = 0 ↔ IsOrientableWord w) := by
  sorry

end OMA.S_arxiv_1801_08071_c2

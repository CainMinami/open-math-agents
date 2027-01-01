-- corrects: mo-277106
import Mathlib

/-!
[MathOverflow 277106](https://mathoverflow.net/questions/277106).
Index the four rows and columns in two consecutive pairs. The two input
matrices share their right half. In each left block, the diagonal comes
from the first matrix and the off-diagonal from the second after a signed
column swap. This keeps each indeterminate exactly once, without expansion.
-/

namespace OMA.S_mo_277106_c2

open Matrix

abbrev Four := Fin 2 ⊕ Fin 2

variable {R : Type} [CommRing R]

/-- The original matrix with right blocks -I and I. -/
def M (a b c d : R) : Matrix Four Four R :=
  fromBlocks !![a, 0; 0, c] (-1) !![b, 0; 0, d] 1

/-- Superpose P with the columns of Q in the order (-Q₂, Q₁). -/
def splice (P Q : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  P + !![-Q 0 1, Q 0 0; -Q 1 1, Q 1 0]

def assemble (U V : Matrix Four Four R) : Matrix Four Four R :=
  fromBlocks (splice U.toBlocks₁₁ V.toBlocks₁₁) U.toBlocks₁₂
    (splice U.toBlocks₂₁ V.toBlocks₂₁) U.toBlocks₂₂

theorem main : ∀ (S : Type) [CommRing S] (a b c d a' b' c' d' : S),
    ∃ A : Matrix Four Four S,
      A = assemble (M a b c d) (M a' b' c' d') ∧
      A.det = (M a b c d).det + (M a' b' c' d').det ∧
      A.det = (a + b) * (c + d) + (a' + b') * (c' + d') := by sorry

end OMA.S_mo_277106_c2

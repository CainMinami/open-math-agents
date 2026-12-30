-- corrects: mo-230636
import Mathlib

/-! # The homology of the proposed direct limit of SO(p,q), with the sign misprint fixed
Source: https://mathoverflow.net/questions/230636
We test the necessary well-definedness assertion for the displayed inclusions,
even on the identity components. Block indices retain the order of the source:
new positive coordinates, old coordinates, new negative coordinates.

What was corrected (review issues #199557 and #315122): the question writes the transition map
as `A ↦ I_{p'-p} ⊕ A ⊕ (-I_{q'-q})`, and the previous edition `mo-230636` copied the `-I` block
into `extend`. Its determinant is then `(-1)^s`, so the accepted disproof refutes only the sign
(at `(p,q,r,s) = (0,0,0,1)`). The natural inclusion `SO(p,q) ↪ SO(p+r,q+s)` has `+I` on the new
negative coordinates (it preserves `-I` there as well); this edition uses `+I` in `extend`.
`form`, `SO`, `identity`, `targetForm` (which keeps its `-1`, the form on the new negative
coordinates) and `main` are unchanged.

Credit: corrected statement: @TataSatyaPratheek; the misprint was pointed out in review issue
#199557 (CydeWeys, confirmed by jswiergo and mradon1337) and #315122 (chalu72).

Not stated here: the question's main topic, the homology of the direct limit.
-/
namespace OMA.S_mo_230636_c2
abbrev Idx (p q : ℕ) := Fin p ⊕ Fin q
def form (p q : ℕ) : Matrix (Idx p q) (Idx p q) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)
abbrev SO (p q : ℕ) := {A : Matrix (Idx p q) (Idx p q) ℝ //
  A.det = 1 ∧ A.transpose * form p q * A = form p q}
def identity (p q : ℕ) : SO p q := ⟨1, by simp⟩
def extend (p q r s : ℕ) (A : Matrix (Idx p q) (Idx p q) ℝ) :
    Matrix (Fin r ⊕ (Idx p q ⊕ Fin s)) (Fin r ⊕ (Idx p q ⊕ Fin s)) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks A 0 0 1)
def targetForm (p q r s : ℕ) :
    Matrix (Fin r ⊕ (Idx p q ⊕ Fin s)) (Fin r ⊕ (Idx p q ⊕ Fin s)) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks (form p q) 0 0 (-1))
/-- Necessary well-definedness of the transition maps from signature
`(p,q)` to `(p+r,q+s)`, restricted to the identity component. -/
theorem main : ∀ (p q r s : ℕ) (A : SO p q),
    A ∈ connectedComponent (identity p q) →
    (extend p q r s A.val).det = 1 ∧
    (extend p q r s A.val).transpose * targetForm p q r s *
      extend p q r s A.val = targetForm p q r s := by sorry
end OMA.S_mo_230636_c2

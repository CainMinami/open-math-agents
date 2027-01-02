-- corrects: mo-332885
import Mathlib

/-!
# MathOverflow 332885
https://mathoverflow.net/questions/332885

对任意数域的整数环，检查全部单位根及 Dirichlet 基本单位的范数符号即可。
两组均有限，检查次数至多为单位根数加单位秩。
-/
namespace OMA.S_mo_332885_c2

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem

theorem main : ∀ (K : Type) [Field K] [NumberField K],
    (∃ x : 𝓞 K, Algebra.norm ℚ (x : K) = -1) ↔
    (∃ ζ : torsion K, Algebra.norm ℚ (ζ.val : K) < 0) ∨
    (∃ i : Fin (rank K), Algebra.norm ℚ (fundSystem K i : K) < 0) := by sorry

end OMA.S_mo_332885_c2

-- corrects: mo-439600
import Mathlib

/-!
Derived subgroup of rational points vs. rational points of derived subgroups,
https://mathoverflow.net/questions/439600
Credit: @pankajarm
The sufficient condition named in the question ("if G has simply connected derived subgroup then f
is an equality"), proved in the concrete case G = GL₂ over any field k with an element a ≠ 0 with
a² ≠ 1 (that is, every k except 𝔽₂ and 𝔽₃): SL₂(k) is perfect, the derived subgroup of GL₂(k) is
exactly the kernel of the determinant, and that kernel is exactly the image of SL₂(k) = [GL₂,GL₂](k),
so f is onto. Some hypothesis on k is needed even for GL₂: over 𝔽₂ the commutator subgroup of
GL₂(𝔽₂) ≅ S₃ has order 3 while SL₂(𝔽₂) = GL₂(𝔽₂) has order 6; that example is not proved here.
This is a partial answer: the necessary and sufficient conditions of Questions 1 and 2 (in
particular Kenta Suzuki's criterion Z_{G̃}(k) = 1 over finite fields), the fields 𝔽₂, 𝔽₃ and groups
other than GL₂ are not covered.
-/

namespace OMA.S_mo_439600_c2

open Matrix

theorem main : ∀ (F : Type) [Field F] (a : F), a ≠ 0 → a ^ 2 ≠ 1 →
    commutator (SpecialLinearGroup (Fin 2) F) = ⊤ ∧
    commutator (GL (Fin 2) F) = (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ).ker ∧
    commutator (GL (Fin 2) F) = Subgroup.map SpecialLinearGroup.toGL ⊤ := by
  sorry

end OMA.S_mo_439600_c2

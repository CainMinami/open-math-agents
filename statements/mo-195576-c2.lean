-- corrects: mo-195576
import Mathlib

/-!
Derived subgroup of rational points versus rational points of derived subgroup, https://mathoverflow.net/questions/195576
Credit: @pankajarm
This is a partial answer for G = PGL₂, the question's own example of `A_q ≠ 1`, stated there without proof: for every finite field F of odd characteristic (every q = pⁿ with p odd), the
derived subgroup of PGL₂(F) = GL₂(F)/Fˣ is a proper subgroup, because the determinant modulo squares is a surjective
homomorphism from PGL₂(F) onto Fˣ/(Fˣ)², which is trivial on commutators. So A_q ≠ 1 for all odd q (the earlier
edition treated only q = 3). PGL₂(F) is modelled as GL₂(F) modulo its center. That A_q has order exactly 2, the even
characteristic, the identification with rational points of the algebraic group, and general G are not covered.
-/

namespace OMA.S_mo_195576_c2

theorem main :
    ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
      commutator (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)) ≠ ⊤ := by sorry

end OMA.S_mo_195576_c2

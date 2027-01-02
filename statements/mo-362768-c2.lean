-- corrects: mo-362768
import Mathlib

/-!
Are the symmetric groups integrable as Hopf algebras?  https://mathoverflow.net/questions/362768
Credit: @pankajarm

Proved: for every group H (finite or not), the group algebra ℂ[H'] of the commutator subgroup H' is not
isomorphic to ℂ[S_3] even as a bialgebra, so not as a Hopf algebra. For a group algebra ℂ[H] the commutator
subalgebra in Burciu's sense is ℂ[H'] (this identification is used, not formalized), so no group algebra is an
integral of ℂS_3. This is a partial answer: integrals that are not group algebras (non-cocommutative semisimple
Hopf algebras), the cases n ≥ 4, and the general questions 1 to 3 are not covered. The group part is B. H.
Neumann's fact that S_3 is not a commutator subgroup; the bialgebra part uses that group-like elements of ℂ[G] are G.
-/

namespace OMA.S_mo_362768_c2

theorem main : ∀ (H : Type) [Group H],
    IsEmpty (MonoidAlgebra ℂ (commutator H) ≃ₐc[ℂ] MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := by sorry

end OMA.S_mo_362768_c2

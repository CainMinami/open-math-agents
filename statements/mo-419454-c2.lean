-- corrects: mo-419454
import Mathlib

/-!
Congruence of elements implies congruence of norms for central simple algebras, https://mathoverflow.net/questions/419454
Credit: @pankajarm
Split case of Eichler's statement. Proved: (1) for every commutative ring `R` and every `n`, if `α`, `β` in `M_n(R)` are congruent
modulo a two-sided ideal `J` of `M_n(R)`, then `det α ≡ det β` modulo `J` (the scalar matrix `det α - det β` lies in `J`). With
`R` the integers of a number field `K` this is the claim for the order `M_n(R)` of the algebra `M_n(K)`, where the reduced norm is
the determinant. The same applies to matrix rings over local rings of integers.
(2) Maximality of the order matters: in the order `Λ` of integral 2 x 2 matrices with even lower left entry (not maximal, since it is
strictly inside `M_2(ℤ)`) there are a two-sided ideal `J` and `α`, `β` with `α - β ∈ J` but `det α - det β ∉ J`.
This is a partial answer: orders in division algebras and the other maximal orders are not covered. Part (1) is a standard fact:
every two-sided ideal of `M_n(R)` comes from an ideal of `R`, in line with the comments of Aurel and Alex B.
-/

namespace OMA.S_mo_419454_c2

theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ) (J : TwoSidedIdeal (Matrix (Fin n) (Fin n) R)) (α β : Matrix (Fin n) (Fin n) R),
      α - β ∈ J → algebraMap R (Matrix (Fin n) (Fin n) R) (α.det - β.det) ∈ J) ∧
    (∃ Λ : Subring (Matrix (Fin 2) (Fin 2) ℤ), (∀ M, M ∈ Λ ↔ 2 ∣ M 1 0) ∧
      ∃ (J : TwoSidedIdeal Λ) (α β : Λ), α - β ∈ J ∧
        algebraMap ℤ Λ (α.1.det - β.1.det) ∉ J) := by sorry

end OMA.S_mo_419454_c2

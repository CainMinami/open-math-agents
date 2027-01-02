-- corrects: mo-317368
import Mathlib.Init

/-!
Compatible points in a tower of finite solution sets, https://mathoverflow.net/questions/317368
Credit: @pankajarm
Partial answer proving the compatibility step in Zhiyu's finite residue
field case. For an infinite tower of nonempty finite types of solutions
with arbitrary reduction maps, there is a coherent choice at every level.
No surjectivity is assumed. The theorem abstracts away the equations,
the passage from a compatible system to a ring point and the general case.
-/

namespace OMA.S_mo_317368_c2

theorem main : ∀ (X : Nat → Type) (reduce : ∀ n, X (n+1) → X n),
    (∀ n, Nonempty (X n)) →
    (∀ n, ∃ L : List (X n), ∀ x : X n, x ∈ L) →
    ∃ z : ∀ n, X n, ∀ n, reduce n (z (n+1)) = z n := by sorry

end OMA.S_mo_317368_c2

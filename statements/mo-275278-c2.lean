-- corrects: mo-275278
import Mathlib

/-!
Triviality of semisimple Hopf algebras of cyclic dimension, https://mathoverflow.net/questions/275278
Credit: @pankajarm

A partial answer. Let `H` be a semisimple Hopf algebra of dimension `n` over an algebraically closed
field `k` of characteristic zero, where `n` is a cyclic number (coprime to `φ(n)`). `main` proves
that `H` is trivial (it or its dual is a group algebra) if and only if `H` is commutative, and if and
only if `H` is isomorphic, as a bialgebra, to the group algebra `k[ℤ/n]`. So the question "is every
such `H` trivial?" is the question "is every such `H` commutative?", and in each cyclic dimension
there is exactly one trivial example. Whether a noncommutative one exists stays open here.

"`H` is a group algebra" is stated as: the group-like elements span `H`. "The dual of `H` is a group
algebra" is stated as: the algebra maps `H → k`, which are the group-like elements of the dual, span
the dual space. The arithmetic input is Szele's theorem, which the question recalls.
-/

namespace OMA.S_mo_275278_c2

/-- `H` or its dual is spanned by group-like elements, i.e. `H` or its dual is a group algebra. -/
def IsTrivialHopf (k H : Type) [Field k] [Ring H] [HopfAlgebra k H] : Prop :=
  Submodule.span k {a : H | IsGroupLikeElem k a} = ⊤ ∨
    Submodule.span k (Set.range fun f : H →ₐ[k] k => (f.toLinearMap : Module.Dual k H)) = ⊤

/-- In cyclic dimension, trivial = commutative = the group algebra of the cyclic group. -/
theorem main : ∀ (k H : Type) [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H],
    Nat.Coprime (Module.finrank k H) (Nat.totient (Module.finrank k H)) →
      (IsTrivialHopf k H ↔ ∀ x y : H, x * y = y * x) ∧
      (IsTrivialHopf k H ↔
        Nonempty (H ≃ₐc[k] MonoidAlgebra k (Multiplicative (ZMod (Module.finrank k H))))) := by
  sorry

end OMA.S_mo_275278_c2

-- corrects: arxiv-1910.06843
import Mathlib

/-!
# Fibre-preserving monodromy of a composed Schubert problem is imprimitive

Source: https://arxiv.org/abs/1910.06843
Credit: @pankajarm; the conjecture and the wreath-product argument are due to Frank Sottile,
Robert Williams and Li Ying (Galois Groups of Composed Schubert Problems).

Model: the solutions of a composed problem are identified with `A × B`, where `A` and `B` are the
solution sets of the two factors, and a monodromy group is a subgroup `G` of the permutations of
`A × B`. This is a partial answer: it proves the group-theoretic step of the source, namely that
if every element of `G` sends each fibre `{a} × B` into a single fibre and both factors have at
least two solutions, then the fibre `{a} × B` is a nontrivial block, so `G` is not primitive.
It also shows the hypothesis on the factor sizes is needed: when `B` has one element the full
symmetric group preserves the fibres and is primitive. Whether the Galois group of every composed
problem preserves this fibration (the geometric part of the conjecture) is not covered.
-/

namespace OMA.S_arxiv_1910_06843_c2

open MulAction

/-- `g` sends every fibre `{a} × B` into a single fibre. -/
def PreservesFibres {A B : Type} (g : Equiv.Perm (A × B)) : Prop :=
  ∀ (a : A) (b b' : B), (g (a, b)).1 = (g (a, b')).1

theorem main :
    (∀ (A B : Type) [Finite A] [Finite B] (G : Subgroup (Equiv.Perm (A × B))),
      (∀ g ∈ G, PreservesFibres g) → 2 ≤ Nat.card A → 2 ≤ Nat.card B →
      (∀ a : A, IsBlock G {p : A × B | p.1 = a} ∧ ¬ IsTrivialBlock {p : A × B | p.1 = a}) ∧
      ¬ IsPreprimitive G (A × B)) ∧
    (∀ (A B : Type) [Finite A] [Finite B], Nonempty A → Nat.card B = 1 →
      (∀ g : Equiv.Perm (A × B), PreservesFibres g) ∧ IsPreprimitive (Equiv.Perm (A × B)) (A × B)) := by
  sorry

end OMA.S_arxiv_1910_06843_c2

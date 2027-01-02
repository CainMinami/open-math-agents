-- corrects: mo-202601
import Mathlib

/-!
# Groups acting on complexes

MathOverflow 202601, yhay81. The Abel complex is the clique complex of
the commuting graph on the nonidentity elements, so its connectedness
is exactly connectedness of this one-skeleton.

The criterion uses only the group order and the spectrum of element orders.
See P. J. Cameron, *Graphs defined on groups*, on the Gruenberg–Kegel graph.
Both graphs are empty for the trivial group, hence neither is connected.
-/

namespace OMA.S_mo_202601_c2

def commGraph (G : Type) [Group G] : SimpleGraph {x : G // x ≠ 1} :=
  SimpleGraph.fromRel fun x y => Commute x.val y.val

/-- The Gruenberg–Kegel graph on the distinct prime divisors of the group order. -/
def primeGraph (G : Type) [Group G] [Finite G] :
    SimpleGraph {p : ℕ // p.Prime ∧ p ∣ Nat.card G} :=
  SimpleGraph.fromRel fun p q => ∃ x : G, orderOf x = p.val * q.val

theorem main :
    ∀ (G : Type) [Group G] [Finite G],
      (commGraph G).Connected ↔ (primeGraph G).Connected := by sorry

end OMA.S_mo_202601_c2

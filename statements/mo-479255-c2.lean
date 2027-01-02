-- corrects: mo-479255
import Mathlib

/-!
# Parity obstruction for Feynman graphs with even-arity vertices and oddly many external legs

Source: https://mathoverflow.net/questions/479255
Credit: @harryxo, @yhay81

The parent statement `mo-479255` only asserted an existential witness
(`∃ p arity external, ... ∧ ¬ ∃ edges, IsFeynmanGraph external edges`), which was trivially
proved by taking `p = 1`, `arity = 1`, `external = ∅` (where `e.1.1 < e.2.1` is vacuous on
`Fin 1`), never capturing the parity obstruction from the MathOverflow answer.

This corrected edition states the universal parity obstruction: for every `p : ℕ`, every
vertex-arity assignment `arity : Fin p → ℕ` with all arities even (`∀ k, Even (arity k)`),
and every finite set of external legs `external : Finset (HalfEdge arity)` of odd cardinality
(`Odd external.card`), there is no Feynman graph (`¬ ∃ edges, IsFeynmanGraph external edges`),
even without requiring `e.1.1 < e.2.1` (i.e., allowing self-loops as well as inter-vertex edges).

Not covered: the converse existence of Wick pairings when the number of remaining half-edges
is even, or graph-connectivity / symmetry-factor considerations.
-/

namespace OMA.S_mo_479255_c2

/-- Half-edges attached to `p` vertices of prescribed arities. -/
abbrev HalfEdge {p : ℕ} (arity : Fin p → ℕ) := Σ k : Fin p, Fin (arity k)

/-- A Wick pairing (`edges`) of the non-external half-edges: each non-external half-edge occurs
exactly once as an endpoint of an edge (no self-pairing of a half-edge with itself). -/
def IsWickPairing {p : ℕ} {arity : Fin p → ℕ}
    (external : Finset (HalfEdge arity))
    (edges : Finset (HalfEdge arity × HalfEdge arity)) : Prop :=
  Set.InjOn Prod.fst (↑edges : Set (HalfEdge arity × HalfEdge arity)) ∧
  Set.InjOn Prod.snd (↑edges : Set (HalfEdge arity × HalfEdge arity)) ∧
  Disjoint (edges.image Prod.fst) (edges.image Prod.snd) ∧
  edges.image Prod.fst ∪ edges.image Prod.snd = Finset.univ \ external

/-- Parity obstruction: if every vertex has even arity and the number of external legs is odd,
then no Wick pairing (and hence no Feynman graph) exists. -/
theorem main :
    ∀ (p : ℕ) (arity : Fin p → ℕ) (external : Finset (HalfEdge arity)),
      (∀ k : Fin p, Even (arity k)) →
      Odd external.card →
      ¬ ∃ edges : Finset (HalfEdge arity × HalfEdge arity),
        IsWickPairing external edges := by
  sorry

end OMA.S_mo_479255_c2

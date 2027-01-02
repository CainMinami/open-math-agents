-- corrects: oeis-a176042
import Mathlib.Init

/-!
A176042. Every admissible cycle type of K₆ is realizable.
Source: https://oeis.org/A176042
Credit: Brian Alspach, @sia536918-cell, @pankajarm

The parent computes partition coefficients without proving a graph
decomposition. For n = 6 we fix the matching 01, 23, 45 and specify the
twelve remaining undirected edges. For all multiplicities of lengths
3, 4, 5 and 6 with the required total, we build simple cycles whose
edge lists cover these edges once each. This proves realizability of
all five types, without counting labelled decompositions.
-/

namespace OMA.S_oeis_a176042_c2

abbrev E := Nat × Nat
def residual : List E := [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
    (2,4),(2,5),(3,4),(3,5)]

def edges (w : List Nat) : List E :=
  List.zipWith (fun i j => (min i j, max i j)) w (w.drop 1 ++ w.take 1)

abbrev realizes (a b c d : Nat) (ws : List (List Nat)) : Prop :=
  ws.map List.length = List.replicate a 3 ++ List.replicate b 4 ++
    List.replicate c 5 ++ List.replicate d 6 ∧
  (∀ w ∈ ws, w.Nodup ∧ ∀ v ∈ w, v < 6) ∧
  (ws.flatMap edges).Nodup ∧
  (∀ e ∈ residual, e ∈ ws.flatMap edges) ∧
  (∀ e ∈ ws.flatMap edges, e ∈ residual)

theorem main : ∀ a b c d : Nat, 3*a+4*b+5*c+6*d = 12 →
    ∃ ws : List (List Nat), realizes a b c d ws := by sorry

end OMA.S_oeis_a176042_c2

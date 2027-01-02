-- corrects: oeis-a137938
import Mathlib.Init

/-!
Crossing multiplicity in convex polygons, https://oeis.org/A137938
Credit: @pankajarm
For Graeme McRae’s A137938 we correct the parent’s noncrossing pairing.
Label vertices in cyclic order, pair (a,c) and (b,d) for a<b<c<d,
and express interior crossing by strict alternation of endpoints. A pairwise
crossing family has at most half as many diagonals as vertices. Diameters
attain the bound for even orders, and four crossings are impossible in a
hexagon. The theorem concerns the combinatorics, without counting points.
-/

namespace OMA.S_oeis_a137938_c2

abbrev Chord := Nat × Nat

def cross (p q : Chord) :=
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨
  (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

def family (n : Nat) (L : List Chord) :=
  (∀ p ∈ L, p.1+1 < p.2 ∧ p.2 < n ∧ ¬(p.1 = 0 ∧ p.2+1 = n)) ∧ L.Pairwise cross

def diameters (k : Nat) := (List.range k).map (fun i => (i,i+k))

theorem main :
    (∀ n L, family n L → 2*L.length ≤ n) ∧
    (∀ k : Nat, 2 ≤ k → family (2*k) (diameters k) ∧ (diameters k).length = k) ∧
    (∀ L, family 6 L → L.length < 4) := by sorry

end OMA.S_oeis_a137938_c2

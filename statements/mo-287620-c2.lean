-- corrects: mo-287620
import Mathlib

/-!
Corporate salesman problem, https://mathoverflow.net/questions/287620

The related Travelling Salesperson Problem with Hotel Selection (Vansteenwegen,
Souffriau and Sörensen, 2012) usually bounds daily travel time on a tour.
Here the path is open and the exact (p,q) rule applies between cities.
The final city block may be short. Hotel distinctness resets after each rest.

The subset recurrence eliminates hotels locally. Its nonemptiness decides
feasibility and its least element gives optimal cost. Use unit edge costs and
zero lodging for shortest length, or add a constant or varying hotel charge
to each incoming edge. No symmetry or positivity of costs is needed.
-/
namespace OMA.S_mo_287620_c2

variable {V R : Type} [DecidableEq V] [AddMonoid R] [LinearOrder R]

/-- After the kth city x, record both the remaining cities and the full
remaining vertex sequence. No hotel is required after the final city. -/
inductive Pattern (H : Finset V) (p q : ℕ) : ℕ → V → List V → List V → Prop
  | stop (k x) : Pattern H p q k x [] []
  | next {k x y cs w} (b : List V)
      (len : b.length = if p ∣ k then q else 0)
      (hotels : ∀ z ∈ b, z ∈ H) (distinct : b.Nodup)
      (rest : Pattern H p q (k+1) y cs w) :
      Pattern H p q k x (y :: cs) (b ++ y :: w)

def cost (d : V → V → R) (x : V) : List V → R
  | [] => 0
  | y :: w => d x y + cost d y w

/-- A nonempty city tail ensures distinct endpoints by city uniqueness. -/
def Route (G : SimpleGraph V) (C H : Finset V) (p q : ℕ)
    (x : V) (w : List V) : Prop :=
  ∃ cs : List V, cs ≠ [] ∧ (x :: cs).Nodup ∧ (x :: cs).toFinset = C ∧
    Pattern H p q 1 x cs w ∧ (x :: w).IsChain G.Adj

def blocks (H : Finset V) : ℕ → Finset (List V)
  | 0 => {[]}
  | r+1 => H.biUnion fun z => (blocks H r).image (List.cons z)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset V)
  (p q : ℕ) (d : V → V → R)

/-- Edge weights in the city graph for a gap of r hotels. -/
def legs (r : ℕ) (x y : V) : Finset R :=
  ((blocks H r).filter fun b => b.Nodup ∧ (x :: (b ++ [y])).IsChain G.Adj).image
    (fun b => cost d x (b ++ [y]))

/-- Subset DP with current city x, unvisited set S, and k cities already
visited. The recursion depth is initialized to the size of S. -/
def dp : ℕ → ℕ → V → Finset V → Finset R
  | 0, _, _, _ => {0}
  | n+1, k, x, S => S.biUnion fun y =>
      (legs G H d (if p ∣ k then q else 0) x y).biUnion fun a =>
        (dp n (k+1) y (S.erase y)).image (a + ·)

def prices (C : Finset V) : Finset R :=
  if 2 ≤ C.card then
    C.biUnion fun x => dp G H p q d (C.erase x).card 1 x (C.erase x)
  else ∅

theorem main : ∀ (V R : Type) [AddMonoid R] [LinearOrder R] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C H : Finset V)
    (p q : ℕ) (d : V → V → R),
    C ∪ H = Finset.univ → Disjoint C H → 0 < p → 0 < q →
    ((∃ x w, Route G C H p q x w) ↔ (prices G H p q d C).Nonempty) ∧
    (∀ a, a ∈ prices G H p q d C ↔ ∃ x w, Route G C H p q x w ∧ cost d x w = a) ∧
    (∀ h : (prices G H p q d C).Nonempty,
      IsLeast {a | ∃ x w, Route G C H p q x w ∧ cost d x w = a}
        ((prices G H p q d C).min' h)) := by sorry

end OMA.S_mo_287620_c2

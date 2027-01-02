-- corrects: wp-covering-problem-of-rado
import Mathlib

/-!
Covering problem of Rado, https://en.wikipedia.org/wiki/Covering_problem_of_Rado
The problem itself stays open; this is a partial answer: the upper bound `f ≤ 1/4` for the sharp constant `f`.
Question: if finitely many axis-parallel squares have union of area 1, how large a total area can one always cover
by a pairwise disjoint subfamily? `main` proves: four closed squares of side `1/2` with the common corner `(0,0)`
have union `[-1/2,1/2]^2` of area 1, while every pairwise disjoint subfamily covers area at most `1/4`; hence every
guaranteed area `c` satisfies `c ≤ 1/4`. This example is standard. Not covered: any positive lower bound (Rado's
`1/9` and later improvements) and any upper bound below `1/4`; the exact value stays open.
Model (the parent statement's, by @konradsiebor): closed squares with positive sides; squares sharing a boundary
point are not disjoint. The parent only asserted that a greatest guaranteed area exists, which holds trivially.
Credit: @pankajarm
-/

namespace OMA.S_wp_covering_problem_of_rado_c2

abbrev Plane := ℝ × ℝ

structure Square where
  corner : Plane
  side : ℝ
  side_pos : 0 < side

def Square.points (square : Square) : Set Plane :=
  Set.prod
    (Set.Icc square.corner.1 (square.corner.1 + square.side))
    (Set.Icc square.corner.2 (square.corner.2 + square.side))

noncomputable def unionArea (family : Finset Square) : ℝ :=
  (MeasureTheory.volume (⋃ square ∈ family, square.points)).toReal

/-- The selected subfamily consists of pairwise disjoint squares. -/
def PairwiseDisjointSquares (selected : Finset Square) : Prop :=
  (selected : Set Square).Pairwise (fun first second => Disjoint first.points second.points)

def GuaranteedArea (area : ℝ) : Prop :=
  ∀ family : Finset Square, unionArea family = 1 →
    ∃ selected : Finset Square, selected ⊆ family ∧ PairwiseDisjointSquares selected ∧
      area ≤ unionArea selected

theorem main :
    (∃ family : Finset Square, unionArea family = 1 ∧
      ∀ selected ⊆ family, PairwiseDisjointSquares selected → unionArea selected ≤ 1/4) ∧
    ∀ c : ℝ, GuaranteedArea c → c ≤ 1/4 := by sorry

end OMA.S_wp_covering_problem_of_rado_c2

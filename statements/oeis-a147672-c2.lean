-- corrects: oeis-a147672
import Mathlib

/-!
# A147672: the optimal time of the bridge-crossing puzzle with crossing times 1, 2, 4, ..., 2^(n-1)

Source: https://oeis.org/A147672. The entry is the BRIDGE transform of the powers of two,
a(0..3) = 0, 1, 2, 7 and a(n) = a(n-2) + 2^(n-1) + 5 for n > 3, and its comments say:

> The name comes from the puzzle "Crossing the bridge": If this puzzle is generalized to a group of
> n people who need c(0),...,c(n-1) minutes to cross the bridge, then b(n) is an upper bound for
> the optimal solution, conjectured to be optimal.

For this entry c(i) = 2^i, so the claim is that a(n) is the least total time in which n persons
with crossing times 1, 2, 4, ..., 2^(n-1) can cross. The puzzle: all persons start on one side
with the torch; a crossing takes one or two persons from the side where the torch is, together
with the torch, to the other side, and lasts as long as the slowest person in it; at the end
nobody is on the starting side. The entry's example: a(4) = 15 by the crossings
{1,2}, {1}, {4,8}, {2}, {1,2}.

What was corrected (issue #381318, after #164194, #117310, #116170): the original edition's `main`
only restated the recurrence that defines `a`, so it said nothing beyond the definition. This
edition states the entry's claim for its own sequence: `a n` is attained by a schedule and no
schedule is faster. The definition of `a` is unchanged from the original edition.
-/

namespace OMA.S_oeis_a147672_c2

/-- a(0)=0, a(1)=1, a(2)=2, a(3)=7, a(n) = a(n-2) + 2^(n-1) + 5 for n ≥ 4. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 7
  | n + 4 => a (n + 2) + 2 ^ (n + 3) + 5

/-- A position of the puzzle with persons `Fin n`: the set of persons still on the starting side,
and whether the torch is on the starting side (`true`) or on the far side (`false`). -/
abbrev Pos (n : ℕ) := Finset (Fin n) × Bool

/-- The persons on the side where the torch is. -/
def torchSide {n : ℕ} (s : Pos n) : Finset (Fin n) :=
  if s.2 then s.1 else Finset.univ \ s.1

/-- The position after the group `G` crosses with the torch. -/
def cross {n : ℕ} (s : Pos n) (G : Finset (Fin n)) : Pos n :=
  (if s.2 then s.1 \ G else s.1 ∪ G, !s.2)

/-- Person `i` needs `2 ^ i` minutes; a group crosses at the pace of its slowest member. -/
def time {n : ℕ} (G : Finset (Fin n)) : ℕ :=
  G.sup fun i => 2 ^ i.val

/-- A list of groups is a legal schedule from `s` if each group is one or two persons who are on
the torch's side at that moment. -/
def Legal {n : ℕ} : Pos n → List (Finset (Fin n)) → Prop
  | _, [] => True
  | s, G :: gs => G ⊆ torchSide s ∧ G.Nonempty ∧ G.card ≤ 2 ∧ Legal (cross s G) gs

/-- The position reached from `s` after the groups `gs` have crossed in order. -/
def final {n : ℕ} : Pos n → List (Finset (Fin n)) → Pos n
  | s, [] => s
  | s, G :: gs => final (cross s G) gs

/-- `a n` is the least total time of a legal schedule that starts with everybody and the torch on
the starting side and ends with nobody on it. -/
theorem main : ∀ n : ℕ, IsLeast {T : ℕ | ∃ gs : List (Finset (Fin n)),
    Legal (Finset.univ, true) gs ∧ (final (Finset.univ, true) gs).1 = ∅ ∧
      T = (gs.map time).sum} (a n) := by
  sorry

end OMA.S_oeis_a147672_c2

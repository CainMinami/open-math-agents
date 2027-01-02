-- corrects: oeis-a084618
import Mathlib

/-!
# A084618 : circles of area 1 packed in a circle of area n, the first nine terms proved optimal

Source: https://oeis.org/A084618
Credit: @pankajarm

## The entry

Name: "Maximum number of circles of area 1 that can be packed in a circle of area n.", offset 1, data
1, 1, 1, 2, 3, 4, 4, 5, 7, 7, 8, ... Comment: "For most values of n these are only conjectures,
supported by numerical results." Examples: "a(4)=2 because a circle of area 4 is the smallest one
covering two circles of area 1." and "a(9)=7 is the arrangement of 6 circles closely packed around
another circle. This arrangement fits into a circle that has 3*radius of smaller circles and thus 9*their
area."

## What is stated

This is a PARTIAL result: the first nine terms are proved, upper bounds included, from the real
geometric definition, and a simple bound is proved for all `n`. The unit of length is chosen so that a
disc of area 1 has radius 1; then a disc of area `A` has radius `√A`. `Packs m A` says that `m` closed
discs of radius 1 with pairwise disjoint interiors fit into the closed disc of radius `√A`.

1. For every natural number `n`, the numbers `m` with `Packs m n` have a greatest element, it is `a n`,
   and `a n ≤ n`. So the maximum in the name exists.
2. `a 1, ..., a 9` are `1, 1, 1, 2, 3, 4, 4, 5, 7`.
3. For a real number `A`, two discs fit if and only if `4 ≤ A`. This is the first example.
4. For a real number `A`, six discs fit if and only if `9 ≤ A`, and seven fit if and only if `9 ≤ A`.

Not covered: every term from `a 10` on, which includes all terms that the entry calls conjectural, and the
growth of the sequence.

## How it is settled

The centres lie in a disc of radius `√A - 1` and have distances at least 2. Among `N` points of the
plane there are two whose directions from the origin differ by an angle of at most `2π/N`, by a
pigeonhole argument relative to the first point. Their distance is then less than 2 if `√A - 1` is
small, which gives the upper bounds for `N = 3, 4, 5, 6`; for `a 9` it is applied to seven points other than
the origin. The lower bounds are explicit arrangements. The bound `a n ≤ n` compares areas.

## Earlier work

The parent `statements/oeis-a084618.lean` defines the sequence by a list of numbers and checks four
of its entries, so it says nothing about packings. This was flagged on 2026-12-13 and reported in
issue 265193 by CydeWeys. The optimal packings of up to seven equal circles in a circle are classical
and elementary; nothing here is new mathematics.
-/

namespace OMA.S_oeis_a084618_c2

/-- `m` discs of radius 1 (area 1 in suitable units) with pairwise disjoint interiors fit into a disc
of radius `√A` (area `A` in the same units). -/
def Packs (m : ℕ) (A : ℝ) : Prop :=
  ∃ c : Fin m → ℂ,
    (∀ i, Metric.closedBall (c i) 1 ⊆ Metric.closedBall (0 : ℂ) (Real.sqrt A)) ∧
    ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)

/-- A084618: the greatest number of discs of area 1 that can be packed in a disc of area `n`. -/
noncomputable def a (n : ℕ) : ℕ := sSup {m : ℕ | Packs m n}

theorem main :
    (∀ n : ℕ, IsGreatest {m : ℕ | Packs m n} (a n) ∧ a n ≤ n) ∧
    (a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 2 ∧ a 5 = 3 ∧ a 6 = 4 ∧ a 7 = 4 ∧ a 8 = 5 ∧ a 9 = 7) ∧
    (∀ A : ℝ, Packs 2 A ↔ 4 ≤ A) ∧
    (∀ A : ℝ, (Packs 6 A ↔ 9 ≤ A) ∧ (Packs 7 A ↔ 9 ≤ A)) := by
  sorry

end OMA.S_oeis_a084618_c2

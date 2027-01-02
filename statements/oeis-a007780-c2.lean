-- corrects: oeis-a007780
import Mathlib

/-!
# A007780: Losing initial configurations in 2-hole Tchuka Ruma

Source: https://oeis.org/A007780
Credit: @pankajarm

## The entry
Name: Losing initial configurations in 2-hole Tchuka Ruma.
Comment (Pab Ter, Nov 08 2005): The 2-hole Tchuka Ruma game cannot be won for the initial seeds 3^i (i>=1)
or 2*3^i (i>=0). Though a sufficient condition, this is not necessary, as can be seen from the terms a(6)=11,
a(8)=20, a(10)=30 and a(14)=168.
The recurrence a(n) = 3*a(n-2) for n>16 and a generating function are listed there as conjectures (Colin Barker,
Jan 25 2018).

## What is stated
This is a PARTIAL result towards the conjectures: it proves the comment of Pab Ter in full, from the rules of the game.

The game: two holes, left and right, and a store, the Ruma, in the cyclic order left, right, Ruma, left, ...
At the start each hole holds `n` seeds and the Ruma is empty. The player lifts all seeds of a nonempty hole and drops them
one by one in the places that follow in cyclic order (the Ruma and the lifted hole included, in their turn). If the last seed
falls in the Ruma, the player chooses again. If it falls in a hole that was not empty, all seeds of that hole are lifted
and sown in the same way. If it falls in an empty hole, the game is lost. The game is won when all seeds are in the Ruma.
The entry does not spell out the rules; these are the usual ones, and they reproduce its data as far as it is checked
in the third clause.

`Losing n` says that `n` is positive and that no sequence of choices wins from `n` seeds in each hole. The theorem says:
1. for every `i >= 0`, `3^i` is losing (the comment says `i >= 1`; `i = 0` is the first term 1 of the sequence);
2. for every `i >= 0`, `2*3^i` is losing;
3. for `n <= 200`, `n` is losing exactly when it is one of 1, 2, 3, 6, 9, 11, 18, 20, 27, 30, 54, 81, 162, 168. These are
   the first 14 terms of the entry, with the four sporadic ones 11, 20, 30 and 168 of the comment.

Not covered: whether there are losing numbers above 200 other than `3^i` and `2*3^i`. So the recurrence, the generating
function, and the absence of further sporadic terms stay open here.

## How it is settled
If a hole with `3^i` seeds is sown, the last seed falls in the same hole, which then holds `3^(i-1)` seeds, and so on down to
3 seeds, whose last one falls in the hole just emptied: lost. With `2*3^i` seeds in each hole the same descent goes down to
2 seeds in the lifted hole; after these are sown, that hole is empty and the other one holds `3^(i+1)` seeds and has to be sown
next, which is lost. The third clause is a finite search, evaluated in the kernel.

## Earlier work
The parent oeis-a007780 defines the sequence by its first 16 terms and the conjectured recurrence, and derives the conjectured
generating function from that; the game does not occur in it. This was reported by CydeWeys in review issue 267456, and
confirmed by Cameron-Lyons and eltociear. The fact about `3^i` and `2*3^i` is asserted in the entry by Pab Ter, without a
proof there; the argument is elementary.
-/

namespace OMA.S_oeis_a007780_c2

/-- The three places of the board, in the cyclic order left, right, ruma. -/
inductive Place
  | left
  | right
  | ruma

/-- The place that follows in the cyclic order. -/
def Place.next : Place → Place
  | .left => .right
  | .right => .ruma
  | .ruma => .left

/-- A position: the number of seeds in each place. -/
structure Board where
  left : ℕ
  right : ℕ
  ruma : ℕ

/-- The number of seeds in a place. -/
def Board.count (h : Board) : Place → ℕ
  | .left => h.left
  | .right => h.right
  | .ruma => h.ruma

/-- Drop one seed in a place. -/
def Board.drop (h : Board) : Place → Board
  | .left => { h with left := h.left + 1 }
  | .right => { h with right := h.right + 1 }
  | .ruma => { h with ruma := h.ruma + 1 }

/-- Take all seeds out of a place. -/
def Board.lift (h : Board) : Place → Board
  | .left => { h with left := 0 }
  | .right => { h with right := 0 }
  | .ruma => { h with ruma := 0 }

/-- Sow `s` seeds from the hand, one by one, beginning at the place after `p`. The result is the place of the last
seed and the new position. -/
def sow : ℕ → Place → Board → Place × Board
  | 0, p, h => (p, h)
  | s + 1, p, h => sow s p.next (h.drop p.next)

/-- Lift all seeds of the place `p` and sow them. -/
def sowFrom (h : Board) (p : Place) : Place × Board :=
  sow (h.count p) p (h.lift p)

/-- `Turn h p h'` says that the turn that begins with lifting the hole `p` in position `h` ends with a last seed in the
Ruma, in position `h'`. In a `relay` the last seed has fallen in a hole that was not empty, so that this hole now holds at
least 2 seeds, and the turn goes on from there. A last seed in an empty hole has no rule: the game is then lost. -/
inductive Turn : Board → Place → Board → Prop
  | stop (h : Board) (p : Place) : (sowFrom h p).1 = .ruma → Turn h p (sowFrom h p).2
  | relay (h : Board) (p : Place) (h' : Board) : (sowFrom h p).1 ≠ .ruma →
      2 ≤ (sowFrom h p).2.count (sowFrom h p).1 → Turn (sowFrom h p).2 (sowFrom h p).1 h' → Turn h p h'

/-- `Winnable h`: some sequence of choices brings all seeds to the Ruma. -/
inductive Winnable : Board → Prop
  | won (h : Board) : h.left = 0 → h.right = 0 → Winnable h
  | move (h : Board) (p : Place) (h' : Board) : p ≠ .ruma → 0 < h.count p → Turn h p h' → Winnable h' → Winnable h

/-- `n` is a term of A007780: the game with `n` seeds in each of the two holes cannot be won. -/
def Losing (n : ℕ) : Prop := 0 < n ∧ ¬ Winnable ⟨n, n, 0⟩

/-- Powers of 3 and their doubles are losing, and the losing numbers up to 200 are the terms of the entry. -/
theorem main :
    (∀ i : ℕ, Losing (3 ^ i)) ∧
    (∀ i : ℕ, Losing (2 * 3 ^ i)) ∧
    (∀ n : ℕ, n ≤ 200 →
      (Losing n ↔ n ∈ ([1, 2, 3, 6, 9, 11, 18, 20, 27, 30, 54, 81, 162, 168] : List ℕ))) := by
  sorry

end OMA.S_oeis_a007780_c2

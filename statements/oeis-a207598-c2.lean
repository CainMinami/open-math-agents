-- corrects: oeis-a207598
import Mathlib

/-!
# A207598: n X 7 binary arrays avoiding 000, 010 across and 001, 101 down, counted on the arrays

Source: https://oeis.org/A207598 (R. H. Hardin, 2012; Colin Barker, 2018)
Credit: completing edition by @pankajarm (former edition by @blakestone-x).

**The entry.** A207598: number of n X 7 0..1 arrays avoiding 0 0 0 and 0 1 0 horizontally and
0 0 1 and 1 0 1 vertically. Data 40, 1600, 9240, 30400, 75400, ... (offset 1). Barker
conjectured the g.f. 40x(1 + 35x + 41x^2 - 5x^3)/(1 - x)^5 and the order-5 recurrence; these are
the site question.

**The former edition** (statement by @blakestone-x) encodes rows as 7-bit masks and defines a(n)
by a list program: `rows 7 0 2` lists the masks without the horizontal triples 000 and 010,
`tails` lists the continuations in which each row is a subset of the row above, and a(n + 1)
counts a free first row followed by such a continuation started below the all-ones mask;
a(0) = 0 is the constant term of the generating series. It proves Barker's g.f. and recurrence
for that program. It does not define the arrays that the entry counts.

**What is stated here.** An n X 7 binary array is `A : Fin n → Fin 7 → Fin 2`. `HorizontalOk A`
says that no three horizontally consecutive entries read 0 0 0 or 0 1 0 from left to right;
`VerticalOk A` says that no three vertically consecutive entries read 0 0 1 or 1 0 1 from top to
bottom. `count n` is the number of arrays with both properties. `main` says that
`count n = a n` for every n ≥ 1 (the entry's offset; for n = 0 the empty array is the only one,
while the former edition sets a(0) = 0), and then states the former edition's theorem word for
word.
-/

namespace OMA.S_oeis_a207598_c2

/-- A mask is a width-w row, with its leftmost cell the most significant bit.
The three-bit number at position j reads one contiguous horizontal triple. -/
def rows (w p q : Nat) : List Nat :=
  (List.range (2^w)).filter fun r => (List.range (w-2)).all fun j =>
    let triple := (r >>> j) % 8
    triple != p && triple != q

/-- Vertical 001 and 101 are precisely the triples ending in 01. -/
def below (rs : List Nat) (r : Nat) : List Nat :=
  rs.filter fun s => s &&& r == s

/-- Enumerate length-h suffixes in which each row is a subset of its predecessor. -/
def tails (rs : List Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | h+1, r => (below rs r).flatMap fun s => (tails rs h s).map (s :: ·)

/-- The first row is free. Starting the suffix below an all-ones mask gives
the second row a free choice as well. Zero is the generating series offset. -/
def gridCount (w p q : Nat) : Nat → Int
  | 0 => 0
  | h+1 =>
    let rs := rows w p q
    ((rs.flatMap fun r => (tails rs h (2^w-1)).map (r :: ·)).length : Int)


def a : Nat → Int := gridCount 7 0 2

/-- No three horizontally consecutive entries read 0 0 0 or 0 1 0. -/
def HorizontalOk {n : Nat} (A : Fin n → Fin 7 → Fin 2) : Prop :=
  ∀ (i : Fin n) (j j' j'' : Fin 7), (j' : Nat) = j + 1 → (j'' : Nat) = j' + 1 →
    (A i j, A i j', A i j'') ≠ (0, 0, 0) ∧ (A i j, A i j', A i j'') ≠ (0, 1, 0)

/-- No three vertically consecutive entries read 0 0 1 or 1 0 1. -/
def VerticalOk {n : Nat} (A : Fin n → Fin 7 → Fin 2) : Prop :=
  ∀ (i i' i'' : Fin n) (j : Fin 7), (i' : Nat) = i + 1 → (i'' : Nat) = i' + 1 →
    (A i j, A i' j, A i'' j) ≠ (0, 0, 1) ∧ (A i j, A i' j, A i'' j) ≠ (1, 0, 1)

/-- A207598(n): the number of n X 7 binary arrays avoiding 0 0 0 and 0 1 0 horizontally and
0 0 1 and 1 0 1 vertically. -/
noncomputable def count (n : Nat) : Nat :=
  Set.ncard {A : Fin n → Fin 7 → Fin 2 | HorizontalOk A ∧ VerticalOk A}

theorem main :
    (∀ n : Nat, 1 ≤ n → (count n : Int) = a n) ∧
    (PowerSeries.mk a * (1-PowerSeries.X)^5 =
      40 * PowerSeries.X * (1 + 35*PowerSeries.X + 41*PowerSeries.X^2 - 5*PowerSeries.X^3)) ∧
    (∀ n : Nat, a (n+6) = 5*a (n+5) - 10*a (n+4) + 10*a (n+3) - 5*a (n+2) + a (n+1)) := by
  sorry

end OMA.S_oeis_a207598_c2

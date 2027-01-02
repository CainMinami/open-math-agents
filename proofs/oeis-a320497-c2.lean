import OMAStatements.S_oeis_a320497_c2

open OMA.S_oeis_a320497_c2
namespace Barker

/-!
Disjoint indexing of the translation lattice for counting. Each triple (o,u,v)
lists the cells o + x u + y v with nonnegative integer counters. A zero
direction has its counter fixed at zero. After the origin there are six blocks,
one for each half-open sector a A + b B with a positive and b nonnegative,
starting at A=(1,0), B=(0,1) and rotating by (p,q) ↦ (-q,p+q).
Put L=2A+B. In each block the first two rows cover b=0, the next three
cover b>0 and a≥2b (equality, excess one, larger excess), and the last
three cover a<2b (even a, odd a with 2b-a=1, remaining odd a).
This indexing uses no graph distances.
-/
abbrev Chart := Cell × Cell × Cell

def charts : List Chart := [
    ((0, 0), (0, 0), (0, 0)),
    ((1, 0), (0, 0), (0, 0)),
    ((2, 0), (1, 0), (0, 0)),
    ((2, 1), (0, 0), (2, 1)),
    ((3, 1), (0, 0), (2, 1)),
    ((4, 1), (1, 0), (2, 1)),
    ((2, 2), (0, 1), (2, 1)),
    ((1, 1), (0, 0), (2, 1)),
    ((1, 2), (0, 1), (2, 1)),
    ((0, 1), (0, 0), (0, 0)),
    ((0, 2), (0, 1), (0, 0)),
    ((-1, 3), (0, 0), (-1, 3)),
    ((-1, 4), (0, 0), (-1, 3)),
    ((-1, 5), (0, 1), (-1, 3)),
    ((-2, 4), (-1, 1), (-1, 3)),
    ((-1, 2), (0, 0), (-1, 3)),
    ((-2, 3), (-1, 1), (-1, 3)),
    ((-1, 1), (0, 0), (0, 0)),
    ((-2, 2), (-1, 1), (0, 0)),
    ((-3, 2), (0, 0), (-3, 2)),
    ((-4, 3), (0, 0), (-3, 2)),
    ((-5, 4), (-1, 1), (-3, 2)),
    ((-4, 2), (-1, 0), (-3, 2)),
    ((-2, 1), (0, 0), (-3, 2)),
    ((-3, 1), (-1, 0), (-3, 2)),
    ((-1, 0), (0, 0), (0, 0)),
    ((-2, 0), (-1, 0), (0, 0)),
    ((-2, -1), (0, 0), (-2, -1)),
    ((-3, -1), (0, 0), (-2, -1)),
    ((-4, -1), (-1, 0), (-2, -1)),
    ((-2, -2), (0, -1), (-2, -1)),
    ((-1, -1), (0, 0), (-2, -1)),
    ((-1, -2), (0, -1), (-2, -1)),
    ((0, -1), (0, 0), (0, 0)),
    ((0, -2), (0, -1), (0, 0)),
    ((1, -3), (0, 0), (1, -3)),
    ((1, -4), (0, 0), (1, -3)),
    ((1, -5), (0, -1), (1, -3)),
    ((2, -4), (1, -1), (1, -3)),
    ((1, -2), (0, 0), (1, -3)),
    ((2, -3), (1, -1), (1, -3)),
    ((1, -1), (0, 0), (0, 0)),
    ((2, -2), (1, -1), (0, 0)),
    ((3, -2), (0, 0), (3, -2)),
    ((4, -3), (0, 0), (3, -2)),
    ((5, -4), (1, -1), (3, -2)),
    ((4, -2), (1, 0), (3, -2)),
    ((2, -1), (0, 0), (3, -2)),
    ((3, -1), (1, 0), (3, -2))]

def chart (k : ℕ) : Chart := charts.getD k (0,0,0)

def pos (k x y : ℕ) : Cell :=
  (chart k).1 + x • (chart k).2.1 + y • (chart k).2.2

def valid (k x y : ℕ) : Prop :=
  ((chart k).2.1 = 0 → x = 0) ∧ ((chart k).2.2 = 0 → y = 0)

/- Distance labels for the 21 motifs at each chart origin, obtained by a
breadth-first search. Only the labels are used. The proof of their correctness
is by edge inequalities and descent, independently of the search. -/
def base : List (List ℕ) := [
    [0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4],
    [8, 8, 7, 7, 8, 9, 9, 7, 6, 6, 6, 8, 7, 9, 9, 8, 8, 6, 5, 10, 10],
    [14, 14, 13, 13, 14, 15, 15, 13, 12, 12, 12, 14, 13, 15, 15, 14, 13, 11, 11, 16, 16],
    [16, 17, 17, 15, 16, 18, 18, 18, 17, 16, 14, 16, 15, 17, 19, 19, 19, 17, 16, 18, 20],
    [22, 23, 23, 21, 22, 24, 24, 23, 22, 22, 20, 22, 21, 23, 25, 24, 24, 22, 21, 24, 26],
    [28, 29, 29, 27, 28, 30, 30, 29, 28, 28, 26, 28, 27, 29, 31, 30, 29, 27, 27, 30, 32],
    [22, 23, 23, 21, 21, 23, 24, 24, 23, 22, 20, 21, 20, 22, 25, 25, 25, 23, 22, 23, 26],
    [11, 12, 12, 10, 10, 12, 13, 13, 12, 11, 9, 10, 9, 11, 14, 14, 14, 12, 11, 12, 15],
    [17, 18, 18, 16, 16, 18, 19, 19, 18, 17, 15, 16, 15, 17, 20, 20, 20, 18, 17, 18, 21],
    [6, 7, 7, 5, 5, 7, 8, 8, 8, 6, 4, 5, 4, 6, 9, 9, 9, 8, 7, 7, 10],
    [12, 13, 13, 11, 11, 13, 14, 14, 14, 12, 10, 11, 10, 12, 15, 15, 15, 14, 13, 13, 16],
    [16, 17, 17, 16, 15, 16, 18, 18, 18, 17, 15, 15, 14, 15, 19, 19, 19, 19, 18, 16, 20],
    [22, 23, 23, 21, 21, 22, 24, 24, 24, 22, 20, 21, 20, 21, 25, 25, 25, 24, 23, 22, 26],
    [28, 29, 29, 27, 27, 28, 30, 30, 30, 28, 26, 27, 26, 27, 31, 31, 31, 30, 29, 28, 32],
    [22, 22, 23, 22, 21, 21, 23, 24, 24, 23, 21, 20, 20, 20, 24, 25, 25, 25, 24, 20, 24],
    [11, 11, 12, 11, 10, 10, 12, 13, 13, 12, 10, 9, 9, 9, 13, 14, 14, 14, 13, 10, 14],
    [17, 17, 18, 17, 16, 16, 18, 19, 19, 18, 16, 15, 15, 15, 19, 20, 20, 20, 19, 15, 19],
    [6, 6, 7, 6, 5, 5, 7, 8, 8, 7, 7, 4, 5, 4, 8, 9, 9, 9, 8, 4, 8],
    [12, 12, 13, 12, 11, 11, 13, 14, 14, 13, 13, 10, 11, 10, 14, 15, 15, 15, 14, 10, 14],
    [17, 16, 17, 17, 16, 15, 17, 18, 18, 18, 18, 15, 16, 14, 16, 17, 18, 19, 19, 13, 15],
    [22, 22, 23, 22, 21, 21, 23, 24, 24, 23, 23, 20, 21, 20, 22, 23, 24, 25, 24, 19, 21],
    [28, 28, 29, 28, 27, 27, 29, 30, 30, 29, 29, 26, 27, 26, 28, 29, 30, 31, 30, 25, 27],
    [23, 22, 23, 23, 22, 21, 22, 23, 24, 24, 24, 21, 22, 20, 21, 22, 23, 25, 25, 19, 20],
    [12, 11, 12, 12, 11, 10, 11, 12, 13, 13, 13, 10, 11, 9, 10, 11, 12, 14, 14, 8, 9],
    [18, 17, 18, 18, 17, 16, 17, 18, 19, 19, 19, 16, 17, 15, 16, 17, 18, 20, 20, 14, 15],
    [8, 7, 8, 8, 7, 6, 6, 7, 8, 9, 9, 6, 7, 5, 5, 6, 7, 9, 9, 4, 4],
    [14, 13, 14, 14, 13, 12, 12, 13, 14, 15, 15, 12, 13, 11, 11, 12, 13, 15, 15, 10, 10],
    [16, 15, 16, 17, 17, 16, 14, 15, 16, 18, 18, 17, 18, 16, 13, 14, 15, 17, 17, 15, 12],
    [22, 21, 22, 23, 23, 22, 20, 21, 22, 24, 24, 22, 23, 21, 19, 20, 21, 23, 23, 20, 18],
    [28, 27, 28, 29, 29, 28, 26, 27, 28, 30, 30, 28, 29, 27, 25, 26, 27, 29, 29, 26, 24],
    [22, 21, 21, 23, 23, 22, 20, 20, 21, 23, 24, 23, 24, 22, 19, 19, 19, 22, 22, 21, 18],
    [11, 10, 10, 12, 12, 11, 9, 9, 10, 12, 13, 12, 13, 11, 8, 8, 9, 11, 11, 10, 7],
    [17, 16, 16, 18, 18, 17, 15, 15, 16, 18, 19, 18, 19, 17, 14, 14, 14, 17, 17, 16, 13],
    [6, 5, 5, 7, 7, 6, 4, 4, 5, 7, 8, 8, 8, 7, 3, 3, 3, 6, 6, 8, 4],
    [12, 11, 11, 13, 13, 12, 10, 10, 11, 13, 14, 14, 14, 13, 9, 9, 9, 12, 12, 14, 10],
    [16, 16, 15, 17, 17, 17, 15, 14, 15, 16, 18, 18, 18, 18, 14, 14, 13, 14, 15, 19, 15],
    [22, 21, 21, 23, 23, 22, 20, 20, 21, 22, 24, 24, 24, 23, 19, 19, 19, 20, 21, 24, 20],
    [28, 27, 27, 29, 29, 28, 26, 26, 27, 28, 30, 30, 30, 29, 25, 25, 25, 26, 27, 30, 26],
    [22, 22, 21, 22, 23, 23, 21, 20, 20, 21, 23, 24, 24, 24, 20, 20, 19, 19, 20, 25, 21],
    [11, 11, 10, 11, 12, 12, 10, 9, 9, 10, 12, 13, 13, 13, 9, 9, 8, 8, 9, 14, 10],
    [17, 17, 16, 17, 18, 18, 16, 15, 15, 16, 18, 19, 19, 19, 15, 15, 14, 14, 15, 20, 16],
    [6, 6, 5, 6, 7, 7, 7, 5, 4, 5, 7, 8, 8, 8, 7, 6, 5, 3, 4, 9, 8],
    [12, 12, 11, 12, 13, 13, 13, 11, 10, 11, 13, 14, 14, 14, 12, 11, 10, 9, 10, 15, 13],
    [17, 17, 16, 16, 17, 18, 18, 16, 15, 15, 17, 18, 18, 19, 18, 17, 16, 14, 14, 20, 19],
    [22, 22, 21, 22, 23, 23, 23, 21, 20, 21, 23, 24, 24, 24, 23, 22, 21, 19, 20, 25, 24],
    [28, 28, 27, 28, 29, 29, 29, 27, 26, 27, 29, 30, 30, 30, 28, 27, 26, 25, 26, 31, 29],
    [23, 23, 22, 22, 23, 24, 24, 22, 21, 21, 22, 24, 23, 25, 24, 23, 22, 20, 20, 26, 25],
    [12, 12, 11, 11, 12, 13, 13, 11, 10, 10, 11, 13, 12, 14, 13, 12, 11, 9, 9, 15, 14],
    [18, 18, 17, 17, 18, 19, 19, 17, 16, 16, 17, 19, 18, 20, 19, 18, 17, 15, 15, 21, 20]]

def ht (k i x y : ℕ) := (base.getD k []).getD i 0 + 6*x + 16*y

def limits : List (ℕ × ℕ) := [
    (0, 0),
    (0, 0),
    (3, 0),
    (0, 1),
    (0, 1),
    (3, 1),
    (2, 0),
    (0, 1),
    (1, 1),
    (0, 0),
    (3, 0),
    (0, 1),
    (0, 1),
    (3, 1),
    (2, 0),
    (0, 1),
    (1, 1),
    (0, 0),
    (3, 0),
    (0, 1),
    (0, 1),
    (3, 1),
    (2, 0),
    (0, 1),
    (1, 1),
    (0, 0),
    (3, 0),
    (0, 1),
    (0, 1),
    (3, 1),
    (2, 0),
    (0, 1),
    (1, 1),
    (0, 0),
    (3, 0),
    (0, 1),
    (0, 1),
    (3, 1),
    (2, 0),
    (0, 1),
    (1, 1),
    (0, 0),
    (3, 0),
    (0, 1),
    (0, 1),
    (3, 1),
    (2, 0),
    (0, 1),
    (1, 1)]

def cx (k : ℕ) := (limits.getD k (0,0)).1
def cy (k : ℕ) := (limits.getD k (0,0)).2

abbrev Address := ℕ × ℕ × ℕ

/- For each k and each (x,y) in its closed rectangle, in lexicographic
order, give the seven addresses of pos k x y + steps[s]. The predicate geom
checks both the address and the direction of continuation at a boundary. -/
def jumps : List (List (List Address)) := [
    [[(0, 0, 0), (1, 0, 0), (9, 0, 0), (17, 0, 0), (25, 0, 0), (33, 0, 0), (41, 0, 0)]],
    [[(1, 0, 0), (2, 0, 0), (7, 0, 0), (9, 0, 0), (0, 0, 0), (41, 0, 0), (47, 0, 0)]],
    [[(2, 0, 0), (2, 1, 0), (3, 0, 0), (7, 0, 0), (1, 0, 0), (47, 0, 0), (48, 0, 0)], [(2, 1, 0), (2, 2, 0), (4, 0, 0), (3, 0, 0), (2, 0, 0), (48, 0, 0), (48, 1, 0)], [(2, 2, 0), (2, 3, 0), (5, 0, 0), (4, 0, 0), (2, 1, 0), (48, 1, 0), (48, 2, 0)], [(2, 3, 0), (2, 4, 0), (5, 1, 0), (5, 0, 0), (2, 2, 0), (48, 2, 0), (48, 3, 0)]],
    [[(3, 0, 0), (4, 0, 0), (6, 0, 0), (8, 0, 0), (7, 0, 0), (2, 0, 0), (2, 1, 0)], [(3, 0, 1), (4, 0, 1), (6, 0, 1), (8, 0, 1), (7, 0, 1), (5, 0, 0), (5, 1, 0)]],
    [[(4, 0, 0), (5, 0, 0), (7, 0, 1), (6, 0, 0), (3, 0, 0), (2, 1, 0), (2, 2, 0)], [(4, 0, 1), (5, 0, 1), (7, 0, 2), (6, 0, 1), (3, 0, 1), (5, 1, 0), (5, 2, 0)]],
    [[(5, 0, 0), (5, 1, 0), (3, 0, 1), (7, 0, 1), (4, 0, 0), (2, 2, 0), (2, 3, 0)], [(5, 0, 1), (5, 1, 1), (3, 0, 2), (7, 0, 2), (4, 0, 1), (5, 2, 0), (5, 3, 0)], [(5, 1, 0), (5, 2, 0), (4, 0, 1), (3, 0, 1), (5, 0, 0), (2, 3, 0), (2, 4, 0)], [(5, 1, 1), (5, 2, 1), (4, 0, 2), (3, 0, 2), (5, 0, 1), (5, 3, 0), (5, 4, 0)], [(5, 2, 0), (5, 3, 0), (5, 0, 1), (4, 0, 1), (5, 1, 0), (2, 4, 0), (2, 5, 0)], [(5, 2, 1), (5, 3, 1), (5, 0, 2), (4, 0, 2), (5, 1, 1), (5, 4, 0), (5, 5, 0)], [(5, 3, 0), (5, 4, 0), (5, 1, 1), (5, 0, 1), (5, 2, 0), (2, 5, 0), (2, 6, 0)], [(5, 3, 1), (5, 4, 1), (5, 1, 2), (5, 0, 2), (5, 2, 1), (5, 5, 0), (5, 6, 0)]],
    [[(6, 0, 0), (7, 0, 1), (6, 1, 0), (8, 1, 0), (8, 0, 0), (3, 0, 0), (4, 0, 0)], [(6, 1, 0), (8, 0, 1), (6, 2, 0), (8, 2, 0), (8, 1, 0), (6, 0, 0), (7, 0, 1)], [(6, 2, 0), (8, 1, 1), (6, 3, 0), (8, 3, 0), (8, 2, 0), (6, 1, 0), (8, 0, 1)]],
    [[(7, 0, 0), (3, 0, 0), (8, 0, 0), (10, 0, 0), (9, 0, 0), (1, 0, 0), (2, 0, 0)], [(7, 0, 1), (3, 0, 1), (8, 0, 1), (6, 1, 0), (6, 0, 0), (4, 0, 0), (5, 0, 0)]],
    [[(8, 0, 0), (6, 0, 0), (8, 1, 0), (10, 1, 0), (10, 0, 0), (7, 0, 0), (3, 0, 0)], [(8, 0, 1), (6, 0, 1), (8, 1, 1), (6, 2, 0), (6, 1, 0), (7, 0, 1), (3, 0, 1)], [(8, 1, 0), (6, 1, 0), (8, 2, 0), (10, 2, 0), (10, 1, 0), (8, 0, 0), (6, 0, 0)], [(8, 1, 1), (6, 1, 1), (8, 2, 1), (6, 3, 0), (6, 2, 0), (8, 0, 1), (6, 0, 1)]],
    [[(9, 0, 0), (7, 0, 0), (10, 0, 0), (15, 0, 0), (17, 0, 0), (0, 0, 0), (1, 0, 0)]],
    [[(10, 0, 0), (8, 0, 0), (10, 1, 0), (11, 0, 0), (15, 0, 0), (9, 0, 0), (7, 0, 0)], [(10, 1, 0), (8, 1, 0), (10, 2, 0), (12, 0, 0), (11, 0, 0), (10, 0, 0), (8, 0, 0)], [(10, 2, 0), (8, 2, 0), (10, 3, 0), (13, 0, 0), (12, 0, 0), (10, 1, 0), (8, 1, 0)], [(10, 3, 0), (8, 3, 0), (10, 4, 0), (13, 1, 0), (13, 0, 0), (10, 2, 0), (8, 2, 0)]],
    [[(11, 0, 0), (10, 1, 0), (12, 0, 0), (14, 0, 0), (16, 0, 0), (15, 0, 0), (10, 0, 0)], [(11, 0, 1), (13, 1, 0), (12, 0, 1), (14, 0, 1), (16, 0, 1), (15, 0, 1), (13, 0, 0)]],
    [[(12, 0, 0), (10, 2, 0), (13, 0, 0), (15, 0, 1), (14, 0, 0), (11, 0, 0), (10, 1, 0)], [(12, 0, 1), (13, 2, 0), (13, 0, 1), (15, 0, 2), (14, 0, 1), (11, 0, 1), (13, 1, 0)]],
    [[(13, 0, 0), (10, 3, 0), (13, 1, 0), (11, 0, 1), (15, 0, 1), (12, 0, 0), (10, 2, 0)], [(13, 0, 1), (13, 3, 0), (13, 1, 1), (11, 0, 2), (15, 0, 2), (12, 0, 1), (13, 2, 0)], [(13, 1, 0), (10, 4, 0), (13, 2, 0), (12, 0, 1), (11, 0, 1), (13, 0, 0), (10, 3, 0)], [(13, 1, 1), (13, 4, 0), (13, 2, 1), (12, 0, 2), (11, 0, 2), (13, 0, 1), (13, 3, 0)], [(13, 2, 0), (10, 5, 0), (13, 3, 0), (13, 0, 1), (12, 0, 1), (13, 1, 0), (10, 4, 0)], [(13, 2, 1), (13, 5, 0), (13, 3, 1), (13, 0, 2), (12, 0, 2), (13, 1, 1), (13, 4, 0)], [(13, 3, 0), (10, 6, 0), (13, 4, 0), (13, 1, 1), (13, 0, 1), (13, 2, 0), (10, 5, 0)], [(13, 3, 1), (13, 6, 0), (13, 4, 1), (13, 1, 2), (13, 0, 2), (13, 2, 1), (13, 5, 0)]],
    [[(14, 0, 0), (12, 0, 0), (15, 0, 1), (14, 1, 0), (16, 1, 0), (16, 0, 0), (11, 0, 0)], [(14, 1, 0), (15, 0, 1), (16, 0, 1), (14, 2, 0), (16, 2, 0), (16, 1, 0), (14, 0, 0)], [(14, 2, 0), (16, 0, 1), (16, 1, 1), (14, 3, 0), (16, 3, 0), (16, 2, 0), (14, 1, 0)]],
    [[(15, 0, 0), (10, 0, 0), (11, 0, 0), (16, 0, 0), (18, 0, 0), (17, 0, 0), (9, 0, 0)], [(15, 0, 1), (13, 0, 0), (11, 0, 1), (16, 0, 1), (14, 1, 0), (14, 0, 0), (12, 0, 0)]],
    [[(16, 0, 0), (11, 0, 0), (14, 0, 0), (16, 1, 0), (18, 1, 0), (18, 0, 0), (15, 0, 0)], [(16, 0, 1), (11, 0, 1), (14, 0, 1), (16, 1, 1), (14, 2, 0), (14, 1, 0), (15, 0, 1)], [(16, 1, 0), (14, 0, 0), (14, 1, 0), (16, 2, 0), (18, 2, 0), (18, 1, 0), (16, 0, 0)], [(16, 1, 1), (14, 0, 1), (14, 1, 1), (16, 2, 1), (14, 3, 0), (14, 2, 0), (16, 0, 1)]],
    [[(17, 0, 0), (9, 0, 0), (15, 0, 0), (18, 0, 0), (23, 0, 0), (25, 0, 0), (0, 0, 0)]],
    [[(18, 0, 0), (15, 0, 0), (16, 0, 0), (18, 1, 0), (19, 0, 0), (23, 0, 0), (17, 0, 0)], [(18, 1, 0), (16, 0, 0), (16, 1, 0), (18, 2, 0), (20, 0, 0), (19, 0, 0), (18, 0, 0)], [(18, 2, 0), (16, 1, 0), (16, 2, 0), (18, 3, 0), (21, 0, 0), (20, 0, 0), (18, 1, 0)], [(18, 3, 0), (16, 2, 0), (16, 3, 0), (18, 4, 0), (21, 1, 0), (21, 0, 0), (18, 2, 0)]],
    [[(19, 0, 0), (18, 0, 0), (18, 1, 0), (20, 0, 0), (22, 0, 0), (24, 0, 0), (23, 0, 0)], [(19, 0, 1), (21, 0, 0), (21, 1, 0), (20, 0, 1), (22, 0, 1), (24, 0, 1), (23, 0, 1)]],
    [[(20, 0, 0), (18, 1, 0), (18, 2, 0), (21, 0, 0), (23, 0, 1), (22, 0, 0), (19, 0, 0)], [(20, 0, 1), (21, 1, 0), (21, 2, 0), (21, 0, 1), (23, 0, 2), (22, 0, 1), (19, 0, 1)]],
    [[(21, 0, 0), (18, 2, 0), (18, 3, 0), (21, 1, 0), (19, 0, 1), (23, 0, 1), (20, 0, 0)], [(21, 0, 1), (21, 2, 0), (21, 3, 0), (21, 1, 1), (19, 0, 2), (23, 0, 2), (20, 0, 1)], [(21, 1, 0), (18, 3, 0), (18, 4, 0), (21, 2, 0), (20, 0, 1), (19, 0, 1), (21, 0, 0)], [(21, 1, 1), (21, 3, 0), (21, 4, 0), (21, 2, 1), (20, 0, 2), (19, 0, 2), (21, 0, 1)], [(21, 2, 0), (18, 4, 0), (18, 5, 0), (21, 3, 0), (21, 0, 1), (20, 0, 1), (21, 1, 0)], [(21, 2, 1), (21, 4, 0), (21, 5, 0), (21, 3, 1), (21, 0, 2), (20, 0, 2), (21, 1, 1)], [(21, 3, 0), (18, 5, 0), (18, 6, 0), (21, 4, 0), (21, 1, 1), (21, 0, 1), (21, 2, 0)], [(21, 3, 1), (21, 5, 0), (21, 6, 0), (21, 4, 1), (21, 1, 2), (21, 0, 2), (21, 2, 1)]],
    [[(22, 0, 0), (19, 0, 0), (20, 0, 0), (23, 0, 1), (22, 1, 0), (24, 1, 0), (24, 0, 0)], [(22, 1, 0), (22, 0, 0), (23, 0, 1), (24, 0, 1), (22, 2, 0), (24, 2, 0), (24, 1, 0)], [(22, 2, 0), (22, 1, 0), (24, 0, 1), (24, 1, 1), (22, 3, 0), (24, 3, 0), (24, 2, 0)]],
    [[(23, 0, 0), (17, 0, 0), (18, 0, 0), (19, 0, 0), (24, 0, 0), (26, 0, 0), (25, 0, 0)], [(23, 0, 1), (20, 0, 0), (21, 0, 0), (19, 0, 1), (24, 0, 1), (22, 1, 0), (22, 0, 0)]],
    [[(24, 0, 0), (23, 0, 0), (19, 0, 0), (22, 0, 0), (24, 1, 0), (26, 1, 0), (26, 0, 0)], [(24, 0, 1), (23, 0, 1), (19, 0, 1), (22, 0, 1), (24, 1, 1), (22, 2, 0), (22, 1, 0)], [(24, 1, 0), (24, 0, 0), (22, 0, 0), (22, 1, 0), (24, 2, 0), (26, 2, 0), (26, 1, 0)], [(24, 1, 1), (24, 0, 1), (22, 0, 1), (22, 1, 1), (24, 2, 1), (22, 3, 0), (22, 2, 0)]],
    [[(25, 0, 0), (0, 0, 0), (17, 0, 0), (23, 0, 0), (26, 0, 0), (31, 0, 0), (33, 0, 0)]],
    [[(26, 0, 0), (25, 0, 0), (23, 0, 0), (24, 0, 0), (26, 1, 0), (27, 0, 0), (31, 0, 0)], [(26, 1, 0), (26, 0, 0), (24, 0, 0), (24, 1, 0), (26, 2, 0), (28, 0, 0), (27, 0, 0)], [(26, 2, 0), (26, 1, 0), (24, 1, 0), (24, 2, 0), (26, 3, 0), (29, 0, 0), (28, 0, 0)], [(26, 3, 0), (26, 2, 0), (24, 2, 0), (24, 3, 0), (26, 4, 0), (29, 1, 0), (29, 0, 0)]],
    [[(27, 0, 0), (31, 0, 0), (26, 0, 0), (26, 1, 0), (28, 0, 0), (30, 0, 0), (32, 0, 0)], [(27, 0, 1), (31, 0, 1), (29, 0, 0), (29, 1, 0), (28, 0, 1), (30, 0, 1), (32, 0, 1)]],
    [[(28, 0, 0), (27, 0, 0), (26, 1, 0), (26, 2, 0), (29, 0, 0), (31, 0, 1), (30, 0, 0)], [(28, 0, 1), (27, 0, 1), (29, 1, 0), (29, 2, 0), (29, 0, 1), (31, 0, 2), (30, 0, 1)]],
    [[(29, 0, 0), (28, 0, 0), (26, 2, 0), (26, 3, 0), (29, 1, 0), (27, 0, 1), (31, 0, 1)], [(29, 0, 1), (28, 0, 1), (29, 2, 0), (29, 3, 0), (29, 1, 1), (27, 0, 2), (31, 0, 2)], [(29, 1, 0), (29, 0, 0), (26, 3, 0), (26, 4, 0), (29, 2, 0), (28, 0, 1), (27, 0, 1)], [(29, 1, 1), (29, 0, 1), (29, 3, 0), (29, 4, 0), (29, 2, 1), (28, 0, 2), (27, 0, 2)], [(29, 2, 0), (29, 1, 0), (26, 4, 0), (26, 5, 0), (29, 3, 0), (29, 0, 1), (28, 0, 1)], [(29, 2, 1), (29, 1, 1), (29, 4, 0), (29, 5, 0), (29, 3, 1), (29, 0, 2), (28, 0, 2)], [(29, 3, 0), (29, 2, 0), (26, 5, 0), (26, 6, 0), (29, 4, 0), (29, 1, 1), (29, 0, 1)], [(29, 3, 1), (29, 2, 1), (29, 5, 0), (29, 6, 0), (29, 4, 1), (29, 1, 2), (29, 0, 2)]],
    [[(30, 0, 0), (32, 0, 0), (27, 0, 0), (28, 0, 0), (31, 0, 1), (30, 1, 0), (32, 1, 0)], [(30, 1, 0), (32, 1, 0), (30, 0, 0), (31, 0, 1), (32, 0, 1), (30, 2, 0), (32, 2, 0)], [(30, 2, 0), (32, 2, 0), (30, 1, 0), (32, 0, 1), (32, 1, 1), (30, 3, 0), (32, 3, 0)]],
    [[(31, 0, 0), (33, 0, 0), (25, 0, 0), (26, 0, 0), (27, 0, 0), (32, 0, 0), (34, 0, 0)], [(31, 0, 1), (30, 0, 0), (28, 0, 0), (29, 0, 0), (27, 0, 1), (32, 0, 1), (30, 1, 0)]],
    [[(32, 0, 0), (34, 0, 0), (31, 0, 0), (27, 0, 0), (30, 0, 0), (32, 1, 0), (34, 1, 0)], [(32, 0, 1), (30, 1, 0), (31, 0, 1), (27, 0, 1), (30, 0, 1), (32, 1, 1), (30, 2, 0)], [(32, 1, 0), (34, 1, 0), (32, 0, 0), (30, 0, 0), (30, 1, 0), (32, 2, 0), (34, 2, 0)], [(32, 1, 1), (30, 2, 0), (32, 0, 1), (30, 0, 1), (30, 1, 1), (32, 2, 1), (30, 3, 0)]],
    [[(33, 0, 0), (41, 0, 0), (0, 0, 0), (25, 0, 0), (31, 0, 0), (34, 0, 0), (39, 0, 0)]],
    [[(34, 0, 0), (39, 0, 0), (33, 0, 0), (31, 0, 0), (32, 0, 0), (34, 1, 0), (35, 0, 0)], [(34, 1, 0), (35, 0, 0), (34, 0, 0), (32, 0, 0), (32, 1, 0), (34, 2, 0), (36, 0, 0)], [(34, 2, 0), (36, 0, 0), (34, 1, 0), (32, 1, 0), (32, 2, 0), (34, 3, 0), (37, 0, 0)], [(34, 3, 0), (37, 0, 0), (34, 2, 0), (32, 2, 0), (32, 3, 0), (34, 4, 0), (37, 1, 0)]],
    [[(35, 0, 0), (40, 0, 0), (39, 0, 0), (34, 0, 0), (34, 1, 0), (36, 0, 0), (38, 0, 0)], [(35, 0, 1), (40, 0, 1), (39, 0, 1), (37, 0, 0), (37, 1, 0), (36, 0, 1), (38, 0, 1)]],
    [[(36, 0, 0), (38, 0, 0), (35, 0, 0), (34, 1, 0), (34, 2, 0), (37, 0, 0), (39, 0, 1)], [(36, 0, 1), (38, 0, 1), (35, 0, 1), (37, 1, 0), (37, 2, 0), (37, 0, 1), (39, 0, 2)]],
    [[(37, 0, 0), (39, 0, 1), (36, 0, 0), (34, 2, 0), (34, 3, 0), (37, 1, 0), (35, 0, 1)], [(37, 0, 1), (39, 0, 2), (36, 0, 1), (37, 2, 0), (37, 3, 0), (37, 1, 1), (35, 0, 2)], [(37, 1, 0), (35, 0, 1), (37, 0, 0), (34, 3, 0), (34, 4, 0), (37, 2, 0), (36, 0, 1)], [(37, 1, 1), (35, 0, 2), (37, 0, 1), (37, 3, 0), (37, 4, 0), (37, 2, 1), (36, 0, 2)], [(37, 2, 0), (36, 0, 1), (37, 1, 0), (34, 4, 0), (34, 5, 0), (37, 3, 0), (37, 0, 1)], [(37, 2, 1), (36, 0, 2), (37, 1, 1), (37, 4, 0), (37, 5, 0), (37, 3, 1), (37, 0, 2)], [(37, 3, 0), (37, 0, 1), (37, 2, 0), (34, 5, 0), (34, 6, 0), (37, 4, 0), (37, 1, 1)], [(37, 3, 1), (37, 0, 2), (37, 2, 1), (37, 5, 0), (37, 6, 0), (37, 4, 1), (37, 1, 2)]],
    [[(38, 0, 0), (40, 1, 0), (40, 0, 0), (35, 0, 0), (36, 0, 0), (39, 0, 1), (38, 1, 0)], [(38, 1, 0), (40, 2, 0), (40, 1, 0), (38, 0, 0), (39, 0, 1), (40, 0, 1), (38, 2, 0)], [(38, 2, 0), (40, 3, 0), (40, 2, 0), (38, 1, 0), (40, 0, 1), (40, 1, 1), (38, 3, 0)]],
    [[(39, 0, 0), (42, 0, 0), (41, 0, 0), (33, 0, 0), (34, 0, 0), (35, 0, 0), (40, 0, 0)], [(39, 0, 1), (38, 1, 0), (38, 0, 0), (36, 0, 0), (37, 0, 0), (35, 0, 1), (40, 0, 1)]],
    [[(40, 0, 0), (42, 1, 0), (42, 0, 0), (39, 0, 0), (35, 0, 0), (38, 0, 0), (40, 1, 0)], [(40, 0, 1), (38, 2, 0), (38, 1, 0), (39, 0, 1), (35, 0, 1), (38, 0, 1), (40, 1, 1)], [(40, 1, 0), (42, 2, 0), (42, 1, 0), (40, 0, 0), (38, 0, 0), (38, 1, 0), (40, 2, 0)], [(40, 1, 1), (38, 3, 0), (38, 2, 0), (40, 0, 1), (38, 0, 1), (38, 1, 1), (40, 2, 1)]],
    [[(41, 0, 0), (47, 0, 0), (1, 0, 0), (0, 0, 0), (33, 0, 0), (39, 0, 0), (42, 0, 0)]],
    [[(42, 0, 0), (43, 0, 0), (47, 0, 0), (41, 0, 0), (39, 0, 0), (40, 0, 0), (42, 1, 0)], [(42, 1, 0), (44, 0, 0), (43, 0, 0), (42, 0, 0), (40, 0, 0), (40, 1, 0), (42, 2, 0)], [(42, 2, 0), (45, 0, 0), (44, 0, 0), (42, 1, 0), (40, 1, 0), (40, 2, 0), (42, 3, 0)], [(42, 3, 0), (45, 1, 0), (45, 0, 0), (42, 2, 0), (40, 2, 0), (40, 3, 0), (42, 4, 0)]],
    [[(43, 0, 0), (46, 0, 0), (48, 0, 0), (47, 0, 0), (42, 0, 0), (42, 1, 0), (44, 0, 0)], [(43, 0, 1), (46, 0, 1), (48, 0, 1), (47, 0, 1), (45, 0, 0), (45, 1, 0), (44, 0, 1)]],
    [[(44, 0, 0), (47, 0, 1), (46, 0, 0), (43, 0, 0), (42, 1, 0), (42, 2, 0), (45, 0, 0)], [(44, 0, 1), (47, 0, 2), (46, 0, 1), (43, 0, 1), (45, 1, 0), (45, 2, 0), (45, 0, 1)]],
    [[(45, 0, 0), (43, 0, 1), (47, 0, 1), (44, 0, 0), (42, 2, 0), (42, 3, 0), (45, 1, 0)], [(45, 0, 1), (43, 0, 2), (47, 0, 2), (44, 0, 1), (45, 2, 0), (45, 3, 0), (45, 1, 1)], [(45, 1, 0), (44, 0, 1), (43, 0, 1), (45, 0, 0), (42, 3, 0), (42, 4, 0), (45, 2, 0)], [(45, 1, 1), (44, 0, 2), (43, 0, 2), (45, 0, 1), (45, 3, 0), (45, 4, 0), (45, 2, 1)], [(45, 2, 0), (45, 0, 1), (44, 0, 1), (45, 1, 0), (42, 4, 0), (42, 5, 0), (45, 3, 0)], [(45, 2, 1), (45, 0, 2), (44, 0, 2), (45, 1, 1), (45, 4, 0), (45, 5, 0), (45, 3, 1)], [(45, 3, 0), (45, 1, 1), (45, 0, 1), (45, 2, 0), (42, 5, 0), (42, 6, 0), (45, 4, 0)], [(45, 3, 1), (45, 1, 2), (45, 0, 2), (45, 2, 1), (45, 5, 0), (45, 6, 0), (45, 4, 1)]],
    [[(46, 0, 0), (46, 1, 0), (48, 1, 0), (48, 0, 0), (43, 0, 0), (44, 0, 0), (47, 0, 1)], [(46, 1, 0), (46, 2, 0), (48, 2, 0), (48, 1, 0), (46, 0, 0), (47, 0, 1), (48, 0, 1)], [(46, 2, 0), (46, 3, 0), (48, 3, 0), (48, 2, 0), (46, 1, 0), (48, 0, 1), (48, 1, 1)]],
    [[(47, 0, 0), (48, 0, 0), (2, 0, 0), (1, 0, 0), (41, 0, 0), (42, 0, 0), (43, 0, 0)], [(47, 0, 1), (48, 0, 1), (46, 1, 0), (46, 0, 0), (44, 0, 0), (45, 0, 0), (43, 0, 1)]],
    [[(48, 0, 0), (48, 1, 0), (2, 1, 0), (2, 0, 0), (47, 0, 0), (43, 0, 0), (46, 0, 0)], [(48, 0, 1), (48, 1, 1), (46, 2, 0), (46, 1, 0), (47, 0, 1), (43, 0, 1), (46, 0, 1)], [(48, 1, 0), (48, 2, 0), (2, 2, 0), (2, 1, 0), (48, 0, 0), (46, 0, 0), (46, 1, 0)], [(48, 1, 1), (48, 2, 1), (46, 3, 0), (46, 2, 0), (48, 0, 1), (46, 0, 1), (46, 1, 1)]]]

def nextCell (k x y s : ℕ) : Address :=
  (((jumps.getD k []).getD (x*(cy k+1)+y) []).getD s (0,0,0))

def small (k x y : ℕ) : Prop := k < 49 ∧ x ≤ cx k ∧ y ≤ cy k

def geom (k x y s : ℕ) (w : Address) : Prop :=
  w.1 < 49 ∧ valid w.1 w.2.1 w.2.2 ∧
  pos w.1 w.2.1 w.2.2 = pos k x y + steps.getD s 0 ∧
  (x = cx k → (chart k).2.1 ≠ 0 → (chart w.1).2.1 = (chart k).2.1) ∧
  (y = cy k → (chart k).2.2 ≠ 0 → (chart w.1).2.2 = (chart k).2.2)

instance (k x y : ℕ) : Decidable (valid k x y) := by unfold valid; infer_instance
instance (k x y s : ℕ) (w : Address) : Decidable (geom k x y s w) := by
  unfold geom; infer_instance

def target (k x y : ℕ) (e : ℕ × ℕ) :=
  let w := nextCell k x y e.2
  ht w.1 e.1 w.2.1 w.2.2

def checkD (k x y i : ℕ) : Bool :=
  let d := ht k i x y
  let es := edges.getD i []
  es.all (fun e => decide (e.1 < 21 ∧ e.2 < 7 ∧ d ≤ target k x y e + 1)) &&
    (decide (d = 0) || es.any (fun e => decide (target k x y e + 1 = d)))

def test (k : ℕ) : Bool :=
  (List.range (cx k+1)).all fun x =>
  (List.range (cy k+1)).all fun y =>
    ((List.range 7).all fun s => decide (geom k x y s (nextCell k x y s))) &&
    ((List.range 21).all fun i => checkD k x y i)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem certified : (List.range 49).all test = true := by decide +kernel

/- An explicit left inverse guarantees that counting by charts is injective.
The lemma cover below gives the other direction for every reachable cell. -/
def sector (p : Cell) : ℕ × ℤ × ℤ :=
  let a := p.1
  let b := p.2
  if 0 < a ∧ 0 ≤ b then (0,a,b)
  else if 0 < a+b ∧ a ≤ 0 then (1,a+b,-a)
  else if 0 < b ∧ a+b ≤ 0 then (2,b,-a-b)
  else if a < 0 ∧ b ≤ 0 then (3,-a,-b)
  else if a+b < 0 ∧ 0 ≤ a then (4,-a-b,a)
  else (5,-b,a+b)

def decode (r : ℕ) (a b : ℤ) : Address :=
  if b = 0 then
    if a = 1 then (8*r+1,0,0) else (8*r+2,(a-2).toNat,0)
  else if a = 2*b then (8*r+3,0,(b-1).toNat)
  else if a = 2*b+1 then (8*r+4,0,(b-1).toNat)
  else if a > 2*b+1 then (8*r+5,(a-2*b-2).toNat,(b-1).toNat)
  else if a%2 = 0 then (8*r+6,(b-a/2-1).toNat,(a/2-1).toNat)
  else if 2*b-a = 1 then (8*r+7,0,(b-1).toNat)
  else (8*r+8,(b-a/2-2).toNat,(a/2).toNat)

def locate (p : Cell) : Address :=
  if p = 0 then (0,0,0) else
  let t := sector p
  decode t.1 t.2.1 t.2.2

def turn (r : ℕ) (p : Cell) : Cell :=
  match r with
  | 0 => p
  | 1 => (-p.2,p.1+p.2)
  | 2 => (-p.1-p.2,p.1)
  | 3 => (-p.1,-p.2)
  | 4 => (p.2,-p.1-p.2)
  | _ => (p.1+p.2,-p.1)

theorem turn_pos {r : ℕ} (hr : r < 6) (o u v : Cell) (x y : ℕ) :
    turn r o + x • turn r u + y • turn r v = turn r (o + x • u + y • v) := by
  rcases o with ⟨a,b⟩
  rcases u with ⟨c,d⟩
  rcases v with ⟨e,f⟩
  interval_cases r <;>
    simp only [turn,Prod.mk_add_mk, Prod.smul_mk, nsmul_eq_mul, Prod.mk.injEq] <;>
    constructor <;> first | trivial | ring

set_option maxHeartbeats 1200000 in
theorem locate_turn {r : ℕ} (hr : r < 6) {a b : ℤ} (ha : 0 < a) (hb : 0 ≤ b) :
    locate (turn r (a,b)) = decode r a b := by
  interval_cases r <;>
    simp (disch := omega) only [turn, locate, Prod.zero_eq_mk, Prod.mk.injEq, sector,
      if_pos, if_neg] <;> congr 1 <;> omega

def rotated (r j : ℕ) : Chart :=
  let c := chart j
  (turn r c.1,turn r c.2.1,turn r c.2.2)

theorem tables {r j : ℕ} (hr : r < 6) (hj : j ∈ List.range' 1 8) :
    chart (8*r+j) = rotated r j ∧
    ((chart j).2.1 = 0 → (chart (8*r+j)).2.1 = 0) ∧
    ((chart j).2.2 = 0 → (chart (8*r+j)).2.2 = 0) := by
  have c : (List.range 6).all (fun a => (List.range' 1 8).all fun b =>
    decide (chart (8*a+b) = rotated a b ∧
    ((chart b).2.1 = 0 → (chart (8*a+b)).2.1 = 0) ∧
    ((chart b).2.2 = 0 → (chart (8*a+b)).2.2 = 0))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at c
  exact c r hr j hj

set_option maxHeartbeats 1800000 in
theorem block {r j x y : ℕ} (hr : r < 6) (hj : j ∈ List.range' 1 8)
    (hv : valid (8*r+j) x y) : locate (pos (8*r+j) x y) = (8*r+j,x,y) := by
  obtain ⟨he,hu,hw⟩ := tables hr hj
  have v : valid j x y := ⟨fun h => hv.1 (hu h), fun h => hv.2 (hw h)⟩
  have hp : pos (8*r+j) x y = turn r (pos j x y) := by
    unfold pos
    rw [he]
    exact turn_pos hr _ _ _ _ _
  rw [hp]
  clear hp he hu hw hv
  rw [List.mem_range'] at hj
  have h1 : 1 ≤ j := by omega
  have h2 : j ≤ 8 := by omega
  interval_cases j <;>
    simp only [valid, pos, Prod.zero_eq_mk, Prod.mk.injEq, Prod.smul_mk,
      nsmul_eq_mul, Prod.mk_add_mk,
      show chart 1 = ((1, 0), (0, 0), (0, 0)) from rfl,
      show chart 2 = ((2, 0), (1, 0), (0, 0)) from rfl,
      show chart 3 = ((2, 1), (0, 0), (2, 1)) from rfl,
      show chart 4 = ((3, 1), (0, 0), (2, 1)) from rfl,
      show chart 5 = ((4, 1), (1, 0), (2, 1)) from rfl,
      show chart 6 = ((2, 2), (0, 1), (2, 1)) from rfl,
      show chart 7 = ((1, 1), (0, 0), (2, 1)) from rfl,
      show chart 8 = ((1, 2), (0, 1), (2, 1)) from rfl] at v ⊢ <;>
    rw [locate_turn hr (by omega) (by omega)] <;>
    unfold decode <;> split_ifs <;> simp only [Prod.mk.injEq, true_and, true_implies] at v ⊢ <;> omega

theorem inv {k x y : ℕ} (hk : k < 49) (hv : valid k x y) :
    locate (pos k x y) = (k,x,y) := by
  by_cases h : k = 0
  · subst k
    obtain ⟨rfl,rfl⟩ : x = 0 ∧ y = 0 := ⟨hv.1 rfl, hv.2 rfl⟩
    rfl
  let r := (k-1)/8
  let j := (k-1)%8+1
  have he : k = 8*r+j := by unfold r j; omega
  have hr : r < 6 := by unfold r; omega
  have hj : j ∈ List.range' 1 8 := by
    rw [List.mem_range']
    exact ⟨(k-1)%8, by omega, by unfold j; omega⟩
  rw [he] at hv ⊢
  exact block hr hj hv

/- Each chart has constant increments 6 and 16. Beyond the small rectangle
specified by limits, every neighboring cell has the same translation
in each unbounded direction. Thus the inequalities and a descending edge
verified on that rectangle extend without change. -/

theorem checks {k x y : ℕ} (h : small k x y) :
    (∀ s, s < 7 → geom k x y s (nextCell k x y s)) ∧
    (∀ i, i < 21 →
      (∀ e ∈ edges.getD i [], e.1 < 21 ∧ e.2 < 7 ∧ ht k i x y ≤ target k x y e + 1) ∧
      (ht k i x y = 0 ∨ ∃ e ∈ edges.getD i [], target k x y e + 1 = ht k i x y)) := by
  have c := certified
  simp only [test, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, checkD, Bool.or_eq_true, List.any_eq_true] at c
  exact c k h.1 x (Nat.lt_succ_of_le h.2.1) y (Nat.lt_succ_of_le h.2.2)

def dest (k x y s : ℕ) : Address :=
  let w := nextCell k (min x (cx k)) (min y (cy k)) s
  (w.1,w.2.1+(x-cx k),w.2.2+(y-cy k))

theorem rect (k x y : ℕ) (hk : k < 49) :
    small k (min x (cx k)) (min y (cy k)) :=
  ⟨hk, min_le_right _ _, min_le_right _ _⟩

theorem move {k x y s : ℕ} (hk : k < 49) (hv : valid k x y) (hs : s < 7) :
    let w := dest k x y s
    w.1 < 49 ∧ valid w.1 w.2.1 w.2.2 ∧
      pos w.1 w.2.1 w.2.2 = pos k x y + steps.getD s 0 := by
  let a := min x (cx k)
  let b := min y (cy k)
  let w := nextCell k a b s
  obtain ⟨hl,hw,he,hx,hy⟩ := (checks (rect k x y hk)).1 s hs
  change w.1 < 49 ∧ valid w.1 (w.2.1+(x-cx k)) (w.2.2+(y-cy k)) ∧ _
  have ux : x ≤ cx k ∨ (chart w.1).2.1 = (chart k).2.1 := by
    by_cases h : x ≤ cx k
    · exact .inl h
    exact .inr (hx (min_eq_right (by omega)) (fun e => h (by have := hv.1 e; omega)))
  have uy : y ≤ cy k ∨ (chart w.1).2.2 = (chart k).2.2 := by
    by_cases h : y ≤ cy k
    · exact .inl h
    exact .inr (hy (min_eq_right (by omega)) (fun e => h (by have := hv.2 e; omega)))
  change valid w.1 w.2.1 w.2.2 at hw
  refine ⟨hl, ⟨?_,?_⟩, ?_⟩
  · intro e
    rw [hw.1 e]
    rcases ux with u|u
    · omega
    · have := hv.1 (u.symm.trans e)
      omega
  · intro e
    rw [hw.2 e]
    rcases uy with u|u
    · omega
    · have := hv.2 (u.symm.trans e)
      omega
  · have ex : (x-cx k) • (chart w.1).2.1 = (x-cx k) • (chart k).2.1 := by
      rcases ux with u|u
      · simp [Nat.sub_eq_zero_of_le u]
      · rw [u]
    have ey : (y-cy k) • (chart w.1).2.2 = (y-cy k) • (chart k).2.2 := by
      rcases uy with u|u
      · simp [Nat.sub_eq_zero_of_le u]
      · rw [u]
    change pos w.1 (w.2.1+(x-cx k)) (w.2.2+(y-cy k)) = _
    calc
      _ = pos w.1 w.2.1 w.2.2 + (x-cx k) • (chart k).2.1 + (y-cy k) • (chart k).2.2 := by
        unfold pos
        rw [add_smul, add_smul, ex, ey]
        abel
      _ = _ := by
        rw [show pos w.1 w.2.1 w.2.2 = pos k a b + steps.getD s 0 from he]
        have ax : a + (x-cx k) = x := by unfold a; omega
        have ay : b + (y-cy k) = y := by unfold b; omega
        unfold pos
        conv_rhs => rw [← ax, ← ay, add_smul, add_smul]
        abel

theorem rootOnly {k i x y : ℕ} (hk : k < 49) (hi : i < 21)
    (h : ht k i x y = 0) : k = 0 ∧ i = 0 := by
  have c : (List.range 49).all (fun l => (List.range 21).all fun j =>
      decide (ht l j 0 0 = 0 → l = 0 ∧ j = 0)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at c
  apply c k hk i hi
  unfold ht at *
  omega

theorem atCenter {x y : ℕ} (h : valid 0 x y) : x = 0 ∧ y = 0 :=
  ⟨h.1 rfl, h.2 rfl⟩

theorem bellman {k i x y : ℕ} (hk : k < 49) (hi : i < 21) (hv : valid k x y) :
    (∀ e ∈ edges.getD i [], ∃ l a b, l < 49 ∧ e.1 < 21 ∧ valid l a b ∧
      pos l a b = pos k x y + steps.getD e.2 0 ∧ ht k i x y ≤ ht l e.1 a b + 1) ∧
    ((i = 0 ∧ pos k x y = 0 ∧ ht k i x y = 0) ∨
      ∃ e ∈ edges.getD i [], ∃ l a b, l < 49 ∧ e.1 < 21 ∧ valid l a b ∧
        pos l a b = pos k x y + steps.getD e.2 0 ∧ ht l e.1 a b + 1 = ht k i x y) := by
  obtain ⟨hs,hp⟩ := (checks (rect k x y hk)).2 i hi
  constructor
  · intro e he
    obtain ⟨hj,hn,hd⟩ := hs e he
    obtain ⟨hl,hw,hm⟩ := move hk hv hn
    refine ⟨_,_,_,hl,hj,hw,hm,?_⟩
    simp only [dest, target, ht] at hd ⊢
    omega
  · rcases hp with h|⟨e,he,hd⟩
    · obtain ⟨rfl,rfl⟩ := rootOnly hk hi h
      obtain ⟨rfl,rfl⟩ := atCenter hv
      exact .inl ⟨rfl, by simp [pos]; rfl, rfl⟩
    · obtain ⟨hj,hn,_⟩ := hs e he
      obtain ⟨hl,hw,hm⟩ := move hk hv hn
      refine .inr ⟨e,he,_,_,_,hl,hj,hw,hm,?_⟩
      simp only [dest, target, ht] at hd ⊢
      omega

theorem cover {n i : ℕ} {p : Cell} (hi : i < 21) (h : walk n i p) :
    ∃ k x y, k < 49 ∧ valid k x y ∧ pos k x y = p := by
  induction n generalizing i p with
  | zero =>
    rw [walk] at h
    exact ⟨0,0,0,by decide,⟨fun _ => rfl,fun _ => rfl⟩,by rw [h.2]; simp [pos]; rfl⟩
  | succ n ih =>
    rw [walk] at h
    obtain ⟨e,he,hh⟩ := h
    have rev : (List.range 21).all (fun j => (edges.getD j []).all fun d =>
        decide (d.1 < 21) && (List.range 7).any fun s =>
          decide (steps.getD d.2 0 + steps.getD s 0 = 0)) = true := by decide +kernel
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, List.any_eq_true,
      decide_eq_true_eq] at rev
    obtain ⟨hj,s,hs,hr⟩ := rev i hi e he
    obtain ⟨k,x,y,hk,hv,hp⟩ := ih hj hh
    obtain ⟨hl,hw,hm⟩ := move hk hv hs
    exact ⟨_,_,_,hl,hw,by rw [hm,hp,add_assoc,hr,add_zero]⟩

theorem lower {k i x y n : ℕ} (hk : k < 49) (hi : i < 21) (hv : valid k x y)
    (h : walk n i (pos k x y)) : ht k i x y ≤ n := by
  induction n generalizing k i x y with
  | zero =>
    rw [walk] at h
    have hh := inv hk hv
    rw [h.2, show locate 0 = (0,0,0) from rfl] at hh
    simp only [Prod.mk.injEq] at hh
    rw [← hh.1, ← hh.2.1, ← hh.2.2, h.1]
    exact Nat.le_refl 0
  | succ n ih =>
    rw [walk] at h
    obtain ⟨e,he,hh⟩ := h
    obtain ⟨l,a,b,hl,hj,hw,hm,hd⟩ := (bellman hk hi hv).1 e he
    rw [← hm] at hh
    exact hd.trans (Nat.succ_le_succ (ih hl hj hw hh))

theorem upper {k i x y n : ℕ} (hk : k < 49) (hi : i < 21) (hv : valid k x y)
    (h : ht k i x y = n) : walk n i (pos k x y) := by
  induction n generalizing k i x y with
  | zero =>
    obtain ⟨rfl,rfl⟩ := rootOnly hk hi h
    obtain ⟨rfl,rfl⟩ := atCenter hv
    rw [walk]
    exact ⟨rfl, by simp [pos]; rfl⟩
  | succ n ih =>
    rcases (bellman hk hi hv).2 with ⟨_,_,hz⟩|⟨e,he,l,a,b,hl,hj,hw,hm,hd⟩
    · omega
    rw [walk]
    exact ⟨e,he,hm ▸ ih hl hj hw (by omega)⟩

theorem exactLevel {k i x y : ℕ} {n : ℤ} (hk : k < 49) (hi : i < 21) (hv : valid k x y) :
    sphere n i (pos k x y) ↔ (ht k i x y : ℤ) = n := by
  constructor
  · rintro ⟨m,rfl,hw,hmin⟩
    have h := lower hk hi hv hw
    have : ¬ ht k i x y < m := fun h' => hmin _ h' (upper hk hi hv rfl)
    omega
  · rintro rfl
    exact ⟨_,rfl,upper hk hi hv rfl,fun j hj hw => Nat.not_le_of_gt hj (lower hk hi hv hw)⟩

/- Count points of a single chart. True flags mean the corresponding
counter is fixed. The two backward differences remove the free counters. -/
abbrev Pair := ℕ × ℕ

def box (d : ℕ) (u v : Bool) (n : ℤ) : Set Pair :=
  {p | (u = true → p.1 = 0) ∧ (v = true → p.2 = 0) ∧
    ((d + 6*p.1 + 16*p.2 : ℕ) : ℤ) = n}

theorem bounded (d : ℕ) (u v : Bool) (n : ℤ) : (box d u v n).Finite := by
  apply (Set.finite_Iic (n.toNat,n.toNat)).subset
  rintro ⟨x,y⟩ ⟨_,_,h⟩
  change x ≤ n.toNat ∧ y ≤ n.toNat
  dsimp at h
  omega

noncomputable def count (d : ℕ) (u v : Bool) (n : ℤ) : ℤ :=
  (box d u v n).ncard

def atom (d : ℕ) (n : ℤ) : ℤ := if (d : ℤ) = n then 1 else 0

theorem fixed (d : ℕ) (n : ℤ) : count d true true n = atom d n := by
  unfold count atom
  split
  next h =>
    have he : box d true true n = {(0,0)} := by
      ext ⟨a,b⟩
      simp [box, h]
      omega
    simp [he]
  next h =>
    have he : box d true true n = ∅ := by
      ext ⟨a,b⟩
      simp [box]
      omega
    simp [he]

theorem stripX (d : ℕ) (v : Bool) (n : ℤ) :
    count d false v n - count d false v (n-6) = count d true v n := by
  let f : Pair → Pair := fun p => (p.1+1,p.2)
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    simp [f]
  have he : box d false v n = box d true v n ∪ f '' box d false v (n-6) := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨_,hb,h⟩
      cases a with
      | zero => exact .inl ⟨fun _ => rfl,hb,h⟩
      | succ a =>
        exact .inr ⟨(a,b),⟨by simp,hb,by dsimp at h ⊢; omega⟩,rfl⟩
    · rintro (⟨_,hb,h⟩|⟨⟨c,e⟩,⟨_,hb,h⟩,he⟩)
      · exact ⟨by simp,hb,h⟩
      · simp only [f,Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        exact ⟨by simp,hb,by dsimp at h ⊢; omega⟩
  have hd : Disjoint (box d true v n) (f '' box d false v (n-6)) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨p,_,rfl⟩
    exact Nat.succ_ne_zero _ (h.1 rfl)
  unfold count
  rw [he,Set.ncard_union_eq hd (bounded _ _ _ _) ((bounded _ _ _ _).image _),
    Set.ncard_image_of_injective _ hf]
  omega

theorem stripY (d : ℕ) (n : ℤ) :
    count d true false n - count d true false (n-16) = atom d n := by
  rw [← fixed]
  let f : Pair → Pair := fun p => (p.1,p.2+1)
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    simp [f]
  have he : box d true false n = box d true true n ∪ f '' box d true false (n-16) := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨ha,_,h⟩
      cases b with
      | zero => exact .inl ⟨ha,fun _ => rfl,h⟩
      | succ b =>
        exact .inr ⟨(a,b),⟨ha,by simp,by dsimp at h ⊢; omega⟩,rfl⟩
    · rintro (⟨ha,_,h⟩|⟨⟨c,e⟩,⟨ha,_,h⟩,he⟩)
      · exact ⟨ha,by simp,h⟩
      · simp only [f,Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        exact ⟨ha,by simp,by dsimp at h ⊢; omega⟩
  have hd : Disjoint (box d true true n) (f '' box d true false (n-16)) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨p,_,rfl⟩
    exact Nat.succ_ne_zero _ (h.2.1 rfl)
  unfold count
  rw [he,Set.ncard_union_eq hd (bounded _ _ _ _) ((bounded _ _ _ _).image _),
    Set.ncard_image_of_injective _ hf]
  omega

def weight (d : ℕ) (u v : Bool) (n : ℤ) : ℤ :=
  atom d n - (if u then atom d (n-6) else 0) -
    (if v then atom d (n-16) else 0) + (if u && v then atom d (n-22) else 0)

theorem difference (d : ℕ) (u v : Bool) (n : ℤ) :
    count d u v n - count d u v (n-6) - count d u v (n-16) + count d u v (n-22)
    = weight d u v n := by
  have h := stripY d (n-6)
  have g := stripX d v (n-16)
  rw [show n-6-16 = n-22 by omega] at h
  rw [show n-16-6 = n-22 by omega] at g
  have f := stripX d v n
  have e := stripY d n
  cases u <;> cases v <;> simp only [weight, Bool.false_eq_true, if_false, if_true,
    Bool.and_false, Bool.false_and, Bool.true_and, fixed] at * <;> omega

def fx (k : ℕ) := decide ((chart k).2.1 = 0)
def fy (k : ℕ) := decide ((chart k).2.2 = 0)
def depth (k i : ℕ) := (base.getD k []).getD i 0

def points (k i : ℕ) (n : ℤ) := box (depth k i) (fx k) (fy k) n

theorem mem_points {k i x y : ℕ} {n : ℤ} :
    (x,y) ∈ points k i n ↔ valid k x y ∧ (ht k i x y : ℤ) = n := by
  simp only [points, box, fx, fy, depth, valid, ht, Set.mem_ofPred_eq, decide_eq_true_eq,
    and_assoc]

def patch (i : ℕ) (n : ℤ) (k : ℕ) := (fun p : Pair => pos k p.1 p.2) '' points k i n

theorem split_level (i : ℕ) (hi : i < 21) (n : ℤ) :
    {p : Cell | sphere n i p} = ⋃ k ∈ Finset.range 49, patch i n k := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
  constructor
  · intro h
    obtain ⟨m,hm,hw,hmin⟩ := h
    obtain ⟨k,x,y,hk,hv,rfl⟩ := cover hi hw
    exact ⟨k,hk,(x,y),mem_points.mpr ⟨hv,(exactLevel hk hi hv).mp ⟨m,hm,hw,hmin⟩⟩,rfl⟩
  · rintro ⟨k,hk,⟨x,y⟩,hp,rfl⟩
    obtain ⟨hv,hh⟩ := mem_points.mp hp
    exact (exactLevel hk hi hv).mpr hh

theorem patch_size {i k : ℕ} (hk : k < 49) (n : ℤ) :
    (patch i n k).ncard = (points k i n).ncard := by
  apply Set.InjOn.ncard_image
  rintro ⟨x,y⟩ hp ⟨a,b⟩ hq he
  have eq := (inv hk (mem_points.mp hp).1).symm.trans
    ((congrArg locate he).trans (inv hk (mem_points.mp hq).1))
  exact (Prod.mk.inj eq).2

theorem tally (i : ℕ) (n : ℤ) (m : ℕ) (hm : m ≤ 49) :
    ((⋃ k ∈ Finset.range m, patch i n k).ncard : ℤ) =
      ∑ k ∈ Finset.range m, count (depth k i) (fx k) (fy k) n := by
  have fin (k : ℕ) : (patch i n k).Finite := (bounded _ _ _ _).image _
  induction m with
  | zero => simp
  | succ m ih =>
    have hd : Disjoint (patch i n m) (⋃ k ∈ Finset.range m, patch i n k) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨x,y⟩,hp,rfl⟩ h
      simp only [Set.mem_iUnion, Finset.mem_range] at h
      obtain ⟨k,hk,⟨a,b⟩,hq,he⟩ := h
      have eq := (inv (show k < 49 by omega) (mem_points.mp hq).1).symm.trans
        ((congrArg locate he).trans (inv (show m < 49 by omega) (mem_points.mp hp).1))
      exact hk.ne (Prod.mk.inj eq).1
    have hfin : (⋃ k ∈ Finset.range m, patch i n k).Finite :=
      (Finset.range m).finite_toSet.biUnion (fun k _ => fin k)
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.set_biUnion_insert,
      Set.ncard_union_eq hd (fin _) hfin, Nat.cast_add, ih (by omega),
      patch_size (show m < 49 by omega), add_comm]
    rfl

theorem expansion (n : ℤ) :
    a n = ∑ i ∈ Finset.range 21, ∑ k ∈ Finset.range 49,
      count (depth k i) (fx k) (fy k) n := by
  unfold a
  apply Finset.sum_congr rfl
  intro i hi
  rw [split_level i (Finset.mem_range.mp hi), tally i n 49 le_rfl]

def coeff (n : ℕ) : ℤ :=
  ((List.range 21).map fun i =>
    ((List.range 49).map fun k => weight (depth k i) (fx k) (fy k) n).sum).sum

theorem asList (n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append,
      Finset.sum_range_succ, ih]; simp

theorem identity (n : ℕ) :
    a n - a ((n : ℤ)-6) - a ((n : ℤ)-16) + a ((n : ℤ)-22) = coeff n := by
  simp only [expansion, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, difference]
  simp only [asList, coeff]

theorem cutoff {n : ℕ} (h : 55 ≤ n) : coeff n = 0 := by
  have hd : (List.range 21).all (fun i => (List.range 49).all fun k =>
      decide (depth k i ≤ 32)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hd
  have e : (∑ i ∈ Finset.range 21, ∑ k ∈ Finset.range 49,
      weight (depth k i) (fx k) (fy k) n) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro k hk
    have b := hd i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk)
    unfold weight atom
    split_ifs <;> omega
  simpa only [coeff, asList] using e

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem finitePart :
    (List.range 55).all (fun n => decide (coeff n = numerator.getD n 0)) = true := by
  decide +kernel

theorem gf (n : ℕ) :
    a n - a ((n : ℤ)-6) - a ((n : ℤ)-16) + a ((n : ℤ)-22) = numerator.getD n 0 := by
  rw [identity]
  by_cases h : n < 55
  · exact of_decide_eq_true (List.all_eq_true.mp finitePart n (List.mem_range.mpr h))
  · rw [cutoff (show 55 ≤ n by omega), List.getD_eq_default _ _ (by change 26 ≤ n; omega)]

end Barker

theorem OMA.solution : type_of% @OMA.S_oeis_a320497_c2.main := by
  refine ⟨Barker.gf, ?_⟩
  intro n hn
  have h := Barker.gf n
  rw [List.getD_eq_default _ _ (by change 26 ≤ n; omega)] at h
  omega

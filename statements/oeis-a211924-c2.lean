-- corrects: oeis-a211924
import Mathlib

/-!
OEIS A211924. Rows and columns start at zero. The schedule stores the
indices of earlier neighbors for each cell, newest cell first. Color lists
themselves are in forward row-major order. At each step one may append
the next new color or any previously introduced color absent from the
neighboring cells. The index k counts distinct colors, so the colors
present are exactly 0 through k-1. The requested color T-2 exists only
for T ≥ 2 and is present iff T-2 < k. The generating function identity
is given coefficientwise after multiplication by (1-x)^5.
-/

namespace OMA.S_oeis_a211924_c2
open Finset

def tri (r : ℕ) := r * (r+1) / 2

def neighbors (r c : ℕ) : Finset ℕ :=
  (if 0 < c then {tri r + c - 1} else ∅) ∪
  (if c < r then {tri (r-1) + c} else ∅) ∪
  (if c+1 < r then {tri (r-1) + c + 1} else ∅)

abbrev Schedule := List (Finset ℕ)

def row (r : ℕ) (s : Schedule) : ℕ → Schedule
  | 0 => s
  | c+1 => neighbors r c :: row r s c

def triangle : ℕ → Schedule
  | 0 => []
  | r+1 => row r (triangle r) (r+1)

def forbidden (a : List ℕ) (b : Finset ℕ) :=
  b.image fun i => a[i]?.getD 0

def arrays : Schedule → ℕ → Finset (List ℕ)
  | [], k => if k = 0 then {[]} else ∅
  | _ :: _, 0 => ∅
  | b :: s, k+1 =>
    ((arrays s k).image fun a => a ++ [k]) ∪
    (((arrays s (k+1)) ×ˢ (range (k+1))).filter
      fun p => p.2 ∉ forbidden p.1 b).image fun p => p.1 ++ [p.2]

def sequence (n : ℕ) : ℤ :=
  if tri n < 2 then 0 else
    ∑ k ∈ Ioc (tri n - 2) (tri n), ((arrays (triangle n) k).card : ℤ)

def lag (d n : ℕ) : ℤ := if d ≤ n then sequence (n-d) else 0
def numerator (n : ℕ) : ℤ := if n = 2 then 2 else if n = 3 then -1 else if n = 4 then 6 else if n = 5 then -5 else if n = 6 then 1 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n) ∧
    (∀ k : ℕ, sequence (k+7) = 6*sequence (k+6) - 15*sequence (k+5) + 20*sequence (k+4) - 15*sequence (k+3) + 6*sequence (k+2) - sequence (k+1)) := by
  sorry
end OMA.S_oeis_a211924_c2

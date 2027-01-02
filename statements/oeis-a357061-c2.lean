-- corrects: oeis-a357061
import Mathlib

/-!
OEIS A357061 (https://oeis.org/A357061). Put N = n+1. Square i has vertices
(i,0), (N,i), (N-i,N), (0,N-i). By quarter-turn symmetry it suffices to
subdivide the first side P(t) = (i+(N-i)t, i t) of each square.

For j ≠ i the bottom-right side of j meets P at t = j/N (substitute in
(N-j)y = j(x-j)). The opposite side cannot meet P since x > y on P
and x < y on that opposite side. Of the two remaining parallel sides,
the bottom-left one meets P if i < j, the top-right one if j < i.
Indeed the linear form L = (N-j)x + j y increases from (N-j)i to
(N-j)N + ji, and the two levels are j(N-j) and (N-j)N + j².
The parameter below is (level - initial value) / change in L.
Thus each label names a crossing side, and equal parameters on one
side identify exactly coincident cuts. All parameters are rational.
-/

namespace OMA.S_oeis_a357061_c2

def indices (n : ℕ) := Finset.Icc 1 n

def crossings (n i : ℕ) := ((indices n).erase i) ×ˢ (Finset.univ : Finset Bool)

def cut (n i : ℕ) (label : ℕ × Bool) : ℚ :=
  let N : ℚ := (n : ℚ) + 1
  let x : ℚ := i
  let j : ℚ := label.1
  if label.2 then j / N else
    let level := if i < label.1 then j * (N-j) else (N-j)*N + j^2
    (level - (N-j)*x) / ((N-j)*(N-x) + j*x)

def simple (n : ℕ) : Prop :=
  ∀ i ∈ indices n, Set.InjOn (cut n i) ↑(crossings n i)

/-- Each outer side has n+1 pieces. Each distinct interior cut adds one piece. -/
def a (n : ℕ) : ℕ :=
  4 * (n + 1) + 4 * ∑ i ∈ indices n, (((crossings n i).image (cut n i)).card + 1)

theorem main : ∀ n : ℕ, (simple n → a n = 8 * n ^ 2 + 4) ∧
    (Odd n → 5 ≤ n → ¬ simple n ∧ a n < 8 * n ^ 2 + 4) := by sorry

end OMA.S_oeis_a357061_c2

-- corrects: oeis-a357825
import Mathlib

/-!
# A357825: n-tuples of semi-Dyck paths and Bala's supercongruence (completing edition)

Source: https://oeis.org/A357825
Credit: @pankajarm

Entry name (Alois P. Heinz): "Total number of n-tuples of semi-Dyck paths from (0,0) to (n,n-2*j)
for j = 0..floor(n/2)." Formula: a(n) = Sum_{j=0..floor(n/2)} b(n,n-2j)^n, where b(x,y) is the
number of semi-Dyck paths from (0,0) to (x,y) (the entry's Maple program). Conjecture (Peter Bala,
Mar 20 2023): a(2p-1) == 1 (mod p^3) for all primes p >= 5.

Parent: `oeis-a357825` on main. It defines b by the Maple recursion and a by the formula, and does
not define the paths or the tuples of the entry's name. This edition adds them.

This edition. A semi-Dyck path of length x is its height sequence s(0), ..., s(x) (s(0) = 0, steps
+1 or -1, never negative); `pcount x y` counts those ending at (x, y). `Tup n` is the set of n-tuples
of paths of length n with a common end point (n, n-2j), 0 <= j <= floor(n/2). `main` states
1. the parent's theorem (Bala's supercongruence for a, every prime p >= 5), kept word for word;
2. `pcount x y = b x y` for all x and all integers y: the Maple recursion counts the paths;
3. `#Tup n = a n` for every n >= 0. For n = 0 the only tuple is the empty one, counted once
   (j = 0 is the only index), so #Tup 0 = 1 = a 0.

Scope: the whole site question for the count of the entry's name.

Earlier work: the parent (above); the entry, the formula and the program are Heinz's, the conjecture
is Bala's.
-/

namespace OMA.S_oeis_a357825_c2

/-- `b x y`: the number of semi-Dyck paths (steps `(1,1)` and `(1,-1)`, never below the x-axis)
from `(0,0)` to `(x,y)`, by the recursion of the Maple program of the entry. -/
def b : ℕ → ℤ → ℕ
  | 0, y => if y = 0 then 1 else 0
  | x + 1, y => if y < 0 ∨ ((x : ℤ) + 1) < y then 0 else b x (y - 1) + b x (y + 1)

/-- A357825: `a(n) = Sum_{j=0..floor(n/2)} b(n, n-2*j)^n`. -/
def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n / 2 + 1), ((b n ((n : ℤ) - 2 * (j : ℤ)) : ℕ) : ℤ) ^ n

/-- The semi-Dyck paths of length x, as the sequence of heights s(0), ..., s(x): s(0) = 0, every
step is +1 or -1 (steps (1,1) and (1,-1)), and no height is negative. The path ends at (x, s(x)). -/
def SD (x : ℕ) : Set (Fin (x + 1) → ℤ) :=
  {s | s 0 = 0 ∧ (∀ i : Fin x, s i.succ = s i.castSucc + 1 ∨ s i.succ = s i.castSucc - 1) ∧
    ∀ i, 0 ≤ s i}

/-- The number of semi-Dyck paths from (0,0) to (x,y). -/
noncomputable def pcount (x : ℕ) (y : ℤ) : ℕ := Set.ncard {s | s ∈ SD x ∧ s (Fin.last x) = y}

/-- The n-tuples of semi-Dyck paths from (0,0) to (n, n-2j), for some j = 0..floor(n/2): n paths
of length n with a common end point (n, n-2j). -/
def Tup (n : ℕ) : Set (Fin n → Fin (n + 1) → ℤ) :=
  {t | (∀ i, t i ∈ SD n) ∧ ∃ j : ℕ, j ≤ n / 2 ∧ ∀ i, t i (Fin.last n) = (n : ℤ) - 2 * (j : ℤ)}

/-- Bala's supercongruence (the parent's theorem), the path counts, and A357825 as named: the
number of these tuples. -/
theorem main :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ((p : ℤ) ^ 3) ∣ (a (2 * p - 1) - 1)) ∧
    (∀ (x : ℕ) (y : ℤ), pcount x y = b x y) ∧
    ∀ n : ℕ, ((Tup n).ncard : ℤ) = a n := by
  sorry

end OMA.S_oeis_a357825_c2

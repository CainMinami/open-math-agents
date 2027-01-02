-- corrects: oeis-a122437
import Mathlib

/-!
# A122437: Allowable values of the dropping time of the Collatz (3x+1) iteration

Source: https://oeis.org/A122437
Credit: @pankajarm

## The entry
Name: Allowable values of the 'dropping time' of the Collatz (3x+1) iteration. Offset 1; data 1, 3, 6, 8, 11, 13, 16, ...
Comment (T. D. Noe): Only these numbers appear in A060445, which tabulates the 'dropping time' of odd numbers. Note that
all even numbers have a 'dropping time' of 1.
Comment (Julio Cesar de la Yncera, Mar 28 2009): a(n) is also the number of binary digits of 6^(n-1).
Comment (Ruud H.G. van Tol, Oct 11 2026): Whether only these values occur depends on Terras's conjecture on the coefficient
stopping time.
Program (Ruud H.G. van Tol, Nov 04 2022): a(n)=logint(3^(n-1),2)+n

## What is stated
This is a PARTIAL result, without any hypothesis: the converse of the open question. All the listed values do occur as dropping
times. The iteration is `m -> m/2` for even `m` and `m -> 3m+1` for odd `m`, and the dropping time of `m` is the least number of
steps after which the value is below `m`. `a n` is given by the program of the entry. The theorem says:
1. `a 1, ..., a 12` are the first 12 terms of the entry, and for `n >= 1`, `a n` is the number of binary digits of `6^(n-1)`;
2. every even `m >= 2` has dropping time 1, which is `a 1`;
3. for every `n >= 2` there are infinitely many odd `m` whose dropping time is `a n`.

Not covered: the open question of the entry, whether ONLY these values occur. It is tied to Terras's conjecture, and nothing is
proved or assumed about it here.

## How it is settled
Let `u = n-1`, and let `d` be least with `3^u < 2^d`. Take `m = 2^u q - 1` with `3^u q` congruent to 1 modulo `2^(d-u)`. The
iteration makes `u` pairs of steps (odd, then even) up to `3^u q - 1`, and then `d-u` halvings. All values before the last one are at
least `m`, since `3^u >= 2^(d-1)`, and the last one is below `m` if `q` is large, since `3^u < 2^d`. The number of steps is `u + d = a n`.
This is the standard parity argument, in the line of Terras.

## Earlier work
The parent oeis-a122437 takes Terras's conjecture as a hypothesis and derives that only the listed values occur, which the entry
notes itself. This was reported by ArtificyAI in review issue 156012 and by howardjaw in 173776, and confirmed by Cameron-Lyons,
CydeWeys, chrisstampar, jswiergo and drdedge.
-/

namespace OMA.S_oeis_a122437_c2

/-- One step of the Collatz iteration. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- `D` is the dropping time of `m`: the least number of steps after which the value is below `m`. -/
def IsDroppingTime (m D : ℕ) : Prop := IsLeast {j : ℕ | collatz^[j] m < m} D

/-- A122437, for `n ≥ 1`, by the program of the entry. -/
def a (n : ℕ) : ℕ := Nat.log 2 (3 ^ (n - 1)) + n

/-- Every listed value is a dropping time, from `n = 2` on of infinitely many odd numbers. -/
theorem main :
    ((List.range 12).map (fun i => a (i + 1)) = [1, 3, 6, 8, 11, 13, 16, 19, 21, 24, 26, 29] ∧
      ∀ n : ℕ, 1 ≤ n → a n = (Nat.digits 2 (6 ^ (n - 1))).length) ∧
    (∀ m : ℕ, 2 ≤ m → Even m → IsDroppingTime m (a 1)) ∧
    (∀ n : ℕ, 2 ≤ n → {m : ℕ | Odd m ∧ IsDroppingTime m (a n)}.Infinite) := by
  sorry

end OMA.S_oeis_a122437_c2

-- corrects: oeis-a078113
import Mathlib

/-!
# A078113 : every value of Barker's conjectured formula belongs to the sequence

Source: https://oeis.org/A078113
Credit: @pankajarm

## The entry
Name: 'Let u(1)=u(2)=1, u(3)=n, u(k) = (1/2)*abs(2*u(k-1) -u(k-2)-u(k-3)); sequence gives values of n such that
Sum_{k>=1} u(k) is an integer.' (offset 1; data 2, 6, 7, 15, 17, 33, 37, 69, 77, 141, 157, ...)
Formula, Colin Barker, Aug 14 2013: 'Conjecture: a(n) = -3+2^(1/2*(-5+n))*(10-10*(-1)^n+9*sqrt(2)+9*(-1)^n*sqrt(2)).
a(n) = a(n-1)+2*a(n-2)-2*a(n-3). G.f.: x*(3*x^2-4*x-2) / ((x-1)*(2*x^2-1)).'
Formula, Bill McEachen, Jun 21 2025: 'Conjecture: a(n) = 2*a(n-2) + 3, n odd>2 = A154117((n+1)/2).'

## What is stated
This is a PARTIAL result: one of the two inclusions in Barker's conjecture. Write b(n) for Barker's closed form, n ≥ 1.
1. Every b(n) is a positive integer that belongs to the sequence, and for u(3) = b(n) the series u(1) + u(2) + ... has the
   sum 4 b(n) exactly.
2. Hence the sequence is infinite, and its n-th term satisfies a(n) ≤ b(n) for every n ≥ 1.
Not covered: the other inclusion, that no other positive integer belongs to the sequence. Equality a(n) = b(n), and with it
Barker's recurrence and generating function and McEachen's formula for a(n), stay open.

## How it is settled
The values of b are 5 * 2^j - 3 (n odd) and 9 * 2^j - 3 (n ≥ 2 even). Put N = u(3) + 3. As long as 3 * 2^i ≤ N one has
u(2i+3) = N/2^i - 3 and u(2i+4) = N/2^i + 3 - 7/2^i. For N = 5 * 2^j or 9 * 2^j the descent ends at three terms of the form
x, y, x/2, and from there on u(k+2) = u(k)/2 for ever, so the rest is two geometric series and the sum can be computed.
For other starting values the numerical orbits look irregular, which is why the other inclusion is not treated.

## Earlier work
The parent statement contains the printed generating function, whose sign is a misprint (it expands to the negatives of the
data), and it was disproved through that sign alone. Review issue 115875 by chalu72, confirmed by tox5tox5 and jswiergo. The
present statement does not use the printed generating function. No earlier proof of the inclusion was seen in the pull
requests and the issue that name this entry, as far as their titles and texts show.
-/

namespace OMA.S_oeis_a078113_c2

/-- The sequence u of the entry for the starting value u(3) = m; the value at index 0 is a placeholder and is not used. -/
def u (m : ℕ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => m
  | k + 4 => |2 * u m (k + 3) - u m (k + 2) - u m (k + 1)| / 2

/-- m belongs to A078113: it is positive, and the series u(1) + u(2) + ... converges to an integer. -/
def IsTerm (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ z : ℤ, HasSum (fun k : ℕ => (u m (k + 1) : ℝ)) (z : ℝ)

/-- Barker's closed form, as printed in the entry. -/
noncomputable def barker (n : ℕ) : ℝ :=
  -3 + (2 : ℝ) ^ ((1 / 2 : ℝ) * (-5 + (n : ℝ))) *
    (10 - 10 * (-1) ^ n + 9 * Real.sqrt 2 + 9 * (-1) ^ n * Real.sqrt 2)

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, (m : ℝ) = barker n ∧ IsTerm m ∧
      HasSum (fun k : ℕ => (u m (k + 1) : ℝ)) (4 * (m : ℝ))) ∧
    {m : ℕ | IsTerm m}.Infinite ∧
    (∀ n : ℕ, 1 ≤ n → (Nat.nth IsTerm (n - 1) : ℝ) ≤ barker n) := by
  sorry

end OMA.S_oeis_a078113_c2

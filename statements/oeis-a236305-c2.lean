-- corrects: oeis-a236305
import Mathlib

/-!
# OEIS A236305: Baruchel's formula with the index shifted by one, giving a(n - 1)

Source: https://oeis.org/A236305 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definition is that of the former edition
(formalization by @agchua).

A236305 (offset 0): "The number of P-positions in the game of Nim with up to 3 piles, allowing
for piles of zero, such that the number of objects in each pile does not exceed n."
Data: 1, 4, 7, 16, 19, 28, 43, 64, 67, 76, 91, 112, 139, 172, 211, 256, ...
Formula section: "a(n) = 4^floor(log(n)/log(2)) + 3*(n mod 2^floor(log(n)/log(2)))^2
(conjectured). - Thomas Baruchel, May 15 2018"
Comment section: "This sequence seems to be A256534(n+1)/4. - Thomas Baruchel, May 15 2018"

Conventions (as in the former edition): offset 0. The P-positions of Nim are the tuples of pile
sizes with Nim-sum (bitwise XOR) 0; piles of size 0 are allowed and ordered triples are counted,
so a(n) is the number of (x, y, z) with x, y, z <= n and x XOR y XOR z = 0.
floor(log(n)/log(2)) is Nat.log 2 n, and mod is the remainder of natural numbers.

What changed. As literally printed the formula is false for every n >= 1 (at n = 1: a(1) = 4
against 4^0 + 3*0^2 = 1). Its values 1, 4, 7, 16, 19, ... at n = 1, 2, 3, ... are the data
shifted by one place: the printed right-hand side at n is a(n - 1). This edition states that
identity, a(n - 1) = 4^floor(log_2 n) + 3*(n mod 2^floor(log_2 n))^2 for every n >= 1, the
offset slip named by the project's review of the former edition. Nothing else changes.
Check at n = 3: a(2) = 7 and 4^1 + 3*1^2 = 7.
-/

namespace OMA.S_oeis_a236305_c2

/-- a(n): the number of ordered triples (x, y, z) with x, y, z <= n and x XOR y XOR z = 0. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun t => t.1 ^^^ t.2.1 ^^^ t.2.2 = 0)).card

/-- The conjectured formula of Thomas Baruchel (May 15 2018) with the index shifted by one:
for every n >= 1 its right-hand side equals a(n - 1). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a (n - 1) = 4 ^ Nat.log 2 n + 3 * (n % 2 ^ Nat.log 2 n) ^ 2 := by
  sorry

end OMA.S_oeis_a236305_c2

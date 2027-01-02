-- corrects: oeis-a380971
import Mathlib

/-!
The three displayed identities in https://oeis.org/A380971, as printed.
The row recurrence is given directly in ℤ[X]. Empty rows have zero polynomial.
See https://oeis.org/A380944 for the binary recurrence (including the PARI
initial conditions) and https://oeis.org/A380179 for the rational sum.
-/
namespace OMA.S_oeis_a380971_c2
open Polynomial

def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

noncomputable def R (n : ℕ) : ℤ[X] :=
  if h : n = 0 then 0 else
    let p := R (n / 2)
    let w := wt (n / 2)
    if n % 2 = 1 then X * p else
      (w : ℤ[X]) * X * ((X + 1)^w - X^w) +
        ∑ i ∈ Finset.Icc 1 w, (i : ℤ[X]) * X^i * C (p.coeff i)
termination_by n
decreasing_by omega

noncomputable def T (n i : ℕ) : ℤ := (R n).coeff i

def B (n j : ℕ) : ℤ :=
  if j = 0 then 1 else if h : n = 0 then 0 else
    let odd := B (n / 2) j + B (n / 2) (j - 1)
    if n % 2 = 1 then odd else ((wt (n / 2) : ℤ) - j + 1) * odd
termination_by n
decreasing_by all_goals omega

def b (n : ℕ) : ℤ := B n (wt n)

def triangle (n k : ℕ) : ℚ :=
  -(Nat.choose (n + 1) k : ℚ) + ∑ i ∈ Finset.range (k + 1),
    ∑ j ∈ Finset.range (i + 2),
      (i + 1 : ℚ) ^ (n - i + j) * (-1 : ℚ) ^ (k - i) /
        ((j.factorial : ℚ) * ((k - i).factorial : ℚ))

def c (m k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc k m, Nat.stirlingSecond j k

theorem main :
    (∀ m k : ℕ, b (2^m * (2*k+1)) = b (2^m * (2^wt k - 1)) +
      ∑ i ∈ Finset.Icc 1 (wt k), (i+1 : ℤ)^m * T k i * (-1 : ℤ)^(wt k - i)) ∧
    (∀ m n : ℕ, b (2^m * (2^n - 1)) =
      (n+1 : ℤ)^m - (n : ℤ) * n.factorial * c m (n+1)) ∧
    (∀ n k : ℕ, k < n → triangle n k =
      ∑ i ∈ Finset.range (2^(n+1)), if wt i ≤ k+1 then
        (T i (k+1) : ℚ) * (-1 : ℚ)^((wt i : ℤ) - k + 1) else 0) := by sorry

end OMA.S_oeis_a380971_c2

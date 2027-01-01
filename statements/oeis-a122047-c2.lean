-- corrects: oeis-a122047
import Mathlib

/-!
OEIS A122047, Mathar's conjectures. Index k in P represents k - 6.
We follow the entry's Mathematica code including the negative exponent at zero.
Degree at infinity agrees with the highest exponent for Laurent polynomials.
A099443 (offset zero) is given by its period of ten.
-/
namespace OMA.S_oeis_a122047_c2

open PowerSeries

noncomputable def P : ℕ → RatFunc ℚ
  | n + 6 => (RatFunc.X ^ ((n : ℤ) - 1) * P (n+5) * P (n+1) +
      P (n+4) * P (n+2)) / P n
  | _ => 1

noncomputable def a (n : ℕ) : ℤ := (P (n+6)).intDegree

def b (k : ℕ) : ℤ :=
  if k % 10 < 4 then 1 else if 5 ≤ k % 10 ∧ k % 10 < 9 then -1 else 0

theorem main :
    (∀ n, P n ≠ 0) ∧
    (∀ n : ℕ, 8 ≤ n → a n = 3*a (n-1) - 3*a (n-2) + a (n-3) + a (n-5)
      - 3*a (n-6) + 3*a (n-7) - a (n-8)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) *
      (1 - X) ^ 4 = X ^ 2) ∧
    (∀ n : ℕ, 30 * a n ≤ (n:ℤ)^3 + 6*n^2 + 5*n ∧
      (n:ℤ)^3 + 6*n^2 + 5*n < 30 * (a n + 1)) ∧
    (∀ n : ℕ, 5 * a n = ((n:ℤ)+1)*(n+2)*(n+3) / 6 - n - 2 -
       (if n = 0 then -1 else (-1 : ℤ) ^ ((n-1) / 5)) * b (n+1)) := by sorry

end OMA.S_oeis_a122047_c2

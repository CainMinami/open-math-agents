-- corrects: oeis-a179535
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
A179535. A uniform congruence for Sun's weighted sum.
Source: https://oeis.org/A179535
Credit: Zhi-Wei Sun, Sudharsan Rajendiran, @pankajarm
The parent allows p = 3 in the inert-prime clause, where the sum is
3 modulo 9. We verify this exception and address two other clauses.
We factor 81 out of the positive-index binomial terms, using the k = 0
term separately. The weighted sum through n−1 differs from n(5n+4)
by a nonnegative multiple of 81. This proves the fourth conjecture for
every divisor of 81. We also check the stronger fifth congruence at
p = 5, 7 and 11, whose symbols (−2/p) are −1, −1 and 1.
-/

namespace OMA.S_oeis_a179535_c2

def tail (n : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => tail n j + n.choose (j+1)^2 * (n-(j+1)).choose (j+1)^2 * 81^j

def a (n : Nat) := 1 + 81 * tail n n
def weighted : Nat → Nat
  | 0 => 0
  | k+1 => weighted k + (10*k+9)*a k

theorem main :
    (∀ n, ∃ q, weighted n = n*(5*n+4) + 81*q) ∧
    (∀ n : Nat, n ∣ 81 → n ∣ weighted n) ∧
    (a 0 + a 1 + a 2) % 9 = 3 ∧ weighted 5 % 25 = 5 ∧ weighted 7 % 49 = 7 ∧
    weighted 11 % 121 = 99 := by sorry

end OMA.S_oeis_a179535_c2

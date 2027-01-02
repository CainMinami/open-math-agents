-- corrects: oeis-a380049
import Mathlib.Data.Nat.Prime.Defs

/-!
A weighted Liouville sum and its parity, https://oeis.org/A380049
Credit: @pankajarm
Background result for Tsuyoshi Hanatate's sequence, using the double
accumulation described by Vaclav Kotesovec. We implement factor counting
by iterated least-prime-factor division with n steps of fuel. The double
sum equals a linear combination of two single sums. Its second difference
is the signed summand and its parity is that of 1+…+(n−1).
No asymptotic estimate is claimed.
-/

namespace OMA.S_oeis_a380049_c2

def count : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, j => if j ≤ 1 then 0 else 1 + count fuel (j / Nat.minFac j)

def sign (j : Nat) : Int := if count j j % 2 = 1 then 1 else -1

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f (n+1)

def diff := total (fun j => if j = 1 then 0 else sign j)
def moment := total (fun j => if j = 1 then 0 else (j : Int) * sign j)
def a := total diff

theorem main : ∀ n : Nat,
    a n = ((n : Int)+1) * diff n - moment n ∧
    a (n+2) - 2*a (n+1) + a n = sign (n+2) ∧
    a (n+1) % 2 = total (fun j => (j : Int)) n % 2 := by sorry

end OMA.S_oeis_a380049_c2

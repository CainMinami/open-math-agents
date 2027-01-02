-- corrects: oeis-a155005
import Mathlib

/-!
OEIS A155005, Wilson 猜想 (2009-01-23)
https://oeis.org/A155005
https://oeis.org/A121041

按通常书写顺序枚举所有非空且无前导零的连续十进制串。
同一约数出现多次只计一次。用 IsLeast 同时表达计数恰好相等及最小性。
源表第 19、20 项分别为 1125000、3124800，与猜想在 n = 3 时冲突。
-/

namespace OMA.S_oeis_a155005_c2

def blocks (m : ℕ) : Finset ℕ :=
  let ds := (Nat.digits 10 m).reverse
  ((List.range ds.length).flatMap fun i =>
    let tail := ds.drop i
    if tail.head? = some 0 then []
    else (List.range tail.length).map fun j =>
      Nat.ofDigits 10 (tail.take (j + 1)).reverse).toFinset

def containedDivisors (m : ℕ) : Finset ℕ :=
  (blocks m).filter fun d => 0 < d ∧ m % d = 0

def count (m : ℕ) : ℕ := (containedDivisors m).card

def IsTerm (k m : ℕ) : Prop :=
  IsLeast {x : ℕ | 0 < x ∧ count x = k} m

theorem main : ∀ n : ℕ, 0 < n → IsTerm (5 + 5 * n) (1125 * 10 ^ n) := by sorry

end OMA.S_oeis_a155005_c2

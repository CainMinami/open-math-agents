-- corrects: oeis-a271489
import Mathlib

/-!
OEIS A271489 (https://oeis.org/A271489, CC BY-SA 4.0).
每层列出全部二叉分支。Barker 的生成函数按整数系数逐项表述，
分母为 1 - 2X³ - X⁶ - X⁹。分子在 10 和 13 次仍有非零项，
故齐次递推从 14 开始。最后三项按同余类写出 Blomberg 的猜想。
-/
namespace OMA.S_oeis_a271489_c2

abbrev Triple := ℕ × ℕ × ℕ

def children (p : Triple) : List Triple :=
  [(p.2.2, p.1 + p.2.2, p.2.1), (p.1, p.2.1, p.1 + p.2.2)]

def level : ℕ → List Triple
  | 0 => [(1,1,1)]
  | n+1 => (level n).flatMap children

def a (n : ℕ) : ℕ :=
  (level n).foldr (fun p m => max p.1 (max p.2.1 (max p.2.2 m))) 0

def numerator (n : ℕ) : ℤ :=
  ([1,2,3,2,1,1,1,1,1,0,1,0,0,-1] : List ℤ)[n]?.getD 0

theorem main :
    (∀ n : ℕ, (a n : ℤ) - (if 3 ≤ n then 2 * (a (n-3) : ℤ) else 0)
      - (if 6 ≤ n then (a (n-6) : ℤ) else 0)
      - (if 9 ≤ n then (a (n-9) : ℤ) else 0) = numerator n) ∧
    (∀ n : ℕ, 13 < n → a n = 2 * a (n-3) + a (n-6) + a (n-9)) ∧
    (∀ k : ℕ, a (3*k+6) = a (3*k+5) + a (3*k+2)) ∧
    (∀ k : ℕ, a (3*k+10) + a (3*k) = a (3*k+9) + a (3*k+6)) ∧
    (∀ k : ℕ, a (3*k+23) + a (3*k+9) + a (3*k+2) =
      a (3*k+22) + a (3*k+19)) := by sorry

end OMA.S_oeis_a271489_c2

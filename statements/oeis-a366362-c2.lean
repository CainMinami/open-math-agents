-- corrects: oeis-a366362
import Mathlib

/-!
# OEIS A366362 的对角线与各行非零项

保留原条目 FORMULA 中的对角线猜想。仅更换剩余类代表元即可得到该等式，
因此这里同时给出对角线的素数幂分解，并解决 COMMENTS 中的非零项数猜想。
素数幂分解使用 A060457 的乘性，局部因子仍按仿射解的个数定义。
非零项的位置与 A320111 所计的约数未必相同，结论区分位置和个数。

https://oeis.org/A366362
https://oeis.org/A060457
https://oeis.org/A320111
-/

namespace OMA.S_oeis_a366362_c2

def f (x y : ℤ) : ℤ := x ^ 3 - x ^ 2 - y ^ 2 - y

/-- 用满足 gcd 条件的有序对数表示 A366362 的双重指示函数和。 -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.card {z : (Finset.Icc 1 n) × (Finset.Icc 1 n) //
    Int.gcd (f (z.1.val : ℤ) (z.2.val : ℤ)) (n : ℤ) = k}

/-- A060457 在正模数 n 下计数仿射解，不计无穷远点。 -/
noncomputable def a060457 (n : ℕ) : ℕ :=
  Nat.card {z : ZMod n × ZMod n // z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2}

/-- A320111 计数不形如 4j+2 的正约数。 -/
def a320111 (n : ℕ) : ℕ :=
  (n.divisors.filter fun d => d % 4 ≠ 2).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    T n n = a060457 n ∧
    T n n = ∏ p ∈ n.primeFactors, a060457 (p ^ n.factorization p) ∧
    (∀ k : ℕ, T n k ≠ 0 ↔ k ∣ n ∧ (2 ∣ n → 2 ∣ k)) ∧
    ((Finset.Icc 1 n).filter fun k => T n k ≠ 0).card = a320111 n := by
  sorry

end OMA.S_oeis_a366362_c2

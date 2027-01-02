-- corrects: oeis-a341379
import Mathlib

/-!
# OEIS A341379 的两个同余猜想

原题 https://oeis.org/A341379 中 A(x) = ∑ₙ a(n) x^[n]，其中 x^[n] = x^n/n!。
取常数项为 1 的平方根 A(x) = √(∑ᵢ x^[i] exp(x A(x)^i))。
展开指数后得到
  A² = ∑ᵢⱼ x^[i] x^[j] A^(ij),    A(0) = 1.
求导时，对两个单项式求导的贡献由对称性相等。对 A^(ij) 求导时，
利用 i x^[i] = x x^[i-1] 并将两个指标各减一。两边约去 2 得
  A A' = ∑ᵢⱼ x^[i] x^[j] A^((i+1)j)
       + x^[2] ∑ᵢⱼ x^[i] x^[j] A' A^(ij+i+j).
反过来，积分并使用常数项 1 即恢复平方等式，常数项也确定了平方根分支。

令 D(k) = A' A^k，则 A^k 的常数项为 1，次数 n+1 的系数为 k D(k-1)ₙ。
令 T(k) = A' (A^k - 1)，于是 D(k) = A' + T(k)，特别地 D(1) = A A'。
上式右端记为 B，则 D(k) = B - T(1) + T(k)。次数 n 的右端只涉及
次数严格小于 n 的 D，因此从全零表开始递推 n+1 次即可确定 D(k)ₙ。
-/

namespace OMA.S_oeis_a341379_c2

/-- 从 (i,j) 起按 Pascal 递推计算 ∑ₕ binom(n,h) f(i+h,j+n-h)。 -/
def diag {R : Type} [Add R] (f : ℕ → ℕ → R) : ℕ → ℕ → ℕ → R
  | 0, i, j => f i j
  | n+1, i, j => diag f n (i+1) j + diag f n i (j+1)

/-- ∑ᵢⱼ x^[i] x^[j] F(i,j) 的第 n 个系数，其中 f i j r 是 F(i,j) 的第 r 个系数。 -/
def triple {R : Type} [Add R] (f : ℕ → ℕ → ℕ → R) (n : ℕ) : R :=
  diag (fun m r => diag (fun i j => f i j r) m 0 0) n 0 0

/-- A^k 去掉常数项后的系数。 -/
def positive {R : Type} [CommRing R] (D : ℕ → ℕ → R) (k : ℕ) : ℕ → R
  | 0 => 0
  | n+1 => (k : R) * D (k-1) n

/-- A^k 的系数。 -/
def powerCoeff {R : Type} [CommRing R] (D : ℕ → ℕ → R) (k n : ℕ) : R :=
  if n = 0 then 1 else positive D k n

/-- A' (A^k - 1) 的系数。 -/
def tailProd {R : Type} [CommRing R] (D : ℕ → ℕ → R) (k n : ℕ) : R :=
  diag (fun i j => D 0 i * positive D k j) n 0 0

/-- 求导并约去 2 后，等式右端 B 的系数。 -/
def rhs {R : Type} [CommRing R] (D : ℕ → ℕ → R) (n : ℕ) : R :=
  triple (fun i j r => powerCoeff D ((i+1)*j) r) n +
  diag (fun h m => if h = 2 then triple (fun i j r => D (i*j+i+j) r) m else 0) n 0 0

def iterateD : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | t+1, k, n => rhs (iterateD t) n - tailProd (iterateD t) 1 n + tailProd (iterateD t) k n

/-- A(0) = 1，A' = D(0)。 -/
def a : ℕ → ℤ
  | 0 => 1
  | n+1 => iterateD (n+1) 0 n

theorem main :
    (∀ n : ℕ, 1 ≤ n → Odd (a (4*n)) ∧ Odd (a (4*n+1)) ∧
      Even (a (4*n+2)) ∧ Even (a (4*n+3))) ∧
    (∀ n : ℕ, ¬ (3 : ℤ) ∣ a n) := by sorry

end OMA.S_oeis_a341379_c2

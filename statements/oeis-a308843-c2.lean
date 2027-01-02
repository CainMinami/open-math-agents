-- corrects: oeis-a308843
import Mathlib

/-!
OEIS A308843, https://oeis.org/A308843
David A. Corneth 猜想的下界包含 195。原条目称表内均成立，但
https://oeis.org/A308843/b308843.txt 第 195、196 项分别为 1703121、1701579。
保留原不等式和下界，证明文件独立计算这两项。
-/
namespace OMA.S_oeis_a308843_c2

/-- 检查从 2 到 m + 1 的所有整数的平方都不整除 x。 -/
def checkSquares (x : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => x % ((m + 2) * (m + 2)) != 0 && checkSquares x m

/-- 正无平方因子数只需试除至平方根。 -/
def sf (x : ℕ) : Bool := x != 0 && checkSquares x (Nat.sqrt x - 1)

/-- 无平方因子数的生成多项式在 b 处的值，指数从 1 到 t。 -/
def poly (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => poly b t + (if sf (t + 1) then b ^ (t + 1) else 0)

/-- 区间 [lo,hi] 内无平方因子数的无序二元组生成函数，允许重复。
平方枚举有序对，再加一次对角项，除以二后每个无序对恰好一次。 -/
def pairs (b lo hi : ℕ) : ℕ :=
  let p := poly b hi - poly b (lo - 1)
  let diag := poly (b*b) hi - poly (b*b) (lo - 1)
  (p*p + diag) / 2

/-- 固定第三份 j。较小两份均在 [1,j]，较大两份均在 [j,n]。
乘积中次数 n-j 的系数就是分拆数。基数超过所有四元组数 n^4，
因此每个系数独占一位，没有进位。 -/
def weight (n j : ℕ) : ℕ :=
  let b := n^4 + 2
  if sf j then
    j * ((pairs b 1 j * pairs b j n / b ^ (n - j)) % b)
  else 0

/-- 累加第三份不超过 t 的贡献。 -/
def total (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => total n t + weight n (t + 1)

/-- 第三份及更大两份之和至少为第三份的三倍。 -/
def a (n : ℕ) : ℕ := total n (n / 3)

theorem main : ∀ k : ℕ, 4 * k + 3 ≥ 195 → a (4 * k + 3) < a (4 * k + 4) := by sorry

end OMA.S_oeis_a308843_c2

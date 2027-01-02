-- corrects: oeis-a379817
import Mathlib

/-!
# OEIS A379817 的四项猜想

采用 A329369 中与 Ehrenborg 和 Steingrímsson 命题 2.5 等价的三项递推。
`powers n m` 存储 b(2^m n)。若 x(m) = b(2^m n)，则插入末位 1 得到
y(m) = b(2^m (2n+1))。此时 y(0) = x(0)，而 y(m+1) 是
b(2^(m+1) n)、y(m) 和 b(2^m (4n+1)) 的和，末项由移位后的 x 递归计算。

线性方程组采用有理数域。列从 0 编号，`R k j` 表示原文的 R(k,j+1)。
-/

namespace OMA.S_oeis_a379817_c2

open Finset

def shift (x : ℕ → ℚ) (m : ℕ) : ℚ := x (m + 1)

def appendOne : ℕ → (ℕ → ℚ) → ℚ
  | 0, x => x 0
  | m + 1, x => x (m + 1) + appendOne m x + appendOne m (shift x)

def oddStream (x : ℕ → ℚ) (m : ℕ) : ℚ := appendOne m x

def powers : ℕ → ℕ → ℚ :=
  Nat.binaryRec (motive := fun _ => ℕ → ℚ) (fun _ => 1)
    (fun bit _ x => if bit then oddStream x else shift x)

def b (n : ℕ) : ℚ := powers n 0

def wt : ℕ → ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 0 (fun bit _ w => if bit then w + 1 else w)

/- 末位为 1 时的递推延伸至 n = 0，给出 c(1,1) = 1。
   第 0 列从 1 开始，奇数处复制，偶数处乘以 wt(n)+1，正是 A341392。 -/
def oddRow (w : ℕ) (x : ℕ → ℚ) : ℕ → ℚ
  | 0 => x 0
  | j + 1 => x (j + 1) + (w + 1 - (j : ℚ)) * x j

def c : ℕ → ℕ → ℚ :=
  Nat.binaryRec (motive := fun _ => ℕ → ℚ) (fun j => if j = 0 then 1 else 0)
    (fun bit n x => if bit then oddRow (wt n) x
      else fun j => (wt n + 1 - (j : ℚ)) * oddRow (wt n) x j)

/-- 有符号第一类 Stirling 数 s(n+1,j+1)，用标准递推定义。 -/
def signed : ℕ → ℕ → ℚ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, 0 => -(n + 1 : ℚ) * signed n 0
  | n + 1, j + 1 => signed n j - (n + 1 : ℚ) * signed n (j + 1)

def systemRow (k : ℕ) (r : ℕ → ℚ) : Prop :=
  ∀ i < k, b (2^k * (2^(i+1) - 1)) =
    ∑ j ∈ range k, b (2^j * (2^(i+1) - 1)) * r j

def f (R : ℕ → ℕ → ℚ) (n k : ℕ) : ℚ :=
  b (2^k * (2*n+1)) - ∑ j ∈ range k, b (2^j * (2*n+1)) * R k j

def T (R : ℕ → ℕ → ℚ) (n k : ℕ) : ℚ := f R n k / f R (2^k-1) k

theorem main :
    ∃ R : ℕ → ℕ → ℚ,
      (∀ k, systemRow k (R k) ∧
        (∀ r, systemRow k r → ∀ j < k, r j = R k j) ∧
        (∀ j < k, R k j = -signed (k+1) (j+1))) ∧
      (∀ k, f R (2^k-1) k = (Nat.factorial (k+1) : ℚ)^2) ∧
      (∀ n k, k ≤ n → T R (2^n-1) k = (Nat.stirlingSecond (n+1) (k+1) : ℚ)) ∧
      (∀ n k, k ≤ wt n → T R n k = c n (wt n - k)) := by sorry

end OMA.S_oeis_a379817_c2

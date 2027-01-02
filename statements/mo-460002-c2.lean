-- corrects: mo-460002
import Mathlib

/-!
MathOverflow 460002 问能否更简便地求逆，或把时间降到 O(n log n)。
这里回答前一问。用 GF(p) 上的循环卷积和系数重排（同址时求和）构成一元电路。
输入是任意首列，按 ZMod n 编号。群代数的乘法正是模 X^n - 1 的乘法。
只需预先在 p^0,...,p^n 模 n 的余数中找一对相等项，位置记作 a 和 a+d+1。
此步骤只依赖 p,n，可用长度 n 的表依次记录各余数首次出现的位置。

计数包括每个卷积、每次系数重排以及末尾验算用的一个卷积。重排的乘数
p^k mod n 可预先算好，每次重排至多累加 n 个系数。界限针对这些向量操作，
不声称总运行时间为 O(n log n)。算法无需单位根、扩域或多项式 gcd。
https://mathoverflow.net/questions/460002
-/

namespace OMA.S_mo_460002_c2

abbrev Col (p n : ℕ) := AddMonoidAlgebra (ZMod p) (ZMod n)

noncomputable def mat {p n : ℕ} (x : Col p n) :=
  Matrix.circulant (fun i => x.coeff i)

/-- pipe 先计算左侧一次，结果作为右侧电路的输入，可重复取用。 -/
inductive Circuit where
  | inp
  | unit
  | conv (f g : Circuit)
  | scatter (k : ℕ) (f : Circuit)
  | pipe (f g : Circuit)

def Circuit.cost : Circuit → ℕ
  | .inp | .unit => 0
  | .conv f g => f.cost + g.cost + 1
  | .scatter _ f => f.cost + 1
  | .pipe f g => f.cost + g.cost

noncomputable def Circuit.run {p n : ℕ} : Circuit → Col p n → Col p n
  | .inp, x => x
  | .unit, _ => 1
  | .conv f g, x => f.run x * g.run x
  | .scatter k f, x =>
      AddMonoidAlgebra.mapDomain (fun i : ZMod n => (p : ZMod n) ^ k * i) (f.run x)
  | .pipe f g, x => g.run (f.run x)

/-- 二分计算 k 项乘积，所用 Frobenius 次数依次为 0,t,...,(k-1)t。
t = 0 给出普通二进制乘幂，t = 1 给出连续 Frobenius 像的乘积。 -/
def chain (t k : ℕ) : Circuit :=
  if _h : k = 0 then .unit else
    let twice := Circuit.pipe (chain t (k / 2)) (.conv .inp (.scatter (t * (k / 2)) .inp))
    if k % 2 = 0 then twice else .conv .inp (.scatter t twice)
termination_by k
decreasing_by omega

/-- 对输入 x，先用 u = x^(p-2) 和 v = x*u 组成两个连续乘积。 -/
def candidate (p a d : ℕ) : Circuit :=
  let u := chain 0 (p - 2)
  let v := Circuit.conv .inp u
  .conv (.pipe v (chain 1 a))
    (.scatter a (.conv u (.scatter 1 (.pipe v (chain 1 d)))))

/-- 对每个素数和每个正阶数均有参数，满足碰撞条件的任意参数都可用。
验算结果等于单位首列恰好刻画可逆性，此时输出生成双侧逆矩阵。 -/
theorem main : ∀ (p n : ℕ) [Fact p.Prime] [NeZero n],
    (∃ a d : ℕ, a + (d + 1) ≤ n ∧ (p : ZMod n) ^ a = (p : ZMod n) ^ (a + (d + 1))) ∧
    ∀ a d : ℕ, a + (d + 1) ≤ n → (p : ZMod n) ^ a = (p : ZMod n) ^ (a + (d + 1)) →
      (candidate p a d).cost + 1 ≤ 12 * Nat.log 2 p + 8 * Nat.log 2 n + 27 ∧
      ∀ x : Col p n, let y := (candidate p a d).run x
        (IsUnit (mat x) ↔ x * y = 1) ∧
        (IsUnit (mat x) → mat x * mat y = 1 ∧ mat y * mat x = 1) := by sorry

end OMA.S_mo_460002_c2

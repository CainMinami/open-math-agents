-- corrects: mo-405933
import Mathlib

/-!
MathOverflow 405933。原题未限定输入编码。这里用初值为 1 的单寄存器程序表示数，
允许加常数、乘常数和平方。literal 可以表示任意自然数，power 按指数的二进制位
生成平方乘法程序。只有数学规格使用 value，判定过程无需先展开巨幂。

采用 François Brunault 在原题评论中提出的低位取模思路。每轮 probe 遍历一次程序，
同时计算模 m 的余数和截断到 m 的值。后者识别最高位，避免把前导零计入。
grow 计算循环次数上界。check 返回判定结果和实际探测次数，数字 0 本身记为一位零。

定理给出任意进制和程序的正确性与精确停止条件，并统计区间 [0, u * b^k) 内
超过 k 轮的输入数。这里计的是探测次数，无零时可能需要检查全部数位。
-/
namespace OMA.S_mo_405933_c2

inductive Op where
  | add (c : ℕ)
  | mul (c : ℕ)
  | sq

def step (x : ℕ) : Op → ℕ
  | .add c => x + c
  | .mul c => x * c
  | .sq => x * x

def value (p : List Op) : ℕ := p.foldl step 1

def power (a e : ℕ) : List Op :=
  e.bits.reverse.flatMap fun d => [Op.sq, Op.mul (if d then a else 1)]

def grow (k : ℕ) : Op → ℕ
  | .add c => k + c + 1
  | .mul c => k + c + 1
  | .sq => k + k

def probe (p : List Op) (m : ℕ) : ℕ × ℕ :=
  p.foldl (fun x op => (step x.1 op % m, min (step x.2 op) m)) (1 % m, min 1 m)

def scan (p : List Op) (b : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, j => (false, j)
  | fuel + 1, j =>
    let t := b ^ j
    let r := probe p (t * b)
    if r.1 < t then (true, j + 1)
    else if r.2 < t * b then (false, j + 1)
    else scan p b fuel (j + 1)

def check (b : ℕ) (p : List Op) : Bool × ℕ :=
  scan p b (p.foldl grow 1) 0

def hasZero (b n : ℕ) : Prop :=
  n = 0 ∨ ∃ j : ℕ, b ^ j ≤ n ∧ n / b ^ j % b = 0

def literal (n : ℕ) : List Op := [.mul n]

theorem main :
    (∀ b : ℕ, 2 ≤ b → ∀ p : List Op,
      ((check b p).1 = true ↔ hasZero b (value p)) ∧
      (∀ k : ℕ, k < (check b p).2 ↔
        k = 0 ∨ (b ^ k ≤ value p ∧ ∀ i < k, value p / b ^ i % b ≠ 0))) ∧
    (∀ b k u : ℕ, 2 ≤ b → 0 < k →
      ((Finset.range (u * b ^ k)).filter fun n => k < (check b (literal n)).2).card =
        (u - 1) * (b - 1) ^ k) ∧
    (∀ a e : ℕ, value (power a e) = a ^ e ∧ (power a e).length = 2 * e.bits.length) ∧
    check 10 (power 2 (13579 ^ 3597)) = (true, 8) := by sorry

end OMA.S_mo_405933_c2

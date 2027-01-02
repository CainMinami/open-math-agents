-- corrects: mo-292152
import Mathlib

/-!
https://mathoverflow.net/questions/292152

原题问是否存在更快的情形。这里比较承诺两两互素的有序三元组上的整数算术次数。
加、减、乘、整除、取余、比较各计一次，赋值、类型转换、布尔组合和计数器免费。
只展开各程序在所研究输入上经过的分支。返回 none 表示超出所展开的路径。
结论要求每条路径都成功，并从非负整数表示的定义证明其输出正确。

Tripathi, J. Number Theory 170 (2017), Theorem 4, p. 378.
Ramírez Alfonsín & Rødseth, Numerical semigroups: Apéry sets and Hilbert series,
§§4.1, 4.3, k = 1. 后者给出 Greenberg 正余数加速算法的版本。
两种通用算法都从原始三元组用扩展欧几里得算法求 s₀。比较不涵盖预先提供
逆元、给通用算法也增设特例识别、或以位运算计费的情形。
-/

namespace OMA.S_mo_292152_c2

structure Counted (α : Type) where
  val : α
  cost : ℕ

instance : Monad Counted where
  pure x := ⟨x, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

def tick {α : Type} (v : α) : Counted α := ⟨v, 1⟩

/-- 当 a>4、a+c=3b 且 a≡1 (mod 3)，则 ℓ=3，k=2，r̄=1。
此时 b(ℓ-r̄)=2b<c，定理 4 第二支直接给出 c⌊a/3⌋-a。
两个识别条件也计费。 -/
def tripathi (a b c : ℕ) : Counted (Option ℕ) := do
  let x ← tick (a + c)
  let y ← tick (3 * b)
  let h ← tick (decide (x = y))
  let r ← tick (a % 3)
  let j ← tick (decide (r = 1))
  let m ← tick (a / 3)
  let w ← tick (c * m)
  let f ← tick (w - a)
  pure (if h && j then some f else none)

/-- Bézout 系数。终止时只测试零，每轮另有取余、整除、乘、减。 -/
def bez (x y : ℕ) : Counted (ℤ × ℤ) :=
  if h : x = 0 then ⟨(0, 1), 1⟩
  else
    let z := bez (y % x) x
    ⟨(z.val.2 - (↑(y / x) : ℤ) * z.val.1, z.val.1), z.cost + 5⟩
termination_by x
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- d=b-a，求解 d s₀ ≡ c (mod a)。 -/
def initial (a b c : ℕ) : Counted ℕ := do
  let d ← tick (b - a)
  let z ← bez d a
  let u ← tick (z.1 * (c : ℤ))
  let s ← tick (u % (a : ℤ))
  pure s.toNat

/-- 取两个 Apéry 矩形右上角的较大权重，再减 a。
参数依次为 sᵥ, sᵥ₊₁, Pᵥ, Pᵥ₊₁。 -/
def corners (a b c s t p q : ℕ) : Counted ℕ := do
  let x ← tick (s - t)
  let y ← tick (x - 1)
  let z ← tick (q - 1)
  let u ← tick (b * y)
  let v ← tick (c * z)
  let w ← tick (u + v)
  let i ← tick (s - 1)
  let j ← tick (q - p)
  let k ← tick (j - 1)
  let l ← tick (b * i)
  let m ← tick (c * k)
  let n ← tick (l + m)
  let top ← tick (max w n)
  tick (top - a)

/-- Rødseth 负余数算法在 R₀>0、R₁≤0 时的完整路径。 -/
def rodStep (a b c s : ℕ) : Counted (Option ℕ) := do
  let u ← tick (b * s)
  let pos ← tick (decide (c < u))
  let v ← tick (a + s)
  let w ← tick (v - 1)
  let q ← tick (w / s)
  let l ← tick (q * s)
  let t ← tick (l - a)
  let x ← tick (b * t)
  let y ← tick (c * q)
  let stop ← tick (decide (x ≤ y))
  let f ← corners a b c s t 1 q
  pure (if pos && stop then some f else none)

def rodseth (a b c : ℕ) : Counted (Option ℕ) := do
  let s ← initial a b c
  rodStep a b c s

/-- Greenberg 加速版，Algorithm Apéry 的第一个偶数停止点 T₂≤0<T₀。
以自然数存储 -T₂，按第 5 步的矩阵还原两个角。 -/
def greenStep (a b c s : ℕ) : Counted (Option ℕ) := do
  let x ← tick (b * s)
  let y ← tick (x - c)
  let t0 ← tick (y / a)
  let pos ← tick (decide (0 < t0))
  let q ← tick (a / s)
  let r ← tick (a % s)
  let nz ← tick (decide (0 < r))
  let j ← tick (q * t0)
  let t1 ← tick (b - j)
  let k ← tick (s / r)
  let r2 ← tick (s % r)
  let l ← tick (k * q)
  let p2 ← tick (l + 1)
  let h ← tick (k * t1)
  let stop ← tick (decide (t0 ≤ h))
  let negT2 ← tick (h - t0)
  let g ← tick (negT2 / t1)
  let gamma ← tick (g + 1)
  let u ← tick (gamma * r)
  let sv ← tick (u + r2)
  let v ← tick (g * r)
  let sn ← tick (v + r2)
  let i ← tick (gamma * q)
  let pv ← tick (p2 - i)
  let o ← tick (g * q)
  let pn ← tick (p2 - o)
  let f ← corners a b c sv sn pv pn
  pure (if pos && nz && stop then some f else none)

def greenberg (a b c : ℕ) : Counted (Option ℕ) := do
  let s ← initial a b c
  greenStep a b c s

def ThreeGap (a b c f : ℕ) : Prop :=
  IsGreatest {n : ℕ | ¬ ∃ x y z : ℕ, n = a*x + b*y + c*z} f

/-- 在同一无限输入族上，两种通用实现与公式的成本比都趋于无穷。 -/
theorem main : ∀ n : ℕ,
    ∃ a b c f : ℕ,
    n + 5 ≤ a ∧ a < b ∧ b < c ∧
    a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    c < a*b-a-b ∧ (¬ ∃ x y : ℕ, c = a*x + b*y) ∧
    a+c = 3*b ∧ a % 3 = 1 ∧ ThreeGap a b c f ∧
    (tripathi a b c).val = some f ∧
    (rodseth a b c).val = some f ∧
    (greenberg a b c).val = some f ∧
    (tripathi a b c).cost = 8 ∧
    n * (tripathi a b c).cost < (rodseth a b c).cost ∧
    n * (tripathi a b c).cost < (greenberg a b c).cost := by sorry

end OMA.S_mo_292152_c2

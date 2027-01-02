-- corrects: oeis-a171111
import Mathlib

/-!
# OEIS A171111 — 亏格为 3 的平面曲线的 Gromov–Witten 数

https://oeis.org/A171111 所引 Eguchi–Xiong (arXiv:hep-th/9801010, (31))
预测了复射影平面中次数 d、亏格 3、通过 3d+2 个一般点的不可约曲线数。

这里采用这些不变量的等价递推刻画。几何解释依据下列已发表的结果，
Lean 中的任务是从递推式算出三个数值，几何对应定理本身不在形式化范围内。

* Gathmann–Markwig, arXiv:math/0504392, Definitions 2.2–2.3, Theorem 2.4
  给出 Caporaso–Harris 递推。相对计数允许可约曲线。
* Fomin–Mikhalkin, arXiv:0906.3828, §1, (1.7)–(1.10)
  给出 Severi 度与不可约曲线 Gromov–Witten 数之间的分解公式。
  本文件按包含第一个指定点的分量反解该式。以点数 m 代替节点数 δ 时，
  δ = d(d+3)/2 - m，故分量的点数相加已计入不同分量间的交点。
-/

namespace OMA.S_oeis_a171111_c2

noncomputable section

/-- 有限和，指标从 0 到 n-1。 -/
def sumBelow (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i) n

/-- 与 f n 相同。先归约自然数参数，使相同接触条件的子问题可共享计算。 -/
def atNat (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) (1 + n) (f 0) f

/-- 接触向量以 B 进制表示，最低位是阶数 1 的接触点数。
B 取初始次数加一，所以递推过程中各位相加均不会进位。 -/
def digit (B v k : ℕ) : ℕ := v / B ^ (k - 1) % B

/-- 枚举 α 中被移去的子向量 ρ，允许阶数 1 到 k。
向 f 传入 ρ 及其加权和 Iρ，系数为各阶二项式 C(αᵢ,ρᵢ) 之积。 -/
def removeFixed (B a k : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) f
    (fun i recSum r w =>
      let c := digit B a (i + 1)
      if c = 0 then recSum r w else
      sumBelow (c + 1) fun j =>
        c.choose j * recSum (r + j * B ^ i) (w + j * (i + 1))) k 0 0

/-- 枚举 Iγ = w 的新自由接触向量，阶数不超过 k。
向 f 传入 β+γ，系数为 ∏ i^γᵢ C(βᵢ+γᵢ,γᵢ)。 -/
def addFree (B b k w : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun t v => if t = 0 then f v else 0)
    (fun i recSum t v =>
      if t = 0 then f v else
      if t < i + 1 then recSum t v else
      sumBelow (t / (i + 1) + 1) fun j =>
        (i + 1) ^ j * (digit B b (i + 1) + j).choose j *
          recSum (t - j * (i + 1)) (v + j * B ^ i)) k w b

/-- Caporaso–Harris 相对计数。参数为点数 m、次数 d、固定和自由接触向量 α、β。
用 m = 2d+g+|β|-1 代替可为负的亏格。两项均消耗一个点。
第一项把一个自由接触固定，第二项剥离直线，此时 Iγ = Iρ-1，
等价的亏格变化为 g-g' = |γ|-1。零次只计无点条件的空曲线一次，
这样一次时得到过两个一般点或过一个一般点及一个固定接触点的唯一直线。
正次数时 g ≥ 1-d，故 m ≥ d，而 m 不超过完整线性系的维数。 -/
def relative (B m : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun d _ _ => if d = 0 then 1 else 0)
    (fun n prev d a b =>
      if n + 1 < d ∨ d * (d + 3) / 2 < n + 1 then 0 else
      (sumBelow d fun i =>
        if digit B b (i + 1) = 0 then 0 else
        (i + 1) * atNat (a + B ^ i) fun x => atNat (b - B ^ i) fun y => prev d x y) +
      (removeFixed B a d fun r w =>
        if w = 0 then 0 else
        addFree B b (w - 1) (w - 1) fun v =>
          atNat (d - 1) fun e => atNat (a - r) fun x => atNat v fun y => prev e x y)) m

/-- d 次曲线经过 m 个一般点的 Severi 度。没有固定接触，只有 d 个自由单接触。 -/
def severi (d m : ℕ) : ℕ :=
  atNat d fun e => atNat m fun n => relative (e + 1) n e 0 e

/-- 在 k ≤ n 时用阶乘计算二项式系数。 -/
def binom (n k : ℕ) : ℕ :=
  n.factorial / (k.factorial * (n - k).factorial)

/-- 在次数上递推不可约曲线数。第 d 层保留所有较低次数的值。
从 Severi 度中扣除经过首点的分量次数 e < d 的全部情形。
该分量经过 k 个点，另选 k-1 个点有 C(m-1,k-1) 种方式。
其亏格在 0 到 (e-1)(e-2)/2 之间，其余分量合计至少需要 2(d-e) 个点。 -/
def connectedUpTo (bound : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun n prev d m =>
      if d ≠ n + 1 then prev d m else
      if m < 3 * d - 1 ∨ d * (d + 3) / 2 < m then 0 else
      severi d m - sumBelow n fun i =>
        let e := i + 1
        sumBelow ((e - 1) * (e - 2) / 2 + 1) fun g =>
          let k := 3 * e + g - 1
          if m < k + 2 * (d - e) then 0 else
          binom (m - 1) (k - 1) * prev e k * severi (d - e) (m - k)) bound

/-- 复射影平面中次数 d、亏格 g 的点约束 Gromov–Witten 数。 -/
def planeGW (d g : ℕ) : ℕ := connectedUpTo d d (3 * d + g - 1)

end

theorem main :
    planeGW 8 3 = 800457740515775 ∧
    planeGW 9 3 = 5039930694167991360 ∧
    planeGW 10 3 = 38747510483053595091600 := by sorry

end OMA.S_oeis_a171111_c2

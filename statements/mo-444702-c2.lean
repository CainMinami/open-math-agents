-- corrects: mo-444702
import Mathlib

/-!
# 零测度闭集的并与弱 König 引理

https://mathoverflow.net/questions/444702

给出同时分离两个蕴涵的 ω-反模型。采用 RCA₀ 的标准 ω-模型刻画，
二阶部分用全函数表示，构成 Turing ideal。自然数是标准的，归纳自动成立。
对模型中的任意有限组参数可计算的全函数仍在模型中，这给出 Δ₁⁰ 理解。
这样的一个反模型就足以否定在 RCA₀ 上的可证性。

实数用快速逼近的二进有理数列表示。ℝ 只用于在外部解释名字和区间。
将误差小于网格间距四分之一的有理逼近舍入到最近的非负网格点，
即可得到下述名字。开集编码为可枚举的基区间之并，闭集由补集的开码给出。
任意有理开区间都可在 [0,1] 上有效分解为基区间之并。
对零测覆盖，长度为 L 的小区间也可用一个基区间放大覆盖，取网格间距
L < h ≤ 2L 并将中点舍入到最近的网格点即可，长度至多放大四倍。
若中点为负且区间与 [0,1] 相交，可直接取中心 0。
总长度严格小于 ε 用所有有限部分和有一个严格小于 ε 的共同上界表示，
不额外要求模型中存在一个表示无穷和的实数。
-/

namespace OMA.S_mo_444702_c2

abbrev Family := Set (ℕ → ℕ)

/-- Oracle 推导是有限的，所以每个推导仅用到有限多个模型参数。 -/
def RCA0Omega (M : Family) : Prop :=
  ∀ f : ℕ → ℕ, ComputableIn ((fun g : ℕ → ℕ => fun i => Part.some (g i)) '' M) f → f ∈ M

noncomputable def mesh (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

def UnitReal (M : Family) (x : ℝ) : Prop :=
  x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ a ∈ M, ∀ n, |x - a n * mesh n| < mesh n

/-- 0 是空区间，其余代码表示中心为 y / 2ⁿ、半径为 1 / 2ⁿ 的开区间。
这些区间构成 [0,1] 的有效基。 -/
def InInterval (x : ℝ) : ℕ → Prop
  | 0 => False
  | c + 1 => |x - (Nat.unpair c).2 * mesh (Nat.unpair c).1| < mesh (Nat.unpair c).1

noncomputable def lengthOf : ℕ → ℝ
  | 0 => 0
  | c + 1 => 2 * mesh (Nat.unpair c).1

/-- 以单个二阶参数同时编码整列闭集。 -/
def closedAt (C : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i, ¬ InInterval x (C (Nat.pair n i))}

def NullIn (M : Family) (S : Set ℝ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ I ∈ M,
    (∃ b : ℚ, b < ε ∧ ∀ N : ℕ, ∑ i ∈ Finset.range N, lengthOf (I i) ≤ (b : ℝ)) ∧
    ∀ x, UnitReal M x → x ∈ S → ∃ i, InInterval x (I i)

def PHP (M : Family) : Prop :=
  ∀ C ∈ M, (∀ n, NullIn M (closedAt C n)) → NullIn M (⋃ n, closedAt C n)

/-- n 位串由小于 2ⁿ 的自然数表示，首位是最低位，取前缀即取余。 -/
def level (T : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter fun y => T (Nat.pair n y) ≠ 0

def IsTree (T : ℕ → ℕ) : Prop :=
  ∀ n y, y ∈ level T n → ∀ m ≤ n, y % (2 ^ m) ∈ level T m

def HasPath (M : Family) (T : ℕ → ℕ) : Prop :=
  ∃ p ∈ M, (∀ n, p n ∈ level T n) ∧ ∀ n m, m ≤ n → p n % (2 ^ m) = p m

def WKL (M : Family) : Prop :=
  ∀ T ∈ M, IsTree T → (∀ n, (level T n).Nonempty) → HasPath M T

def WWKL (M : Family) : Prop :=
  ∀ T ∈ M, IsTree T → (∃ d : ℕ, ∀ n, 2 ^ n ≤ d * (level T n).card) → HasPath M T

theorem main : ∃ M : Family, RCA0Omega M ∧ PHP M ∧ ¬ WKL M ∧ ¬ WWKL M := by sorry

end OMA.S_mo_444702_c2

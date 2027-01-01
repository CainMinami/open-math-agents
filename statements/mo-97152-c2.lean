-- corrects: mo-97152
import Mathlib

/-!
# 闭区间上显式解析函数的严格正性判定

原题 https://mathoverflow.net/questions/97152
作者对输入形式的说明 https://stackoverflow.com/posts/10625585/comments

原题未指定封闭的元件函数库。这里考察一般解析形式能否统一判定。
允许有理数、多项式运算、正弦、余弦、指数和由有限递推式给出系数的
指数生成函数。前几项已能直接写出题中的两种电路模型。幂级数给出一类
具有精确 Taylor 数据的非线性元件特性。结论不涉及仅使用初等运算的
子语言是否可判定。

判定器读到区间两端、完整公式树和一阶导数树。任意阶导数可继续符号求导。
有理端点已足以检验一般算法。只要求在满足解析性和导数条件的输入上停机。
-/

namespace OMA.S_mo_97152_c2

/-- 自然数列的有限递推式。用自然数配对表示多元参数。 -/
inductive Recurrence where
  | lit (m : ℕ)
  | index
  | succ
  | left
  | right
  | pair (a b : Recurrence)
  | comp (a b : Recurrence)
  | fold (initial step : Recurrence)

/-- fold 在参数 z、阶数 n 上从 initial(z) 出发，
第 i 步用 step(z, i, 前一项) 求下一项，恰好迭代 n 次。 -/
def Recurrence.term : Recurrence → ℕ → ℕ
  | .lit m => fun _ => m
  | .index => id
  | .succ => Nat.succ
  | .left => fun n => n.unpair.1
  | .right => fun n => n.unpair.2
  | .pair a b => fun n => Nat.pair (a.term n) (b.term n)
  | .comp a b => fun n => a.term (b.term n)
  | .fold a b => Nat.unpaired fun z n =>
      n.rec (a.term z) fun i v => b.term (Nat.pair z (Nat.pair i v))

def Recurrence.tree : Recurrence → ℕ
  | .lit m => Nat.pair 0 m
  | .index => Nat.pair 1 0
  | .succ => Nat.pair 2 0
  | .left => Nat.pair 3 0
  | .right => Nat.pair 4 0
  | .pair a b => Nat.pair 5 (Nat.pair a.tree b.tree)
  | .comp a b => Nat.pair 6 (Nat.pair a.tree b.tree)
  | .fold a b => Nat.pair 7 (Nat.pair a.tree b.tree)

/-- 指数生成函数的第 k 阶导数的幂级数系数。
原数列取递推式非零项的指示值，故绝对值由 1/n! 控制。 -/
noncomputable def coeff (a : Recurrence) (k n : ℕ) : ℝ :=
  if a.term (n + k) = 0 then 0 else (n.factorial : ℝ)⁻¹

noncomputable def egf (a : Recurrence) (k : ℕ) (x : ℝ) : ℝ :=
  ∑' n, coeff a k n * x ^ n

inductive Formula where
  | X
  | rat (q : ℚ)
  | add (u v : Formula)
  | mul (u v : Formula)
  | neg (u : Formula)
  | sin (u : Formula)
  | cos (u : Formula)
  | exp (u : Formula)
  | series (a : Recurrence) (k : ℕ)

noncomputable def Formula.val : Formula → ℝ → ℝ
  | .X => fun x => x
  | .rat q => fun _ => q
  | .add u v => fun x => u.val x + v.val x
  | .mul u v => fun x => u.val x * v.val x
  | .neg u => fun x => -u.val x
  | .sin u => fun x => Real.sin (u.val x)
  | .cos u => fun x => Real.cos (u.val x)
  | .exp u => fun x => Real.exp (u.val x)
  | .series a k => egf a k

def Formula.diff : Formula → Formula
  | .X => .rat 1
  | .rat _ => .rat 0
  | .add u v => .add u.diff v.diff
  | .mul u v => .add (.mul u.diff v) (.mul u v.diff)
  | .neg u => .neg u.diff
  | .sin u => .mul (.cos u) u.diff
  | .cos u => .mul (.neg (.sin u)) u.diff
  | .exp u => .mul (.exp u) u.diff
  | .series a k => .series a (k + 1)

def Formula.tree : Formula → ℕ
  | .X => Nat.pair 0 0
  | .rat q => Nat.pair 1 (Encodable.encode q)
  | .add u v => Nat.pair 2 (Nat.pair u.tree v.tree)
  | .mul u v => Nat.pair 3 (Nat.pair u.tree v.tree)
  | .neg u => Nat.pair 4 u.tree
  | .sin u => Nat.pair 5 u.tree
  | .cos u => Nat.pair 6 u.tree
  | .exp u => Nat.pair 7 u.tree
  | .series a k => Nat.pair 8 (Nat.pair a.tree k)

def input (l r : ℚ) (e : Formula) : ℕ :=
  Nat.pair (Encodable.encode (l, r)) (Nat.pair e.tree e.diff.tree)

theorem main : ¬ ∃ test : ℕ →. Bool, Partrec test ∧
    ∀ (l r : ℚ) (e : Formula), l < r →
      AnalyticOnNhd ℝ e.val (Set.Icc (l : ℝ) (r : ℝ)) →
      (∀ k : ℕ, ∀ x ∈ Set.Icc (l : ℝ) (r : ℝ),
        iteratedDeriv k e.val x = (Formula.diff^[k] e).val x) →
      ∃ ans ∈ test (input l r e),
        (ans = true ↔ ∀ x ∈ Set.Icc (l : ℝ) (r : ℝ), 0 < e.val x) := by sorry

end OMA.S_mo_97152_c2

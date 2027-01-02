-- corrects: oeis-a165105
import Mathlib

/-!
# 八进制 Kaprekar 不动点的生成函数与递推

https://oeis.org/A165105 与 https://oeis.org/A165066 所列公式相同。
这里保留 A165105 的八进制设定，求出适合八进制的公式。
分类参考 Kay 和 Downes-Ward, arXiv:2408.12257, §5，完备性也在证明中处理。

用排序减法的数位差记录不动点。把降序和升序两个数从高位开始逐列相减，
暂不借位。差从大到小排列，后半与前半反号。正差 1 到 7 的重数依次为
a 到 g，中间 z 列差为零。用累计位数描述排序，保留升序数前导零所占的列。
计数的对象是满足映射关系的规范八进制数位串。
-/

namespace OMA.S_oeis_a165105_c2

structure Gaps where
  z : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ

def Gaps.pairs (x : Gaps) : ℕ := x.a + x.b + x.c + x.d + x.e + x.f + x.g

def Gaps.width (x : Gaps) : ℤ := 2 * (x.pairs : ℤ) + x.z

def Gaps.hi (x : Gaps) : ℕ :=
  if 0 < x.g then 7 else if 0 < x.f then 6 else if 0 < x.e then 5 else
  if 0 < x.d then 4 else if 0 < x.c then 3 else if 0 < x.b then 2 else 1

def Gaps.lo (x : Gaps) : ℕ :=
  if 0 < x.a then 1 else if 0 < x.b then 2 else if 0 < x.c then 3 else
  if 0 < x.d then 4 else if 0 < x.e then 5 else if 0 < x.f then 6 else 7

/-- 验证重新排序后差至少为 t 的列数 s。第 i 步的 l、l' 分别统计小于 i、
不超过 i 的位数，r 统计至少为 i+t 的位数。前 min(l',r) 列的差至少是 t。
超过 max(l,r) 的列差小于 t。对所有分界 i 检查两界就精确确定了 s，
若两个值 s < u 同时满足条件，从 l = 0 ≤ s 开始，由 u ≤ r 推出 l' ≤ s，
逐步传递至末步 i = 8-t 时将有 u ≤ r = 0，矛盾。 -/
def cuts (s : ℤ) : List ℤ → List ℤ → Prop
  | [l], [r] => s ≤ l ∨ s ≤ r
  | l :: l' :: ls, r :: r' :: rs =>
    (l' ≤ s ∨ r ≤ s) ∧ (s ≤ l ∨ s ≤ r) ∧ cuts s (l' :: ls) (r' :: rs)
  | _, _ => False

/-- 从输入的八个数位重数检查全部七个正差的累计重数。 -/
def matchesGaps (x : Gaps) (k0 k1 k2 k3 k4 k5 k6 k7 : ℤ) : Prop :=
  let l1 := k0
  let l2 := l1 + k1
  let l3 := l2 + k2
  let l4 := l3 + k3
  let l5 := l4 + k4
  let l6 := l5 + k5
  let l7 := l6 + k6
  let r1 := k7
  let r2 := r1 + k6
  let r3 := r2 + k5
  let r4 := r3 + k4
  let r5 := r4 + k3
  let r6 := r5 + k2
  let r7 := r6 + k1
  let s7 : ℤ := x.g
  let s6 := s7 + x.f
  let s5 := s6 + x.e
  let s4 := s5 + x.d
  let s3 := s4 + x.c
  let s2 := s3 + x.b
  let s1 := s2 + x.a
  cuts s7 [0,l1] [r1,0] ∧
  cuts s6 [0,l1,l2] [r2,r1,0] ∧
  cuts s5 [0,l1,l2,l3] [r3,r2,r1,0] ∧
  cuts s4 [0,l1,l2,l3,l4] [r4,r3,r2,r1,0] ∧
  cuts s3 [0,l1,l2,l3,l4,l5] [r5,r4,r3,r2,r1,0] ∧
  cuts s2 [0,l1,l2,l3,l4,l5,l6] [r6,r5,r4,r3,r2,r1,0] ∧
  cuts s1 [0,l1,l2,l3,l4,l5,l6,l7] [r7,r6,r5,r4,r3,r2,r1,0]

/-- 降序数减升序数时，从高位到低位的正差，以及负差逐列借位后的数位。
负差部分暂按每列都向右边借出 1 计算。 -/
def Gaps.front (x : Gaps) : List ℕ :=
  List.replicate x.g 7 ++ List.replicate x.f 6 ++ List.replicate x.e 5 ++
  List.replicate x.d 4 ++ List.replicate x.c 3 ++ List.replicate x.b 2 ++
  List.replicate x.a 1

def Gaps.back (x : Gaps) : List ℕ :=
  List.replicate x.a 6 ++ List.replicate x.b 5 ++ List.replicate x.c 4 ++
  List.replicate x.d 3 ++ List.replicate x.e 2 ++ List.replicate x.f 1 ++
  List.replicate x.g 0

/-- 实际的逐列减法。末位无须向右借出 1，故为 8-hi。借位经过中间的
零差列（得到 z 个 7），一直传到最后一个正差列，其数位变为 lo-1。 -/
def Gaps.result (x : Gaps) : List ℕ :=
  if x.pairs = 0 then [0] else
  x.front.dropLast ++ [x.lo - 1] ++ List.replicate x.z 7 ++
  x.back.dropLast ++ [8 - x.hi]

def Gaps.fits (x : Gaps) (w : List ℕ) : Prop :=
  x.width = (w.length : ℤ) ∧
  matchesGaps x (w.count 0) (w.count 1) (w.count 2) (w.count 3)
    (w.count 4) (w.count 5) (w.count 6) (w.count 7)

/-- 八进制 Kaprekar 映射的逐列减法关系，数位串按高位在前书写。
全为相同数字时得到 [0]。其余情况保留可能出现的结果前导零，
这样得到的结果若带有前导零，就不可能等于同长度的规范输入。 -/
def Kaprekar (w v : List ℕ) : Prop := ∃ x : Gaps, x.fits w ∧ x.result = v

/-- A165105。只数规范八进制表示，零为一位，非正下标补零。 -/
def FixedWord (w : List ℕ) : Prop :=
  (∀ i ∈ w, i < 8) ∧ (w = [0] ∨ 0 < w.headD 0) ∧ Kaprekar w w

noncomputable def a (n : ℤ) : ℤ :=
  Nat.card {w : List ℕ // FixedWord w ∧ (w.length : ℤ) = n}

/-- 按权重 w 枚举所得形式幂级数的系数。 -/
noncomputable def coeff {α : Type} (w : α → ℤ) (n : ℤ) : ℤ := Nat.card {x : α // w x = n}

/-- 单项式 X^m。 -/
def mono (m : ℤ) (_ : Unit) : ℤ := m

/-- 乘以几何级数 1/(1-X^k)，新坐标记录取第几项。 -/
def geom {α : Type} (k : ℤ) (w : α → ℤ) (p : ℕ × α) : ℤ := k * p.1 + w p.2

/-- 与多项式 1-X^k 相乘对应的差分。 -/
def diff (k : ℤ) (f : ℤ → ℤ) (n : ℤ) : ℤ := f n - f (n-k)

/-- 生成函数为 X + X² + X³/(1-X³) + X⁶/(1-X⁶) + X⁷/(1-X⁷)²
+ X¹²/((1-X⁵)(1-X⁷)) + X⁸/((1-X²)(1-X⁶)(1-X⁷))。
第二部分给出相应的常系数线性递推，采用未约分的公分母。 -/
theorem main :
    (∀ n : ℤ, a n =
      coeff (mono 1) n + coeff (mono 2) n +
      coeff (geom 3 (mono 3)) n + coeff (geom 6 (mono 6)) n +
      coeff (geom 7 (geom 7 (mono 7))) n +
      coeff (geom 5 (geom 7 (mono 12))) n +
      coeff (geom 2 (geom 6 (geom 7 (mono 8)))) n) ∧
    (∀ n : ℤ, 32 < n →
      diff 7 (diff 7 (diff 6 (diff 5 (diff 3 (diff 2 a))))) n = 0) := by sorry

end OMA.S_oeis_a165105_c2

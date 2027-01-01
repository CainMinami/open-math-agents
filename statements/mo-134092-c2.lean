-- corrects: mo-134092
import Mathlib

/-!
# 二进制向量的实仿射包判定
原题 https://mathoverflow.net/questions/134092

以齐次坐标上的标准稠密 Gram–Schmidt 线性无关性检验为比较对象。
采用精确算术模型，标量四则运算、零检验、位选择、打包一位和按字查表各计一步。
数组保存中间结果，普通布线及循环控制不计。这里研究算术复杂度，不计有理数位长。
块宽随列数增长，每个掩码可放入一个索引字。两个方向的矩阵都只打包一次。

算法对最小二乘问题作共轭方向迭代。每次矩阵向量乘法先制表，再按行取各块的
子集和。系数计算使用精确有理数，正确性目标允许任意实系数。
-/

namespace OMA.S_mo_134092_c2

structure Work (α : Type) where
  out : α
  ops : ℕ

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Bits (m n : ℕ) := Fin m → Fin n → Bool

variable {m n k : ℕ}

/-- 将每个单元的值物化一次，后续通过数组索引共享。 -/
def save {α : Type} (f : Fin n → α) : Fin n → α :=
  let a := Vector.ofFn f
  fun i => a[i.val]

def batch {α : Type} (f : Fin n → Work α) : Work (Fin n → α) :=
  let a := save f
  ⟨fun i => (a i).out, ∑ i, (a i).ops⟩

def blocks (n k : ℕ) := n / k + 1

abbrev Packed (m n k : ℕ) := Fin m → Fin (blocks n k) → Fin (2 ^ k)

def pad {α : Type} (z : α) (v : Fin n → α) (i : ℕ) :=
  if h : i < n then v ⟨i, h⟩ else z

def word (f : Fin k → Bool) : Fin (2 ^ k) :=
  ((BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn).toFin

def pack (k : ℕ) (A : Bits m n) : Work (Packed m n k) :=
  batch fun i => batch fun b =>
    ⟨word (fun j : Fin k => pad false (A i) (b.val * k + j.val)), k⟩

/-- 每项一次位选择和一次加法，累加器从零开始。 -/
def tables (k : ℕ) (v : Vec n) : Work (Fin (blocks n k) → Fin (2 ^ k) → ℚ) :=
  batch fun b => batch fun w =>
    ⟨∑ j : Fin k, if (BitVec.ofFin w).getLsbD j.val then
        pad 0 v (b.val * k + j.val) else 0, 2 * k⟩

def mv (P : Packed m n k) (v : Vec n) : Work (Vec m) :=
  let t := tables k v
  let z := batch fun i => (⟨∑ b, t.out b (P i b), 2 * blocks n k⟩ : Work ℚ)
  ⟨z.out, t.ops + z.ops⟩

def dot (x y : Vec m) : Work ℚ := ⟨∑ i, x i * y i, 2 * m⟩

def update (x : Vec m) (a : ℚ) (y : Vec m) : Work (Vec m) :=
  batch fun i => ⟨x i - a * y i, 2⟩

/-- 状态为残差和搜索方向。有理数的全定义除法在分母为零时返回零，
此时残差已正交于列空间。 -/
def step (P : Packed m n k) (T : Packed n m k) (s : Vec m × Vec n) :
    Work (Vec m × Vec n) :=
  let q := mv P s.2
  let d := dot q.out q.out
  let u := dot q.out s.1
  let a := u.out / d.out
  let r := update s.1 a q.out
  let t := mv T r.out
  let w := mv P t.out
  let z := dot q.out w.out
  let b := z.out / d.out
  let p := update t.out b s.2
  ⟨(r.out, p.out), q.ops + d.ops + u.ops + 1 + r.ops + t.ops + w.ops + z.ops + 1 + p.ops⟩

def iterateCG (P : Packed m n k) (T : Packed n m k) (y : Vec m) :
    ℕ → Work (Vec m × Vec n)
  | 0 =>
    let p := mv T y
    ⟨(y, p.out), p.ops⟩
  | i + 1 =>
    let s := iterateCG P T y i
    let z := step P T s.out
    ⟨z.out, s.ops + z.ops⟩

def width (n : ℕ) := max 1 (Nat.log 2 n / 2)

def liftBits {D : ℕ} (x : Fin D → Bool) : Fin (D + 1) → Bool := Fin.cons true x

def target {D : ℕ} (y : Fin D → Bool) : Vec (D + 1) :=
  fun i => if liftBits y i then 1 else 0

def decideSpan {D : ℕ} (X : Bits n D) (y : Fin D → Bool) : Work Bool :=
  let A : Bits (D + 1) n := fun i j => liftBits (X j) i
  let P := pack (width n) A
  let T := pack (width n) (fun j i => A i j)
  let v := save (target y)
  let s := iterateCG P.out T.out v n
  let e := dot s.out.1 s.out.1
  ⟨decide (e.out = 0), P.ops + T.ops + (D + 1) + s.ops + e.ops + 1⟩

def realPoint {D : ℕ} (x : Fin D → Bool) : Fin D → ℝ := fun i => if x i then 1 else 0

def member {D : ℕ} (X : Bits n D) (y : Fin D → Bool) : Prop :=
  ∃ c : Fin n → ℝ, (∑ j, c j) = 1 ∧ ∀ i, (∑ j, c j * realPoint (X j) i) = realPoint y i

/-- 稠密的修正 Gram–Schmidt，每次将剩余各列投影到首列的正交补。 -/
def project (q : Vec m) (d : ℚ) (x : Vec m) : Work (Vec m) :=
  let u := dot q x
  let v := update x (u.out / d) q
  ⟨v.out, u.ops + 1 + v.ops⟩

def denseTest : (n : ℕ) → (Fin n → Vec m) → Work Bool
  | 0, _ => ⟨true, 0⟩
  | n + 1, A =>
    let q := A 0
    let d := dot q q
    let R := batch fun i : Fin n => project q d.out (A i.succ)
    let z := denseTest n R.out
    ⟨decide (d.out ≠ 0) && z.out, d.ops + 1 + R.ops + z.ops⟩

def augmented {D : ℕ} (X : Bits n D) (y : Fin D → Bool) : Fin (n + 1) → Vec (D + 1) :=
  Fin.snoc (fun i => target (X i)) (target y)

def realVec (v : Vec m) : Fin m → ℝ := fun i => v i

/- 在同一份输入上比较两种算法。基准程序在任意有理列族上判定实线性无关。
对原题的仿射无关输入，两种判定互补，且列数足够大后加速倍数超过任意给定常数。 -/
theorem main :
    (∀ (m n : ℕ) (A : Fin n → Vec m),
      (denseTest n A).out = true ↔ LinearIndependent ℝ (fun j => realVec (A j))) ∧
    (∀ (D n : ℕ) (X : Bits n D) (y : Fin D → Bool),
      AffineIndependent ℝ (fun j => realPoint (X j)) →
      ((decideSpan X y).out = true ↔ member X y) ∧
      (decideSpan X y).out = (!(denseTest (n + 1) (augmented X y)).out) ∧
      width n * (decideSpan X y).ops ≤ 100 * (D + 1) * (n + 1)^2) ∧
    (∀ factor : ℕ, ∃ n₀ : ℕ, ∀ (D n : ℕ) (X : Bits n D) (y : Fin D → Bool),
      n₀ ≤ n → AffineIndependent ℝ (fun j => realPoint (X j)) →
      factor * (decideSpan X y).ops < (denseTest (n + 1) (augmented X y)).ops) := by sorry

end OMA.S_mo_134092_c2

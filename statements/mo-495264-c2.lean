-- corrects: mo-495264
import Mathlib

/-!
# 循环外延性与双解释
https://mathoverflow.net/questions/495264

两问均按正长度成员环与原帖下标分别作答。原式的 n 个点只给出 n − 1 条边，
所以 n = 1 时允许零条边。Emil Jeřábek 指出了这个下标问题。
无环的遗传单元素集来自 Zuhair Al-Johar 在原帖回答中的建议。

采用一阶语义，固定的类型层级可容纳 ZFSet.{0}。变量以自然数编号。
F.rel 把第 0 个变量赋为第一个实参，其余变量赋为第二个实参，
F.sub 是这一二元关系的代入记号。F.inst 则保留编号 2 起的所有参数。
每个公式只用有限多个变量。
-/

namespace OMA.S_mo_495264_c2

structure World where
  U : Type 1
  E : U → U → Prop

inductive F where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | neg (p : F)
  | conj (p q : F)
  | disj (p q : F)
  | imp (p q : F)
  | iff' (p q : F)
  | all (i : ℕ) (p : F)
  | ex (i : ℕ) (p : F)
  | sub (p : F) (i j : ℕ)

def args (M : World) (x y : M.U) (i : ℕ) : M.U := if i = 0 then x else y

def F.eval (M : World) : F → (ℕ → M.U) → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => M.E (v i) (v j)
  | .neg p, v => ¬ p.eval M v
  | .conj p q, v => p.eval M v ∧ q.eval M v
  | .disj p q, v => p.eval M v ∨ q.eval M v
  | .imp p q, v => p.eval M v → q.eval M v
  | .iff' p q, v => p.eval M v ↔ q.eval M v
  | .all i p, v => ∀ x, p.eval M (fun k => if k = i then x else v k)
  | .ex i p, v => ∃ x, p.eval M (fun k => if k = i then x else v k)
  | .sub p i j, v => p.eval M (args M (v i) (v j))

def F.rel (p : F) (M : World) (x y : M.U) : Prop := p.eval M (args M x y)

def F.inst (p : F) (M : World) (v : ℕ → M.U) (x y : M.U) : Prop :=
  p.eval M (fun i => if i = 0 then x else if i = 1 then y else v i)

/-- 去掉 Regularity 的 ZF。最后两项为分离与替换公理模式。 -/
def Base (M : World) : Prop :=
  (∀ x y, (∀ t, M.E t x ↔ M.E t y) → x = y) ∧
  (∃ e, ∀ t, ¬ M.E t e) ∧
  (∀ x y, ∃ a, ∀ t, M.E t a ↔ t = x ∨ t = y) ∧
  (∀ x, ∃ a, ∀ t, M.E t a ↔ ∃ z, M.E z x ∧ M.E t z) ∧
  (∀ x, ∃ a, ∀ t, M.E t a ↔ ∀ z, M.E z t → M.E z x) ∧
  (∃ a e, (∀ t, ¬ M.E t e) ∧ M.E e a ∧
    ∀ x, M.E x a → ∃ y, M.E y a ∧ ∀ t, M.E t y ↔ M.E t x ∨ t = x) ∧
  (∀ (p : F) v x, ∃ a, ∀ t, M.E t a ↔ M.E t x ∧ p.inst M v t t) ∧
  (∀ (p : F) v x, (∀ t, M.E t x → ∃! y, p.inst M v t y) →
    ∃ a, ∀ y, M.E y a ↔ ∃ t, M.E t x ∧ p.inst M v t y)

/-- 在 Base 上用等价的集合归纳模式表述 Regularity。 -/
def ZF (M : World) : Prop :=
  Base M ∧ ∀ (p : F) v, (∀ x, (∀ y, M.E y x → p.inst M v y y) → p.inst M v x x) →
    ∀ x, p.inst M v x x

def Bisim (M : World) (R : M.U → M.U → Prop) : Prop :=
  ∀ x y, R x y →
    (∀ u, M.E u x → ∃ w, M.E w y ∧ R u w) ∧
    (∀ w, M.E w y → ∃ u, M.E u x ∧ R u w)

/-- Aczel 强外延性取图装饰的唯一性部分 AFA₂，等价地，双模拟只关联相等的集合。
在 Base 上可用带参数的可定义双模拟来表达。给定一对相关的点，
把双模拟限制在分别含这两点的两个传递集的积上，由分离得到集合双模拟。
反之，集合编码的双模拟可直接用该集合作参数定义。 -/
def Aczel (M : World) : Prop :=
  Base M ∧ ∀ (p : F) v, Bisim M (p.inst M v) → ∀ x y, p.inst M v x y → x = y

def Walk (M : World) : ℕ → M.U → M.U → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ t, M.E t x ∧ Walk M n t y

def Describes (M : World) (p : F) (v : ℕ → M.U) (a : M.U) : Prop :=
  ∀ y, M.E y a ↔ p.inst M v y a

/-- 以同一公式的第二个实参表示 a 或 b，从而只替换自由出现。
Walk 从集合走向其元素，环的存在性与从元素走向集合的写法等价。 -/
def Cyclic (first : ℕ) (M : World) : Prop :=
  Base M ∧ ∀ n p v, (∀ a, Describes M p v a → Walk M (n + first) a a) →
    ∀ a b, Describes M p v a → Describes M p v b → a = b

/-!
解释采用统一的无参数公式翻译。P x y 表示 M 中的代表元 x 表示 N 中的 y。
P 是外部的部分满射。把相等公式拉回 M，其对角线定义解释域，整条关系给出
取商所用的等价关系。把成员公式拉回就得到解释后的成员关系。要求一切二元公式
均可拉回与通常的定义等价，因为可按公式递归翻译，并把两个自由变量限制在解释域。
Base 允许用迭代有序对给固定长度的元组编码，故一个代表元足以处理多维解释。

BiInterpretable 要求两个方向的解释，并要求两个复合解释各自与原模型可定义同构。
这里 a 和 b 是相互独立的公式，分别定义从复合解释的代表元到原模型的映射。
Presents 的满射、单值性以及对相等和成员关系的要求保证它们在商上诱导同构。
翻译和同构公式都在量化模型之前选定。
-/

def Presents (M N : World) (P : M.U → N.U → Prop) (tr : F → F) : Prop :=
  (∀ y, ∃ x, P x y) ∧ (∀ x y z, P x y → P x z → y = z) ∧
  ∀ p x x', (tr p).rel M x x' ↔ ∃ y y', P x y ∧ P x' y' ∧ p.rel N y y'

def Interprets (T S : World → Prop) (i : F → F) : Prop :=
  ∀ M, T M → ∃ N, S N ∧ ∃ P, Presents M N P i

def BiInterpretable (T S : World → Prop) : Prop :=
  ∃ (i j : F → F) (a b : F),
    Interprets T S i ∧ Interprets S T j ∧
    (∀ M, T M → Presents M M (a.rel M) (i ∘ j)) ∧
    (∀ N, S N → Presents N N (b.rel N) (j ∘ i))

theorem main :
    (¬ BiInterpretable (Cyclic 1) ZF) ∧
    (¬ BiInterpretable (Cyclic 1) Aczel) ∧
    (¬ BiInterpretable (Cyclic 0) ZF) ∧
    (¬ BiInterpretable (Cyclic 0) Aczel) := by sorry

end OMA.S_mo_495264_c2

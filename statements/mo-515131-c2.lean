-- corrects: mo-515131
import Mathlib

/-!
# 实数轴上有限 Fσ 覆盖的不交细化
https://mathoverflow.net/questions/515131

第一部分用双类一阶逻辑的语义后承表述更强的 ACA₀ 上界。数域可以是非标准模型，
集合域是数域上满足外延性的子集族。所有实数、输入和输出编码都必须属于该集合域，
而 n 也取遍模型内部的数。由一阶完备性可得 ACA₀ 可证，进而 ATR₀ 可证。

有理数通过无端点稠密线序的编码给出，例如取无重复的有理数枚举，将严格序拉回数域。
实数用非空、有上界且无最大元的严格下分割表示。在 ACA₀ 中，快速 Cauchy 列可由
算术理解取严格下分割，反向可逐级搜索夹住分割且长度小于相应误差的有理区间。

第二部分回答原帖追加的问题。直接给出各个闭集，不要求其补集的区间枚举。
-/
namespace OMA.S_mo_515131_c2

structure Arithmetic (N : Type) where
  zero : N
  succ : N → N
  add : N → N → N
  mul : N → N → N
  pair : N → N → N
  fst : N → N
  snd : N → N
  sets : Set (Set N)

variable {N : Type} (M : Arithmetic N)

/-- 带数参数的项。单个自由变量编码整个赋值环境。 -/
inductive Term : (N → N) → Prop where
  | var : Term (fun z => z)
  | const (a : N) : Term (fun _ => a)
  | succ {f} : Term f → Term (fun z => M.succ (f z))
  | add {f g} : Term f → Term g → Term (fun z => M.add (f z) (g z))
  | mul {f g} : Term f → Term g → Term (fun z => M.mul (f z) (g z))
  | pair {f g} : Term f → Term g → Term (fun z => M.pair (f z) (g z))
  | fst {f} : Term f → Term (fun z => M.fst (f z))
  | snd {f} : Term f → Term (fun z => M.snd (f z))

variable [LinearOrder N]

/-- 算术公式的浅嵌入。数变量量化通过解包配对来扩展赋值环境，
两个投影恒等式保证覆盖所有赋值。集合参数限于模型的集合域。 -/
inductive Arith : (N → Prop) → Prop where
  | eq {f g} : Term M f → Term M g → Arith (fun z => f z = g z)
  | lt {f g} : Term M f → Term M g → Arith (fun z => f z < g z)
  | le {f g} : Term M f → Term M g → Arith (fun z => f z ≤ g z)
  | mem {f} {A : Set N} : A ∈ M.sets → Term M f → Arith (fun z => f z ∈ A)
  | neg {P} : Arith P → Arith (fun z => ¬ P z)
  | conj {P Q} : Arith P → Arith Q → Arith (fun z => P z ∧ Q z)
  | disj {P Q} : Arith P → Arith Q → Arith (fun z => P z ∨ Q z)
  | imp {P Q} : Arith P → Arith Q → Arith (fun z => P z → Q z)
  | ex {P : N → N → Prop} :
      Arith (fun z => P (M.fst z) (M.snd z)) → Arith (fun z => ∃ y, P z y)
  | all {P : N → N → Prop} :
      Arith (fun z => P (M.fst z) (M.snd z)) → Arith (fun z => ∀ y, P z y)

/-- Peano 算术、集合归纳与算术理解。Cantor 配对是定义扩张。
同时列出集合归纳的等价形式，即非空集合的最小数原理。 -/
structure ACA₀ : Prop where
  bottom : ∀ a, M.zero ≤ a
  step : ∀ a b, a < M.succ b ↔ a ≤ b
  pred : ∀ a, a = M.zero ∨ ∃ b, a = M.succ b
  add_zero : ∀ a, M.add a M.zero = a
  add_succ : ∀ a b, M.add a (M.succ b) = M.succ (M.add a b)
  mul_zero : ∀ a, M.mul a M.zero = M.zero
  mul_succ : ∀ a b, M.mul a (M.succ b) = M.add (M.mul a b) a
  cantor : ∀ a b, M.add (M.pair a b) (M.pair a b) =
    M.add (M.mul (M.add a b) (M.succ (M.add a b))) (M.add b b)
  left : ∀ a b, M.fst (M.pair a b) = a
  right : ∀ a b, M.snd (M.pair a b) = b
  unpack : ∀ z, M.pair (M.fst z) (M.snd z) = z
  comp : ∀ {P : N → Prop}, Arith M P → {z | P z} ∈ M.sets
  induction : ∀ A ∈ M.sets, M.zero ∈ A → (∀ a, a ∈ A → M.succ a ∈ A) → ∀ a, a ∈ A
  least : ∀ A ∈ M.sets, (∃ a, a ∈ A) → ∃ a ∈ A, ∀ b, b < a → b ∉ A

/-- Q 编码有理数指标间的严格序。允许任意内部的无端点稠密线序。 -/
def Below (Q : Set N) (a b : N) : Prop := M.pair a b ∈ Q

def RationalOrder (Q : Set N) : Prop :=
  Q ∈ M.sets ∧
  (∀ a, ¬ Below M Q a a) ∧
  (∀ a b c, Below M Q a b → Below M Q b c → Below M Q a c) ∧
  (∀ a b, Below M Q a b ∨ a = b ∨ Below M Q b a) ∧
  (∀ a b, Below M Q a b → ∃ c, Below M Q a c ∧ Below M Q c b) ∧
  (∀ a, ∃ b c, Below M Q b a ∧ Below M Q a c)

/-- x 是严格下分割，此式表示 x < b。 -/
def Above (Q x : Set N) (b : N) : Prop := ∃ t, ¬ t ∈ x ∧ Below M Q t b

def RealCut (Q x : Set N) : Prop :=
  x ∈ M.sets ∧ (∃ a, a ∈ x) ∧ (∃ b, b ∉ x) ∧
  (∀ a b, Below M Q a b → b ∈ x → a ∈ x) ∧
  (∀ a ∈ x, ∃ b ∈ x, Below M Q a b)

/-- X 同时编码全部开补集。列 m = ⟨i,k⟩ 枚举第 i 个 Fσ 集的第 k 个闭片
所排除的开区间。 -/
def ClosedAt (Q X : Set N) (m : N) (x : Set N) : Prop :=
  ∀ a b, M.pair m (M.pair a b) ∈ X → a ∈ x → ¬ Above M Q x b

def SigmaAt (Q X : Set N) (i : N) (x : Set N) : Prop :=
  ∃ k, ClosedAt M Q X (M.pair i k) x

def CodedReduction : Prop :=
  ∀ Q, RationalOrder M Q → ∀ (n : N) (X : Set N), X ∈ M.sets →
    (∀ x, RealCut M Q x → ∃ i, i ≤ n ∧ SigmaAt M Q X i x) →
    ∃ Y ∈ M.sets,
      (∀ i, i ≤ n → ∀ x, RealCut M Q x → SigmaAt M Q Y i x → SigmaAt M Q X i x) ∧
      (∀ x, RealCut M Q x → ∃! i, i ≤ n ∧ SigmaAt M Q Y i x)

def UncodedReduction : Prop :=
  ∀ (n : ℕ) (X : Fin (n+1) → ℕ → Set ℝ), (∀ i k, IsClosed (X i k)) →
    (∀ x : ℝ, ∃ i k, x ∈ X i k) →
    ∃ Y : Fin (n+1) → ℕ → Set ℝ, (∀ i k, IsClosed (Y i k)) ∧
      (∀ i x, (∃ k, x ∈ Y i k) → ∃ k, x ∈ X i k) ∧
      (∀ x : ℝ, ∃! i, ∃ k, x ∈ Y i k)

theorem main : (∀ (D : Type) [LinearOrder D] (A : Arithmetic D),
    ACA₀ A → CodedReduction A) ∧ UncodedReduction := by sorry

end OMA.S_mo_515131_c2

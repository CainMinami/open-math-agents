-- corrects: mo-421132
import Mathlib

/-!
MathOverflow 421132, https://mathoverflow.net/questions/421132

ZF 加 Hahn–Banach 定理能否推出 Banach 极限存在？

这里在任意 ZF 模型都满足的一组多类一阶条件下证明该蕴涵。解释时，I 是模型的 ω，
R 是其 Dedekind 实数，X 是其所有有界实序列构成的 ℓ∞，G 是其幂集 𝒫(X × R)，
mem 表示有序对属于某个图。序列与图的量词都在模型内部取值，因此即使 ω 非标准，
或模型中缺少外部存在的某些泛函，结论也要求得到模型内的 Banach 极限。

逐点运算和移位在 X 中封闭。每条序列的每个尾段的值域都是非空有上界的实数集，
故在 ZF 中由 Dedekind 实数的完备性得到 tailSup。Separation 只对 X × R 作一次
公式分离。HahnBanach 是实赋范空间延拓定理在 ℓ∞ 上的特例，取范数上界 1。
证明不要求从外部为一族非空集合选取元素，也不要求外部子集有上确界。
-/

namespace OMA.S_mo_421132_c2

/-- 模型内部的序列运算、有界性与尾段上确界。 -/
structure Sequences (I R X G : Type) [LinearOrder I] [Field R] [LinearOrder R]
    [IsOrderedRing R] [NeZero (2 : R)] where
  first : I
  first_le : ∀ n, first ≤ n
  succ : I → I
  advance : ∀ n, n < succ n
  val : X → I → R
  ext : ∀ x y, (∀ i, val x i = val y i) → x = y
  const : R → X
  add : X → X → X
  scale : R → X → X
  shift : X → X
  val_const : ∀ a i, val (const a) i = a
  val_add : ∀ x y i, val (add x y) i = val x i + val y i
  val_scale : ∀ a x i, val (scale a x) i = a * val x i
  val_shift : ∀ x i, val (shift x) i = val x (succ i)
  bounded : ∀ x, ∃ M, ∀ i, |val x i| ≤ M
  tailSup : ∀ x n, ∃ s, (∀ i, n ≤ i → val x i ≤ s) ∧
    ∀ b, (∀ i, n ≤ i → val x i ≤ b) → s ≤ b
  mem : G → X → R → Prop

namespace Sequences

variable {I R X G : Type} [LinearOrder I] [Field R] [LinearOrder R]
  [IsOrderedRing R] [NeZero (2 : R)] (D : Sequences I R X G)

/-- 用模型内部的下标和正实数定义普通收敛。 -/
def Converges (x : X) (a : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ n, ∀ i, n ≤ i → |D.val x i - a| ≤ ε

/-- x + (S - 1)y. -/
def adjust (x y : X) : X :=
  D.add x (D.add (D.shift y) (D.scale (-1) y))

/-- 若存在有界序列 y 使 x + (S - 1)y 收敛到 a，就将 (x, a) 纳入图中。 -/
def InitialGraph (p : G) : Prop :=
  ∀ x a, D.mem p x a ↔ ∃ y, D.Converges (D.adjust x y) a

/-- ZF 分离公理模式的一个实例。这里只断言子集存在，单值性、线性和范数界均待证。 -/
def Separation : Prop := ∃ p, D.InitialGraph p

/-- 子空间上线性映射的图。定义域是图在 X 上的投影。
最后一项用所有逐点绝对值上界表达算子范数不超过 1。 -/
structure Contraction (p : G) : Prop where
  zero : D.mem p (D.const 0) 0
  add : ∀ {x y a b}, D.mem p x a → D.mem p y b → D.mem p (D.add x y) (a + b)
  scale : ∀ c, ∀ {x a}, D.mem p x a → D.mem p (D.scale c x) (c * a)
  unique : ∀ {x a b}, D.mem p x a → D.mem p x b → a = b
  bound : ∀ {x a}, D.mem p x a → ∀ M, (∀ i, |D.val x i| ≤ M) → |a| ≤ M

def Total (g : G) : Prop := ∀ x, ∃ a, D.mem g x a

/-- 实 Hahn–Banach 定理对 ℓ∞ 子空间上范数不超过 1 的线性泛函的延拓性质。 -/
def HahnBanach : Prop :=
  ∀ p, D.Contraction p → ∃ g, D.Contraction g ∧ D.Total g ∧
    ∀ x a, D.mem p x a → D.mem g x a

/-- 在所有有界序列上定义的正、归一化、移位不变的有界线性泛函，且延拓普通极限。 -/
structure BanachLimit (g : G) : Prop where
  linear : D.Contraction g
  total : D.Total g
  normalized : D.mem g (D.const 1) 1
  positive : ∀ {x a}, D.mem g x a → (∀ i, 0 ≤ D.val x i) → 0 ≤ a
  invariant : ∀ {x a}, D.mem g x a → D.mem g (D.shift x) a
  regular : ∀ {x a}, D.Converges x a → D.mem g x a

end Sequences

/-- 在上述 ZF 中可解释的条件下，Hahn–Banach 推出 Banach 极限存在。 -/
theorem main : ∀ (I R X G : Type) [LinearOrder I] [Field R] [LinearOrder R]
    [IsOrderedRing R] [NeZero (2 : R)] (D : Sequences I R X G),
    D.Separation → D.HahnBanach → ∃ g, D.BanachLimit g := by sorry

end OMA.S_mo_421132_c2

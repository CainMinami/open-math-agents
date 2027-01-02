-- corrects: mo-476793
import Mathlib

/-!
# 自由结合代数上的微分与几乎自由分解
https://mathoverflow.net/questions/476793

Getzler–Kapranov 的引理 5.12 假设代数已经分次自由。对一般的 A，
仅用零次生成元得到的正长度张量代数，其自然增广在 A 非零时有非零核。
下面给出一种非极小的构造。选取 A 的基，对每个已经形成的非空词 w
再加入次数高一的生成元 [w]。在线性延拓的加括号算子 h 上要求
d h = id - s ε - h d，并按分次 Leibniz 规则延拓。
这里 s 是生成元的线性嵌入，无需保持乘法。零次部分正是 F(Ass,A)。
只取这部分时，降次微分必为零，乘法关系留在零次同调中。
在扩大的代数上，链同伦给出 ε 在同调上的逆映射 s_*。
-/

namespace OMA.S_mo_476793_c2

/-- 非空词，首字母为原始生成元或加括号的新生成元，尾词可空。 -/
inductive Word (I : Type) where
  | atom : I → Word I
  | box : Word I → Word I
  | cons : I → Word I → Word I
  | join : Word I → Word I → Word I

variable {I : Type}

def letters : Word I → List (I ⊕ Word I)
  | .atom i => [.inl i]
  | .box w => [.inr w]
  | .cons i v => .inl i :: letters v
  | .join w v => .inr w :: letters v

def cat : Word I → Word I → Word I
  | .atom i, y => .cons i y
  | .box w, y => .join w y
  | .cons i v, y => .cons i (cat v y)
  | .join w v, y => .join w (cat v y)

def deg : Word I → ℤ
  | .atom _ => 0
  | .box w => deg w + 1
  | .cons _ v => deg v
  | .join w v => (deg w + 1) + deg v

abbrev R (K I : Type) [Zero K] := Word I →₀ K

variable (K : Type) [Field K]

noncomputable def mon (w : Word I) : R K I := Finsupp.single w 1

noncomputable def piece (I : Type) (n : ℤ) : Submodule K (R K I) :=
  Submodule.span K (mon K '' {w : Word I | deg w = n})

/-- 通过非空词基验证分次自由性，包括词的唯一分解和拼接规则。 -/
def FreeWords (I : Type) : Prop :=
  Function.Injective (letters (I := I)) ∧
  (∀ l : List (I ⊕ Word I), (∃ w, letters w = l) ↔ l ≠ []) ∧
  (∀ u v : Word I, letters (cat u v) = letters u ++ letters v) ∧
  (∀ u v : Word I, deg (cat u v) = deg u + deg v) ∧
  (∀ w : Word I, 0 ≤ deg w) ∧
  (∀ w : Word I, deg w = 0 ↔ ∀ a ∈ letters w, ∃ i, a = Sum.inl i)

variable (A : Type) [NonUnitalRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- 使用正长度词，故结合代数无需单位。微分采用同调次数。
bare 描述零次张量代数上的障碍。relation 显式给出乘法关系的原像。
split 和 exact 表明增广在零次同调上诱导同构，且高次同调消失。 -/
structure Resolution (I : Type) (b : Module.Basis I K A) where
  mul : R K I →ₗ[K] R K I →ₗ[K] R K I
  d : R K I →ₗ[K] R K I
  ε : R K I →ₗ[K] A
  s : A →ₗ[K] R K I
  h : R K I →ₗ[K] R K I
  free : FreeWords I
  product : ∀ u v, mul (mon K u) (mon K v) = mon K (cat u v)
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  graded : ∀ i j x y, x ∈ piece K I i → y ∈ piece K I j → mul x y ∈ piece K I (i + j)
  lowers : ∀ n x, x ∈ piece K I n → d x ∈ piece K I (n - 1)
  square : ∀ x, d (d x) = 0
  leibniz : ∀ n x y, x ∈ piece K I n →
    d (mul x y) = mul (d x) y + (-1 : K) ^ n • mul x (d y)
  onBasis : ∀ i, s (b i) = mon K (.atom i)
  section_zero : ∀ a, s a ∈ piece K I 0
  split : ∀ a, ε (s a) = a
  multiplicative : ∀ x y, ε (mul x y) = ε x * ε y
  concentrated : ∀ n x, n ≠ 0 → x ∈ piece K I n → ε x = 0
  chain : ∀ x, ε (d x) = 0
  bracket : ∀ w, h (mon K w) = mon K (.box w)
  raises : ∀ n x, x ∈ piece K I n → h x ∈ piece K I (n + 1)
  homotopy : ∀ x, d (h x) + h (d x) = x - s (ε x)
  bare : piece K I (-1) = ⊥ ∧ (∀ x, x ∈ piece K I 0 → d x = 0) ∧
    (Nontrivial A → ∃ x, x ∈ piece K I 0 ∧ ε x = 0 ∧ x ≠ 0)
  relation : ∀ a c, d (h (mul (s a) (s c))) = mul (s a) (s c) - s (a * c)
  exact : ∀ n x, x ∈ piece K I n → d x = 0 →
    (ε x = 0 ↔ ∃ y, y ∈ piece K I (n + 1) ∧ d y = x)

theorem main : ∀ (K : Type) [Field K] (A : Type) [NonUnitalRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A],
    ∃ (I : Type) (b : Module.Basis I K A), Nonempty (Resolution K A I b) := by sorry

end OMA.S_mo_476793_c2

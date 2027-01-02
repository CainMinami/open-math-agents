-- corrects: oeis-a007949
import Mathlib

namespace OMA.S_oeis_a007949_c2

/-!
A007949 的第一个断言在自然数字母表上。第二个断言是关于 A282317 的猜想，
分组及复制规则见 A286940 的 Example 和程序。这里保留父题的分组公式，
对所有组数提出预测。原例只预测到最后一个 B 被截空，之后的行为未知。
反例只用到末段 B 尚未截空的组，因此也适用于原例的预测范围。
-/

/-- 从位置 s 开始的三个连续 p 字母块不能全相同。 -/
def CubeFree {α : Type} (w : ℕ → α) : Prop :=
  ∀ s p : ℕ, 0 < p → ¬ ∀ i < 2 * p, w (s + i) = w (s + i + p)

def LexLE {α : Type} [LT α] (w v : ℕ → α) : Prop :=
  w = v ∨ ∃ i : ℕ, (∀ j < i, w j = v j) ∧ w i < v i

def Earliest {α : Type} [LT α] (w : ℕ → α) : Prop :=
  CubeFree w ∧ ∀ v : ℕ → α, CubeFree v → LexLE w v

/-- A007949 从正整数 1 开始，这里把第一个字母放在下标 0。 -/
def ruler (i : ℕ) : ℕ := padicValNat 3 (i + 1)

abbrev Word := ℕ → Bool

def HasPrefix (w : Word) (xs : List Bool) : Prop :=
  ∀ i : ℕ, ∀ h : i < xs.length, w i = xs[i]

def A : List ℕ := [1,42,39,42,39,42,28]

def B : List ℕ := [42,39,42,39,35,7,32,7,35,7,32,7,35,7,32,4]

def C : List ℕ := A ++ A ++ [1] ++ B ++ [39] ++ B ++ [39] ++ B

/-- 从 C 末尾去掉 2e 项，再补上 28。 -/
def group (e : ℕ) : List ℕ := C.take (C.length - 2 * e) ++ [28]

/-- 两个例外的初始零单独给出。其余六个初始长度之后，逐组使用三进赋值。 -/
def lengths : ℕ → List ℕ
  | 0 => [1,3,2,7,15,13]
  | j+1 => lengths j ++ group (ruler j)

/-- 长度为 l 的普通片段复制前 l−1 位，最后一位为 1。 -/
def chunk (w : Word) (l : ℕ) : List Bool := (List.range (l - 1)).map w ++ [true]

def prediction (w : Word) (j : ℕ) : List Bool :=
  [false,false] ++ (lengths j).flatMap (chunk w)

def Statement : Prop :=
  Earliest ruler ∧ ∃ w : Word, Earliest w ∧ ∀ j : ℕ, HasPrefix w (prediction w j)

theorem main : Statement := by sorry

end OMA.S_oeis_a007949_c2

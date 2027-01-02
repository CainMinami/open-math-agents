-- corrects: mo-234187
import Mathlib

/-!
# 按 Frobenius 范数逐层枚举离散矩阵群

https://mathoverflow.net/questions/234187

原题未指定任意复数的输入表示。这里采用可计算分析中的有理近似表示。
只给出生成元个数和各矩阵的任意精度近似，不另给精确相等判定或离散半径。
问是否存在统一算法，能依次求出每个非空层，层内每个元素恰好一次。
连无时间上界的算法都不存在，就排除了这种输入模型下的高效算法。

请求层号 k 和精度 p 时，依次试读长度 m 的输入前缀。none 表示尚未得出答案，
some 表示输出该层所有矩阵的近似，位置与该次输入对应的层内枚举一致。
这允许有界步数模拟任意查询式算法，增大 m 同时放宽模拟时间和可读前缀。
若群有限，最后一层之后不要求报告结束。层号从 0 开始，排除单位元。
-/

namespace OMA.S_mo_234187_c2

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev QComplex := ℚ × ℚ
abbrev Sample := QComplex × QComplex × QComplex × QComplex

def entry (s : Sample) (i j : Fin 2) : QComplex :=
  if i = 0 then (if j = 0 then s.1 else s.2.1)
  else (if j = 0 then s.2.2.1 else s.2.2.2)

noncomputable def value (z : QComplex) : ℂ := z.1 + z.2 * Complex.I

def Approx (p : ℕ) (s : Sample) (x : SL) : Prop :=
  ∀ i j, ‖value (entry s i j) - x i j‖ ≤ 1 / ((p : ℝ) + 1)

def Names {n : ℕ} (a : ℕ → Fin n → Sample) (g : Fin n → SL) : Prop :=
  ∀ p i, Approx p (a p i) (g i)

noncomputable def frobSq (x : SL) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖x i j‖ ^ 2

def OrderedLayers (G : Subgroup SL) (L : ℕ → List SL) : Prop :=
  (∀ x, (∃ k, x ∈ L k) ↔ x ∈ G ∧ x ≠ 1) ∧
  (∀ k, (L k).Nodup) ∧
  (∀ i j, i ≤ j → L j ≠ [] → L i ≠ []) ∧
  (∀ i j, ∀ x ∈ L i, ∀ y ∈ L j, i ≤ j ↔ frobSq x ≤ frobSq y)

abbrev Machine := (ℕ × ℕ × ℕ × List (List ℕ)) → Option (List ℕ)

def run {n : ℕ} (A : Machine) (a : ℕ → Fin n → Sample) (k p m : ℕ) :=
  A (n, k, p, (List.range m).map fun r => (List.ofFn (a r)).map Encodable.encode)

def Reports (p : ℕ) (out : List ℕ) (xs : List SL) : Prop :=
  List.Forall₂ (fun c x => ∃ s : Sample, Encodable.encode s = c ∧ Approx p s x) out xs

theorem main : ∃ A : Machine, Computable A ∧
    ∀ (n : ℕ) (g : Fin n → SL), DiscreteTopology (Subgroup.closure (Set.range g)) →
    ∀ a, Names a g → ∃ L, OrderedLayers (Subgroup.closure (Set.range g)) L ∧
      ∀ k p, (L k ≠ [] → ∃ m out, run A a k p m = some out) ∧
        (∀ m out, run A a k p m = some out → Reports p out (L k)) := by sorry

end OMA.S_mo_234187_c2

-- corrects: mo-153627
import Mathlib

namespace OMA.S_mo_153627_c2

/-!
MathOverflow 153627 询问在哪些情形下可以简洁刻画某一可计算函数类对应的丢番图集。
https://mathoverflow.net/questions/153627

这里选取任意有限输入、输出维数的一元多带有理转导（unary rational transductions）。
正则表达式描述所有成功运行。每个字母表示从指定输入带读取一个符号，
或向指定输出带写入一个符号。输入和输出分别由各带符号的总数给出。
要求每个输入至少有一次成功运行，且相同输入的所有成功运行都给出相同输出。
-/

/-- 正则表达式的 Parikh 像。 -/
def counts {ι : Type} [DecidableEq ι] (r : RegularExpression ι) : Set (ι → ℕ) :=
  {v | ∃ w ∈ r.matches', (fun i => w.count i) = v}

/-- 用不交并标记函数图中的输入和输出坐标。 -/
def graph {k m : ℕ} (f : (Fin k → ℕ) → Fin m → ℕ) : Set (Fin k ⊕ Fin m → ℕ) :=
  {v | f (v ∘ Sum.inl) = v ∘ Sum.inr}

/-- 由正则读写序列实现的全函数。 -/
def UnaryRational {k m : ℕ} (f : (Fin k → ℕ) → Fin m → ℕ) : Prop :=
  ∃ r : RegularExpression (Fin k ⊕ Fin m), counts r = graph f

/-- 有限个线性丢番图方程组的解集投影之并。正负项可以分列等式两边。
各分支可以有不同的有限行指标集和辅助变量个数。 -/
def LinearDioph {ι : Type} [Fintype ι] (s : Set (ι → ℕ)) : Prop :=
  ∃ S : Set (Set (ι → ℕ)), S.Finite ∧ s = ⋃₀ S ∧
    ∀ t ∈ S, ∃ (n : ℕ) (ρ : Type) (_ : Finite ρ) (a b : ρ → ℕ)
      (A B : Matrix ρ (ι ⊕ Fin n) ℕ),
      t = {v | ∃ z : Fin n → ℕ,
        a + A.mulVec (Sum.elim v z) = b + B.mulVec (Sum.elim v z)}

/-- 这类函数的图恰好可用上述线性丢番图系统刻画，也等价于可用任意
Presburger 公式定义。函数本身是原始递归的，且每个输出坐标至多随输入总长度线性增长。 -/
theorem main : ∀ (k m : ℕ) (f : (Fin k → ℕ) → Fin m → ℕ),
    (UnaryRational f ↔ LinearDioph (graph f)) ∧
    (UnaryRational f ↔ (∅ : Set ℕ).Definable FirstOrder.Language.presburger (graph f)) ∧
    (UnaryRational f → Dioph (graph f) ∧ Primrec f ∧
      ∃ C : ℕ, ∀ x j, f x j ≤ C * (1 + ∑ i, x i)) := by
  sorry

end OMA.S_mo_153627_c2

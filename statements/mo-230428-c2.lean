-- corrects: mo-230428
import Mathlib

namespace OMA.S_mo_230428_c2

/-!
实数版存在性判定的确定性上界。用有编号的出现项表示多重集，逐值比较重数。
成本模型为展开后的有界循环公式，输入下标是静态的。读取和乘法各一步，
Lean 的全定义除法按零测试和除法两步计。每次重数扫描逐项重新计算
目标值与被测值，另计相等测试与累加。有限合取、析取各从单位元开始。
-/

abbrev Grid (m n : ℕ) := Fin m × Fin n

noncomputable def freq {I : Type} [Fintype I] (s : I → ℝ) (x : ℝ) : ℕ :=
  ∑ i, if s i = x then 1 else 0

def Factors (m n : ℕ) (s : Grid m n → ℝ) : Prop :=
  ∃ a : Fin m → ℝ, ∃ b : Fin n → ℝ,
    ∀ x, freq s x = freq (fun p : Grid m n => a p.1 * b p.2) x

inductive ExprCost {I : Type} : ((I → ℝ) → ℝ) → ℕ → Prop
  | read (i : I) : ExprCost (fun s => s i) 1
  | mul {f g k l} : ExprCost f k → ExprCost g l →
      ExprCost (fun s => f s * g s) (k+l+1)
  | div {f g k l} : ExprCost f k → ExprCost g l →
      ExprCost (fun s => f s / g s) (k+l+2)

inductive Cost {I : Type} [Fintype I] : ((I → ℝ) → Prop) → ℕ → Prop
  | scan {t : (I → ℝ) → I → ℝ} {x k l} :
      (∀ i, ExprCost (fun s => t s i) k) → ExprCost x l →
      Cost (fun s => freq s (x s) = freq (t s) (x s))
        (Fintype.card I * ((1+l+2)+(k+l+2))+1)
  | both {P Q k l} : Cost P k → Cost Q l → Cost (fun s => P s ∧ Q s) (k+l+1)
  | all {J : Type} [Fintype J] {P : J → (I → ℝ) → Prop} {k} :
      (∀ j, Cost (P j) k) → Cost (fun s => ∀ j, P j s) (Fintype.card J * (k+1))
  | any {J : Type} [Fintype J] {P : J → (I → ℝ) → Prop} {k} :
      (∀ j, Cost (P j) k) → Cost (fun s => ∃ j, P j s) (Fintype.card J * (k+1))

theorem main : ∀ m n : ℕ, 0 < m → 0 < n →
    let N := m*n
    Cost (Factors m n) (N^(m+n+1) * (N * (N * 36 + 4) + 1)) := by sorry

end OMA.S_mo_230428_c2

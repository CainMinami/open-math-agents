-- corrects: mo-269103
import Mathlib

/-!
原题 https://mathoverflow.net/questions/269103 要求给出凹性条件。
这里选择拟凹性，正因子条件逐点限定可行域。
必要条件是矩阵的二次型在任意两个概率向量之差上非正。
由于每个非零零和向量都能写成这种差的正倍数，这就是条件负半定性。
-/
namespace OMA.S_mo_269103_c2

noncomputable def factor {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  1 - ∑ j, x j / (1 + ∑ i, A i j * x i)

noncomputable def objective {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ j, x j) * factor A x

theorem main : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ),
    (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
    QuasiconcaveOn ℝ {x | (∀ i, 0 ≤ x i) ∧ 0 < factor A x} (objective A) →
    ∀ x y : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∑ i, x i) = 1 → (∑ i, y i) = 1 →
      (∑ j, (x j - y j) * (∑ i, A i j * (x i - y i))) ≤ 0 := by sorry

end OMA.S_mo_269103_c2

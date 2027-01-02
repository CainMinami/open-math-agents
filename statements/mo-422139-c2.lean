-- corrects: mo-422139
import Mathlib

/-!
MathOverflow 422139, sqrt6, CC BY-SA 4.0
https://mathoverflow.net/questions/422139

原题问是否有简单的函数条件保证等距采样矩阵可逆。这里把“简单”具体化为
在每个固定大小的等距网格上检验一个整系数多项式等式和一个不等式。
网格大小和两个多项式都由存在量词约束，须对所有采样阶数统一有效。
要求有一个处处非零的函数连同其任意非零行、列缩放都通过检验，以确保条件有实质内容。

采用原题公式的两个起点 a、b 和从 1 开始的指标。起点任意，因而也覆盖
以矩形两条坐标区间的左端点为起点的约定。检验网格用其第一个点定位。
-/

namespace OMA.S_mo_422139_c2

def Passes {k : ℕ} (P Q : MvPolynomial (Fin k × Fin k) ℤ) (f : ℝ × ℝ → ℂ) : Prop :=
  ∀ x y h d : ℝ, h ≠ 0 → d ≠ 0 →
    let s : Fin k × Fin k → ℂ :=
      fun ij => f (x + (ij.1.val : ℝ) * h, y + (ij.2.val : ℝ) * d)
    MvPolynomial.aeval s P = 0 ∧ MvPolynomial.aeval s Q ≠ 0

theorem main :
    ∃ k : ℕ, 0 < k ∧ ∃ P Q : MvPolynomial (Fin k × Fin k) ℤ,
      (∃ g : ℝ × ℝ → ℂ, (∀ p, g p ≠ 0) ∧
        ∀ u v : ℝ → ℂ, (∀ x, u x ≠ 0) → (∀ y, v y ≠ 0) →
          Passes P Q (fun p => u p.1 * v p.2 * g p)) ∧
      (∀ f : ℝ × ℝ → ℂ, Passes P Q f →
        ∀ (n : ℕ) (a b dx dy : ℝ), 0 < n → dx ≠ 0 → dy ≠ 0 →
          IsUnit (Matrix.of (fun i j : Fin n =>
            f (a + ((i.val : ℝ) + 1) * dx, b + ((j.val : ℝ) + 1) * dy)))) := by
  sorry

end OMA.S_mo_422139_c2

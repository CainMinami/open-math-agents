-- corrects: mo-364052
import Mathlib

namespace OMA.S_mo_364052_c2

open MeasureTheory Matrix MvPolynomial
noncomputable section

/-!
SO(N) 的 Weingarten 公式。N = n + 1，原题的多重指标长度为 m = 2k。
把 Householder 反射乘以分母 q 后取 m 次张量幂，作用于 v 所得的各分量即 rowPoly。
要求每个分量都是 q^m 的常数倍。比较系数得到有限个整数系数线性方程。
取解空间的任一组基为 B 的列，即可用同一个 Gram 逆矩阵计算该次数的所有矩。

例如 N = m = 2 时，按 00, 01, 10, 11 排列各分量，可取两列
(1, 0, 0, 1) 和 (0, 1, -1, 0)。Gram 矩阵为 2I，故第 01 行、第 01 列
对应的对角元乘积的平均值为 1/2。
-/

abbrev Idx (n : ℕ) := Fin (n + 1)
abbrev Word (n m : ℕ) := Fin m → Idx n
abbrev SO (n : ℕ) := Matrix.specialOrthogonalGroup (Idx n) ℝ

instance {n : ℕ} : MeasurableSpace (SO n) := borel _
instance {n : ℕ} : BorelSpace (SO n) := ⟨rfl⟩

def q (n : ℕ) : MvPolynomial (Idx n) ℝ := ∑ a, X a ^ 2

def rowPoly {n m : ℕ} (v : Word n m → ℝ) (i : Word n m) : MvPolynomial (Idx n) ℝ :=
  ∑ j : Word n m, (∏ t : Fin m,
    ((if i t = j t then q n else 0) - 2 * X (i t) * X (j t))) * C (v j)

/-- 比较次数为 2m 的单项式系数，比例常数取在第一个单位向量处的值。 -/
def equations {n m : ℕ} (v : Word n m → ℝ) : Prop :=
  ∀ i, rowPoly v i = q n ^ m * C (eval (fun a => if a = 0 then 1 else 0) (rowPoly v i))

def solutionBasis {n m r : ℕ} (B : Matrix (Word n m) (Fin r) ℝ) : Prop :=
  Function.Injective B.mulVec ∧ ∀ v, equations v ↔ ∃ c, B *ᵥ c = v

theorem main : ∀ (n m : ℕ),
    (∃ (r : ℕ) (B : Matrix (Word n m) (Fin r) ℝ), solutionBasis B) ∧
    ∀ (r : ℕ) (B : Matrix (Word n m) (Fin r) ℝ), solutionBasis B →
      (Bᵀ * B).det ≠ 0 ∧
      ∀ (μ : Measure (SO n)) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
        (i j : Word n m),
        (∫ U : SO n, ∏ t : Fin m, U.val (i t) (j t) ∂μ) =
          ∑ a : Fin r, ∑ b : Fin r, B i a * (Bᵀ * B)⁻¹ a b * B j b := by
  sorry

end
end OMA.S_mo_364052_c2

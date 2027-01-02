-- corrects: mo-373950
import Mathlib

/-!
# 高斯核积分算子的谱不能确定概率测度
https://mathoverflow.net/questions/373950

取实直线上的二原子概率测度类。对每个固定的正参数 γ，使用原题的
特征核 exp(-γ‖x-y‖²)。在两个原子的示性函数基下，积分恰为加权求和，
故下列矩阵表示整个 L² 上的 Hilbert-Schmidt 算子。该基是正交基，
其平方范数为相应的原子质量。特征多项式记录全部特征值及重数。
直线等距变换若将一个测度推到另一个，必诱导保质量和距离的原子置换。
-/

namespace OMA.S_mo_373950_c2

noncomputable def integralMatrix (γ : ℝ) (x w : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => Real.exp (-γ * (x i - x j)^2) * w j

def Congruent (x y w v : Fin 2 → ℝ) : Prop :=
  ∃ e : Equiv.Perm (Fin 2), (∀ i, w i = v (e i)) ∧
    ∀ i j, |x i - x j| = |y (e i) - y (e j)|

theorem main :
    ∀ γ : ℝ, 0 < γ →
    ∃ x y w v : Fin 2 → ℝ,
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i, 0 < w i) ∧ (∀ i, 0 < v i) ∧
      (∑ i, w i) = 1 ∧ (∑ i, v i) = 1 ∧
      (integralMatrix γ x w).charpoly = (integralMatrix γ y v).charpoly ∧
      ¬ Congruent x y w v := by sorry

end OMA.S_mo_373950_c2

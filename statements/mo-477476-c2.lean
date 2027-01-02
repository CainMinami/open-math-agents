-- corrects: mo-477476
import Mathlib

/-!
MathOverflow 477476. 对 n 个实二次方程给出有限代数判据。
允许次数下降、重根及空解集。IsDiscrete 表示每个实解在实解集中孤立。
判据的否定只需检验一个有限多项式系统的实可行性，向量互异可以用
坐标差的平方和严格为正来表示。界来自六次扰动，无需复零点集为零维。
-/

namespace OMA.S_mo_477476_c2

open MvPolynomial

abbrev Point (n : ℕ) := Fin n → ℝ

def zeros {n : ℕ} (F : Point n → Point n) : Set (Point n) :=
  {x | ∀ i, F x i = 0}

/-- 每组 5^n + 1 个互异向量中，至少一个向量违反至少一条方程。 -/
def test {n : ℕ} (F : Point n → Point n) : Prop :=
  ∀ X : Fin (5 ^ n + 1) → Point n, Function.Injective X → ∃ k i, F (X k) i ≠ 0

/-- 两个方向均为充要条件，涵盖孤立点与非孤立点并存的情形。 -/
def criterion {n : ℕ} (F : Point n → Point n) : Prop :=
  (IsDiscrete (zeros F) ↔ test F) ∧
  (¬ (zeros F).Countable ↔ ¬ test F)

noncomputable def row {n : ℕ} (a : Fin n → Point n) (i : Fin n) (x : Point n) : ℝ :=
  ∑ j, a i j * x j

/-- 提出公因子 x_i 后的原题方程。 -/
noncomputable def family {n : ℕ} (a b : Fin n → Point n) (x : Point n) (i : Fin n) : ℝ :=
  x i * row a i x + row b i x + 1

/-- 除了完整判据，给出较小的必要条件。在任一实解处，
雅可比矩阵的核中使所有二次齐次项消失的方向只能是零。 -/
theorem main :
    (∀ (n : ℕ) (p : Fin n → MvPolynomial (Fin n) ℝ),
      (∀ i, (p i).totalDegree ≤ 2) →
      criterion (fun x i => eval x (p i))) ∧
    (∀ (n : ℕ) (a b : Fin n → Point n),
      criterion (family a b) ∧
      (IsDiscrete (zeros (family a b)) →
        ∀ x ∈ zeros (family a b), ∀ v : Point n,
          (∀ i, v i * row a i v = 0) →
          (∀ i, v i * row a i x + x i * row a i v + row b i v = 0) →
          v = 0)) := by sorry

end OMA.S_mo_477476_c2

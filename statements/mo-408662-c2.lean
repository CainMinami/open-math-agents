-- corrects: mo-408662
import Mathlib

/-!
JoJo, https://mathoverflow.net/questions/408662 (CC BY-SA 4.0).

采用 Eckart–Young 的最佳低秩逼近刻画，以零为首下标，超出维数补零。
对同一光滑信号在 (0,T] 上均匀采样。细网格的行列都按零基偶数、
奇数分组，故两个非对角块正是粗网格，右下块循环前移一格。
误差矩阵只含相邻采样值之差（含周期接缝），无需计算细网格的 SVD。
-/

namespace OMA.S_mo_408662_c2
open Matrix
open scoped Matrix.Norms.L2Operator ContDiff

noncomputable def sigma {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ B : Matrix ι ι ℝ, B.rank ≤ k ∧ r = ‖A - B‖}

noncomputable def coarse (C : ℝ → ℝ) (T : ℝ) (n : ℕ) [NeZero n] :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => C ((((i+j).val : ℝ) + 1) * T / n)

noncomputable def mid (C : ℝ → ℝ) (T : ℝ) (n : ℕ) [NeZero n] (s : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => C ((((i+j+s).val : ℝ) + 1/2) * T / n)

noncomputable def fine (C : ℝ → ℝ) (T : ℝ) (n : ℕ) [NeZero n] :=
  fromBlocks (mid C T n 0) (coarse C T n) (coarse C T n) (mid C T n 1)

theorem main :
    ∀ (C : ℝ → ℝ) (T : ℝ), 0 < T → ContDiffOn ℝ ∞ C (Set.Icc 0 T) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ), k < 2*n →
      let A := coarse C T n
      let E := fromBlocks (mid C T n 0 - A) (0 : Matrix (Fin n) (Fin n) ℝ)
        (0 : Matrix (Fin n) (Fin n) ℝ) (mid C T n 1 - A)
      sigma A k ≤ sigma (fine C T n) k ∧
      sigma (fine C T n) k ≤ 2 * sigma A k + ‖E‖ := by sorry

end OMA.S_mo_408662_c2

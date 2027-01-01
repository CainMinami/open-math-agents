-- corrects: oeis-a138540
import Mathlib

/-!
# OEIS A138540 · USp(6) 的迹矩

原条目 https://oeis.org/A138540 给出了 Haar 概率测度下矩阵迹的各阶矩。
本修订保留 @max-otc 原陈述中的群、积分和从 0 到 22 的全部下标，
修正从第 6 阶开始有误的偶数阶矩。第 6 阶矩为 15。
条目中关于广义 Sato–Tate 猜想的条件性解释不参与这个群积分命题。
-/

namespace OMA.S_oeis_a138540_c2

/-- A138540 的前 23 项，从第 0 阶矩开始。 -/
def terms : List ℕ :=
  [1, 0, 1, 0, 3, 0, 15, 0, 104, 0, 909, 0, 9449, 0, 112398, 0, 1489410, 0,
    21562086, 0, 336086022, 0, 5577242292]

/-- 同时满足酉条件与辛条件的复矩阵本身构成子群，故取生成子群不改变其元素。 -/
def USp6 : Subgroup (Matrix.unitaryGroup (Fin 3 ⊕ Fin 3) ℂ) :=
  Subgroup.closure
    {A | (A : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ) ∈ Matrix.symplecticGroup (Fin 3) ℂ}

theorem main :
    ∀ [MeasurableSpace USp6] [BorelSpace USp6] (μ : MeasureTheory.Measure USp6)
      [μ.IsHaarMeasure] [MeasureTheory.IsProbabilityMeasure μ],
      ∀ n : Fin terms.length,
        ∫ A : USp6,
            ((A.1.1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ).trace) ^ (n : ℕ) ∂μ
          = (terms.get n : ℂ) := by
  sorry

end OMA.S_oeis_a138540_c2

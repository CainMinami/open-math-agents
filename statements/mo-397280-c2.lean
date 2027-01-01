-- corrects: mo-397280
import Mathlib

/-!
# 圆柱映射的符号动力学

原题 https://mathoverflow.net/questions/397280 的第二个问题是如何证明混沌行为。
这里证明二次迭代在一个紧致正向不变集上以单边二符号全移位为拓扑因子。
因此每个无限二进制序列都由真实轨道实现，且移位作用对应原映射的两步。
这给出了正拓扑熵的判据，无需判定指定鞍点的流形是否横截相交。
-/

namespace OMA.S_mo_397280_c2

abbrev Cylinder := ℝ × AddCircle (1 : ℝ)

/-- 在圆周上用区间 [0,1) 中的代表元计算周期为 1 的项。 -/
noncomputable def kick : AddCircle (1 : ℝ) → ℝ :=
  AddCircle.liftIco 1 0 (fun u : ℝ => Real.sin (Real.pi * u) ^ 2 + 1 / 100)

/-- 原题的二维映射，第二坐标按模 1 相加。 -/
noncomputable def T (z : Cylinder) : Cylinder :=
  let h := kick (z.2 + ↑(z.1 / 2))
  (z.1 / 4 + h, z.2 + ↑(3 * z.1 / 4 + h))

theorem main :
    Continuous T ∧
    ∃ (K : Set Cylinder) (F : K → K) (code : K → ℕ → Bool),
      IsCompact K ∧ (∀ z : K, (F z).val = T (T z.val)) ∧ Continuous F ∧
      Continuous code ∧ Function.Surjective code ∧
      ∀ (z : K) (n : ℕ), code (F z) n = code z (n + 1) := by sorry

end OMA.S_mo_397280_c2

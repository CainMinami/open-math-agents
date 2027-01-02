-- corrects: mo-232843
import Mathlib

/-!
# DVR 上无挠层的最高外幂

https://mathoverflow.net/questions/232843

给出对 X 的精确逐点判据。取正则整射影平坦 R-概形 X 的任一点 x，
A 为其局部环，M 为秩 n 无挠凝聚层的茎。外幂与取茎交换。
结论左侧对所有这样的有限模成立，右侧仅在特殊纤维上要求局部维数至多一。
证明对任意平坦正则局部整域代数都成立，故无需使用射影性。

必要性所用的秩二反例是极大理想与 A 的直和。在特殊纤维闭点 x，
它就是闭点理想层与结构层直和的茎，因而适用于原问题的全局凝聚层。
-/
namespace OMA.S_mo_232843_c2

theorem main : ∀ (R A : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [IsDomain A] [IsRegularLocalRing A] [Algebra R A] [Module.Flat R A],
    (∀ (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
      [Module.IsTorsionFree A M] (n : ℕ), Module.finrank A M = n →
      letI := Module.compHom M (algebraMap R A)
      letI := Module.compHom (⋀[A]^n M) (algebraMap R A)
      Module.Flat R M → Module.Flat R (⋀[A]^n M)) ↔
    ((∃ r : R, r ≠ 0 ∧ algebraMap R A r ∈ IsLocalRing.maximalIdeal A) →
      ringKrullDim A ≤ 1) := by sorry

end OMA.S_mo_232843_c2

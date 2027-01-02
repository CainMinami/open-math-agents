-- corrects: mo-492198
import Mathlib

/-!
# CM 域的单位指数
原题 https://mathoverflow.net/questions/492198 （A. Maarefparvar）。

按评审所关心的单位版本，考察最大全实子域 K 的次数为偶数的情形。
此时 ±1 的范数都为 1，负范数见证必须是非平凡单位。
原文只要求 K 中的元素。本版本的反例也直接反驳原文的命题。

L 全虚且是全实域 K 的二次扩张，因此 K 就是 L 的最大全实子域。
-/

namespace OMA.S_mo_492198_c2

open NumberField

/-- L 的单位根与 K 的整单位在 L 中生成的子群。 -/
def muTimesUnits (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] : Subgroup (𝓞 L)ˣ :=
  CommGroup.torsion (𝓞 L)ˣ ⊔ (Units.map (algebraMap (𝓞 K) (𝓞 L)).toMonoidHom).range

theorem main : ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L],
    IsTotallyReal K → IsTotallyComplex L → Module.finrank K L = 2 →
    Even (Module.finrank ℚ K) →
    (∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1) →
    (muTimesUnits K L).index = 1 := by sorry

end OMA.S_mo_492198_c2

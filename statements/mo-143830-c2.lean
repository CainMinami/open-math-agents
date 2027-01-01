-- corrects: mo-143830
import Mathlib

/-!
对任意数域，用各素域上的加法特征检测范数一单位的生成性。
在生成条件下，理想类恰由范数一单位在理想格上的同时共轭类区分。
原题 https://mathoverflow.net/questions/143830
-/

open NumberField
open scoped nonZeroDivisors

namespace OMA.S_mo_143830_c2

noncomputable def normUnits (K : Type) [Field K] [NumberField K] : Submonoid (𝓞 K) where
  carrier := {x | IsUnit x ∧ Algebra.norm ℤ x = 1}
  one_mem' := ⟨isUnit_one, map_one _⟩
  mul_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    exact ⟨ha.mul hb, by rw [map_mul, ea, eb, one_mul]⟩

theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      (Subring.closure (normUnits K : Set (𝓞 K)) = ⊤ ↔
        ∀ P : Ideal ℤ, P.IsMaximal → ∀ f : 𝓞 K →+ (ℤ ⧸ P),
          (∀ u ∈ normUnits K, f u = 0) → f = 0) ∧
      (Subring.closure (normUnits K : Set (𝓞 K)) = ⊤ →
        ∀ I J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = ClassGroup.mk0 J ↔
          ∃ e : I.val ≃+ J.val, ∀ u ∈ normUnits K, ∀ a : I.val,
            e (u • a) = u • e a) := by
  sorry

end OMA.S_mo_143830_c2

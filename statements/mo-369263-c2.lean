-- corrects: mo-369263
import Mathlib

/-!
MathOverflow 369263 的域扩张问题。检验对任意整仿射有限型概形的余维零拉回是否满射。
余维零的整闭子概形恰为不可约分支，没有余维负一的子概形产生有理等价。
这里涉及的环均为 Noetherian 环，极小素理想只有有限个，故所有整数系数族都有限支撑。
源概形整，其唯一分支的平坦逆像为整个基变换概形，各泛点的重数取其局部环长度。
-/
namespace OMA.S_mo_369263_c2

open scoped TensorProduct

abbrev CH0Codim (R : Type) [CommRing R] := ↥(minimalPrimes R) → ℤ

noncomputable def multiplicity {R : Type} [CommRing R] (q : ↥(minimalPrimes R)) : ℕ :=
  letI : q.val.IsPrime := q.property.1.1
  Module.length (Localization.AtPrime q.val) (Localization.AtPrime q.val) |>.toNat

noncomputable def flatPullback (k A L : Type) [Field k] [CommRing A] [IsDomain A]
    [Field L] [Algebra k A] [Algebra k L] [Algebra.FiniteType k A] :
    CH0Codim A →+ CH0Codim (A ⊗[k] L) where
  toFun z q := z ⟨⊥, by rw [IsDomain.minimalPrimes_eq_singleton_bot]; exact rfl⟩ * multiplicity q
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul]

theorem main : ∀ (k A L : Type) [Field k] [CommRing A] [IsDomain A]
    [Field L] [Algebra k A] [Algebra k L] [Algebra.FiniteType k A],
    Function.Surjective (flatPullback k A L) := by sorry

end OMA.S_mo_369263_c2

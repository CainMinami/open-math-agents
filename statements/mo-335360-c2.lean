-- corrects: mo-335360
import Mathlib

namespace OMA.S_mo_335360_c2

/-- MathOverflow 335360, van der Lee 定理 6.1。对任意有限群及任意子群 H，
满足生成子群 ⟨H,g⟩ 的阶整除 n 的元素个数乘以正规化子指数后是 n 的倍数。 -/
theorem main : ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (n : ℕ),
    n ∣ Nat.card G →
    n ∣ (Subgroup.normalizer (H : Set G)).index *
      Nat.card {g : G // Nat.card (H ⊔ Subgroup.zpowers g : Subgroup G) ∣ n} := by
  sorry

end OMA.S_mo_335360_c2

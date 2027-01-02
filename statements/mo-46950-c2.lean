-- corrects: mo-46950
import Mathlib

/-!
# 无限直积的群环

采用原题允许的附加结构。每个输入环带增广映射和 Hamming 重量，
即非零系数的个数。构造只使用这些数据与环运算，不接收群或基的索引。
这里没有断言遗忘重量或增广后仍可重建。
https://mathoverflow.net/questions/46950/group-rings-of-infinite-products-of-groups
-/

namespace OMA.S_mo_46950_c2

noncomputable section

def augmentation (R G : Type) [Ring R] [Group G] : MonoidAlgebra R G →+* R :=
  MonoidAlgebra.liftNCRingHom (RingHom.id R) (1 : G →* R)
    (fun _ _ => Commute.one_right _)

def weight {R G : Type} [Ring R] [Group G] (x : MonoidAlgebra R G) : ℕ :=
  x.coeff.support.card

def normalized {R A : Type} [Ring R] [Ring A] (ε : A →+* R) (w : A → ℕ) :
    Submonoid A :=
  Submonoid.closure {x | ε x = 1 ∧ w x = 1}

abbrev rebuild (R : Type) [Ring R] {I : Type} (A : I → Type) [∀ i, Ring (A i)]
    (ε : ∀ i, A i →+* R) (w : ∀ i, A i → ℕ) : Type :=
  MonoidAlgebra R (∀ i, ↥(normalized (ε i) (w i)))


theorem main :
    ∀ (R I : Type) [Ring R] [Infinite I] (G : I → Type) [∀ i, Group (G i)],
      Nonempty (rebuild R (fun i => MonoidAlgebra R (G i))
        (fun i => augmentation R (G i)) (fun _ => weight) ≃+*
        MonoidAlgebra R (∀ i, G i)) := by sorry

end

end OMA.S_mo_46950_c2

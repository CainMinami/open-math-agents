-- corrects: mo-124417
import Mathlib

namespace OMA.S_mo_124417_c2

open scoped MatrixGroups

/-!
原题 https://mathoverflow.net/questions/124417 询问单群和域的类比，
没有指定唯一的对应。这里采用 Todd Trimble 在评论中指出的同余关系观点，
并给出两个方向的存在性答案。研究动机的历史归属不作为数学命题。

群与环的商都由同余关系控制。对非平凡对象，同余格只有两元等价于
每个同态都平凡或单射。环同态允许不保单位元，因而包括零映射。
交换环中的单环恰为域。

域的加法群为单群恰在域的阶为素数时成立。其余情形（包括 ℚ 和有限域的
二次扩张）给出含该加法群的非交换单群 PSL₂。反向用域扩张及其自同构群
建立联系。任意群都可忠实作用于域，有限时可实现为整个 Galois 群，
此时群的单性恰好排除真中间 Galois 扩张。这也覆盖所有散在单群。
这两种构造不要求互逆，基域也不预先固定。
-/

theorem main :
    (∀ (G : Type) [Group G] [Nontrivial G],
      (IsSimpleGroup G ↔ IsSimpleOrder (Con G)) ∧
      (IsSimpleGroup G ↔ ∀ (H : Type) [Group H] (f : G →* H),
        f = 1 ∨ Function.Injective f)) ∧
    (∀ (R : Type) [Ring R] [Nontrivial R],
      (IsSimpleRing R ↔ IsSimpleOrder (RingCon R)) ∧
      (IsSimpleRing R ↔ ∀ (S : Type) [Ring S] (f : R →ₙ+* S),
        f = 0 ∨ Function.Injective f)) ∧
    (∀ (R : Type) [CommRing R], IsSimpleRing R ↔ IsField R) ∧
    (∀ (F : Type) [Field F],
      (IsSimpleAddGroup F ↔ (Nat.card F).Prime) ∧
      (¬ IsSimpleAddGroup F →
        IsSimpleGroup PSL(2, F) ∧ ¬ IsMulCommutative PSL(2, F) ∧
        ∃ u : Multiplicative F →* PSL(2, F), Function.Injective u)) ∧
    (∀ (G : Type) [Group G] [Nontrivial G],
      ∃ (L : Type) (_ : Field L) (K : Subfield L) (ρ : G →* (L ≃ₐ[K] L)),
        Function.Injective ρ ∧
        (Finite G → FiniteDimensional K L ∧ IsGalois K L ∧ Function.Surjective ρ ∧
          (IsSimpleGroup G ↔
            ∀ E : IntermediateField K L, IsGalois K E → E = ⊥ ∨ E = ⊤))) := by sorry

end OMA.S_mo_124417_c2

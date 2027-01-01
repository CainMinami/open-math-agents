-- corrects: mo-76525
import Mathlib

/-!
https://mathoverflow.net/questions/76525

对任意有限群（包括 Sylow p 子群不正规的情形），用群表和有限域上的
线性消元判定根基成员。每轮只需把当前空间的一组基左乘 x，再作所有
群左平移并取列空间。每轮至多有 |G|² 个生成向量，无需枚举群代数中的乘子。
-/

namespace OMA.S_mo_76525_c2

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G]

noncomputable def step (x : MonoidAlgebra (ZMod p) G)
    (V : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G)) :
    Submodule (ZMod p) (MonoidAlgebra (ZMod p) G) :=
  let b := Module.finBasis (ZMod p) V
  Submodule.span (ZMod p) (Set.range fun gi : G × Fin (Module.finrank (ZMod p) V) =>
    MonoidAlgebra.of (ZMod p) G gi.1 * x * (b gi.2).val)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G]
    (x : MonoidAlgebra (ZMod p) G),
    x ∈ Ring.jacobson (MonoidAlgebra (ZMod p) G) ↔
      (step x)^[Fintype.card G] ⊤ = ⊥ := by sorry

end OMA.S_mo_76525_c2

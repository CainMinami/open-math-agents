-- corrects: mo-408690
import Mathlib

/-!
MathOverflow 408690。交换两个因子的顺序，把角放在左边。
A 是角与整个单形的乘积，空子复形不贡献任何额外的面。
每层的 m 是一族角包含的余积。原像等式说明旧层恰好包含每个新单形的角，
推出方块说明沿这些角粘合就得到下一层。同一层的填充可以独立进行。
-/
open CategoryTheory MonoidalCategory Simplicial SSet

namespace OMA.S_mo_408690_c2

theorem main :
    ∀ (n m : ℕ) (k : Fin (m + 2)),
    let A := Subcomplex.unionProd.{0} Λ[m + 1, k] (⊥ : (Δ[n] : SSet).Subcomplex)
    ∃ (P : A.Pairing) (_ : P.IsRegular) (r : P.RankFunction ℕ),
      r.filtration 0 = A ∧ (⨆ j, r.filtration j) = ⊤ ∧
      (∀ j, (∀ c : r.Cell j, (r.filtration j).preimage c.map = c.horn) ∧
        IsPushout (r.t j) (r.m j)
          (Subcomplex.homOfLE (r.filtration_monotone (Order.le_succ j))) (r.b j)) ∧
      ∀ (K : SSet) [KanComplex K] (f : (A : SSet) ⟶ K),
        ∃ F : (Δ[m + 1] ⊗ Δ[n]) ⟶ K, A.ι ≫ F = f := by sorry

end OMA.S_mo_408690_c2

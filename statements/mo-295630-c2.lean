-- corrects: mo-295630
import Mathlib

open CategoryTheory AlgebraicGeometry

open scoped MonObj

namespace OMA.S_mo_295630_c2

/-!
在 S 上的群概形正合列中，层的核逐截面计算，故在每个 S-概形 T 上检验
F 和 G 处的正合性。H 处要求大 fppf 站点上的可表层之间的映射为满态射。
-/
theorem main :
    ∀ (S : Scheme.{0}) (F G H : Over S) [GrpObj F] [GrpObj G] [GrpObj H]
      (i : F ⟶ G) (p : G ⟶ H) [IsMonHom i] [IsMonHom p],
      (∀ T : Over S, Function.Injective (fun x : T ⟶ F => x ≫ i) ∧
        ∀ y : T ⟶ G, y ≫ p = 1 ↔ ∃ x : T ⟶ F, x ≫ i = y) →
      Epi ((Scheme.fppfTopology.over S).yoneda.map p) →
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left := by
  sorry

end OMA.S_mo_295630_c2

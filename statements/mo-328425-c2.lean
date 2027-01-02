-- corrects: mo-328425
import Mathlib

/-!
MathOverflow 328425。对局部环上的交换群概形证明特化映射的单射性，
因而适用于 DVR 上的 Néron 模型。证明不需要泛纤维的性质或 Néron 映射性质。
hU 在特殊纤维的子空间拓扑中刻画单位开子群的特殊纤维。
π 可取为模去单位分支 k 点的商映射，也可在原题给出的识别下取为到 φ(k) 的映射。
只有最后的同构结论使用原题已知的满射性。
-/

namespace OMA.S_mo_328425_c2

open AlgebraicGeometry CategoryTheory MonObj

noncomputable section

variable (R : Type) [CommRing R] [IsLocalRing R]

abbrev base := Spec (CommRingCat.of R)
abbrev integral := Over.mk (𝟙 (base R))
abbrev special := Over.mk (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))

def closed : special R ⟶ integral R :=
  Over.homMk (special R).hom (Category.comp_id _)

variable {R} {U G : Over (base R)} [GrpObj U] [GrpObj G]

/-- 开子群的整点在群概形整点群中的像。 -/
def integralSubgroup (i : U ⟶ G) [IsMonHom i] : Subgroup (integral R ⟶ G) :=
  MonoidHom.range (show (integral R ⟶ U) →* (integral R ⟶ G) from
    { toFun := fun s => s ≫ i
      map_one' := MonObj.one_comp i
      map_mul' := fun s t => MonObj.mul_comp s t i })

def reducePoint (G : Over (base R)) [GrpObj G] :
    (integral R ⟶ G) →* (special R ⟶ G) where
  toFun s := closed R ≫ s
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

/-- 特殊纤维中包含单位元的连通分支。 -/
def neutral (G : Over (base R)) [GrpObj G] : Set G.left :=
  connectedComponentIn (G.hom ⁻¹' {IsLocalRing.closedPoint R})
    ((1 : integral R ⟶ G).left (IsLocalRing.closedPoint R))

theorem main : ∀
    (R : Type) [CommRing R] [IsLocalRing R]
    (U G : Over (base R)) [GrpObj U] [GrpObj G] [IsCommMonObj G]
    (i : U ⟶ G) [IsMonHom i] [IsOpenImmersion i.left]
    (hU : Set.range i.left ∩ (G.hom ⁻¹' {IsLocalRing.closedPoint R}) = neutral G)
    (Phi : Type) [Group Phi] (π : (special R ⟶ G) →* Phi)
    (hπ : ∀ t, π t = 1 ↔ t.left (IsLocalRing.closedPoint (IsLocalRing.ResidueField R)) ∈ neutral G),
    integralSubgroup i = (π.comp (reducePoint G)).ker ∧
    (∃ f : ((integral R ⟶ G) ⧸ integralSubgroup i) →* Phi,
      Function.Injective f ∧ ∀ s : integral R ⟶ G, f (QuotientGroup.mk s) = π (reducePoint G s)) ∧
    (Function.Surjective (π.comp (reducePoint G)) →
    ∃ e : ((integral R ⟶ G) ⧸ integralSubgroup i) ≃* Phi,
      ∀ s : integral R ⟶ G, e (QuotientGroup.mk s) = π (reducePoint G s)) := by sorry

end
end OMA.S_mo_328425_c2

-- corrects: mo-173506
import Mathlib

/-!
普通小站点上的延拓判据。若左伴随 g 保持拉回，只需检查它是否把每个覆盖筛
送到生成覆盖筛的箭族。若 f 反映覆盖，还可只在 D 上检查自函子 g ⋙ f。
无需假定拓扑次典范。例如在 D = C × [1] 上取逐层的覆盖（由固定层内的
C 覆盖生成），g 为投影，f 取顶层。投影保持拉回，反射把每层覆盖送到
顶层覆盖。此时延拓把层沿两层常值延伸，可用于具有非平凡覆盖的 C。
-/
namespace OMA.S_mo_173506_c2
open CategoryTheory CategoryTheory.Limits

theorem main : ∀ {C D : Type} [SmallCategory C] [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (f : C ⥤ D) [f.IsContinuous J K] (g : D ⥤ C) (_adj : g ⊣ f)
    [HasPullbacks D] [PreservesLimitsOfShape WalkingCospan g],
    let preserves := ∀ P : Cᵒᵖ ⥤ Type, Presheaf.IsSheaf J P →
      Presheaf.IsSheaf K (f.op.lan.obj P)
    (preserves ↔ CoverPreserving K J g) ∧
    ((∀ {X : C} (S : Sieve X), S.functorPushforward f ∈ K (f.obj X) → S ∈ J X) →
      (preserves ↔ CoverPreserving K K (g ⋙ f))) := by sorry

end OMA.S_mo_173506_c2

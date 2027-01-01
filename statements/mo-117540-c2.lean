-- corrects: mo-117540
import Mathlib

/-!
# 带切丛结构的层拓扑斯的浸入

原题 https://mathoverflow.net/questions/117540 允许添加光滑结构。
这里保留一阶数据。给层拓扑斯配备一个投影几何态射，光滑映射
诱导的态射另带一个覆盖它的切提升。几何态射用直像函子表示。
对空间上的层拓扑斯，用空间的点给出点几何态射，在 sober 空间
（特别是 Hausdorff 流形）上这些点穷尽拓扑斯的点直到同构。
判据要求交换方块中的源投影与提升联合区分点，完全用函子同构表述。
这并不声称裸层拓扑斯能辨认光滑结构。
-/

namespace OMA.S_mo_117540_c2

open CategoryTheory TopCat
open scoped ContDiff Manifold

noncomputable section

abbrev direct {X Y : TopCat.{0}} (f : X ⟶ Y) := Sheaf.pushforward (Type 0) f

def pt {X : TopCat.{0}} (x : X) :=
  direct (X := TopCat.of Unit) (Y := X) (ofHom (ContinuousMap.const Unit x))

def Immersive {A X B Y : TopCat.{0}}
    (p : A.Sheaf (Type 0) ⥤ X.Sheaf (Type 0))
    (q : B.Sheaf (Type 0) ⥤ Y.Sheaf (Type 0))
    (g : X.Sheaf (Type 0) ⥤ Y.Sheaf (Type 0))
    (t : A.Sheaf (Type 0) ⥤ B.Sheaf (Type 0)) : Prop :=
  Nonempty (p ⋙ g ≅ t ⋙ q) ∧
  ∀ a b : A, Nonempty (pt a ⋙ p ≅ pt b ⋙ p) →
    Nonempty (pt a ⋙ t ≅ pt b ⋙ t) → Nonempty (pt a ≅ pt b)

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

def projection (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    TopCat.of (TangentBundle 𝓘(ℝ, E) M) ⟶ TopCat.of M :=
  ofHom ⟨fun v => v.proj, FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) (M := M))⟩

theorem main : ∀ (f : M → N) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f),
    Immersive (direct (projection E M)) (direct (projection F N))
      (direct (ofHom (⟨f, hf.continuous⟩ : C(M, N))))
      (direct (ofHom ⟨tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) f,
        hf.continuous_tangentMap (by simp)⟩)) ↔
    ∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) := by sorry

end
end OMA.S_mo_117540_c2

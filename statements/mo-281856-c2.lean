-- corrects: mo-281856
import Mathlib

/-!
# Torsors for torsion-free discrete groups on the small étale site

MathOverflow 281856, https://mathoverflow.net/questions/281856

本题考察无挠离散群。我们在局部 Noetherian、几何单支的概形上证明结论。
原题的光滑复代数簇及 Spec ℤ 上光滑拟射影整概形都是正则概形，因而正规，
故属于这一范围。几何单支性使用 étale 邻域判据（Stacks Project, Tags 0BQ3, 0CB4）。
基底无需连通。

常值 étale 群层在 U 上的截面为从 |U| 到 G 的局部常值映射（Stacks Project, Tag 03YZ）。
右扭子用差映射 d(s,t) 表示，它是把 s 送到 t 的唯一群截面。由双射性，
给定 s 和 g 可以解出满足 d(s,t) = g 的唯一 t，从而恢复右作用。余循环恒等式
给出作用律，自然性保证作用与限制相容。每个基底点都有带截面的 étale 邻域，
而全局截面给出扭子的平凡化。
-/

open AlgebraicGeometry CategoryTheory Opposite

namespace OMA.S_mo_281856_c2

def GeometricallyUnibranch (S : Scheme.{0}) : Prop :=
  ∀ (U : S.Etale) (x : U.left),
    ∃! Z : Set U.left, Z ∈ irreducibleComponents U.left ∧ x ∈ Z

abbrev Sections {S : Scheme.{0}} (F : S.Etaleᵒᵖ ⥤ Type) (U : S.Etale) :=
  F.obj (op U)

structure EtaleTorsor {S : Scheme.{0}} (G : Type) [Group G]
    (F : S.Etaleᵒᵖ ⥤ Type) where
  sheaf : Presieve.IsSheaf S.smallEtaleTopology F
  locally_inhabited : ∀ x : S, ∃ (U : S.Etale) (u : U.left),
    U.hom u = x ∧ Nonempty (Sections F U)
  d : ∀ {U : S.Etale}, Sections F U → Sections F U → LocallyConstant U.left G
  bijective : ∀ {U : S.Etale} (s : Sections F U), Function.Bijective (d s)
  cocycle : ∀ {U : S.Etale} (s t r : Sections F U) (x : U.left),
    d s t x * d t r x = d s r x
  naturality : ∀ {U V : S.Etale} (a : V ⟶ U) (s t : Sections F U) (x : V.left),
    d (F.map a.op s) (F.map a.op t) x = d s t (a.left x)

theorem main : ∀ (S : Scheme.{0}) [IsLocallyNoetherian S], GeometricallyUnibranch S →
    ∀ (G : Type) [Group G], (∀ g : G, IsOfFinOrder g → g = 1) →
    ∀ (F : S.Etaleᵒᵖ ⥤ Type), EtaleTorsor G F →
      Nonempty (Sections F (Scheme.Etale.mk (𝟙 S))) := by sorry

end OMA.S_mo_281856_c2

-- corrects: mo-385917
import Mathlib

/-!
# 四重覆盖曲线的光滑完备模型、几何亏格和原点分支

原题见 https://mathoverflow.net/questions/385917 。原帖评论中 Noam D. Elkies
和 Alexandre Eremenko 分别给出了 Magma 和 Maple 的亏格计算结果。

这里使用紧黎曼曲面的代数表述。复数域上的一元函数域对应于连通光滑射影曲线，
此处的模型是原曲线的射影闭包的正规化。我们证明原方程不可约，坐标环为整环，
且其分式域是有理函数域的有限扩张。模型的点用在 ℂ 上平凡的非平凡赋值环表示，
包括无穷远处的点。几何亏格按处处正则的 Kähler 微分空间的复维数定义。

在 λ = 0 上方，用 ℂ[[λ]] 中的完全分解描述形式局部坐标。常数项为零的
两支均以 λ 为参数，二次项系数分别是 4 + √14 和 4 - √14。另外两支的
常数项为 1 ± i。此表述使用函数域和形式分支，不另行构造复解析图册。
-/

namespace OMA.S_mo_385917_c2

open Polynomial

/-- 原题的定义多项式 `F(λ, y) ∈ ℂ[λ][y]`。 -/
noncomputable def F : Polynomial (Polynomial ℂ) :=
  let l : Polynomial ℂ := Polynomial.X
  let y : Polynomial (Polynomial ℂ) := Polynomial.X
  y ^ 4
    - C (2 * l ^ 8 + l ^ 4 + 2) * y ^ 3
    + C (2 * l ^ 16 + 4 * l ^ 14 + 3 * l ^ 12 + 4 * l ^ 2 + 2) * y ^ 2
    - C (4 * l ^ 2 * (l ^ 20 + l ^ 16 + 4)) * y
    + C (l ^ 4 * (4 * l ^ 24 - 3 * l ^ 20 + 4))

/-- 仿射曲线的坐标环。 -/
abbrev CoordRing := Polynomial (Polynomial ℂ) ⧸ Ideal.span ({F} : Set _)

/-- 在每个非平凡的 ℂ 上赋值环 A 处属于 A 的正则微分的像的有理微分。 -/
noncomputable def regularDifferentials (K : Type) [Field K] [Algebra ℂ K] :
    Submodule ℂ (KaehlerDifferential ℂ K) where
  carrier := {ω | ∀ (A : ValuationSubring K),
    (∀ c : ℂ, algebraMap ℂ K c ∈ A) → A ≠ ⊤ →
    ω ∈ Submodule.span A (Set.range (fun a : A => KaehlerDifferential.D ℂ K (a : K)))}
  zero_mem' A _ _ := Submodule.zero_mem _
  add_mem' h₁ h₂ A hA htop := Submodule.add_mem _ (h₁ A hA htop) (h₂ A hA htop)
  smul_mem' c ω hω A hA htop := by
    have h := Submodule.smul_mem _ (⟨algebraMap ℂ K c, hA c⟩ : A) (hω A hA htop)
    have heq : (⟨algebraMap ℂ K c, hA c⟩ : A) • ω = c • ω := by
      change (algebraMap ℂ K c) • ω = c • ω
      exact algebraMap_smul K c ω
    rwa [heq] at h

/-- 令 λ 为形式幂级数的变量，保留 y 为多项式变量。 -/
noncomputable def FPowerSeries : Polynomial (PowerSeries ℂ) :=
  F.map (Polynomial.coeToPowerSeries.ringHom (R := ℂ))

theorem main :
    Irreducible F ∧
    (∃ h : IsDomain CoordRing,
      letI := h
      (∃ t : FractionRing CoordRing, Transcendental ℂ t ∧
        FiniteDimensional (IntermediateField.adjoin ℂ {t}) (FractionRing CoordRing)) ∧
      Module.finrank ℂ (regularDifferentials (FractionRing CoordRing)) = 41) ∧
    (∃ y₁ y₂ y₃ y₄ : PowerSeries ℂ,
      FPowerSeries = (X - C y₁) * (X - C y₂) * (X - C y₃) * (X - C y₄) ∧
      PowerSeries.constantCoeff y₁ = 0 ∧
      PowerSeries.coeff 1 y₁ = 0 ∧
      PowerSeries.coeff 2 y₁ = (4 + Real.sqrt 14 : ℂ) ∧
      PowerSeries.constantCoeff y₂ = 0 ∧
      PowerSeries.coeff 1 y₂ = 0 ∧
      PowerSeries.coeff 2 y₂ = (4 - Real.sqrt 14 : ℂ) ∧
      PowerSeries.constantCoeff y₃ = 1 + Complex.I ∧
      PowerSeries.constantCoeff y₄ = 1 - Complex.I) := by
  sorry

end OMA.S_mo_385917_c2

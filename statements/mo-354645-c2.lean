-- corrects: mo-354645
import Mathlib

namespace OMA.S_mo_354645_c2

open MeasureTheory SchwartzMap
open scoped ComplexConjugate

noncomputable section

abbrev H := Lp ℂ 2 (volume : Measure ℝ)
abbrev Test := 𝓢(ℝ, ℂ)
abbrev Plane := 𝓢(ℝ × ℝ, ℂ)
abbrev Kernel := 𝓢'(ℝ × ℝ, ℂ)

def embed (f : Test) : H := f.toLp 2 volume

/-- 由两个核分别沿外变量配对得到的 L² 截面。 -/
def Sections (T : Test → Test → Plane) (KA KB : Kernel) (u v : Test → H) : Prop :=
  (∀ g h, KA (T g h) = inner ℂ (u g) (embed h)) ∧
  (∀ h f, KB (T h f) = inner ℂ (embed h) (v f))

/-- 对任意有限和，沿中间变量作 L² 配对，用平面测试函数的连续半范数控制。 -/
def Estimate (T : Test → Test → Plane) (u v : Test → H) (p : Seminorm ℂ Plane) : Prop :=
  ∀ c : (Test × Test) →₀ ℂ,
    ‖Finsupp.linearCombination ℂ (fun i : Test × Test => inner ℂ (u i.1) (v i.2)) c‖ ≤
      p (Finsupp.linearCombination ℂ (fun i : Test × Test => T i.1 i.2) c)

/-- https://mathoverflow.net/questions/354645

分布核复合的弱形式。两个算子的定义域都包含 Schwartz 空间，故稠密。
假设 A 的伴随在 Schwartz 空间上有定义，且 B 将测试函数送入 A 的定义域。
对给定连续半范数 p，核截面的有限和估计等价于存在受 p 控制的温和分布核
表示 AB。此时一切这样的核在乘积测试函数上的值都等于中间变量的收缩。
T 显式给出共轭测试函数与输入测试函数的外积。 -/
theorem main :
    ∀ (T : Test → Test → Plane)
      (hT : ∀ (g f : Test) (x y : ℝ), T g f (x,y) = conj (g x) * f y)
      (DA DB : Submodule ℂ H) (A : DA →ₗ[ℂ] H) (B : DB →ₗ[ℂ] H)
      (ha : ∀ f, embed f ∈ DA) (hb : ∀ f, embed f ∈ DB)
      (hab : ∀ f, B ⟨embed f, hb f⟩ ∈ DA)
      (hadj : ∀ g, ∃ w : H, ∀ h : DA, inner ℂ (embed g) (A h) = inner ℂ w (h : H))
      (KA KB : Kernel)
      (hA : ∀ g f, KA (T g f) = inner ℂ (embed g) (A ⟨embed f, ha f⟩))
      (hB : ∀ g f, KB (T g f) = inner ℂ (embed g) (B ⟨embed f, hb f⟩))
      (p : Seminorm ℂ Plane) (hp : Continuous p),
      let Represents := fun K : Kernel => ∀ g f,
        K (T g f) = inner ℂ (embed g) (A ⟨B ⟨embed f, hb f⟩, hab f⟩)
      ((∃ u v, Sections T KA KB u v ∧ Estimate T u v p) ↔
        ∃ K : Kernel, (∀ Φ, ‖K Φ‖ ≤ p Φ) ∧ Represents K) ∧
      ∀ K : Kernel, Represents K → ∀ u v, Sections T KA KB u v →
        ∀ (g f : Test) (Φ : Plane), (∀ x y, Φ (x,y) = conj (g x) * f y) →
          K Φ = inner ℂ (u g) (v f) := by
  sorry

end
end OMA.S_mo_354645_c2

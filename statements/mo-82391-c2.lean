-- corrects: mo-82391
import Mathlib

/-!
# Laplace 变换的局部 Lᵖ 判据
原题 https://mathoverflow.net/questions/82391 （yhay81）。

对正实轴上的实值 Laplace 变换，给出简单函数逼近的充要判据。
右侧只用 f 的值和有限值可测测试函数，不要求事先知道逆变换。
各指数权下的 L¹ Cauchy 条件保证极限仍有密度，紧集上的一致界控制局部正则性。
取 D = Ioi 0 得开半轴的局部条件，取 D = Ici 0 则也控制原点附近。
p = ∞ 表示局部本质有界，按几乎处处相等理解密度。
-/

namespace OMA.S_mo_82391_c2

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable def ray : Measure ℝ := volume.restrict (Ioi 0)

noncomputable def weighted (x : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(x * t)) * g t

def Represents (D : Set ℝ) (p : ℝ≥0∞) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Measurable g ∧
    (∀ K : Set ℝ, IsCompact K → K ⊆ D → MemLp g p (ray.restrict K)) ∧
    ∀ x : ℝ, 0 < x → Integrable (weighted x g) ray ∧
      f x = ∫ t, weighted x g t ∂ray

def ApproximationTest (D : Set ℝ) (p : ℝ≥0∞) (f : ℝ → ℝ) : Prop :=
  ∃ s : ℕ → SimpleFunc ℝ ℝ,
    (∀ K : Set ℝ, IsCompact K → K ⊆ D → ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ n, eLpNorm (s n) p (ray.restrict K) ≤ C) ∧
    ∀ x : ℝ, 0 < x →
      ∃ h : ∀ n, MemLp (weighted x (s n)) 1 ray,
        CauchySeq (fun n => (h n).toLp (weighted x (s n))) ∧
        Tendsto (fun n => ∫ t, weighted x (s n) t ∂ray) atTop (𝓝 (f x))

theorem main :
    ∀ (D : Set ℝ), Ioi 0 ⊆ D → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : ℝ → ℝ,
      Represents D p f ↔ ApproximationTest D p f := by sorry

end OMA.S_mo_82391_c2

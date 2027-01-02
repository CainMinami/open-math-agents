-- corrects: mo-450773
import Mathlib

/-!
# 有限维实代数的同位分类
https://mathoverflow.net/questions/450773

第一问以坐标空间表示题中列出的四个维数。Law 允许任意实双线性乘法，
不预设结合律或单位元。有限维时，无零因子等价于每个非零元的左右乘法
都是双射。Hurwitz 除代数有双侧单位元和正定的可乘二次型，这里将二次型
写成双线性型的对角值。

第二问在每个有限维实向量空间上讨论所有代数。分类参数是左乘算子空间
在 A ↦ q ∘ A ∘ p⁻¹ 下的轨道。定理给出同位的充要条件、能实现的所有
子空间和其中对应除代数的条件。此分类没有为每条轨道选取唯一标准形。
-/

namespace OMA.S_mo_450773_c2

open Module LinearMap

abbrev Plane := ℝ × ℝ
abbrev Four := Plane × Plane
abbrev Eight := Four × Four
abbrev Law (V : Type) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] V

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def Division (m : Law V) : Prop :=
  Nontrivial V ∧ ∀ x y, m x y = 0 → x = 0 ∨ y = 0

def Isotopic (m n : Law V) : Prop :=
  ∃ a b c : V ≃ₗ[ℝ] V, ∀ x y, m x y = a (n (b x) (c y))

def Hurwitz (m : Law V) : Prop :=
  (∃ e, ∀ x, m e x = x ∧ m x e = x) ∧
  ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ x, x ≠ 0 → 0 < B x x) ∧
    ∀ x y, B (m x y) (m x y) = B x x * B y y

def FromHurwitz (m : Law V) : Prop :=
  ∃ n : Law V, Hurwitz n ∧ Isotopic m n

def EquivalentSpaces (S T : Submodule ℝ (Module.End ℝ V)) : Prop :=
  ∃ p q : V ≃ₗ[ℝ] V, S.map (p.arrowCongr q).toLinearMap = T

theorem main :
    (∀ m : Law ℝ, Division m → FromHurwitz m) ∧
    (∀ m : Law Plane, Division m → FromHurwitz m) ∧
    (∃ m : Law Four, Division m ∧ ¬ FromHurwitz m) ∧
    (∃ m : Law Eight, Division m ∧ ¬ FromHurwitz m) ∧
    ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      (∀ m n : Law W, Isotopic m n ↔ EquivalentSpaces (range m) (range n)) ∧
      (∀ S : Submodule ℝ (Module.End ℝ W),
        (∃ m : Law W, range m = S) ↔ finrank ℝ S ≤ finrank ℝ W) ∧
      (∀ m : Law W, Division m ↔
        Nontrivial W ∧ finrank ℝ (range m) = finrank ℝ W ∧
          ∀ A ∈ range m, A ≠ 0 → Function.Bijective A) := by sorry

end OMA.S_mo_450773_c2

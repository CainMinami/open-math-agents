-- corrects: mo-412889
import Mathlib

/-!
原题 https://mathoverflow.net/questions/412889 的编辑版询问，在 Navier–Stokes
方程中加上 u(t,2x) = (u·∇)u(t,x) 是否矛盾，或能得到什么结论。
这里取三维无外力、密度为一、常正黏度的光滑不可压方程。
时间和空间均遍历全体实坐标，原帖没有指定初值或无穷远条件。
给出相容性、附加条件的独立性以及所有满足附加条件的解的压力调和性。
-/

open scoped ContDiff
namespace OMA.S_mo_412889_c2

abbrev I := Fin 3
abbrev E := ℝ × (I → ℝ)
abbrev Field := E → ℝ
abbrev Velocity := I → Field

noncomputable section

def e (i : I) : E := (0, Pi.single i 1)

def D (v : E) (f : Field) : Field := fun z => fderiv ℝ f z v

def lap (f : Field) : Field := fun z => ∑ j, D (e j) (D (e j) f) z

def adv (u : Velocity) (i : I) : Field := fun z => ∑ j, u j z * D (e j) (u i) z

def NS (ν : ℝ) (u : Velocity) (p : Field) : Prop :=
  (∀ i, ContDiff ℝ ∞ (u i)) ∧ ContDiff ℝ ∞ p ∧
  (∀ z, ∑ i, D (e i) (u i) z = 0) ∧
  ∀ i z, D (1, 0) (u i) z + adv u i z = ν * lap (u i) z - D (e i) p z

def doubling (z : E) : E := (z.1, (2 : ℝ) • z.2)

def extra (u : Velocity) : Prop := ∀ i z, u i (doubling z) = adv u i z

theorem main :
    ∀ ν : ℝ, 0 < ν →
      (∃ u p, NS ν u p ∧ extra u) ∧
      (∃ u p, NS ν u p ∧ ¬ extra u) ∧
      (∀ u p, NS ν u p → extra u → ∀ z, lap p z = 0) := by
  sorry

end
end OMA.S_mo_412889_c2

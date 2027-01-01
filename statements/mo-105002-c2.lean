-- corrects: mo-105002
import Mathlib

/-!
四元数平面曲线的零集判据。采用多项式函数环，即把恒等相等的表达式视为同一多项式。
常数可出现在乘积的任意位置。判据只用环运算和常数子环，选取商环由常数覆盖的真二侧理想。
https://mathoverflow.net/questions/105002
-/
namespace OMA.S_mo_105002_c2

abbrev H := Quaternion ℝ
abbrev F := H × H → H
def C (a : H) : F := fun _ => a

inductive QPlanePoly : F → Prop
  | const (a : H) : QPlanePoly (C a)
  | x : QPlanePoly Prod.fst
  | y : QPlanePoly Prod.snd
  | add {p q : F} : QPlanePoly p → QPlanePoly q → QPlanePoly (p + q)
  | mul {p q : F} : QPlanePoly p → QPlanePoly q → QPlanePoly (p * q)

/-- 多项式函数环中的真二侧理想，且每个剩余类都有常数代表。 -/
structure Admissible (I : Set F) : Prop where
  inside : ∀ p ∈ I, QPlanePoly p
  zero : (0 : F) ∈ I
  sub : ∀ {p q : F}, p ∈ I → q ∈ I → p - q ∈ I
  left : ∀ {p q : F}, QPlanePoly p → q ∈ I → p * q ∈ I
  right : ∀ {p q : F}, p ∈ I → QPlanePoly q → p * q ∈ I
  proper : (1 : F) ∉ I
  repr : ∀ p, QPlanePoly p → ∃ a, p - C a ∈ I

theorem main : ∀ p q : F, QPlanePoly p → QPlanePoly q →
    ({z | p z = 0} = {z | q z = 0} ↔
      ∀ I : Set F, Admissible I → (p ∈ I ↔ q ∈ I)) := by sorry

end OMA.S_mo_105002_c2

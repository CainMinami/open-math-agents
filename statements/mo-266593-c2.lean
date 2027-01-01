-- corrects: mo-266593
import Mathlib

/-!
取 E 为特征二的椭圆曲线 y² + y = x³。以 E 的函数域 K 为底域，
再以 E/K 为参数曲线，考察常椭圆曲线族。用横坐标互异的无穷多个
K 有理好约化点见证余有限单射性失败。每次碰撞都由整截面给出，
故在这些截面上特化就是将参数曲线坐标环按该有理点求值。
-/
namespace OMA.S_mo_266593_c2
open WeierstrassCurve Polynomial
noncomputable section

def E (L : Type) [Field L] : Affine L := ⟨0, 0, 1, 0, 0⟩
abbrev K := (E (ZMod 2)).FunctionField
abbrev R := (E K).CoordinateRing
abbrev F := (E K).FunctionField

def U (L : Type) [Field L] : (E L).CoordinateRing :=
  Affine.CoordinateRing.mk (E L) (C X)
def V (L : Type) [Field L] : (E L).CoordinateRing :=
  Affine.CoordinateRing.mk (E L) X
def constCoord {L : Type} [Field L] (a : L) : (E L).CoordinateRing :=
  Affine.CoordinateRing.mk (E L) (C (C a))

def collision {L : Type} [Field L] (sp : (E L).CoordinateRing →+* L) : Prop :=
  let g := algebraMap (E L).CoordinateRing (E L).FunctionField
  ∃ x y x' y' : (E L).CoordinateRing,
    ∃ (h : (E (E L).FunctionField).Nonsingular (g x) (g y))
      (h' : (E (E L).FunctionField).Nonsingular (g x') (g y'))
      (k : (E L).Nonsingular (sp x) (sp y))
      (k' : (E L).Nonsingular (sp x') (sp y')),
      Affine.Point.some _ _ h ≠ Affine.Point.some _ _ h' ∧
      Affine.Point.some _ _ k = Affine.Point.some _ _ k'

theorem main : (E F).Δ ≠ 0 ∧ (E K).Δ ≠ 0 ∧
    {a : K | ∃ b : K, (E K).Nonsingular a b ∧
      ∃ sp : R →+* K, (∀ c : K, sp (constCoord c) = c) ∧
        sp (U K) = a ∧ sp (V K) = b ∧ collision sp}.Infinite := by sorry
end
end OMA.S_mo_266593_c2

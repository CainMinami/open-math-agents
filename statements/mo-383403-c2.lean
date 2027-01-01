-- corrects: mo-383403
import Mathlib

/-!
依照 Will Sawin 在 https://mathoverflow.net/questions/383403 的解释，
固定椭圆曲线的整系数射影 Weierstrass 模型。其闭点按所在的素数纤维分组。
仿射图的闭点是坐标环的极大理想，唯一的无穷远点用 none 表示。
坏约化纤维也使用整个三次曲线，包括奇点。局部因子采用闭点 Euler 乘积定义。
-/

namespace OMA.S_mo_383403_c2

open scoped Ideal.Quotient
noncomputable section

abbrev FiberRing (W : WeierstrassCurve ℤ) (p : Nat.Primes) :=
  (W.map (Int.castRingHom (ZMod p.val))).toAffine.CoordinateRing

abbrev FiberPoint (W : WeierstrassCurve ℤ) (p : Nat.Primes) :=
  Option (MaximalSpectrum (FiberRing W p))

abbrev ClosedPoint (W : WeierstrassCurve ℤ) := Σ p : Nat.Primes, FiberPoint W p

def residueSize (W : WeierstrassCurve ℤ) : ClosedPoint W → ℕ
  | ⟨p, none⟩ => p.val
  | ⟨p, some x⟩ => Nat.card (FiberRing W p ⧸ x.asIdeal)

abbrev EffectiveCycle (W : WeierstrassCurve ℤ) := ClosedPoint W →₀ ℕ

def cycleNorm (W : WeierstrassCurve ℤ) (D : EffectiveCycle W) : ℕ :=
  D.prod fun x m => residueSize W x ^ m

def localZeta (W : WeierstrassCurve ℤ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  ∏' x : FiberPoint W p, (1 - (residueSize W ⟨p, x⟩ : ℂ) ^ (-s))⁻¹

theorem main : ∀ (W : WeierstrassCurve ℤ) [ (W.map (Int.castRingHom ℚ)).IsElliptic ]
    (s : ℂ), Summable (fun D : EffectiveCycle W => ‖(cycleNorm W D : ℂ) ^ (-s)‖) →
    HasProd (localZeta W s) (∑' D : EffectiveCycle W, (cycleNorm W D : ℂ) ^ (-s)) := by sorry

end
end OMA.S_mo_383403_c2

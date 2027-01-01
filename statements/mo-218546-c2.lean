-- corrects: mo-218546
import Mathlib

/-!
原题 https://mathoverflow.net/questions/218546 按 II 型对称、III 型反对称的约定编号。

I 型采用 m × (m+k) 矩阵 [A B] 的分块坐标，J 为单位矩阵。
III 型采用反对称矩阵 [A B; -Bᵀ 0] 的分块坐标，A 为 2r 阶，
B 的列数分别取 0 和 1，覆盖偶数阶与奇数阶。J 为标准辛矩阵 omega r。

令 X = A J，D = (1-X)⁻¹。Cayley 变换为 W = i(2D-1)，Y = D B。
上半空间中 D = (1-iW)/2，故 height W = D + Dᴴ - 1 = (W-Wᴴ)/(2i)。
III 型要求 Wᵀ J = J W，奇数阶的锥不等式含 Y Yᴴ 与 (Yᵀ J)ᴴ(Yᵀ J) 两项。
两个方向的全纯性均以环境矩阵空间上的延拓在域内每点复可微来表述。
-/

namespace OMA.S_mo_218546_c2

open Matrix
open scoped ComplexOrder Matrix.Norms.Operator
noncomputable section

abbrev Sq (n : Type) := Matrix n n ℂ
abbrev Coord (n k : Type) := Sq n × Matrix n k ℂ

variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]

def den (W : Sq n) : Sq n := (2 : ℂ)⁻¹ • (1 - Complex.I • W)

def height (W : Sq n) : Sq n := den W + (den W)ᴴ - 1

def cayley (J : Sq n) (p : Coord n k) : Coord n k :=
  let D := (1 - p.1 * J)⁻¹
  (Complex.I • (D + D - 1), D * p.2)

def uncayley (J : Sq n) (p : Coord n k) : Coord n k :=
  let E := (den p.1)⁻¹
  ((1 - E) * Jᴴ, E * p.2)

def realizes (J : Sq n) (ball upper : Coord n k → Prop) : Prop :=
  (∀ p, ball p → upper (cayley J p) ∧ uncayley J (cayley J p) = p ∧
    DifferentiableAt ℂ (cayley J) p) ∧
  (∀ q, upper q → ball (uncayley J q) ∧ cayley J (uncayley J q) = q ∧
    DifferentiableAt ℂ (uncayley J) q)

def ballI (p : Coord n k) : Prop :=
  (1 - (p.1 * p.1ᴴ + p.2 * p.2ᴴ)).PosDef

def upperI (p : Coord n k) : Prop :=
  (height p.1 - p.2 * p.2ᴴ).PosDef

def omega (r : ℕ) : Sq (Fin r ⊕ Fin r) :=
  fromBlocks 0 1 (-1) 0

def ballIII [DecidableEq k] (p : Coord n k) : Prop :=
  let Z := fromBlocks p.1 p.2 (-p.2ᵀ) (0 : Sq k)
  p.1ᵀ = -p.1 ∧ (1 - Z * Zᴴ).PosDef

def upperIII (J : Sq n) (p : Coord n k) : Prop :=
  let V := p.2ᵀ * J
  p.1ᵀ * J = J * p.1 ∧ (height p.1 - p.2 * p.2ᴴ - Vᴴ * V).PosDef

theorem main :
    (∀ m k : ℕ, realizes (1 : Sq (Fin m)) (ballI (k := Fin k)) upperI) ∧
    (∀ r : ℕ, realizes (omega r) (ballIII (k := Fin 0)) (upperIII (omega r)) ∧
      realizes (omega r) (ballIII (k := Fin 1)) (upperIII (omega r))) := by
  sorry

end
end OMA.S_mo_218546_c2

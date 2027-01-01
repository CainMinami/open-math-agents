-- corrects: mo-188619
import Mathlib

namespace OMA.S_mo_188619_c2

/-! 用有理坐标表示 ℚ(i)，用 Bool 的异或表示二阶 Galois 群的乘法。
归一化余循环由共轭处的值决定。余边界方程清去分母后，
其所有解（含零）构成扭曲共轭的不动空间。 -/
abbrev K := ℚ × ℚ

def mulK (z w : K) : K :=
  (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)

def act (g : Bool) (z : K) : K := if g then (z.1, -z.2) else z

def cocycle (c : Bool → K) : Prop :=
  c false = (1,0) ∧ (∀ g, c g ≠ (0,0)) ∧
  ∀ g h, c (xor g h) = mulK (c g) (act g (c h))

def fixedBy (c : Bool → K) (z : K) : Prop :=
  ∀ g, mulK (c g) (act g z) = z

/-- 从 (-1,0) 指向 p 的弦方向，在中心取竖直切向量。 -/
def chord (p : K) : K := if p.1 = -1 then (0,1) else (1+p.1,p.2)

def circle (p : K) : Prop := p.1^2 + p.2^2 = 1

/-- H¹ 消失，且余边界的每条纤维恰为对应弦直线去掉原点。
最后一项给出每个有理射影方向唯一对应的余循环。 -/
theorem main :
    (∀ p : K, circle p ↔ ∃! c : Bool → K, cocycle c ∧ c true = p) ∧
    (∀ c, cocycle c →
      (∃ z : K, z ≠ (0,0) ∧ fixedBy c z) ∧
      (∀ z : K, fixedBy c z ↔ ∃ r : ℚ, z = r • chord (c true))) ∧
    (∀ z : K, z ≠ (0,0) → ∃! c, cocycle c ∧ fixedBy c z) := by
  sorry

end OMA.S_mo_188619_c2

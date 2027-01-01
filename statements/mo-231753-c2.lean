-- corrects: mo-231753
import Mathlib

/-!
MathOverflow 231753 的环面版本。考虑孤立的循环 SL₃ 商。
商格 N = ℤ³ + ℤ(a,b,c)/r 中的向量统一乘 r 记录，上层格为通常的 ℤ³。
用正定向的极大锥列出扇，所有面隐含在内。不同锥由过原点的平面分隔，
平面恰好包含双方共有的射线。对所有非负整数向量的覆盖等价于覆盖整个
正八分体，因为有理点可清分母，且有限个闭锥之并是闭集。
-/

namespace OMA.S_mo_231753_c2

abbrev V := ℤ × ℤ × ℤ
abbrev Cone := V × V × V

def det (u v w : V) : ℤ :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) +
  u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

def orthant (x : V) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2

def junior (r a b c : ℤ) (x : V) : Prop :=
  orthant x ∧ x.1 + x.2.1 + x.2.2 = r ∧
  ∃ j : ℤ, r ∣ x.1 - j*a ∧ r ∣ x.2.1 - j*b ∧ r ∣ x.2.2 - j*c

def rays (σ : Cone) : List V := [σ.1, σ.2.1, σ.2.2]

def dot (n x : V) : ℤ := n.1*x.1 + n.2.1*x.2.1 + n.2.2*x.2.2

def separated (σ τ : Cone) : Prop :=
  ∃ n : V, (∀ x ∈ rays σ, if x ∈ rays τ then dot n x = 0 else 0 < dot n x) ∧
           (∀ x ∈ rays τ, if x ∈ rays σ then dot n x = 0 else dot n x < 0)

def containsPoint (σ : Cone) (x : V) : Prop :=
  0 ≤ det x σ.2.1 σ.2.2 ∧ 0 ≤ det σ.1 x σ.2.2 ∧ 0 ≤ det σ.1 σ.2.1 x

/-- 商格乘 r 后余体积为 r²。高度一给出 crepant 条件，行列式给出光滑性。 -/
def resolution (r a b c : ℤ) (F : List Cone) : Prop :=
  (∀ σ ∈ F, (∀ x ∈ rays σ, junior r a b c x) ∧ det σ.1 σ.2.1 σ.2.2 = r*r) ∧
  F.Pairwise separated ∧
  ∀ x : V, orthant x → ∃ σ ∈ F, containsPoint σ x

/-- 同一射线在上层格中的本原生成元。 -/
def primitive (x : V) : V :=
  let d : ℤ := Int.gcd x.1 (Int.gcd x.2.1 x.2.2)
  (x.1 / d, x.2.1 / d, x.2.2 / d)

def smoothAbove (σ : Cone) : Prop :=
  det (primitive σ.1) (primitive σ.2.1) (primitive σ.2.2) = 1

/-- 有限环面商保持扇，只改变格。若奇异商有 crepant 环面解消，是否存在
任意一个光滑的上层环面修改，使其商为光滑 crepant 解消？允许所有细分，
包括经多次等变吹起及收缩得到的扇。 -/
theorem main :
    ∀ r a b c : ℤ, 1 < r → a + b + c = r →
      IsCoprime r a → IsCoprime r b → IsCoprime r c →
      (∃ F, resolution r a b c F) →
      ∃ F, resolution r a b c F ∧ ∀ σ ∈ F, smoothAbove σ := by
  sorry

end OMA.S_mo_231753_c2

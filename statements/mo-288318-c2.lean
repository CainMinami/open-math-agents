-- corrects: mo-288318
import Mathlib

/-!
# King 的判据在非仿射情形的反例

https://mathoverflow.net/questions/288318

取 X = ℙ¹(ℂ)，G = 𝔾ₘ，作用为 [a:b] ↦ [a:tb]。L = O(-1) 带自然线性化。
在 U₀ 和 U₁ 中分别用 (1,z) 和 (w,1) 作标架，w = 1/z。
前一标架为后一标架的 z 倍，故 L^r 的截面系数满足 q(1/z) = z^r p(z)。
两张仿射直线上的正则函数都是多项式。作用在两标架上的乘子分别为 1 和 t。

提升取在 Lᵛ = O(1)。纤维坐标是线性泛函对标架的取值。
用 some z 表示 [1:z]，none 表示 [0:1]，总空间中的点按优先使用 U₀ 的方式编码。
两个图各自给出仿射平面，闭集由两图上的多项式方程组刻画。
分别处理通常的正次数定义及原帖允许零次的定义。
-/

noncomputable section
namespace OMA.S_mo_288318_c2

open Polynomial

def InvariantSection (r : ℕ) (p q : ℂ[X]) : Prop :=
  (∀ z : ℂ, z ≠ 0 → q.eval z⁻¹ = z ^ r * p.eval z) ∧
  (∀ (t : ℂˣ) (z : ℂ), p.eval (t.val * z) = p.eval z) ∧
  (∀ (t : ℂˣ) (w : ℂ), q.eval (w / t.val) = t.val ^ r * q.eval w)

abbrev Base := Option ℂ
abbrev DualTotal := Base × ℂ

def Semistable (minDegree : ℕ) (x : Base) : Prop :=
  ∃ (r : ℕ) (p q : ℂ[X]), minDegree ≤ r ∧ InvariantSection r p q ∧
    (match x with
     | some z => p.eval z
     | none => q.eval 0) ≠ 0

def chart₀ (z u : ℂ) : DualTotal := (some z, u)

def chart₁ (w v : ℂ) : DualTotal :=
  if w = 0 then (none, v) else (some w⁻¹, w⁻¹ * v)

def dualAction (t : ℂˣ) (y : DualTotal) : DualTotal :=
  match y.1 with
  | some z => (some (t.val * z), y.2)
  | none => (none, y.2 / t.val)

/-- 外层变量是纤维坐标，系数为底空间坐标的多项式。 -/
def ClosedInChart (chart : ℂ → ℂ → DualTotal) (S : Set DualTotal) : Prop :=
  ∃ E : Set (Polynomial (Polynomial ℂ)), ∀ z u : ℂ,
    chart z u ∈ S ↔ ∀ F ∈ E, (F.map (evalRingHom z)).eval u = 0

def zariskiClosure (A : Set DualTotal) : Set DualTotal :=
  {y | ∀ S : Set DualTotal, ClosedInChart chart₀ S → ClosedInChart chart₁ S →
    A ⊆ S → y ∈ S}

def zeroSection : Set DualTotal := {y | y.2 = 0}

def AvoidsZero (x : Base) : Prop :=
  ∀ u : ℂ, u ≠ 0 →
    Disjoint (zariskiClosure (Set.range fun t : ℂˣ => dualAction t (x, u))) zeroSection

theorem main :
    (∀ (t : ℂˣ) (w v : ℂ), dualAction t (chart₁ w v) = chart₁ (w / t.val) (v / t.val)) ∧
    (¬ Semistable 1 (some 0) ∧ AvoidsZero (some 0)) ∧
    (Semistable 0 none ∧ ¬ AvoidsZero none) := by sorry

end OMA.S_mo_288318_c2

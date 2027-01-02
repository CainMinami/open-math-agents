-- corrects: mo-234100
import Mathlib

/-!
# 有限域上射影簇的最小正坐标界

原题 https://mathoverflow.net/questions/234100

采用齐次坐标，允许任意非零公因子缩放。固定坐标数与齐次定义方程的次数上界，
从而维数和次数均有界。原题由 Lang–Weil 得到的有理点存在性在此显式列出，
这样坐标界对每个已有有理点的素数都适用。

一般情形的最优统一界为 p。若簇有各坐标均非零的点，还可用缩放给出较小的统一上界。
即使在后一类中，也没有次线性界。对每个固定 k ≥ 1，我们给出一族次数为一的
射影直线，证明最优界恰为 p - ⌊p/(k+1)⌋，其与 p 的比值可任意接近一。
-/

namespace OMA.S_mo_234100_c2

open MvPolynomial

variable {ι : Type} {p : ℕ} [Fact p.Prime]

def OnCone (E : Set (MvPolynomial ι (ZMod p))) (x : ι → ZMod p) : Prop :=
  ∀ f ∈ E, eval x f = 0

/-- 在代数闭包上用仿射锥消失理想的素性刻画绝对不可约性。 -/
def GeomIrred (E : Set (MvPolynomial ι (ZMod p))) : Prop :=
  let K := AlgebraicClosure (ZMod p)
  let vanishes := fun g : MvPolynomial ι K =>
    ∀ x : ι → K, (∀ f ∈ E, eval₂ (algebraMap (ZMod p) K) x f = 0) → eval x g = 0
  ∀ g h, vanishes (g * h) → vanishes g ∨ vanishes h

/-- 有有理点的绝对不可约射影簇。非零向量排除了锥顶。 -/
def PointedVariety (D : ℕ) (E : Set (MvPolynomial ι (ZMod p))) : Prop :=
  (∀ f ∈ E, ∃ d ≤ D, f.IsHomogeneous d) ∧ GeomIrred E ∧
  ∃ x, x ≠ 0 ∧ OnCone E x

def MeetsTorus (E : Set (MvPolynomial ι (ZMod p))) : Prop :=
  ∃ x, (∀ i, x i ≠ 0) ∧ OnCone E x

def Small (E : Set (MvPolynomial ι (ZMod p))) (B : ℕ) : Prop :=
  ∃ a : ι → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ B) ∧
    (fun i => (a i : ZMod p)) ≠ 0 ∧ OnCone E (fun i => (a i : ZMod p))

/-- 自由坐标为 x 和 y，其余坐标为 cᵢ x。 -/
def line (c : ι → ZMod p) : Set (MvPolynomial (Option (Option ι)) (ZMod p)) :=
  Set.range fun i => X (some (some i)) - C (c i) * X none

def signedLine (p k : ℕ) [Fact p.Prime] :
    Set (MvPolynomial (Option (Option (Fin k × Bool))) (ZMod p)) :=
  line fun i => if i.2 then ((i.1.val + 1 : ℕ) : ZMod p) else -((i.1.val + 1 : ℕ) : ZMod p)

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ D : ℕ, 1 ≤ D →
      IsLeast {B : ℕ | ∀ (ι : Type) [Fintype ι] (E : Set (MvPolynomial ι (ZMod p))),
        PointedVariety D E → Small E B} p) ∧
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (D B : ℕ) (E : Set (MvPolynomial ι (ZMod p))),
      PointedVariety D E → MeetsTorus E → Fintype.card ι * (p - 1 - B) < p - 1 →
      Small E B) ∧
    (∀ k : ℕ, 1 ≤ k → k < p →
      PointedVariety 1 (signedLine p k) ∧ MeetsTorus (signedLine p k) ∧
      IsLeast {B : ℕ | Small (signedLine p k) B} (p - p / (k + 1))) := by sorry

end OMA.S_mo_234100_c2

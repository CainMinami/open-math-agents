-- corrects: mo-440501
import Mathlib

/-!
# 箭图表示的两种稳定性
https://mathoverflow.net/questions/440501/two-notions-of-stability

采用 King 命题 3.1 的数值判据（子表示取负号）。在代数闭域上给出几何
GIT 稳定轨迹，在一般域上比较该域的子表示，几何稳定性可在代数闭包上检验。

采用 Bridgeland《Stability conditions on triangulated categories》命题 5.3
的等价定义。固定 Dᵇ(repₖ Q) 的标准有界 t 结构，心为有限维表示，中心荷经
维数向量分解。用弧度记相位（通常相位乘 π）。心中 B/U 的子对象由区间
[U,B] 给出。HN 滤过以有限步从零到全表示，各商半稳定，相位严格递减。
还验证维数格上的支持性质，给出适用于所有心中对象的 ℓ¹ 范数界。

固定非零维数向量后，每个在标量子群上平凡的特征都有对应的中心荷，
反之每个这样的上半平面中心荷都有同稳定轨迹的整数权重。独立选参
可以得到不同轨迹。这里不对任意倾斜心作同一断言。
-/
namespace OMA.S_mo_440501_c2

variable {V : Type} [Fintype V] [Quiver.{0} V] {k : Type} [Field k]
abbrev Rep (k : Type) [Field k] (d : V → ℕ) :=
  ∀ i j : V, (i ⟶ j) → (Fin (d i) → k) →ₗ[k] (Fin (d j) → k)
abbrev Family (k : Type) [Field k] (d : V → ℕ) :=
  ∀ i, Submodule k (Fin (d i) → k)

variable {d : V → ℕ}
def Subrep (A : Rep k d) (U : Family k d) : Prop :=
  ∀ i j (a : i ⟶ j), ∀ x ∈ U i, A i j a x ∈ U j

noncomputable def dimVec (U : Family k d) : V → ℕ := fun i => Module.finrank k (U i)
def weight (θ : V → ℤ) (e : V → ℕ) : ℤ := ∑ i, e i • θ i
noncomputable def charge (z : V → ℂ) (e : V → ℕ) : ℂ := ∑ i, e i • z i
noncomputable def kingCharge (θ : V → ℤ) : V → ℂ := fun i => -(θ i : ℂ) + Complex.I

def Upper (z : V → ℂ) : Prop := ∀ e : V → ℕ, e ≠ 0 → 0 < (charge z e).arg

def GITStable (θ : V → ℤ) (A : Rep k d) : Prop :=
  d ≠ 0 ∧ weight θ d = 0 ∧ ∀ U : Family k d, Subrep A U → ⊥ < U → U < ⊤ →
    weight θ (dimVec U) < 0

def Stable (z : V → ℂ) (A : Rep k d) : Prop :=
  d ≠ 0 ∧ ∀ U : Family k d, Subrep A U → ⊥ < U → U < ⊤ →
    (charge z (dimVec U)).arg < (charge z d).arg

noncomputable def angle (z : V → ℂ) (U B : Family k d) : ℝ :=
  (charge z (dimVec B - dimVec U)).arg

def HNStep (z : V → ℂ) (A : Rep k d) (p q : Family k d × ℝ) : Prop :=
  Subrep A p.1 ∧ Subrep A q.1 ∧ p.1 < q.1 ∧ q.2 = angle z p.1 q.1 ∧ q.2 < p.2 ∧
    ∀ W : Family k d, Subrep A W → p.1 < W → W ≤ q.1 → angle z p.1 W ≤ q.2

def SupportBound (z : V → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ e : V → ℕ, ((∑ i, e i : ℕ) : ℝ) ≤ C * ‖charge z e‖

def HeartCondition (k : Type) [Field k] (z : V → ℂ) : Prop :=
  Upper z ∧ SupportBound z ∧ ∀ (e : V → ℕ) (A : Rep k e), ∃ r : ℝ,
    Relation.ReflTransGen (HNStep z A) (⊥, Real.pi + 1) (⊤, r)

def LociAgree (k : Type) [Field k] (e : V → ℕ) (θ : V → ℤ) (z : V → ℂ) : Prop :=
  ∀ A : Rep k e, GITStable θ A ↔ Stable z A

theorem main :
    (∀ (V : Type) [Fintype V] [Quiver.{0} V] [∀ i j : V, Finite (i ⟶ j)]
        (k : Type) [Field k] (d : V → ℕ), d ≠ 0 →
      (∀ θ : V → ℤ, weight θ d = 0 →
        HeartCondition k (kingCharge θ) ∧ LociAgree k d θ (kingCharge θ)) ∧
      (∀ z : V → ℂ, Upper z →
        HeartCondition k z ∧ ∃ θ : V → ℤ, weight θ d = 0 ∧ LociAgree k d θ z)) ∧
    (∃ (V : Type) (_ : Fintype V) (_ : Quiver.{0} V) (_ : ∀ i j : V, Finite (i ⟶ j))
       (d : V → ℕ) (θ : V → ℤ) (z : V → ℂ) (A : Rep ℂ d),
       GITStable θ A ∧ HeartCondition ℂ z ∧ ¬ Stable z A) := by sorry

end OMA.S_mo_440501_c2

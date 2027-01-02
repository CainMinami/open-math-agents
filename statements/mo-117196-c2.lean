-- corrects: mo-117196
import Mathlib

/-!
采用全纯自守因子描述复环面上的线丛。对周期 m，平凡线丛上的作用为
(p,t) ↦ (p+m,P m p * t)。改变标架对应乘以处处非零的整函数。
对偶环面为反线性泛函空间模去虚部在格上取整数的泛函，点 w 对应的
平坦线丛具有酉特征标 exp(2πi Im w)。

按 Appell–Humbert 表示，H 为第一变量复线性的 Hermitian 形式，
标准因子 Q 的线性指数为 π H(p,m)，常数项的模为 exp(π H(m,m)/2)。
在格上用交替形式 Im H 表示第一陈类，恒等元的混合配对取对偶周期在前。
IdentityClass 用该配对的实双线性延拓指定陈类，并允许任意全纯标架变换 D。
-/

namespace OMA.S_mo_117196_c2
open CategoryTheory AlgebraicTopology ComplexConjugate
noncomputable section

abbrev V (g : ℕ) := Fin g → ℂ
abbrev E (g : ℕ) := V g × V g
abbrev Marking (g : ℕ) := Module.Basis (Fin (2 * g)) ℝ (V g)
variable {g : ℕ}

def lattice (b : Marking g) := AddSubgroup.closure (Set.range b)

def ev (w z : V g) : ℂ := ∑ i, w i * conj (z i)

def periods (b : Marking g) : AddSubgroup (V g) where
  carrier := {w | ∀ l ∈ lattice b, ∃ k : ℤ, (ev w l).im = k}
  zero_mem' := by intro l _; exact ⟨0, by simp [ev]⟩
  add_mem' := by
    intro u v hu hv l hl
    obtain ⟨a, ha⟩ := hu l hl
    obtain ⟨c, hc⟩ := hv l hl
    refine ⟨a + c, ?_⟩
    rw [show ev (u + v) l = ev u l + ev v l by simp [ev, add_mul, Finset.sum_add_distrib]]
    simp [ha, hc]
  neg_mem' := by
    intro u hu l hl
    obtain ⟨a, ha⟩ := hu l hl
    exact ⟨-a, by rw [show ev (-u) l = -ev u l by simp [ev, Finset.sum_neg_distrib]]
                  simp [ha]⟩

abbrev Dual (b : Marking g) := V g ⧸ periods b
def point (b : Marking g) : V g →+ Dual b := QuotientAddGroup.mk' (periods b)
def character (w l : V g) : ℂ :=
  Complex.exp (2 * Real.pi * (ev w l).im * Complex.I)

def Period (b : Marking g) (m : E g) := m.1 ∈ lattice b ∧ m.2 ∈ periods b
abbrev Factor (g : ℕ) := E g → E g → ℂ
def Frame {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : X → ℂ) :=
  Differentiable ℂ f ∧ ∀ x, f x ≠ 0

def LineBundle (b : Marking g) (P : Factor g) : Prop :=
  (∀ m, Period b m → Frame (P m)) ∧
  ∀ m n, Period b m → Period b n → ∀ p, P (m + n) p = P m (p + n) * P n p

def IdentityClass (b : Marking g) (P : Factor g) : Prop :=
  ∃ (Q : Factor g) (D : E g → ℂ) (H : E g → E g → ℂ),
    LineBundle b Q ∧ Frame D ∧
    (∀ m, Period b m → ∀ p, D (p + m) * P m p = Q m p * D p) ∧
    (∀ p q r, H (p + q) r = H p r + H q r) ∧
    (∀ (c : ℂ) p q, H (c • p) q = c * H p q) ∧
    (∀ p q, H p q = conj (H q p)) ∧
    (∀ p q, (H p q).im = (ev p.2 q.1).im - (ev q.2 p.1).im) ∧
    (∀ m, Period b m → ‖Q m 0‖ = Real.exp (Real.pi * (H m m).re / 2)) ∧
    (∀ m, Period b m → ∀ p, Q m p = Q m 0 * Complex.exp (Real.pi * H p m))

/-- 在万有覆叠上用全纯标架变换表示 w 处的切片与 v 所代表的平坦线丛之间的同构。 -/
def Slice (b : Marking g) (P : Factor g) (w v : V g) : Prop :=
  ∃ f : V g → ℂ, Frame f ∧ ∀ l ∈ lattice b, ∀ z,
    f (z + l) * P (l, 0) (z, w) = character v l * f z

def integralChains := (singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)

theorem main : ∀ (g : ℕ) (b : Marking g),
    (∃ P : Factor g, LineBundle b P ∧ IdentityClass b P ∧
      (∀ u ∈ periods b, ∀ w, P (0, u) (0, w) = 1) ∧ ∀ w, Slice b P w w) ∧
    (∀ P : Factor g, LineBundle b P → IdentityClass b P →
      ∃ Φ : TopCat.of (Dual b) ⟶ TopCat.of (Dual b),
        (∀ w v, point b v = Φ (point b w) ↔ Slice b P w v) ∧
        HomologicalComplex.homologyMap (integralChains.map Φ) 1 = 𝟙 _) := by sorry

end
end OMA.S_mo_117196_c2

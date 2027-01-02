-- corrects: mo-489023
import Mathlib

/-!
# 从不变主除子计算特征
https://mathoverflow.net/questions/489023

在紧连通 Riemann 曲面上写 D = Z - P，分别取正部和负部。
给定 L(P) 的任意基和一点 a 不在 D 的支集上，对每个 g 解线性方程
  ev(g⁻¹a) = c ev(a) + ℓ ∘ jet_Z.
只需在基向量上列方程。未知数是 c 和线性泛函 ℓ 的各个系数。
定理证明空间有限维、方程可解且 c 唯一，并把 c 识别为 δ(D)(g)。
这把计算归结到曲线上的 Riemann–Roch 空间与有限线性代数，
不要求输入 D 的主函数或群作用有固定点。
-/

namespace OMA.S_mo_489023_c2

open scoped Manifold
noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- 在 x 处用局部坐标表示函数。 -/
def localRep (f : X → ℂ) (x : X) : ℂ → ℂ := f ∘ (chartAt ℂ x).symm

/-- 主函数用 Mathlib 的标准形表示，在极点处赋值为零。 -/
def HasDivisor (D : X →₀ ℤ) (f : X → ℂ) : Prop :=
  ∀ x, MeromorphicNFAt (localRep f x) (chartAt ℂ x x) ∧
    meromorphicOrderAt (localRep f x) (chartAt ℂ x x) = (D x : WithTop ℤ)

/-- L(P) 的元素在允许极点处统一赋值为零，使加法和数乘可逐点计算。 -/
def PoleBound (D : X →₀ ℤ) (h : X → ℂ) : Prop :=
  ∀ x, MeromorphicAt (localRep h x) (chartAt ℂ x x) ∧
    (↑(min (D x) 0) : WithTop ℤ) ≤ meromorphicOrderAt (localRep h x) (chartAt ℂ x x) ∧
    (D x < 0 → h x = 0) ∧ (0 ≤ D x → AnalyticAt ℂ (localRep h x) (chartAt ℂ x x))

def poleSpace (D : X →₀ ℤ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {h | PoleBound D h}

abbrev JetIndex (D : X →₀ ℤ) := Σ x : ↥D.support, Fin (D x.val).toNat

def jet (D : X →₀ ℤ) (h : X → ℂ) (i : JetIndex D) : ℂ :=
  iteratedDeriv i.2.val (localRep h i.1.val) (chartAt ℂ i.1.val i.1.val)

/-- 由局部坐标表达的解析性及非零导数刻画双全纯群作用。 -/
def HolomorphicAction (G : Type) [Group G] [MulAction G X] : Prop :=
  ∀ (g : G) (x : X),
    let φ := localRep (fun y => chartAt ℂ (g • x) (g • y)) x
    AnalyticAt ℂ φ (chartAt ℂ x x) ∧ deriv φ (chartAt ℂ x x) ≠ 0

/-- 线性系统，输入只涉及群作用、除子和取样点。 -/
def RowSystem {G : Type} [Group G] [MulAction G X]
    (D : X →₀ ℤ) (a : X) (g : G) (c : ℂ) : Prop :=
  ∃ ℓ : (JetIndex D → ℂ) →ₗ[ℂ] ℂ, ∀ h : poleSpace D,
    h.val (g⁻¹ • a) = c * h.val a + ℓ (jet D h.val)

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) 1 X]
      (G : Type) [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
      [ContinuousConstSMul G X], HolomorphicAction (X := X) G →
    ∀ D : X →₀ ℤ, (∀ (g : G) (x : X), D (g • x) = D x) →
      (∃ f, HasDivisor D f) →
      FiniteDimensional ℂ (poleSpace D) ∧ (∃ a, D a = 0) ∧
      ∃ δ : G →* ℂˣ,
        (∀ a, D a = 0 → ∀ (g : G) (c : ℂ), RowSystem D a g c ↔ c = (δ g : ℂ)) ∧
        ∀ f, HasDivisor D f →
          (∀ (g : G) (x : X), f (g⁻¹ • x) = (δ g : ℂ) * f x) ∧
          ((∀ (g : G) (x : X), f (g • x) = f x) ↔ δ = 1) := by
  sorry

end
end OMA.S_mo_489023_c2

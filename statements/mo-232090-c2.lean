-- corrects: mo-232090
import Mathlib

/-!
https://mathoverflow.net/questions/232090
在共轭作用群胚上计算 c(V)。指数正合列的连接映射将线丛的转移函数
送到其第一 Chern 类。下文直接用非齐次 bar 上链描述此映射。
原帖中 S(V) ⋊ G 的 Hochschild 上同调计算涉及的体积形式取对偶作用，
故在每个中心化子上得到移动空间行列式线的负第一 Chern 类。
-/
namespace OMA.S_mo_232090_c2
open Complex
noncomputable section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

def conj (h g : G) := h * g * h⁻¹

def moving (ρ : G →* V ≃ₗ[ℂ] V) (g : G) : Submodule ℂ V :=
  ⨆ a : {a : ℂ // a ≠ 1}, Module.End.eigenspace (ρ g).toLinearMap a.val

variable [FiniteDimensional ℂ V] (ρ : G →* V ≃ₗ[ℂ] V)

/-- n 显式给出同一共轭轨道上共用的指标数。 -/
abbrev Volumes := ∀ (g : G) (n : ℕ), Module.finrank ℂ (moving ρ g) = n →
  (moving ρ g [⋀^Fin n]→ₗ[ℂ] ℂ)

def Nonvanishing (ω : Volumes ρ) := ∀ g n e, ω g n e ≠ 0

def Transport (ω : Volumes ρ) (L : G → G → ℂˣ) :=
  ∀ (h g k : G), conj h g = k →
  ∀ (T : moving ρ g ≃ₗ[ℂ] moving ρ k), (∀ x, (T x : V) = ρ h x) →
  ∀ n e f x, ω g n e x = (L h g : ℂ) * ω k n f (T ∘ x)

def period : ℂ := 2 * Real.pi * I

def IntegralClass (L : G → G → ℂˣ) (C : G → G → G → ℤ) :=
  (∀ a b c g, C b c g - C (a*b) c g + C a (b*c) g - C a b (conj c g) = 0) ∧
  ∃ z : G → G → ℂ, (∀ h g, exp (z h g) = L h g) ∧
    ∀ a b g, z b g + z a (conj b g) - z (a*b) g = C a b g * period

def SameClass (C D : G → G → G → ℤ) :=
  ∃ u : G → G → ℤ, ∀ a b g, D a b g - C a b g =
    u b g + u a (conj b g) - u (a*b) g

/-- 在 C_G(g) 上取 det(V_g) 的对数提升，余边界除以 2πi 给出 c₁。 -/
def DetChern (g : G) (D : G → G → ℤ) :=
  ∃ z : G → ℂ,
    (∀ h, Commute h g → ∃ T : moving ρ g ≃ₗ[ℂ] moving ρ g,
      (∀ x, (T x : V) = ρ h x) ∧ exp (z h) = (LinearEquiv.det T : ℂ)) ∧
    ∀ a b, Commute a g → Commute b g → z b + z a - z (a*b) = D a b * period

theorem main : ∀ [Finite G] (ρ : G →* V ≃ₗ[ℂ] V) (ω : Volumes ρ), Nonvanishing ρ ω →
    ∃ (L : G → G → ℂˣ) (C : G → G → G → ℤ),
      Transport ρ ω L ∧
      (∀ a b g, L (a*b) g = L b g * L a (conj b g)) ∧
      IntegralClass L C ∧
      (∀ g, DetChern ρ g (fun a b => -C a b g)) ∧
      (∀ (η : Volumes ρ) (M : G → G → ℂˣ) (D : G → G → G → ℤ),
        Nonvanishing ρ η → Transport ρ η M → IntegralClass M D → SameClass C D) ∧
      (SameClass C 0 ↔ ∃ η : Volumes ρ, Nonvanishing ρ η ∧ Transport ρ η 1) := by sorry
end
end OMA.S_mo_232090_c2

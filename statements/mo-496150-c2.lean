-- corrects: mo-496150
import Mathlib

namespace OMA.S_mo_496150_c2

/-!
给定 Deligne 定理中的一个解 c，确定所有可用的单位因子。
ord 在零点的值不用。深度零的单位群是整个整数环单位群。
Lin 只在 1+x 非零处求值。最后一项是 ε 扭转公式中的乘子。
-/
variable {F : Type} [Field F]

def Deep (v : F → ℤ) (k : ℤ) (x : F) := x = 0 ∨ k ≤ v x

def U (v : F → ℤ) (k : ℤ) (u : Fˣ) :=
  v u = 0 ∧ Deep v k ((u : F) - 1)

def Cond (v : F → ℤ) (χ : Fˣ →* ℂˣ) (a : ℕ) :=
  ∀ k : ℕ, (∀ u, U v k u → χ u = 1) ↔ a ≤ k

def Level (v : F → ℤ) (φ : AddChar F ℂˣ) (n : ℤ) :=
  ∀ k : ℤ, (∀ x, Deep v k x → φ x = 1) ↔ -n ≤ k

def Lin (v : F → ℤ) (χ : Fˣ →* ℂˣ) (φ : AddChar F ℂˣ) (r : ℤ) (c : Fˣ) :=
  ∀ x : F, Deep v r x → ∀ y : Fˣ, (y : F) = 1 + x → χ y = φ (c * x)

theorem main :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] (v : F → ℤ),
    (∀ x y : F, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y) →
    (∀ x : F, x ≠ 0 → (0 ≤ v x ↔ ValuativeRel.valuation F x ≤ 1)) →
    ∀ (π : Fˣ), v π = 1 →
    ∀ (χ : Fˣ →* ℂˣ) (φ : AddChar F ℂˣ), Continuous χ → Continuous φ →
    ∀ (a : ℕ) (n : ℤ), Cond v χ a → Level v φ n →
    let m := -((a : ℤ) + n)
    let r := ((a : ℤ) + 1) / 2
    ∀ c : Fˣ, v c = m → Lin v χ φ r c →
      (∃ u : Fˣ, v u = 0 ∧ c = π ^ m * u) ∧
      (∀ d : Fˣ, (v d = m ∧ Lin v χ φ r d) ↔ U v (a / 2 : ℤ) (d / c)) ∧
      (Lin v χ φ r (π ^ m) ↔ U v (a / 2 : ℤ) (π ^ m / c)) ∧
      (∀ (β : Fˣ →* ℂˣ), Continuous β → ∀ b : ℕ, Cond v β b → 2*b ≤ a →
        ∀ d : Fˣ, v d = m → Lin v χ φ r d → (β d)⁻¹ = (β c)⁻¹) := by
  sorry

end OMA.S_mo_496150_c2

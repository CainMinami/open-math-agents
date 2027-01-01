-- corrects: mo-232628
import Mathlib

/-!
MathOverflow 232628 的一组充分条件。B λ x + b λ 表示 λᵀ h(x)，其中 h 为仿射映射。
在开凸乘子域上假设存在光滑的驻点最优解选择，以排除活动约束切换造成的奇点。
X 可取紧集，已假设最小值达到，故无需紧性。对凹对偶函数采用负号后检验自协调性。
-/
namespace OMA.S_mo_232628_c2

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def dual (X : Set E) (f : E → ℝ)
    (B : F →L[ℝ] E →L[ℝ] ℝ) (b : F →L[ℝ] ℝ) (l : F) : ℝ :=
  sInf ((fun x => f x + B l x + b l) '' X)

def SelfConcordant (κ : ℝ) (Ω : Set F) (g : F → ℝ) : Prop :=
  IsOpen Ω ∧ ConvexOn ℝ Ω g ∧ ContDiffOn ℝ 3 g Ω ∧
  ∀ l ∈ Ω, ∀ d : F,
    let p := fun t : ℝ => g (l + t • d)
    0 ≤ deriv (deriv p) 0 ∧
    |deriv (deriv (deriv p)) 0| ≤
      2 * κ * (deriv (deriv p) 0) ^ (3 / 2 : ℝ)

theorem main :
    ∀ (X : Set E) (Ω : Set F) (κ : ℝ) (f : E → ℝ)
    (B : F →L[ℝ] E →L[ℝ] ℝ) (b : F →L[ℝ] ℝ)
    (G : E → E →L[ℝ] ℝ) (H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (x : F → E),
    0 ≤ κ → IsOpen Ω → Convex ℝ Ω →
    (ContDiffOn ℝ 3 f X) →
    (∀ y ∈ X, HasFDerivAt f (G y) y) →
    (∀ y ∈ X, HasFDerivAt G (H y) y) →
    (∀ y ∈ X, HasFDerivAt H (T y) y) →
    (∀ y ∈ X, ∀ u v, H y u v = H y v u) →
    (∀ y ∈ X, ∀ v, 0 ≤ H y v v) →
    (∀ y ∈ X, ∀ v, |T y v v v| ≤ 2 * κ * (H y v v) ^ (3 / 2 : ℝ)) →
    ContDiffOn ℝ 3 x Ω → Set.MapsTo x Ω X →
    (∀ l ∈ Ω, ∀ y ∈ X, f (x l) + B l (x l) ≤ f y + B l y) →
    (∀ l ∈ Ω, G (x l) = -B l) →
    SelfConcordant κ Ω (fun l => -dual X f B b l) := by sorry

end OMA.S_mo_232628_c2

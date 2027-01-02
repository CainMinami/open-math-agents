-- corrects: mo-483610
import Mathlib

/-!
原题 https://mathoverflow.net/questions/483610

固定初值，在全实轴上比较经典解。第一部分给出任意系数下存在连续隐式
n 阶 ODE 的充要条件。允许退化方程，阶数表示可用的最高导数。
候选解的每个局部导数数据若都能由延迟方程的解逼近，则它本身必须是解。
第二部分在实解析类中给出线性常系数情形的系数判据，第三部分应用于原例。
-/

namespace OMA.S_mo_483610_c2

def delay (α β γ : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, x * α (f x) (f (x / 2)) * deriv f x +
    x * β (f x) (f (x / 2)) * deriv f (x / 2) + γ (f x) (f (x / 2)) = 0

noncomputable def jet (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ × (Fin (n + 1) → ℝ) :=
  (x, fun i => iteratedDeriv i.val f x)

def dataSet (n : ℕ) (C : ℝ) (α β γ : ℝ → ℝ → ℝ) : Set (ℝ × (Fin (n + 1) → ℝ)) :=
  {p | ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ f 0 = C ∧ delay α β γ f ∧ ∃ x, jet n f x = p}

def linearDelay (a b c d C : ℝ) : (ℝ → ℝ) → Prop :=
  delay (fun _ _ => a) (fun _ _ => b) (fun u v => c * (u - C) + d * (v - C))

noncomputable def symbol (a b c d : ℝ) (k : ℕ) : ℝ :=
  a * k + c + (2 * b * k + d) * (1 / 2 : ℝ) ^ k

theorem main :
    (∀ (n : ℕ), 2 ≤ n → ∀ (C : ℝ) (α β γ : ℝ → ℝ → ℝ),
      (∃ F : ℝ × (Fin (n + 1) → ℝ) → ℝ, Continuous F ∧
        ∀ f : ℝ → ℝ, ContDiff ℝ n f → f 0 = C →
          (delay α β γ f ↔ ∀ x, F (jet n f x) = 0)) ↔
      (∀ f : ℝ → ℝ, ContDiff ℝ n f → f 0 = C →
        (∀ x, jet n f x ∈ closure (dataSet n C α β γ)) → delay α β γ f)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ a b c d C : ℝ,
      (∀ f : ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ → f 0 = C →
        (linearDelay a b c d C f ↔ iteratedDeriv n f = 0)) ↔
      (∀ k : ℕ, 0 < k → (symbol a b c d k = 0 ↔ k < n))) ∧
    (∀ (C : ℝ) (f : ℝ → ℝ), AnalyticOnNhd ℝ f Set.univ → f 0 = C →
      ((∀ x : ℝ, x * deriv f x + 2 * x * deriv f (x / 2) + C +
        4 * f (x / 2) - 5 * f x = 0) ↔ iteratedDeriv 4 f = 0)) := by
  sorry

end OMA.S_mo_483610_c2

-- corrects: mo-108309
import Mathlib

/-!
Dmitry Karp, https://mathoverflow.net/questions/108309 (CC BY-SA 4.0).
分别刻画两类函数。固定两参数之和，从任一端向中点移动时，
上右 Dini 导数非负即可。用任意小步长表述，允许无穷导数。
-/
namespace OMA.S_mo_108309_c2

def kernel (w : ℕ → ℕ → ℝ) (f : ℝ → ℝ) (m : ℕ) (u v : ℝ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
    w m p.1 * (f (u + p.1) * f (v + p.2))

def sums (w : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ x a b : ℝ, 0 ≤ x → 0 < a → 0 < b →
    0 ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, w m p.1 *
      (f (x + a + p.1) * f (x + b + p.2) - f (x + p.1) * f (x + a + b + p.2))

def inward (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u < v → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ h : ℝ, 0 < h ∧ h < δ ∧ K u v - ε * h < K (u + h) (v - h)

def criterion (w : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → inward (kernel w f m)

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ici 0) →
    (∀ t, 0 ≤ t → 0 ≤ f t) →
    (sums (fun _ _ => 1) f ↔ criterion (fun _ _ => 1) f) ∧
    (sums (fun m k => (m.choose k : ℝ)) f ↔ criterion (fun m k => (m.choose k : ℝ)) f) := by sorry

end OMA.S_mo_108309_c2

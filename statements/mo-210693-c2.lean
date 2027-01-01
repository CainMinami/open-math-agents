-- corrects: mo-210693
import Mathlib

/-!
Rosen 的独立策略集博弈，见 https://mathoverflow.net/questions/210693 。
收益最大化对应负收益的梯度下降。用投影的变分不等式描述同步更新，
允许变步长，要求累计步长无界以排除过早停步。误差采用加权欧氏距离的平方。
-/
namespace OMA.S_mo_210693_c2
open scoped RealInnerProductSpace
variable {n : ℕ}

abbrev Strategy (d : Fin n → ℕ) (i : Fin n) := EuclideanSpace ℝ (Fin (d i))
abbrev Profile (d : Fin n → ℕ) := (i : Fin n) → Strategy d i

def Feasible {d : Fin n → ℕ} (S : (i : Fin n) → Set (Strategy d i)) :=
  {x : Profile d | ∀ i, x i ∈ S i}

def Nash {d : Fin n → ℕ} (S : (i : Fin n) → Set (Strategy d i))
    (u : Fin n → Profile d → ℝ) (x : Profile d) : Prop :=
  x ∈ Feasible S ∧ ∀ i t, t ∈ S i → u i (Function.update x i t) ≤ u i x

theorem main :
    ∀ (n : ℕ) (d : Fin n → ℕ) (S : (i : Fin n) → Set (Strategy d i))
      (u : Fin n → Profile d → ℝ) (g : Profile d → Profile d)
      (w : Fin n → ℝ) (e : Profile d),
      (∀ i, IsCompact (S i) ∧ Convex ℝ (S i)) →
      (∀ i, 0 < w i) →
      (∀ i, ContinuousOn (u i) (Feasible S)) →
      (∀ x ∈ Feasible S, ∀ i, ConcaveOn ℝ (S i) (fun t => u i (Function.update x i t))) →
      ContinuousOn g (Feasible S) →
      (∀ x ∈ Feasible S, ∀ i (v : Strategy d i),
        HasDerivAt (fun t : ℝ => u i (Function.update x i (x i + t • v))) ⟪v, g x i⟫ 0) →
      (∀ x ∈ Feasible S, ∀ y ∈ Feasible S, x ≠ y →
        ∑ i, w i * ⟪x i - y i, g x i - g y i⟫ < 0) →
      Nash S u e → (∀ x, Nash S u x → x = e) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ h : ℕ → ℝ, (∀ k, 0 < h k ∧ h k ≤ δ) →
        (∀ B : ℝ, ∃ m : ℕ, B < ∑ k ∈ Finset.range m, h k) →
        ∀ x : ℕ → Profile d, (∀ k, x k ∈ Feasible S) →
          (∀ k i z, z ∈ S i →
            ⟪x k i + h k • g (x k) i - x (k+1) i, z - x (k+1) i⟫ ≤ 0) →
          ∃ N : ℕ, ∀ k ≥ N, (∑ i, w i * ‖x k i - e i‖ ^ 2) < ε := by sorry

end OMA.S_mo_210693_c2

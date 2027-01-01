-- corrects: mo-397027
import Mathlib

/-!
原题 https://mathoverflow.net/questions/397027 问及 PDE 参数辨识的文献。
原帖 Willie Wong 推荐的文献入口为 https://doi.org/10.1007/978-94-009-1704-0_1 。
有关逆问题与最小二乘法，另见 A. Tarantola, Inverse Problem Theory and
Methods for Model Parameter Estimation, https://doi.org/10.1137/1.9780898717921 。

这里形式化原帖的数学目标。对给定的正向解族，刻画何时每组数据都有
最小二乘解，并给出任意加性误差下的预测误差界。另对带未知热源强度的
热方程，验证正向解，给出唯一估计公式，并证明零均值噪声下的无偏性。
-/
namespace OMA.S_mo_397027_c2
open MeasureTheory
noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Data (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- 空间偏导数沿坐标线计算。边界法向由区域提供。 -/
structure Model (n k N : ℕ) where
  Ω : Set (Vec n)
  isOpen : IsOpen Ω
  t : Vec N
  x : Fin N → Vec n
  inside : ∀ i, x i ∈ Ω
  F : ℝ → Vec n → Vec n → Vec n → Vec k → ℝ
  u : Vec k → ℝ → Vec n → ℝ
  pde : ∀ a t z, z ∈ Ω → ∃ p q : Vec n,
    (∀ j, let g := fun r : ℝ => u a t (Function.update z j r)
          HasDerivAt g (p j) (z j) ∧ HasDerivAt (deriv g) (q j) (z j)) ∧
    HasDerivAt (fun s => u a s z) (F t z p q a) t
  boundary : ℝ → Vec n → ℝ
  normal : Vec n → Vec n
  bc : (∀ a t z, z ∈ frontier Ω → u a t z = boundary t z) ∨
    ((∀ z ∈ frontier Ω, (∑ j, normal z j ^ 2) = 1 ∧
      ∀ (γ : ℝ → Vec n) (v : Vec n), γ 0 = z → (∀ r, γ r ∈ frontier Ω) →
        HasDerivAt γ v 0 → (∑ j, normal z j * v j) = 0) ∧
      ∀ a t z, z ∈ frontier Ω →
      HasDerivAt (fun r : ℝ => u a t (z + r • normal z)) (boundary t z) 0)

def sample {n k N} (m : Model n k N) (a : Vec k) : Data N :=
  WithLp.toLp 2 (fun i => m.u a (m.t i) (m.x i))

def loss {N} (v y : Data N) : ℝ := ∑ i, (v i - y i)^2

def heat (a t x : ℝ) := a * (t * x * (1 - x))

def estimate {N} (w y : Vec N) : ℝ := (∑ i, w i * y i) / (∑ i, w i ^ 2)

theorem main :
    (∀ (n k N : ℕ) (m : Model n k N),
      (IsClosed (Set.range (sample m)) ↔
        ∀ y : Data N, ∃ a, ∀ b, loss (sample m a) y ≤ loss (sample m b) y) ∧
      (∀ (a b : Vec k) (ε : Data N),
        (∀ c, loss (sample m b) (sample m a + ε) ≤ loss (sample m c) (sample m a + ε)) →
        loss (sample m b) (sample m a) ≤ 4 * ‖ε‖ ^ 2)) ∧
    (∀ a t : ℝ, heat a 0 t = 0 ∧ heat a t 0 = 0 ∧ heat a t 1 = 0 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ d d₂ : ℝ,
        HasDerivAt (heat a t) d x ∧ HasDerivAt (deriv (heat a t)) d₂ x ∧
        HasDerivAt (fun s => heat a s x) (d₂ + a * (x * (1-x) + 2*t)) t) ∧
    (∀ (N : ℕ) (t x : Vec N), (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) →
      (∃ i, t i ≠ 0) →
      let w : Vec N := fun i => heat 1 (t i) (x i)
      (∀ (y : Vec N) (b : ℝ),
        (∀ c : ℝ, (∑ i, (heat b (t i) (x i) - y i)^2) ≤
          ∑ i, (heat c (t i) (x i) - y i)^2) ↔ b = estimate w y) ∧
      (∀ (a : ℝ) (μ : Measure (Vec N)), IsProbabilityMeasure μ →
        (∀ i, Integrable (fun e => e i) μ) → (∀ i, (∫ e, e i ∂μ) = 0) →
        let fit := fun e : Vec N => estimate w (fun i => heat a (t i) (x i) + e i)
        Integrable fit μ ∧ (∫ e, fit e ∂μ) = a)) := by sorry

end
end OMA.S_mo_397027_c2

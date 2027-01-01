-- corrects: mo-454942
import Mathlib

/-!
MathOverflow 454942, https://mathoverflow.net/questions/454942

以下给出原问题的充要判据。除整个圆盘外，零集须共轭对称且在盘内无聚点。
其余条件只涉及一列自然数界和有限个整数未知量的不等式。每次检验可独立选取
整数向量，各次检验之间没有相容性假设。对固定的界、阶数和有限采样集，
第零层的系数界已将候选向量限制在有限集合中。
-/

namespace OMA.S_mo_454942_c2

open scoped ComplexConjugate
noncomputable section

def IntegralZeroSet (r : ℝ) (S : Set ℂ) : Prop :=
  ∃ a : ℕ → ℤ, (∀ z : ℂ, ‖z‖ < r → Summable (fun n => (a n : ℂ) * z ^ n)) ∧
    ∀ z : ℂ, z ∈ S ↔ ‖z‖ < r ∧ HasSum (fun n => (a n : ℂ) * z ^ n) 0

def gap (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
def inner (r : ℝ) (k : ℕ) : ℝ := r * (1 - gap k)
def outer (r : ℝ) (k : ℕ) : ℝ := (r + inner r k) / 2
def ratio (r : ℝ) (k : ℕ) : ℝ := inner r k / outer r k

/-- 第 k 层在较大半径上控制系数，在较小闭圆盘上检验前 n 项的值。
几何余项界同时给出零点处的上界和远离零集时允许的误差。 -/
def Sample (r : ℝ) (S : Set ℂ) (M : ℕ → ℕ) (k n : ℕ) (z : ℂ)
    (c : Fin n → ℤ) : Prop :=
  let p := ∑ i : Fin n, (c i : ℂ) * z ^ (i : ℕ)
  let e := (M k : ℝ) * ratio r k ^ n / (1 - ratio r k)
  (∀ i : Fin n, ‖c i‖ * outer r k ^ (i : ℕ) ≤ (M k : ℝ)) ∧
    (‖z‖ ≤ inner r k →
      (z ∈ S → ‖p‖ ≤ e) ∧
      ((∀ y ∈ S, gap k ≤ dist z y) → gap (M k) ≤ ‖p‖ + e))

/-- 每次在原点及任意有限采样集上同时检验有限个半径和截断阶数。
各次共用同一列自然数界，原点处的检验确保即使采样集为空也有系数界。 -/
def FiniteTests (r : ℝ) (S : Set ℂ) : Prop :=
  ∃ M : ℕ → ℕ, ∀ (N : ℕ) (F : Finset ℂ), ∃ c : Fin N → ℤ,
    ∀ k ≤ N, ∀ n, ∀ h : n ≤ N, ∀ z : ℂ, z = 0 ∨ z ∈ F →
      Sample r S M k n z (fun i => c (Fin.castLE h i))

theorem main : ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ S : Set ℂ,
    (∀ z ∈ S, ‖z‖ < r) →
    (IntegralZeroSet r S ↔
      S = {z : ℂ | ‖z‖ < r} ∨
        ((∀ z ∈ S, conj z ∈ S) ∧
         (∀ x : ℂ, ‖x‖ < r → ∃ d : ℝ, 0 < d ∧
           ∀ y ∈ S, y ≠ x → d ≤ dist x y) ∧
         FiniteTests r S)) := by sorry

end
end OMA.S_mo_454942_c2

-- corrects: mo-354693
import Mathlib

/-!
MathOverflow 354693 https://mathoverflow.net/questions/354693

对任意有界算子，给出所有连续点的充要判据。每个高于该点局部谱半径的
指数界最终控制每条轨道（起始时间可依赖于向量）。对每个更低的正指数界，
该点都在满足此界的向量集合的闭包之外。
-/
namespace OMA.S_mo_354693_c2
open Filter Topology
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

noncomputable def localRadius (T : H →L[ℂ] H) (x : H) : ℝ :=
  limsup (fun n : ℕ ↦ ‖(T ^ n) x‖ ^ ((n : ℝ)⁻¹)) atTop

def slow (T : H →L[ℂ] H) (a : ℝ) : Set H :=
  {y | ∀ᶠ n : ℕ in atTop, ‖(T ^ n) y‖ ≤ a ^ n}

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (x : H),
    (∀ z : ℕ → H, Tendsto z atTop (𝓝 x) →
      Tendsto (fun n ↦ localRadius T (z n)) atTop (𝓝 (localRadius T x))) ↔
    (∀ a : ℝ, localRadius T x < a → slow T a = Set.univ) ∧
    (∀ a : ℝ, 0 < a → a < localRadius T x → x ∉ closure (slow T a)) := by sorry
end OMA.S_mo_354693_c2

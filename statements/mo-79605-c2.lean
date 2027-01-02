-- corrects: mo-79605
import Mathlib

/-!
MathOverflow 79605, https://mathoverflow.net/questions/79605

对任意重数的非平凡零点，Laurent 展开中非负次数项的根增长率等于
到其余零点的距离的倒数。计算距离时也要考虑平凡零点。

若不同非平凡零点的间距可以任意小，则对每个有限界，无穷多个零点的
根增长率超过这个界。对于原题的加权和，假设零点均简单且每个系数的
无序和收敛。此时各系数为实数。小间距使逐项取绝对值后的幂级数
收敛半径为零。对保留符号的和，若其根增长率低于某一项，去掉该项后
余和的根增长率必与该项完全相同。
-/

open Filter
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_79605_c2

def ZeroInStrip (ρ : ℂ) : Prop :=
  0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0

abbrev StripZero := {ρ : ℂ // ZeroInStrip ρ}

def SmallGaps : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ ρ τ : StripZero, τ ≠ ρ ∧ edist (τ : ℂ) (ρ : ℂ) < ε

/-- 到所有其他零点的距离下确界。 -/
noncomputable def gap (ρ : ℂ) : ℝ≥0∞ :=
  ⨅ z : {z : ℂ // riemannZeta z = 0 ∧ z ≠ ρ}, edist (z : ℂ) ρ

noncomputable def growth (a : ℕ → ℂ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ((‖a n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop

/-- c 的第 j 项对应 Laurent 展开的 j − m 次幂。 -/
def Laurent (ρ : ℂ) (a : ℕ → ℂ) : Prop :=
  ∃ (m : ℕ) (c : ℕ → ℂ), 0 < m ∧ analyticOrderAt riemannZeta ρ = m ∧
    c 0 ≠ 0 ∧ (∀ n, a n = c (n + m)) ∧
    ∀ᶠ z in 𝓝[≠] ρ, HasSum (fun j ↦ c j * (z - ρ)^j / (z - ρ)^m) (riemannZeta z)⁻¹

noncomputable def term (l : ℂ → ℕ → ℂ) (ρ : StripZero) (n : ℕ) : ℂ :=
  l (1 - (ρ : ℂ)) n / ((ρ : ℂ) * deriv riemannZeta (ρ : ℂ))

theorem main : ∃ l : ℂ → ℕ → ℂ,
    (∀ ρ, ZeroInStrip ρ → Laurent ρ (l ρ) ∧ (∀ a, Laurent ρ a → a = l ρ) ∧
      0 < gap ρ ∧ gap ρ < ⊤ ∧
      growth (l ρ) = (gap ρ)⁻¹) ∧
    (SmallGaps → ∀ B : ℝ≥0∞, B < ⊤ →
      {ρ : StripZero | B < growth (l (ρ : ℂ))}.Infinite) ∧
    ((∀ ρ : StripZero, deriv riemannZeta (ρ : ℂ) ≠ 0) →
      ∀ s : ℕ → ℂ, (∀ n, HasSum (fun ρ ↦ term l ρ n) (s n)) →
      (∀ n, (s n).im = 0) ∧
      (SmallGaps → growth (fun n ↦ ↑(∑' τ, ‖term l τ n‖)) = ⊤) ∧
      ∀ ρ : StripZero,
        growth (term l ρ) = (gap (1 - (ρ : ℂ)))⁻¹ ∧
        (gap (1 - (ρ : ℂ)))⁻¹ ≤ growth (fun n ↦ ↑(∑' τ, ‖term l τ n‖)) ∧
        (growth s < (gap (1 - (ρ : ℂ)))⁻¹ →
          growth (fun n ↦ ∑' τ : {τ : StripZero // τ ≠ ρ}, term l τ.val n) =
            (gap (1 - (ρ : ℂ)))⁻¹)) := by sorry

end OMA.S_mo_79605_c2

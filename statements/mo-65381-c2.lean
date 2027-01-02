-- corrects: mo-65381
import Mathlib

namespace OMA.S_mo_65381_c2

open Cardinal

/-- 行指标和每行的定义域都具有基数 λ，任意两条不同的行仅在有限多列取值相同。 -/
def HasAlmostDisjointFamily (lam kap : Cardinal.{0}) : Prop :=
  ∃ f : lam.out → lam.out → kap.out,
    ∀ a b : lam.out, a ≠ b → {x : lam.out | f a x = f b x}.Finite

/-- MathOverflow 65381 及原作者在回答 65397 下的追问。
若每个小于 κ 的基数的可数次幂都不超过 κ，则最大可行的 λ 是 κ。
特别地，存在任意大的不可数 κ，使 κ^ℵ₀ > κ 而最大 λ 仍为 κ，
从而否定原作者猜测的公式 min(κ⁺, κ^ℵ₀)。 -/
theorem main :
    (∀ κ : Cardinal.{0}, ℵ₀ < κ → (∀ μ : Cardinal.{0}, μ < κ → μ ^ ℵ₀ ≤ κ) →
      IsGreatest {lam : Cardinal.{0} | HasAlmostDisjointFamily lam κ} κ) ∧
    (∀ θ : Cardinal.{0}, ∃ κ : Cardinal.{0}, θ < κ ∧ ℵ₀ < κ ∧ κ < κ ^ ℵ₀ ∧
      IsGreatest {lam : Cardinal.{0} | HasAlmostDisjointFamily lam κ} κ) := by
  sorry

end OMA.S_mo_65381_c2

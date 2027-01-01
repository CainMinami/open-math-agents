-- corrects: mo-479063
import Mathlib

/-!
MathOverflow 479063 的两个问题（EM7）及余项条件。
在 1 处的偶阶导数也与 EM13–14 一致。余项取 EM4 在 2p 阶的精确差值。
构造使用 −Z 作为积分常数，未给出 Z 的闭式。
-/

namespace OMA.S_mo_479063_c2

open Filter Real
open scoped ContDiff Topology

noncomputable def remainder (f : ℝ → ℝ) (N p : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 N, f i) - (∫ x in (1 : ℝ)..(N : ℝ), f x) -
    (f N + f 1) / 2 -
    ∑ j ∈ Finset.range p, (bernoulli (2 * (j + 1)) : ℝ) /
      ((2 * (j + 1)).factorial : ℝ) *
      (iteratedDeriv (2 * j + 1) f N - iteratedDeriv (2 * j + 1) f 1)

theorem main :
    ∃ (Z : ℝ) (f : ℝ → ℝ),
      HasSum (fun j : ℕ => riemannZeta ((2 * (j + 1) : ℕ) : ℂ) /
        ((2 * (j + 1)).factorial : ℂ)) (Z : ℂ) ∧
      ContDiff ℝ ∞ f ∧ AnalyticAt ℝ f 1 ∧
      (∀ j : ℕ, iteratedDeriv (2 * j) f 1 = 0 ∧
        iteratedDeriv (2 * j + 1) f 1 =
          (2 * π) ^ (2 * (j + 1)) / (2 * ((2 * (j + 1)).factorial : ℝ)) *
            (-1) ^ (j + 2) ∧
        Tendsto (iteratedDeriv (2 * j + 1) f) atTop (𝓝 0)) ∧
      (∀ x : ℝ, 2 ≤ x → f x = 0) ∧
      (∀ N : ℕ, 2 ≤ N → (∫ x in (1 : ℝ)..(N : ℝ), f x) = Z ∧
        Tendsto (remainder f N) atTop (𝓝 0)) := by sorry

end OMA.S_mo_479063_c2

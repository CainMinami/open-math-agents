-- corrects: mo-151171
import Mathlib

/-!
# Erdős 关于渐近加法基表示数的对数下界猜想

https://mathoverflow.net/questions/151171
沿用 @King-ty 在原版中选取的对数下界猜想，限定阶数至少为二。
这里允许重复使用同一元素，用非降元组保证每种表示只计一次。
-/

namespace OMA.S_mo_151171_c2

open Filter

/-- 除有限多个例外，每个自然数都是 B 中恰好 k 个元素的和。 -/
def IsAsymptoticAddBasis (B : Set ℕ) (k : ℕ) : Prop :=
  ∀ᶠ n : ℕ in cofinite, ∃ f : Fin k → ℕ, (∀ i, f i ∈ B) ∧ ∑ i, f i = n

/-- 将 n 写成 B 中至多 k 个元素之和的无序表示数。 -/
noncomputable def representationCount (B : Set ℕ) (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1),
    {f : Fin j → ℕ | Monotone f ∧ Set.range f ⊆ B ∧ ∑ i, f i = n}.ncard

/-- 对每个阶数至少为二的渐近加法基，是否有正的对数下界无穷多次成立？ -/
theorem main : ∀ (B : Set ℕ) (k : ℕ), 2 ≤ k → IsAsymptoticAddBasis B k →
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      c * Real.log n < (representationCount B k n : ℝ) := by sorry

end OMA.S_mo_151171_c2

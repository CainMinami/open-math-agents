-- corrects: mo-379228
import Mathlib

/-!
# 自然数上的均匀概率能典范地延伸到哪里？

原题 https://mathoverflow.net/questions/379228

沿用提问者引入平移不变均值时的判据。若所有与已知密度兼容的均匀概率
都赋给某集合相同的值，就称该值为典范的。这里要求概率在所有子集上
有限可加、平移不变，并延拓原帖的各阶密度及极限多重对数密度。
结论刻画这一判据的确切边界。任何再向外赋值的做法都必须排除一些
符合这些条件的概率。原帖还允许讨论其他原则，这里不主张判据本身唯一。
-/

namespace OMA.S_mo_379228_c2

open Filter Topology

/-- 将每个对数因子下截到 1，使各阶权重在初始有限段也有定义。 -/
noncomputable def scale : ℕ → ℕ → ℝ
  | 0, n => max 1 (n : ℝ)
  | k + 1, n => max 1 (Real.log (scale k n))

/-- 第 0 阶给出自然密度。第 k+1 阶在尾部的权重为
1 / (n log n ⋯ log^[k] n)，初始有限段不影响极限。 -/
noncomputable def weight : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, n => weight k n / scale k n

noncomputable def mass (k n : ℕ) : ℝ := ∑ i ∈ Finset.range n, weight k i

noncomputable def freq (A : Set ℕ) (k n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, A.indicator (weight k) i) / mass k n

/-- 各阶的上下极限趋于同一值的 ε 表述。截断点可依赖于阶数。 -/
def Multi (A : Set ℕ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ n in atTop, |freq A k n - p| < ε

def Compatible (μ : Set ℕ → ℝ) : Prop :=
  μ Set.univ = 1 ∧ (∀ A, 0 ≤ μ A) ∧
  (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
  (∀ A, μ (Nat.succ ⁻¹' A) = μ A) ∧
  (∀ A k p, Tendsto (freq A k) atTop (𝓝 p) → μ A = p) ∧
  (∀ A p, Multi A p → μ A = p)

theorem main :
    (∀ A k p, Tendsto (freq A k) atTop (𝓝 p) → Multi A p) ∧
    (∃ μ, Compatible μ) ∧
    (∀ A p, Multi A p ↔ ∀ μ, Compatible μ → μ A = p) ∧
    (∃ A μ ν, Compatible μ ∧ Compatible ν ∧ μ A ≠ ν A) := by sorry

end OMA.S_mo_379228_c2

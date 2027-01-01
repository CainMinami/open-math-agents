-- corrects: mo-254332
import Mathlib

/-!
# 由递推系数估计最大正根

对给定的递推，常数项作为边界数据，正指标按题中公式递推。
用 Viète 公式和 Newton 恒等式从第 n 行系数计算第 n 次幂和。
其 n 次方根给出一阶渐近等价式，无需事先知道根或根间距。
-/

open Polynomial Filter Finset Nat
open scoped Topology

namespace OMA.S_mo_254332_c2

noncomputable def row (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | n, 0 => b n
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    f (k + 1) * row f g b n (k + 1) + g (n + 1) (k + 1) * row f g b n k

noncomputable def elementary (c : ℕ → ℝ) (n j : ℕ) : ℝ :=
  c (n - j) / (c n * (-1 : ℝ) ^ j)

/-- 第一自然数参数控制递归深度。计算第 k 次幂和只需 k 层。 -/
noncomputable def newton (e : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d + 1, k =>
    (-1 : ℝ) ^ (k + 1) * k * e k -
      ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1 : ℝ) ^ a.1 * e a.1 * newton e d a.2

noncomputable def estimate (f : ℕ → ℝ) (g : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  let c := fun k => (-1 : ℝ) ^ k * row f g b n k
  newton (elementary c n) n n ^ ((1 : ℝ) / n)

theorem main :
    ∀ (f : ℕ → ℝ) (g a : ℕ → ℕ → ℝ) (P : ℕ → ℝ[X]) (L : ℕ → ℝ),
      (∀ n k, a (n + 1) (k + 1) =
        f (k + 1) * a n (k + 1) + g (n + 1) (k + 1) * a n k) →
      (∀ n k, (P n).coeff k = (-1 : ℝ) ^ k * a n k) →
      (∀ n, (P n).natDegree = n) →
      (∀ n, 0 < n → ∃ r : Fin n → ℝ,
        Function.Injective r ∧ (∀ i, 0 < r i) ∧
        (P n).roots = Finset.univ.val.map r ∧
        (∃ i, r i = L n) ∧ ∀ i, r i ≤ L n) →
      (∀ n, 0 < n → 1 ≤ estimate f g (fun m => a m 0) n / L n ∧
        estimate f g (fun m => a m 0) n / L n ≤ (n : ℝ) ^ ((1 : ℝ) / n)) ∧
      Tendsto (fun n => estimate f g (fun m => a m 0) n / L n) atTop (𝓝 1) := by sorry

end OMA.S_mo_254332_c2

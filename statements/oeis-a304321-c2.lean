-- corrects: oeis-a304321
import Mathlib

/-!
# OEIS A304321

原题 https://oeis.org/A304321 按 x 的幂次从第 0 列起编号。依据其示例及
https://oeis.org/A006691 的修订说明（Robinson、Liskovets），第 k 列等于
k+1 个标号状态、n 个输入的强连通自动机数除以 k!。第 0 列对应单状态自动机。
原评注中的 “k-state” 漏写了指标平移和归一化。

对完全确定的转移表，强连通等价于不存在对所有输入封闭的非空真子集。
这是因为从任一状态可达的状态集非空且封闭。

令 B = 1/F。指数级数的常数项为 1，故系数消失条件逐次唯一确定 B 的各项。
最后一个等式表明整行的归一化计数生成函数等于 -B'/B = F'/F。
-/

namespace OMA.S_oeis_a304321_c2

def Strong {m n : ℕ} (δ : Fin m → Fin n → Fin m) : Prop :=
  ∀ s : Finset (Fin m), s.Nonempty → (∀ i ∈ s, ∀ a, δ i a ∈ s) → s = Finset.univ

noncomputable def count (n m : ℕ) : ℕ :=
  Nat.card {δ : Fin m → Fin n → Fin m // Strong δ}

open PowerSeries

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ B : PowerSeries ℚ,
    constantCoeff B = 1 ∧
    (∀ m : ℕ, 1 ≤ m →
      coeff m (B * PowerSeries.mk (fun j => ((m : ℚ) ^ n) ^ j / j.factorial)) = 0) ∧
    -(derivative ℚ B) = B * PowerSeries.mk (fun k => (count n (k+1) : ℚ) / k.factorial) := by
  sorry

end OMA.S_oeis_a304321_c2

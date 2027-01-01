-- corrects: mo-257923
import Mathlib

/-!
# 部分和的 Dirichlet 生成函数
https://mathoverflow.net/questions/257923 第（3）问。

形式 Dirichlet 级数只读取正指标。将每一项的基数 n 移到 n+1，
则 g 减去移位后的 g 等于 G 加上常数项 a₀。下述 delta 再扣除该常数。
第一部分无收敛限制。第二部分只给出 G 在充分大实数上的值，
刻画所有可能的 g 的正指标系数，因而也确定其收敛处的和。
-/

namespace OMA.S_mo_257923_c2

open Filter LSeries

noncomputable def partialCoeff (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a k

noncomputable def delta (c : ℂ) (b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => b (n + 1) - (if n = 0 then c else b n)

theorem main :
    (∀ a b : ℕ → ℂ,
      (∀ n ≠ 0, b n = partialCoeff a n) ↔
      (∀ n ≠ 0, delta (a 0) b n = a n)) ∧
    (∀ a : ℕ → ℂ, abscissaOfAbsConv a < ⊤ →
      ∀ (c : ℂ) (b : ℕ → ℂ),
        (abscissaOfAbsConv (delta c b) < ⊤ ∧
          (fun x : ℝ => LSeries (delta c b) x) =ᶠ[atTop] (fun x => LSeries a x)) ↔
        ∀ n ≠ 0, b n = partialCoeff a n + (c - a 0)) := by sorry

end OMA.S_mo_257923_c2

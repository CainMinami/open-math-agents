-- corrects: mo-215359
import Mathlib

/-!
# φ(m)/m 有专门的名称吗？

原题 https://mathoverflow.net/questions/215359 的回答给出了记号 π⁻¹(m)。
文字名称的用例来自 The Number Base 的 “Constitutive counting functions” 一节。
https://numberbases.com/constitutive.html

* φ(n)/n = Π (1 − 1/p), the totient ratio,
* The vertical axis represents the totient ratio φ(m)/m,

以下将这两段引文按词转录，公式按其数学含义录入，统一使用变量 m。
引文来自外部文献。定理要求同一非空名称同时出现在等式的同位语和纵轴说明中，
并证明从引文中提取的乘积对每个正整数都等于原题比值。这里问的是有无用例，
未断言该名称是通行标准。
-/

namespace OMA.S_mo_215359_c2

inductive Token where
  | The | vertical | axis | represents | the | totient | ratio
  | equals | comma
  | formula (value : ℕ → ℚ)

def quotient (m : ℕ) : ℚ := (Nat.totient m : ℚ) / m

def formulaExcerpt : List Token :=
  [.formula quotient, .equals, .formula (fun m => ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℚ))),
   .comma, .the, .totient, .ratio, .comma]

def axisExcerpt : List Token :=
  [.The, .vertical, .axis, .represents, .the, .totient, .ratio, .formula quotient, .comma]

theorem main :
    ∃ (term : List Token) (f : ℕ → ℚ), term ≠ [] ∧
      formulaExcerpt = [.formula quotient, .equals, .formula f, .comma, .the] ++
        term ++ [.comma] ∧
      axisExcerpt = [.The, .vertical, .axis, .represents, .the] ++
        term ++ [.formula quotient, .comma] ∧
      ∀ m : ℕ, 0 < m → (Nat.totient m : ℚ) / m = f m := by
  sorry

end OMA.S_mo_215359_c2

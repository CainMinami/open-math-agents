-- corrects: mo-74557
import Mathlib

/-!
# 标号偏序的对数渐近式

MathOverflow 74557 原题接受标号偏序或传递关系任一序列的渐近结果。
这里证明 Richard Stanley 在原帖给出的标号偏序结论，即
P(n) = 2^(n²/4 + o(n²))。标签固定，不按同构取商。

https://mathoverflow.net/questions/74557
-/

namespace OMA.S_mo_74557_c2

/-- 在固定标签集上满足自反性、反对称性和传递性的关系。 -/
def IsPoset {n : ℕ} (r : Fin n → Fin n → Prop) : Prop :=
  (∀ x, r x x) ∧ (∀ x y, r x y → r y x → x = y) ∧
    (∀ x y z, r x y → r y z → r x z)

/-- 标号偏序的数目（OEIS A001035）。 -/
noncomputable def posetCount (n : ℕ) : ℕ :=
  Nat.card {r : Fin n → Fin n → Prop // IsPoset r}

theorem main :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 (posetCount n) / (n : ℝ)^2)
      Filter.atTop (nhds (1 / 4 : ℝ)) := by sorry

end OMA.S_mo_74557_c2

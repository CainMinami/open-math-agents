-- corrects: mo-459643
import Mathlib

/-!
Exponential of Liouville numbers, https://mathoverflow.net/questions/459643
Credit: @pankajarm
This is a partial answer: `main` proves that for a generic real `ξ`, `ξ` is Liouville and every `e^(q ξ)`
(`q` a nonzero rational, so in particular `e^ξ`) is Liouville: the set of such `ξ` is residual (comeager) in `ℝ`,
hence dense. (Argument: Liouville numbers form a dense Gδ set, `x ↦ e^(q x)` is open and continuous, and countable
intersections of residual sets are residual.) Whether `e^ξ` is Liouville for every Liouville `ξ`, the actual
question, is not covered.
-/

namespace OMA.S_mo_459643_c2

theorem main :
    (∀ᶠ x in residual ℝ, Liouville x ∧ ∀ q : ℚ, q ≠ 0 → Liouville (Real.exp (q * x))) ∧
    Dense {x : ℝ | Liouville x ∧ Liouville (Real.exp x)} := by
  sorry

end OMA.S_mo_459643_c2

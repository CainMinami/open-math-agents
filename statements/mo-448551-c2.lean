-- corrects: mo-448551
import Mathlib

/-!
What computable pseudo-ordinals are there with initial segment ω₁^CK(1+η+1)?,
https://mathoverflow.net/questions/448551
Credit: @pankajarm
Background result (Noah Schweber's comments). Order types: `η = ℚ`, `1 + η = WithBot ℚ`, `1 + η + 1 = WithTop (WithBot ℚ)`,
and for a linear order `α` the ordinal-style product `α·β` is `β ×ₗ α` (`β` major). `main` proves: `η + 1 + η ≅ η`;
`1 + η + 1 ≇ 1 + η`; and for every linear order `α` (e.g. `ω₁^CK`), `α·(1+η+1)` embeds in `α·(1+η)` onto a lower set,
so a Harrison order, of type `ω₁^CK(1+η)`, has an initial segment of type `ω₁^CK(1+η+1)`. Computability, the question
itself (which computable orders with that initial segment have no computable descending chain), and `O*` are not covered.
-/

namespace OMA.S_mo_448551_c2

theorem main :
    Nonempty ((ℚ ⊕ₗ Unit) ⊕ₗ ℚ ≃o ℚ) ∧
    ¬ Nonempty (WithTop (WithBot ℚ) ≃o WithBot ℚ) ∧
    ∀ (α : Type) [LinearOrder α], ∃ f : (WithTop (WithBot ℚ)) ×ₗ α ↪o (WithBot ℚ) ×ₗ α,
      IsLowerSet (Set.range f) := by sorry

end OMA.S_mo_448551_c2

-- corrects: mo-85570
import Mathlib.Init

/-!
Composite finite-state machines, https://mathoverflow.net/questions/85570
Credit: @pankajarm
Partial answer under knotted's literal product rule for internal states.
For every finite list of component state counts there is a positive B such
that every target count kB + 1 with k positive is impossible, even with
repeated components and arbitrary wiring that preserves the product.
This does not rule out state minimization or behavioral simulation.
-/

namespace OMA.S_mo_85570_c2

theorem main : ∀ library : List Nat, ∃ B : Nat, 0 < B ∧
    ∀ k : Nat, 0 < k → ∀ parts : List Nat, (∀ a ∈ parts, a ∈ library) →
      parts.prod ≠ k * B + 1 := by sorry

end OMA.S_mo_85570_c2

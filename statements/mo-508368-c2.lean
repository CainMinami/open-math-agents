-- corrects: mo-508368
import Mathlib

namespace OMA.S_mo_508368_c2

/-!
For MathOverflow 508368, count by layer sizes alone. With m unused labels
and a possible parents in the current layer, choose j new labels and
attach each independently. The table for height k uses O(k n²) entries
and O(k n³) summands. The initial factor n chooses the fixed point.
-/

def layers : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => if m = 0 then 1 else 0
  | k + 1, m, a => ∑ j ∈ Finset.range (m + 1),
      m.choose j * a ^ j * layers k (m - j) j

open Function in
theorem main :
    ∀ n k : ℕ, 1 ≤ k → k < n →
      Nat.card {f : Fin n → Fin n // (Set.range (f^[k])).encard = 1} =
        n * layers k (n - 1) 1 := by sorry

end OMA.S_mo_508368_c2

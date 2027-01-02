-- corrects: mo-307210
import Mathlib.Init

/-!
Feit–Higman and regular plane tilings, https://mathoverflow.net/questions/307210
Credit: @pankajarm
Background from user6976's angle condition in GMB's question. For regular
p-gons with q faces at a vertex we classify both the zero angle defect
pq = 2p + 2q and the positive angle defect pq < 2p + 2q. The flat case
gives exactly p = 3, 4, 6. This concerns local angle arithmetic only and
does not derive either global tilings or the Feit–Higman theorem.
-/

namespace OMA.S_mo_307210_c2

theorem main : ∀ p q : Nat, 3 ≤ p → 3 ≤ q →
    (p * q = 2 * p + 2 * q ↔
      (p = 3 ∧ q = 6) ∨ (p = 4 ∧ q = 4) ∨ (p = 6 ∧ q = 3)) ∧
    (p * q < 2 * p + 2 * q ↔
      (p = 3 ∧ q ≤ 5) ∨ (q = 3 ∧ p ≤ 5)) := by sorry

end OMA.S_mo_307210_c2

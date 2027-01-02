-- corrects: mo-217813
import Mathlib

/-!
MathOverflow 217813 asks for an upper bound, allowing conjectures.
We assume the conjectural O(q log² q) least prime bound in all reduced
residue classes, expressed using a dyadic upper bound on q.
-/
namespace OMA.S_mo_217813_c2

noncomputable def P (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

def LeastPrimeBound : Prop :=
  ∃ C : ℕ, ∀ q m r : ℕ, 2 ≤ q → q ≤ 2 ^ m → r < q → Nat.Coprime r q →
    ∃ p : ℕ, p.Prime ∧ p % q = r ∧ p ≤ q * (C * m ^ 2)

theorem main : LeastPrimeBound → ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    ∃ a : ℕ, IsLeast {k : ℕ | 0 < k ∧ Nat.Prime (k * P n + 1)} a ∧
      a ≤ C * n ^ 4 := by sorry

end OMA.S_mo_217813_c2

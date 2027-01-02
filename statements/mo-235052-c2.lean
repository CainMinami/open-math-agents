-- corrects: mo-235052
import Mathlib

/-!
MathOverflow 235052, both questions. We enumerate the chains recursively.
After the first k rows the state is w₀ t₁ ... tₖ. Since reversing the values
complements the inversion set among all ordered pairs i < j, the requirement
that the length drop by one at every step says exactly that the prefix
t₁ ... tₖ has length k. The final state is the identity.
For the nonvanishing question we give a sufficient condition.
-/

namespace OMA.S_mo_235052_c2

def len {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ∑ j, ∑ i, if i < j ∧ w j < w i then 1 else 0

def chains {n : ℕ} : List (Fin n → ℤ) → Equiv.Perm (Fin n) → ℤ
  | [], w => if w = 1 then 1 else 0
  | r :: rs, w =>
    ∑ t : Fin n × Fin n,
      if t.1 < t.2 ∧ len (w * Equiv.swap t.1 t.2) + 1 = len w then
        (r t.1 - r t.2) * chains rs (w * Equiv.swap t.1 t.2)
      else 0

def alpha {n : ℕ} (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ) : ℤ :=
  chains (List.ofFn fun k => A k) Fin.revPerm

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n * (n - 1) / 2)) (Fin n) ℤ),
    (∀ k l, alpha (A.submatrix (Equiv.swap k l) id) = alpha A) ∧
    (∀ i j, i ≠ j → alpha (A.submatrix id (Equiv.swap i j)) = -alpha A) ∧
    ((∀ k, StrictAnti (A k)) → 0 < alpha A) := by
  sorry

end OMA.S_mo_235052_c2

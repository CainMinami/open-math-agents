-- corrects: mo-326659
import Mathlib

namespace OMA.S_mo_326659_c2

def period (n : ℕ) := (Finset.range n).lcm (fun i => i + 1)

def starts (n : ℕ) : Set ℕ :=
  {a | n < a ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (σ i).val + 1 ∣ a + i.val}

def sparse (n b : ℕ) : Prop :=
  ∀ p q : ℕ, b ≤ p → p < q → q < b + n → Nat.Prime p → Nat.Prime q → False

/-! The first window with at most one prime bounds the first matching from below.
The upper bound uses the reflected matching once the period exceeds twice n.
https://mathoverflow.net/questions/326659 -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ a b : ℕ, IsLeast (starts n) a ∧
      IsLeast {x : ℕ | n < x ∧ sparse n x} b ∧ b ≤ a ∧
      a ≤ period n + 1 ∧ (4 ≤ n → a ≤ period n - n) := by sorry

end OMA.S_mo_326659_c2

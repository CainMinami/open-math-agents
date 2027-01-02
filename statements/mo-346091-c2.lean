-- corrects: mo-346091
import Mathlib

/-!
MathOverflow 346091, Luis Ferroni.
https://mathoverflow.net/questions/346091

We require both input representations to have nonzero bases of distinct
absolute values. The excluded representation is unrestricted, including
zero and equal summands. Negative bases are allowed throughout.
-/

namespace OMA.S_mo_346091_c2

def Nondegenerate (k : ℕ) : Set ℤ :=
  {z | ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ |a| ≠ |b| ∧ a ^ k + b ^ k = z}

def S (k : ℕ) : Set ℤ :=
  {z | ∃ a b : ℤ, a ^ k + b ^ k = z}

theorem main : ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → Nat.Coprime m n →
    ((Nondegenerate n ∩ Nondegenerate m) \ S (m * n)).Infinite := by sorry

end OMA.S_mo_346091_c2

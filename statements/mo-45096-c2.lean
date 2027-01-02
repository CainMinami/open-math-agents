-- corrects: mo-45096
import Mathlib

/-!
Integer solutions of n! + 1 = m^2 (Brocard's problem), https://mathoverflow.net/questions/45096
Credit: @pankajarm
The full problem is open. This is a partial answer with two parts. (1) Conditional finiteness: if the abc inequality
c <= K * rad(abc)^(1+e) holds for one exponent e with 0 < e < 1 and some constant K, then n! + 1 = m^2 has only finitely
many solutions (n, m) altogether. The abc inequality is an explicit hypothesis, not proved here. The idea of deducing
finiteness from abc-type conjectures is due to M. Overholt (1993).
(2) Unconditionally, for n <= 300 the only solutions are (4,5), (5,11) and (7,71).
Not covered: an unconditional statement for all n, and an explicit bound in (1).
-/

namespace OMA.S_mo_45096_c2

/-- The radical: the product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The abc inequality with exponent `1 + e` and constant `K`. -/
def ABCInequality (e K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + e)

theorem main :
    ((∃ e K : ℝ, 0 < e ∧ e < 1 ∧ ABCInequality e K) →
      {s : ℕ × ℕ | s.1.factorial + 1 = s.2 ^ 2}.Finite) ∧
    (∀ n m : ℕ, n ≤ 300 →
      (n.factorial + 1 = m ^ 2 ↔ (n, m) = (4, 5) ∨ (n, m) = (5, 11) ∨ (n, m) = (7, 71))) := by sorry

end OMA.S_mo_45096_c2

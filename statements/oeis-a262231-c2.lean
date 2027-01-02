-- corrects: oeis-a262231
import Mathlib

/-!
OEIS A262231 (https://oeis.org/A262231). 从下标 0 开始。
直接采用原题的最小值规则，证明其无条件存在唯一性，
并把原注释中的近距离数对加强为相邻项。
-/
namespace OMA.S_oeis_a262231_c2

def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 2 ∧ ∀ n : ℕ, IsLeast
    {m : ℕ | a n < m ∧ ∀ i ≤ n, ¬ (a i + 1) ∣ m} (a (n + 1))

def TwinPrimeConjecture : Prop :=
  ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime

theorem main : (∃! a, Greedy a) ∧
    (TwinPrimeConjecture → ∀ a, Greedy a → ∀ N : ℕ, ∃ n : ℕ,
      N < n ∧ a n + 2 ≤ a (n + 1) ∧ a (n + 1) ≤ a n + 3) := by sorry

end OMA.S_oeis_a262231_c2

-- corrects: mo-375913
import Mathlib

namespace OMA.S_mo_375913_c2

/-!
原题 https://mathoverflow.net/questions/375913 按整数对计数。
用 k 次幂表达大小限制。因 v 与 n 互素，区间内满足 xv ≡ u 的 x
就是题中的唯一代表元。两个充分大的门槛都可依赖 h，只有上界仅依赖 k。
-/

def T (k n : ℕ) : Set (ℤ × ℤ) :=
  {p | (max p.1.natAbs p.2.natAbs) ^ k ≤ n ∧
    Nat.Coprime p.1.natAbs n ∧ Nat.Coprime p.2.natAbs n}

def matchingPairs (k n : ℕ) (h : Fin k → ℤ) : Set (ℤ × ℤ) :=
  {p ∈ T k n | ∃ x : ℤ, 1 ≤ x ∧ x < (n : ℤ) ∧ x * p.2 ≡ p.1 [ZMOD (n : ℤ)] ∧
    ∃ f : Fin k → ℕ, (∏ i, f i) = n ∧ ∀ i, x ≡ h i [ZMOD (f i : ℤ)]}

theorem main : ∀ k : ℕ, 3 ≤ k → ∃ B : ℕ, ∀ h : Fin k → ℤ,
    (∀ d : ℕ, (∀ i, d ∣ (h i).natAbs) → d = 1) →
    ∃ N W : ℕ, ∀ n : ℕ, 1 < n → Squarefree n → N ≤ n →
      W ≤ n.primeFactors.card → (matchingPairs k n h).encard ≤ B := by sorry

end OMA.S_mo_375913_c2

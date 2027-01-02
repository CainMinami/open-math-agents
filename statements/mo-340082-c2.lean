-- corrects: mo-340082
import Mathlib

namespace OMA.S_mo_340082_c2

/-! 以自然数标记符号和从零开始的坐标。S 是实际填写的格子集，S 外的值无意义。
当行较长时每行恰填短边长度个格子，列较长时对列作相同要求。
整个主对角线都要填写。 -/
theorem main : ∀ m n : ℕ, 0 < m → 0 < n → m ≠ n →
    ∀ L : ℕ × ℕ → Finset ℕ,
    (∀ x ∈ Finset.range m ×ˢ Finset.range n, max m n ≤ (L x).card) →
    ∃ (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ),
      S ⊆ Finset.range m ×ˢ Finset.range n ∧
      (m < n → ∀ i < m, ((Finset.range n).filter fun j => (i,j) ∈ S).card = min m n) ∧
      (n < m → ∀ j < n, ((Finset.range m).filter fun i => (i,j) ∈ S).card = min m n) ∧
      (∀ i < min m n, (i,i) ∈ S) ∧
      (∀ x ∈ S, f x ∈ L x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        x.1 = y.1 ∨ x.2 = y.2 ∨ (x.1 = x.2 ∧ y.1 = y.2) → f x ≠ f y) := by
  sorry

end OMA.S_mo_340082_c2

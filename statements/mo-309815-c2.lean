-- corrects: mo-309815
import Mathlib

/-!
MathOverflow 309815 asks for a connection to established theory.
For positive weights the inner equation below is the one-row vector
partition problem of B. Sturmfels, On Vector Partition Functions (1995).
Thus uniqueness means the sum of the partition counts over admissible
supports is one. We state this via a disjoint union so that even signed
weights and infinite fibers are allowed. R i j encodes x i = 0 → x j = 0.
The original example takes weights (6,3,2), target 13 and edges (0,1),(0,2).
-/

namespace OMA.S_mo_309815_c2

theorem main : ∀ (n : ℕ) (a : Fin n → ℤ) (b : ℤ) (R : Fin n → Fin n → Prop),
    (∃! x : Fin n → ℕ, (∑ i, a i * (x i : ℤ)) = b ∧
      ∀ i j, R i j → x i = 0 → x j = 0) ↔
    (∃! p : Σ s : Finset (Fin n), (↥s → ℕ),
      (∀ i j, R i j → j ∈ p.1 → i ∈ p.1) ∧
      (∑ i : ↥p.1, a i * (p.2 i : ℤ)) = b - ∑ i ∈ p.1, a i) := by sorry

end OMA.S_mo_309815_c2

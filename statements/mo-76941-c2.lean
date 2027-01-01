-- corrects: mo-76941
import Mathlib

/-!
For the one-dimensional three-point finite-difference stencil, a red-black
Gauss-Seidel sweep requires both off-centre reads to come from the other
colour. The periodic grid lists indices 0 through n, with n a second
copy of 0. Thus there are n independent unknowns and n + 1 listed points.
At zero the left read is n - 1, and at n - 1 the right read is the copy n.
Source: https://mathoverflow.net/questions/76941
-/
namespace OMA.S_mo_76941_c2

def RedBlackSweep (n : ℕ) (hn : 0 < n) (c : Fin (n + 1) → Bool) : Prop :=
  c ⟨n, by omega⟩ = c ⟨0, by omega⟩ ∧
  ∀ i : ℕ, ∀ hi : i < n,
    c ⟨i, by omega⟩ ≠ c ⟨if i = 0 then n - 1 else i - 1, by split <;> omega⟩ ∧
    c ⟨i, by omega⟩ ≠ c ⟨i + 1, by omega⟩

theorem main : ∀ n : ℕ, ∀ hn : 0 < n,
    (∃ c, RedBlackSweep n hn c) ↔ (n + 1) % 2 = 1 := by sorry

end OMA.S_mo_76941_c2

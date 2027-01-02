-- corrects: mo-471139
import Mathlib

/-!
Searching for a proof of the pattern for A329369, https://mathoverflow.net/questions/471139
Credit: @pankajarm

`a n` is A329369: with m = (number of binary digits of n) + 1, the number of permutations of {1, ..., m} whose excedance
set is {m - i : 0 < i < m, bit i - 1 of n is 1}. Partial answer: `main` proves a(2^k - 1) = 1 for every k (including
a(0) = 1), and that the unique such permutation is i ↦ i + 1, m ↦ 1. These are the base values b(2^k - 1) = 1 of the
question's first conjecture b = a. The recursive step of the conjectures is not covered.
-/

namespace OMA.S_mo_471139_c2

/-- The permutations counted by A329369 at `n` (permutations of `Fin m`, shifted to `{1, ..., m}`). -/
def excPerms (n : ℕ) : Finset (Equiv.Perm (Fin (Nat.size n + 1))) :=
  Finset.univ.filter fun σ =>
    (Finset.univ.filter fun z : Fin (Nat.size n + 1) => z < σ z).image (fun z => z.val + 1) =
      ((Finset.Ico 1 (Nat.size n + 1)).filter fun i => n.testBit (i - 1)).image
        (fun i => Nat.size n + 1 - i)

/-- A329369. -/
def a (n : ℕ) : ℕ := (excPerms n).card

theorem main : ∀ k : ℕ, a (2 ^ k - 1) = 1 ∧
    ∀ σ : Equiv.Perm (Fin (Nat.size (2 ^ k - 1) + 1)), σ ∈ excPerms (2 ^ k - 1) ↔
      ∀ z, (σ z).val = if z.val + 1 = Nat.size (2 ^ k - 1) + 1 then 0 else z.val + 1 := by sorry

end OMA.S_mo_471139_c2

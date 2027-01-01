-- corrects: oeis-a034917
import Mathlib

/-! OEIS A034917 (https://oeis.org/A034917).
Alcover's conjectures and the conditional values of Pontus von Brömssen.
Persymmetric here means Hankel, constant on each antidiagonal. -/
namespace OMA.S_oeis_a034917_c2

def Adm (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j k l : Fin n, i.val + j.val = k.val + l.val → M i j = M k l) ∧
  ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1

noncomputable def a (n : ℕ) : ℤ := -sInf {d : ℤ | ∃ M, Adm n M ∧ M.det = d}

def Alcover : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ M, Adm n M → M.det = -a n → ∀ i j, M i j ≠ 0) ∧
  a 10 = 73728 ∧ a 11 = 327680 ∧ a 12 = 2097152

theorem main : Alcover ∧
    (Alcover → a 13 = 14929920 ∧ a 14 = 68853760 ∧ a 15 = 390905856) := by
  sorry

end OMA.S_oeis_a034917_c2

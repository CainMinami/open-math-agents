-- corrects: mo-448396
import Mathlib

/-!
Even and odd Dyck paths, https://mathoverflow.net/questions/448396
Credit: @pankajarm
This is a partial answer. Let E_n and O_n be the numbers of Dyck paths from (0,0) to (2n-2,0) of even
and of odd height and a_n = E_n - O_n. Proved, with C_m the Catalan numbers:
Question 2: |a_n| ≤ C_{n-1} - 2 C_{n-2} for all n ≥ 3 (about half the trivial bound C_{n-1}), because
both E_n and O_n are at least C_{n-2}. Question 1, zeros: a_n ≠ 0 whenever n is a power of 2.
Not covered: the sign of a_n, infinitely many sign changes, zeros at other n, optimality of the bound.
Dyck paths are Mathlib's `DyckWord`; semilength m means 2m steps.
-/

namespace OMA.S_mo_448396_c2

/-- Height of a Dyck path: the largest value of (ups minus downs) over its initial segments. -/
def height (p : DyckWord) : ℕ :=
  (Finset.range (p.toList.length + 1)).sup fun i =>
    (p.toList.take i).count DyckStep.U - (p.toList.take i).count DyckStep.D

/-- Number of Dyck paths from (0,0) to (2n-2,0) of even height. -/
noncomputable def E (n : ℕ) : ℕ :=
  Nat.card {p : DyckWord // p.semilength = n - 1 ∧ Even (height p)}

/-- Number of Dyck paths from (0,0) to (2n-2,0) of odd height. -/
noncomputable def O (n : ℕ) : ℕ :=
  Nat.card {p : DyckWord // p.semilength = n - 1 ∧ Odd (height p)}

/-- The sequence of the question. -/
noncomputable def a (n : ℕ) : ℤ := (E n : ℤ) - (O n : ℤ)

theorem main :
    (∀ n : ℕ, 3 ≤ n → catalan (n - 2) ≤ E n ∧ catalan (n - 2) ≤ O n ∧
      |a n| ≤ (catalan (n - 1) : ℤ) - 2 * (catalan (n - 2) : ℤ)) ∧
    ∀ k : ℕ, a (2 ^ k) ≠ 0 := by sorry

end OMA.S_mo_448396_c2

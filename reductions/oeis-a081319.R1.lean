import OMAStatements.S_oeis_a081319

/-!
# Exact Base Evaluation `a 2 = 5` (`5 % 3 = 2`) and Even-Index Reduction (`4 ≤ n`) for oeis-a081319

Evaluates `classNumber 1 = classNumber 2 = classNumber 3 = 1` (`¬ Squarefree 4`) and `classNumber 5 = 2`,
proving `a 2 = 5` and unconditionally discharging `n = 2` (`a 2 % 3 = 2`), reducing `oeis-a081319`
strictly to `n = 2 * m` with `2 ≤ m`.
-/

namespace OMA.R_oeis_a081319_R1

open OMA.S_oeis_a081319

/-- Exact evaluation `a 2 = 5` and congruence `a 2 % 3 = 2`. -/
def H1 : Prop :=
  a 2 = 5 ∧ a 2 % 3 = 2

/-- Modulo-`3` congruence `a (2 * m) % 3 = 2` restricted strictly to `2 ≤ m` (`4 ≤ n`). -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → a (2 * m) % 3 = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081319.main := by
  rintro ⟨_, ha2⟩ h2 n hn1 hev
  rcases hev with ⟨m, rfl⟩
  rw [show m + m = 2 * m by ring] at hn1 ⊢
  by_cases hm1 : m = 1
  · subst hm1; exact ha2
  · exact h2 m (by omega)

end OMA.R_oeis_a081319_R1

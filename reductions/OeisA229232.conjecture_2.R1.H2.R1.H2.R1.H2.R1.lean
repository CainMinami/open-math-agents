import OMAReductions.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → ∀ hn : n > 1, 16 < n → Odd n →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1) - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → ∀ hn : n > 1, 16 < n → Odd n →
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      (2 * ((π i).val + 1) * ((π ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩).val + 1) - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA229232_conjecture_2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_mo_37529_R1_H1_R1

/-!
Refine H2 at lam = 604.
-/

namespace OMA.R_mo_37529_R1_H1_R1_H2_R1

open OMA.S_mo_37529

def H1 : Prop :=
  ∀ lam : ℕ, 302 < lam → lam ≤ 604 → ∃ c : ℕ, ∀ k : ℕ, ∃ N : ℕ, 2 * lam ≤ N ∧
    ∃ col : (Fin k → Fin (N + 1)) → Fin (c + 1),
    ∃ block : (Fin k → Fin (N + 1)) → Fin ((N + 1) ^ k),
      (∀ u v, col u = col v →
        l1Dist (fun i => ((u i).val : ℤ)) (fun i => ((v i).val : ℤ)) < lam →
        block u = block v) ∧
      (∀ u i,
        (∀ v, col v = col u → block v = block u → lam ≤ (v i).val) ∨
        (∀ v, col v = col u → block v = block u → (v i).val ≤ N - lam))

def H2 : Prop :=
  ∀ lam : ℕ, 604 < lam → ∃ c : ℕ, ∀ k : ℕ, ∃ N : ℕ, 2 * lam ≤ N ∧
    ∃ col : (Fin k → Fin (N + 1)) → Fin (c + 1),
    ∃ block : (Fin k → Fin (N + 1)) → Fin ((N + 1) ^ k),
      (∀ u v, col u = col v →
        l1Dist (fun i => ((u i).val : ℤ)) (fun i => ((v i).val : ℤ)) < lam →
        block u = block v) ∧
      (∀ u i,
        (∀ v, col v = col u → block v = block u → lam ≤ (v i).val) ∨
        (∀ v, col v = col u → block v = block u → (v i).val ≤ N - lam))

theorem main : H1 → H2 → OMA.R_mo_37529_R1_H1_R1.H2 := by
  intro h1 h2 lam hlo
  by_cases h : lam ≤ 604
  · exact h1 lam hlo h
  · exact h2 lam (Nat.lt_of_not_ge h)

end OMA.R_mo_37529_R1_H1_R1_H2_R1

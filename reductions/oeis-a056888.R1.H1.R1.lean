import OMAReductions.R_oeis_a056888_R1

/-!
Split H1 at c = 300.
-/

namespace OMA.R_oeis_a056888_R1_H1_R1

open OMA.S_oeis_a056888

def H1 : Prop :=
  ∀ c : ℕ, c ≤ 300 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    c < ((Nat.digits 10 (9 ^ k)).filter (fun x => x != 0)).length

def H2 : Prop :=
  ∀ c : ℕ, 300 < c → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    c < ((Nat.digits 10 (9 ^ k)).filter (fun x => x != 0)).length

theorem main : H1 → H2 → OMA.R_oeis_a056888_R1.H1 := by
  intro h1 h2 c
  by_cases h : c ≤ 300
  · exact h1 c h
  · exact h2 c (Nat.lt_of_not_ge h)

end OMA.R_oeis_a056888_R1_H1_R1

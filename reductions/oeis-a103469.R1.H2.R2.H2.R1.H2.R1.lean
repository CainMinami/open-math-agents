import OMAReductions.R_oeis_a103469_R1_H2_R2_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a103469_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → ∀ hn : 3 < n,
    ∀ c : (OMA.S_oeis_a103469.graph n).ConnectedComponent,
      c ≠ (OMA.S_oeis_a103469.graph n).connectedComponentMk ⟨0, by omega⟩ →
        ∃ v : Fin n,
          (OMA.S_oeis_a103469.graph n).connectedComponentMk v = c ∧
          n < OMA.S_oeis_a103469.step (v.val + 1)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → ∀ hn : 3 < n,
    ∀ c : (OMA.S_oeis_a103469.graph n).ConnectedComponent,
      c ≠ (OMA.S_oeis_a103469.graph n).connectedComponentMk ⟨0, by omega⟩ →
        ∃ v : Fin n,
          (OMA.S_oeis_a103469.graph n).connectedComponentMk v = c ∧
          n < OMA.S_oeis_a103469.step (v.val + 1)

theorem main : H1 → H2 → OMA.R_oeis_a103469_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a103469_R1_H2_R2_H2_R1_H2_R1

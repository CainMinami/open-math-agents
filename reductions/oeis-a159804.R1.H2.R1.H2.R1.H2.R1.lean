import OMAReductions.R_oeis_a159804_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 6002.
-/

namespace OMA.R_oeis_a159804_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 3001 < m → m ≤ 6002 → Odd m →
    ((Finset.Ioc (m ^ 2) (m ^ 2 + m)).filter
      (fun q => m / 2 < q.minFac ∧ (q / q.minFac).Prime)).card ≤
        m / (3 * m.log2)

def H2 : Prop :=
  ∀ m : ℕ, 6002 < m → Odd m →
    ((Finset.Ioc (m ^ 2) (m ^ 2 + m)).filter
      (fun q => m / 2 < q.minFac ∧ (q / q.minFac).Prime)).card ≤
        m / (3 * m.log2)

theorem main : H1 → H2 → OMA.R_oeis_a159804_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 6002
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a159804_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a216539_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 131672.
-/

namespace OMA.R_oeis_a216539_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a216539

def H1 : Prop :=
  ∀ p : ℕ, 65836 < p → p ≤ 131672 → p.Prime → (¬ ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ p.sqrt ∧ ((p+q)/2).Prime) → ∃ t : ℕ, 0 < t ∧ p.sqrt < p-12*t ∧ ∀ ell : ℕ, ell.Prime → ell ≤ p.sqrt → ¬ ell ∣ (p-6*t)*(p-12*t)

def H2 : Prop :=
  ∀ p : ℕ, 131672 < p → p.Prime → (¬ ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ p.sqrt ∧ ((p+q)/2).Prime) → ∃ t : ℕ, 0 < t ∧ p.sqrt < p-12*t ∧ ∀ ell : ℕ, ell.Prime → ell ≤ p.sqrt → ¬ ell ∣ (p-6*t)*(p-12*t)

theorem main : H1 → H2 → OMA.R_oeis_a216539_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 131672
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a216539_R1_H2_R1_H2_R1_H2_R1

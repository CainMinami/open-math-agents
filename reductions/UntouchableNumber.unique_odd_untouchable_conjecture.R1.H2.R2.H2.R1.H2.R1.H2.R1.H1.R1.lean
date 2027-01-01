import OMAReductions.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (858, 1716] at m = 1287.
-/

namespace OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 858 < m → m ≤ 1287 → m % 4 = 3 → (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) →
    ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in

def H2 : Prop :=
  ∀ m : ℕ, 1287 < m → m ≤ 1716 → m % 4 = 3 → (¬ ∃ n, n^2 ≤ (m-1)^3 ∧ ∑ d ∈ n.properDivisors, d = m) →
    ∃ p q, p.Prime ∧ q.Prime ∧ p < q ∧ m = 1+p+q

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in

theorem main : H1 → H2 → OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 1287
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_UntouchableNumber_unique_odd_untouchable_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

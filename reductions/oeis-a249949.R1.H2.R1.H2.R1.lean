import OMAReductions.R_oeis_a249949_R1_H2_R1

/-!
Refine H2 at k = 602.
-/

namespace OMA.R_oeis_a249949_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 301 < k → k ≤ 602 → Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
          (fun n => OMA.S_oeis_a249949.a n = k)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (2 / (3 : ℝ) ^ k))

def H2 : Prop :=
  ∀ k : ℕ, 602 < k → Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter
          (fun n => OMA.S_oeis_a249949.a n = k)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (2 / (3 : ℝ) ^ k))

theorem main : H1 → H2 → OMA.R_oeis_a249949_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 602
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249949_R1_H2_R1_H2_R1

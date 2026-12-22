import OMAReductions.R_oeis_a269420_R1

namespace OMA.R_oeis_a269420_R1_H2_R1

open OMA.S_oeis_a269420

/-- Bridge: natural density `1` of the integer gap bound `q - p < 4 * (Nat.log 3 q)^2` along
`endpoint k` implies natural density `1` of `goodCount N`. -/
def H1 : Prop :=
  (by
    classical
    exact Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter fun k =>
          ∃ p, Adjacent p (endpoint k) ∧ endpoint k - p < 4 * Nat.log 3 (endpoint k) ^ 2).card : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds 1)) →
  Filter.Tendsto (fun N : ℕ => (goodCount N : ℝ) / N) Filter.atTop (nhds 1)

/-- Integer `Nat.log 3` core of Kourbatov's `3 (mod 8)` record-gap conjecture. -/
def H2 : Prop := by
  classical
  exact Filter.Tendsto
    (fun N : ℕ =>
      (((Finset.range N).filter fun k =>
        ∃ p, Adjacent p (endpoint k) ∧ endpoint k - p < 4 * Nat.log 3 (endpoint k) ^ 2).card : ℝ) /
        (N : ℝ))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → OMA.R_oeis_a269420_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a269420_R1_H2_R1

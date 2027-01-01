import OMAReductions.R_oeis_a002049_R1

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A002049 and https://oeis.org/A002048
-- For the membership characterization behind the rank formula see also
-- the lemma omitted in proofs/oeis-a002049.R1.H2.lean (LTS Wiki 4754798).

namespace OMA.R_oeis_a002049_R1_H1_R1

open OMA.S_oeis_a002049 Filter Finset
open scoped Classical

/-- The exact rank of a greedy term in the complement of the block sums. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsSegmented s → ∀ n : ℕ,
    ((Icc 1 (s n)).filter fun x => ∀ i j, i < j → blockSum s i j ≠ x).card = n + 1

/-- Invert a counting asymptotic along a sequence of exact ranks. -/
def H2 : Prop :=
  ∀ s C : ℕ → ℕ, Function.Injective s → (∀ n, C (s n) = n + 1) →
    Tendsto (fun x : ℕ => (C x : ℝ) * Real.log x /
      ((x : ℝ) * Real.log (Real.log x))) atTop (nhds 1) →
    Tendsto (fun n : ℕ => (s n : ℝ) * Real.log (Real.log n) /
      ((n : ℝ) * Real.log n)) atTop (nhds 1)

/-- Sum a pointwise estimate, independently of any greedy structure. -/
def H3 : Prop :=
  ∀ s : ℕ → ℕ,
    Tendsto (fun n : ℕ => (s n : ℝ) * Real.log (Real.log n) /
      ((n : ℝ) * Real.log n)) atTop (nhds 1) →
    Tendsto (fun n : ℕ => ((∑ k ∈ range n, s k : ℕ) : ℝ) /
      ((1 / 2) * (n : ℝ)^2 * Real.log n / Real.log (Real.log n))) atTop (nhds 1)

/-- The open density problem counts each omitted positive value once. -/
def H4 : Prop :=
  ∀ s : ℕ → ℕ, IsSegmented s →
    let C := fun B : ℕ =>
      ((Icc 1 B).filter fun x => ∀ i j, i < j → blockSum s i j ≠ x).card
    Tendsto (fun x : ℕ => (C x : ℝ) * Real.log x /
      ((x : ℝ) * Real.log (Real.log x))) atTop (nhds 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002049_R1.H1 := by
  intro rank inverse sumEstimate density s inj hs
  let C := fun B : ℕ =>
    ((Icc 1 B).filter fun x => ∀ i j, i < j → blockSum s i j ≠ x).card
  exact sumEstimate s (inverse s C inj (rank s hs) (density s hs))

end OMA.R_oeis_a002049_R1_H1_R1

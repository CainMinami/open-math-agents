import OMAReductions.R_oeis_a356591_R1

namespace OMA.R_oeis_a356591_R1_H2_R1

open OMA.S_oeis_a356591 Filter

/-- Bridge from unbounded even count and odd-to-even ratio limit `φ` to relative odd density
`φ / (φ + 1) = φ⁻¹`. -/
def H1 : Prop :=
  (Tendsto (fun N : ℕ => ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ)) atTop atTop ∧
   Tendsto
     (fun N : ℕ =>
       ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ))
     atTop (nhds Real.goldenRatio)) →
  Tendsto
    (fun N : ℕ => ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard)
    atTop (nhds (Real.goldenRatio⁻¹))

/-- Odd-to-even golden-ratio asymptotic core for `A356591`. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ => ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ)) atTop atTop ∧
  Tendsto
    (fun N : ℕ =>
      ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ))
    atTop (nhds Real.goldenRatio)

theorem main : H1 → H2 → OMA.R_oeis_a356591_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a356591_R1_H2_R1

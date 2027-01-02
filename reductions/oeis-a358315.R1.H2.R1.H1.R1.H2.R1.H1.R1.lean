import OMAReductions.R_oeis_a358315_R1_H2_R1_H1_R1_H2_R1

/-!
Group primes by their exact free-orbit count. On a fixed finite
range of counts, point frequencies determine the mean. A uniform
bound at order 302 controls all discarded terms through order 301.
The arithmetic inputs are separate point frequencies and a growth
estimate. The lower counts do not enter this band of moments.
-/

namespace OMA.R_oeis_a358315_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Filter Finset Topology

/-- Shifted binomial transform of the Poisson weights. -/
def H1 : Prop :=
  ∀ r : ℕ, Tendsto (fun T : ℕ => ∑ k ∈ range T, ((k+r).choose r : ℝ) *
    (Real.exp (-(1/6:ℝ)) * (1/6:ℝ)^(k+r) / (k+r).factorial))
    atTop (𝓝 ((1/6:ℝ)^r / r.factorial))

/-- A uniform power bound permits passage from fixed frequencies
to the binomial moment one or more orders below it. -/
def H2 : Prop :=
  ∀ (A : ℕ → Finset ℕ) (f : ℕ → ℕ) (r d : ℕ) (P : ℕ → ℝ) (L : ℝ), r < d →
    (∀ k : ℕ, Tendsto (fun N => (((A N).filter (fun p => f p = k+r)).card:ℝ) /
      (A N).card) atTop (𝓝 (P k))) →
    (∃ C : ℝ, ∀ N, (∑ p ∈ A N, (f p:ℝ)^d) / (A N).card ≤ C) →
    Tendsto (fun T : ℕ => ∑ k ∈ range T, ((k+r).choose r : ℝ) * P k) atTop (𝓝 L) →
    Tendsto (fun N => (∑ p ∈ A N, ((f p).choose r : ℝ)) / (A N).card) atTop (𝓝 L)

/-- Frequencies of fixed large free-orbit counts. -/
def H3 : Prop :=
  let A := fun N => (range (N+1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)
  let f := fun p : ℕ => ((Icc 1 (p - 2)).filter (fun x : ℕ =>
      (p : ℤ) ^ 2 ∣ ((x : ℤ) + 1) ^ p - (x : ℤ) ^ p - 1 ∧
      ¬ (p : ℤ) ∣ (x : ℤ)^2 + (x : ℤ) + 1 ∧
      x ≠ 1 ∧ x ≠ p - 2 ∧ (2 * x + 1) % p ≠ 0)).card / 6
  ∀ k : ℕ, 151 < k → Tendsto (fun N =>
    (((A N).filter (fun p => f p = k)).card:ℝ) / (A N).card)
    atTop (𝓝 (Real.exp (-(1/6:ℝ)) * (1/6:ℝ)^k / k.factorial))

/-- One bound on the aggregate contribution of large orbit counts. -/
def H4 : Prop :=
  let A := fun N => (range (N+1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)
  let f := fun p : ℕ => ((Icc 1 (p - 2)).filter (fun x : ℕ =>
      (p : ℤ) ^ 2 ∣ ((x : ℤ) + 1) ^ p - (x : ℤ) ^ p - 1 ∧
      ¬ (p : ℤ) ∣ (x : ℤ)^2 + (x : ℤ) + 1 ∧
      x ≠ 1 ∧ x ≠ p - 2 ∧ (2 * x + 1) % p ≠ 0)).card / 6
  ∃ C : ℝ, ∀ N, (∑ p ∈ A N, (f p:ℝ)^302) / (A N).card ≤ C

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a358315_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro law transfer freq bound r lo _ hi
  let A := fun N => (range (N+1)).filter (fun p : ℕ => p.Prime ∧ p % 3 = 1)
  let f := fun p : ℕ => ((Icc 1 (p - 2)).filter (fun x : ℕ =>
      (p : ℤ) ^ 2 ∣ ((x : ℤ) + 1) ^ p - (x : ℤ) ^ p - 1 ∧
      ¬ (p : ℤ) ∣ (x : ℤ)^2 + (x : ℤ) + 1 ∧
      x ≠ 1 ∧ x ≠ p - 2 ∧ (2 * x + 1) % p ≠ 0)).card / 6
  exact transfer A f r 302 (fun k => Real.exp (-(1/6:ℝ)) * (1/6:ℝ)^(k+r) / (k+r).factorial)
    _ (by omega) (fun k => freq (k+r) (by omega)) bound (law r)

end OMA.R_oeis_a358315_R1_H2_R1_H1_R1_H2_R1_H1_R1

import OMAReductions.R_oeis_a005669_R2

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A005669
-- Use @kumagi's infinitude lemma in the parent to invert the count
-- at each successive record, including the first gap from 2 to 3.

namespace OMA.R_oeis_a005669_R2_H2_R1
open OMA.S_oeis_a005669 Filter Topology Finset
open scoped Classical

/-- Interpolate a monotone logarithmic count between powers of two. -/
def H1 : Prop :=
  ∀ C : ℕ → ℕ, Monotone C →
    Tendsto (fun m : ℕ => (C (2^m) : ℝ) / (m * Real.log 2)) atTop (𝓝 2) →
    Tendsto (fun x : ℕ => (C x : ℝ) / Real.log x) atTop (𝓝 2)

/-- Linear growth implies a quadratic partial sum, also on square prefixes. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ,
    Tendsto (fun j : ℕ => f j / ((j : ℝ) + 1)) atTop (𝓝 (1 / 2)) →
    Tendsto (fun k : ℕ => (∑ j ∈ range (k ^ 2), f j) /
      ((k : ℝ) ^ 2) ^ 2) atTop (𝓝 (1 / 4))

/-- Number-theoretic input on a fixed grid. Count record gaps by their
starting primes, so the right endpoint may exceed the cutoff. -/
def H3 : Prop :=
  Tendsto (fun m : ℕ =>
    (Nat.count IsRecordGap (Nat.primeCounting (2^m)) : ℝ) / (m * Real.log 2))
    atTop (𝓝 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005669_R2.H2 := by
  intro interp average grid
  let r := Nat.nth IsRecordGap
  let p := fun j => Nat.nth Nat.Prime (r j)
  let C := fun x => Nat.count IsRecordGap (Nat.primeCounting x)
  have hmono : Monotone C :=
    (Nat.count_monotone IsRecordGap).comp Nat.monotone_primeCounting
  have hi := OMA.R_oeis_a005669_R2.records_infinite
  have hp : Tendsto p atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.comp
      (Nat.nth_strictMono hi).tendsto_atTop
  have hc (j : ℕ) : C (p j) = j + 1 := by
    have hπ : Nat.primeCounting (p j) = r j + 1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime _
    unfold C
    rw [hπ]
    exact Nat.count_nth_succ_of_infinite hi j
  apply average (fun j => Real.log (p j : ℝ))
  have h := ((interp C hmono grid).comp hp).inv₀ (by norm_num)
  simpa only [Function.comp_def, hc, Nat.cast_add, Nat.cast_one, inv_div,
    one_div] using h

end OMA.R_oeis_a005669_R2_H2_R1

import OMAReductions.R_oeis_a342877_R2

-- Credit: @thatoneguy006
-- Source: https://oeis.org/A342877
-- Based on the gap comparison of @kkvirani in
-- https://github.com/lefttosolve2/open-math-agents/blob/fbd60ec9b4a51ccb64e431a30d9ad19c617ac0f4/reductions/oeis-a342877.R2.lean

namespace OMA.R_oeis_a342877_R2_H2_R1
open Filter Finset OMA.S_oeis_a342877
open scoped Topology Classical

/-- The running mean is asymptotic to log p by the prime number theorem.
Here p is the prime just before the gap being tested. -/
def H1 : Prop :=
  ∀ᶠ i : ℕ in atTop, (9:ℝ)/10 * Real.log (Nat.nth Nat.Prime (i - 2)) ≤ (avg (i - 1) : ℝ)

/-- Fourth-order Bonferroni bound on an arbitrary finite sample.
For a positive count b the pointwise bound is choose (b-1) 4. -/
def H2 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ),
    let T (k : ℕ) := ∑ i ∈ s, ((f i).choose k : ℝ)
    ((s.filter fun i => f i = 0).card : ℝ) ≤ (s.card : ℝ) - T 1 + T 2 - T 3 + T 4

/-- Once the mean dominates the window length, an increase forces
the window to be empty. Charge the exceptional indices to the cutoff M. -/
def H3 : Prop :=
  let p (i : ℕ) := Nat.nth Nat.Prime (i - 2)
  let f (i : ℕ) := Nat.primeCounting (p i + ⌊(9:ℝ)/10 * Real.log (p i)⌋₊) -
    Nat.primeCounting (p i)
  ∀ M : ℕ, (∀ i ≥ M, (9:ℝ)/10 * Real.log (p i) ≤ (avg (i - 1) : ℝ)) →
    ∀ n : ℕ, ((Icc 3 n).filter fun i =>
      avg (i - 1) < (Nat.nth Nat.Prime (i - 1) : ℚ) - (p i : ℚ)).card ≤
        M + ((Icc 3 n).filter fun i => f i = 0).card

/-- The conjectural input. Only four average counts of prime tuples
are needed. Additional primes inside a window are allowed, and no
convergence of the entire distribution of prime gaps is assumed. -/
def H4 : Prop :=
  let p (i : ℕ) := Nat.nth Nat.Prime (i - 2)
  let f (i : ℕ) := Nat.primeCounting (p i + ⌊(9:ℝ)/10 * Real.log (p i)⌋₊) -
    Nat.primeCounting (p i)
  ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
    Tendsto (fun n : ℕ => (∑ i ∈ Icc 3 n, ((f i).choose k : ℝ)) / n)
      atTop (𝓝 (((9:ℝ)/10)^k / k.factorial))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a342877_R2.H2 := by
  intro hp hb he ht L hL
  let p (i : ℕ) := Nat.nth Nat.Prime (i - 2)
  let f (i : ℕ) := Nat.primeCounting (p i + ⌊(9:ℝ)/10 * Real.log (p i)⌋₊) -
    Nat.primeCounting (p i)
  let T (k n : ℕ) := ∑ i ∈ Icc 3 n, ((f i).choose k : ℝ)
  let C (k : ℕ) := ((9:ℝ)/10)^k / k.factorial
  obtain ⟨M, hM⟩ := eventually_atTop.1 hp
  have hB : Tendsto (fun n : ℕ =>
      M / (n : ℝ) + 1 - T 1 n / n + T 2 n / n - T 3 n / n + T 4 n / n)
      atTop (𝓝 (0 + 1 - C 1 + C 2 - C 3 + C 4)) :=
    (((((tendsto_const_div_atTop_nhds_zero_nat (M:ℝ)).add tendsto_const_nhds).sub
      (ht 1 (by decide) (by decide))).add (ht 2 (by decide) (by decide))).sub
      (ht 3 (by decide) (by decide))).add (ht 4 (by decide) (by decide))
  have bound : L ≤ 0 + 1 - C 1 + C 2 - C 3 + C 4 := by
    refine le_of_tendsto_of_tendsto hL hB ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hc : ((Icc 3 n).card : ℝ) ≤ n := by
      exact_mod_cast (show (Icc 3 n).card ≤ n by rw [Nat.card_Icc]; omega)
    have ha : ((((Icc 3 n).filter fun i =>
        avg (i - 1) < (Nat.nth Nat.Prime (i - 1) : ℚ) - (p i : ℚ)).card : ℝ)) ≤
        (M : ℝ) + (((Icc 3 n).filter fun i => f i = 0).card : ℝ) := by
      exact_mod_cast he M hM n
    have hz : (((Icc 3 n).filter fun i => f i = 0).card : ℝ) ≤
        ((Icc 3 n).card : ℝ) - T 1 n + T 2 n - T 3 n + T 4 n := hb (Icc 3 n) f
    have hsum := ha.trans (add_le_add_right hz (M : ℝ))
    refine (div_le_div_of_nonneg_right hsum hn'.le).trans ?_
    simp only [add_div, sub_div]
    linarith [((div_le_one hn').2 hc)]
  exact lt_of_le_of_lt bound (by norm_num [C, Nat.factorial])

end OMA.R_oeis_a342877_R2_H2_R1

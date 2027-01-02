import OMAStatements.S_oeis_a092645

/-!
# A092645 from frequencies of homogeneous prime blocks

Source: https://oeis.org/A092645 (Charles R. Greathouse IV's conjecture)
Statement: @Dugongue
Credit: @thatoneguy006

C n r s counts starts of r primes that are all one modulo four, with
the cutoff applied at offset s. Extending to the right keeps the cutoff
at offset 3. Extending to the left changes the start and puts it at
offset 4. Both extensions together have length six, still with offset 4.
This keeps the prime after a run available to test maximality even if
that prime itself lies beyond the cutoff. The distribution of the
homogeneous blocks is the open analytic input.
-/

namespace OMA.R_oeis_a092645_R1

open Filter OMA.S_oeis_a092645
open scoped Topology

/-- Subtract the two extensions and add back their intersection. -/
def H1 : Prop :=
  let C := fun n r s : ℕ => (({k : ℕ | Nat.nth Nat.Prime (k+s) < 10^n ∧
    ∀ j < r, Nat.nth Nat.Prime (k+j) % 4 = 1}.ncard) : ℝ)
  ∀ n : ℕ, (a n : ℝ) = C n 4 3 - C n 5 3 - C n 5 4 + C n 6 4

/-- Moving the tested prime one place right loses at most one start. -/
def H2 : Prop :=
  let C := fun n r s : ℕ => (({k : ℕ | Nat.nth Nat.Prime (k+s) < 10^n ∧
    ∀ j < r, Nat.nth Nat.Prime (k+j) % 4 = 1}.ncard) : ℝ)
  ∀ n r s : ℕ, C n r (s+1) ≤ C n r s ∧ C n r s ≤ C n r (s+1) + 1

/-- A single exceptional start has vanishing normalized weight. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * Real.log 10 / (10 : ℝ)^n) atTop (𝓝 0)

/-- Only blocks of lengths four to six, with the usual last-prime cutoff. -/
def H4 : Prop :=
  let C := fun n r s : ℕ => (({k : ℕ | Nat.nth Nat.Prime (k+s) < 10^n ∧
    ∀ j < r, Nat.nth Nat.Prime (k+j) % 4 = 1}.ncard) : ℝ)
  let w := fun n : ℕ => (n : ℝ) * Real.log 10 / (10 : ℝ)^n
  ∀ r : ℕ, 4 ≤ r → r ≤ 6 →
    Tendsto (fun n => C n r (r-1) * w n) atTop (𝓝 (1 / (2 : ℝ)^r))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a092645.main := by
  intro count shift small freq
  let C := fun n r s : ℕ => (({k : ℕ | Nat.nth Nat.Prime (k+s) < 10^n ∧
    ∀ j < r, Nat.nth Nat.Prime (k+j) % 4 = 1}.ncard) : ℝ)
  let w := fun n : ℕ => (n : ℝ) * Real.log 10 / (10 : ℝ)^n
  have wpos (n : ℕ) : 0 ≤ w n := by
    unfold w
    positivity
  have move (r s : ℕ) (L : ℝ)
      (h : Tendsto (fun n => C n r (s+1) * w n) atTop (𝓝 L)) :
      Tendsto (fun n => C n r s * w n) atTop (𝓝 L) := by
    have lim : Tendsto (fun n => C n r (s+1) * w n + w n) atTop (𝓝 L) := by
      simpa only [add_zero] using h.add (show Tendsto w atTop (𝓝 0) from small)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h lim ?_ ?_
    · intro n
      exact mul_le_mul_of_nonneg_right (shift n r s).1 (wpos n)
    · intro n
      simpa only [add_mul, one_mul] using
        mul_le_mul_of_nonneg_right (shift n r s).2 (wpos n)
  have c4 : Tendsto (fun n => C n 4 3 * w n) atTop (𝓝 (1 / (2 : ℝ)^4)) :=
    freq 4 (by decide) (by decide)
  have c5 : Tendsto (fun n => C n 5 4 * w n) atTop (𝓝 (1 / (2 : ℝ)^5)) :=
    freq 5 (by decide) (by decide)
  have c6 : Tendsto (fun n => C n 6 5 * w n) atTop (𝓝 (1 / (2 : ℝ)^6)) :=
    freq 6 (by decide) (by decide)
  have combined := (((c4.sub (move 5 3 _ c5)).sub c5).add (move 6 4 _ c6)).const_mul (64 : ℝ)
  rw [show (64 : ℝ) * (1 / 2^4 - 1 / 2^5 - 1 / 2^5 + 1 / 2^6) = 1 by norm_num] at combined
  apply Asymptotics.isEquivalent_of_tendsto_one
  refine combined.congr' ?_
  filter_upwards with n
  change 64 * (C n 4 3 * w n - C n 5 3 * w n - C n 5 4 * w n + C n 6 4 * w n) =
    (a n : ℝ) / ((10 : ℝ)^n / (64 * Real.log 10 * (n : ℝ)))
  have hn : (a n : ℝ) = C n 4 3 - C n 5 3 - C n 5 4 + C n 6 4 := count n
  rw [hn, div_div_eq_mul_div]
  unfold w
  ring

end OMA.R_oeis_a092645_R1

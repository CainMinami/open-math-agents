import OMAStatements.S_oeis_a362006

/-!
# Two integer tests for the Taylor cutoff in A362006

Source: https://oeis.org/A362006, second conjecture of Luca Onnis.

The numerator P(k) is k! times the partial sum through degree k.
At every degree k ≥ 3n, adding half the last term to the partial sum
gives a nonincreasing upper bound for exp(n). Thus an integer remainder
test at k certifies the floor, even if the partial sum is an integer.

Use k = 10n² to separate two issues. H1 asks that the integer quotient
not change between the linear and quadratic cutoffs. H2 asks only for
clearance at the quadratic cutoff, where the last term decays much
faster. Neither test uses real arithmetic. The lemma `stable` shows that
H1 is necessary for the original bound.
-/

-- Credit: @winsid96

namespace OMA.R_oeis_a362006_R2

open Finset Filter

/-- No integer crossing between the two rational partial sums. -/
def H1 : Prop :=
  ∀ (n : ℕ) (P : ℕ → ℕ), P 0 = 1 →
    (∀ k, P (k + 1) = (k + 1) * P k + n ^ (k + 1)) →
    P (10 * n * n) / (10 * n * n).factorial = P (3 * n) / (3 * n).factorial

/-- At the quadratic cutoff, the gap to the next integer exceeds half
of the last term. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P : ℕ → ℕ), P 0 = 1 →
    (∀ k, P (k + 1) = (k + 1) * P k + n ^ (k + 1)) →
    2 * (P (10 * n * n) % (10 * n * n).factorial) + n ^ (10 * n * n) < 2 * (10 * n * n).factorial

lemma scaledSum (n : ℕ) (P : ℕ → ℕ) (h0 : P 0 = 1)
    (step : ∀ k, P (k + 1) = (k + 1) * P k + n ^ (k + 1)) (k : ℕ) :
    (∑ i ∈ range (k + 1), (n : ℝ) ^ i / (i.factorial : ℝ)) =
      (P k : ℝ) / (k.factorial : ℝ) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [sum_range_succ, ih, step, Nat.factorial_succ]
    push_cast
    have hf : (0 : ℝ) < k.factorial := by positivity
    field_simp

lemma quotientFloor (p d : ℕ) (hd : 0 < d) :
    ⌊(p : ℝ) / (d : ℝ)⌋ = ((p / d : ℕ) : ℤ) := by
  have pos : (0 : ℝ) < d := by exact_mod_cast hd
  have eq : (p % d : ℕ) + (d : ℝ) * ((p / d : ℕ) : ℝ) = p := by
    exact_mod_cast Nat.mod_add_div p d
  have lo : (0 : ℝ) ≤ (p % d : ℕ) := by positivity
  have hi : ((p % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt p hd
  rw [Int.floor_eq_iff, le_div_iff₀ pos, div_lt_iff₀ pos]
  rw [Int.cast_natCast]
  constructor <;> linarith

/-- From degree 3n onward each new term is at most a third of the old one. -/
lemma nextTerm (n k : ℕ) (h : 3 * n ≤ k) :
    3 * ((n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤
      (n : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hf : (0 : ℝ) < k.factorial := by positivity
  have hn : 3 * (n : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 3 * n ≤ k + 1 by omega)
  have hmul := mul_le_mul_of_nonneg_left hn (show 0 ≤ (n : ℝ) ^ k by positivity)
  field_simp
  linarith only [hmul]

lemma upper (n m : ℕ) (hm : 3 * n ≤ m) :
    Real.exp (n : ℝ) ≤ (∑ i ∈ range (m + 1), (n : ℝ) ^ i / (i.factorial : ℝ)) +
      (n : ℝ) ^ m / (m.factorial : ℝ) / 2 := by
  let t (i : ℕ) := (n : ℝ) ^ i / (i.factorial : ℝ)
  let B (k : ℕ) := (∑ i ∈ range (k + 1), t i) + t k / 2
  have dec (k : ℕ) (hk : m ≤ k) : B k ≤ B m := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      refine le_trans ?_ ih
      have r : 3 * t (k + 1) ≤ t k := nextTerm n k (hm.trans hk)
      unfold B
      rw [sum_range_succ]
      linarith only [r]
  have series : HasSum t (Real.exp (n : ℝ)) := by
    simpa [Real.exp_eq_exp_ℝ, t] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (n : ℝ))
  apply le_of_tendsto series.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (m + 1)] with j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have pos : 0 ≤ t k / 2 := by
    unfold t
    positivity
  exact (le_add_of_nonneg_right pos).trans (dec k (by omega))

/-- Any index with sufficient remainder clearance certifies the exact floor. -/
lemma certify (n m : ℕ) (P : ℕ → ℕ) (h0 : P 0 = 1)
    (step : ∀ k, P (k + 1) = (k + 1) * P k + n ^ (k + 1)) (hm : 3 * n ≤ m)
    (gap : 2 * (P m % m.factorial) + n ^ m < 2 * m.factorial) :
    ⌊Real.exp (n : ℝ)⌋ = ((P m / m.factorial : ℕ) : ℤ) := by
  have lo := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) (m + 1)
  have hi := upper n m hm
  rw [scaledSum n P h0 step m] at lo hi
  have pos : (0 : ℝ) < m.factorial := by positivity
  have eq : ((P m % m.factorial : ℕ) : ℝ) +
      (m.factorial : ℝ) * ((P m / m.factorial : ℕ) : ℝ) = P m := by
    exact_mod_cast Nat.mod_add_div (P m) m.factorial
  have hg : 2 * ((P m % m.factorial : ℕ) : ℝ) + (n : ℝ) ^ m <
      2 * (m.factorial : ℝ) := by exact_mod_cast gap
  apply Int.floor_eq_iff.mpr
  constructor
  · refine le_trans ?_ lo
    rw [Int.cast_natCast, le_div_iff₀ pos]
    have hr : (0 : ℝ) ≤ (P m % m.factorial : ℕ) := by positivity
    linarith only [hr, eq]
  · refine lt_of_le_of_lt hi ?_
    rw [Int.cast_natCast]
    field_simp
    linarith only [eq, hg]

/-- A successful witness at or before 3n forces every later quotient
to equal the quotient at 3n. -/
lemma stable (n m k : ℕ) (P : ℕ → ℕ) (h0 : P 0 = 1)
    (step : ∀ i, P (i + 1) = (i + 1) * P i + n ^ (i + 1)) (hm : m ≤ 3 * n) (hk : 3 * n ≤ k)
    (hit : ⌊Real.exp (n : ℝ)⌋ =
      ⌊∑ i ∈ range (m + 1), (n : ℝ) ^ i / (i.factorial : ℝ)⌋) :
    P k / k.factorial = P (3 * n) / (3 * n).factorial := by
  let S (r : ℕ) := ∑ i ∈ range (r + 1), (n : ℝ) ^ i / (i.factorial : ℝ)
  have mono : Monotone S := by
    intro i j hij
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hij))
      (fun _ _ _ => by positivity)
  have floor (r : ℕ) (hr : m ≤ r) :
      ((P r / r.factorial : ℕ) : ℤ) = ⌊Real.exp (n : ℝ)⌋ := by
    rw [← quotientFloor _ _ (Nat.factorial_pos _), ← scaledSum n P h0 step r]
    apply le_antisymm
    · exact Int.floor_mono (Real.sum_le_exp_of_nonneg (by positivity) _)
    · rw [hit]
      exact Int.floor_mono (mono hr)
  exact_mod_cast (floor k (hm.trans hk)).trans (floor _ hm).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362006.main := by
  intro h₁ h₂ n
  let P : ℕ → ℕ := Nat.rec 1 (fun k p => (k + 1) * p + n ^ (k + 1))
  have step (k : ℕ) : P (k + 1) = (k + 1) * P k + n ^ (k + 1) := rfl
  have hm : 3 * n ≤ 10 * n * n := by
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
  refine ⟨3 * n, le_rfl, ?_⟩
  rw [scaledSum n P rfl step, quotientFloor _ _ (Nat.factorial_pos _),
    ← h₁ n P rfl step]
  exact certify n _ P rfl step hm (h₂ n P rfl step)

end OMA.R_oeis_a362006_R2

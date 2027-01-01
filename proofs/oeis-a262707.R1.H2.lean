import OMAReductions.R_oeis_a262707_R1
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.PSeries

-- Credit: @charlesbreeze
-- Credit: @thatoneguy006 for the reduction, @gblacher2 for the statement.
-- Source: https://oeis.org/A262707 (Zhi-Wei Sun)
-- Use Schlömilch condensation at the square indices of the prime sequence.
-- No quantitative prime number theorem is needed.

open Filter Finset

private lemma gap_comparison {P Q j : ℝ} (hP : 0 ≤ P) (h : P + 1 ≤ Q)
    (hj : 1 ≤ j) (hQ : j^2 ≤ Q) :
    (2*j+1) * (1/Q) ≤ 6 * (Real.sqrt Q - Real.sqrt P) := by
  have pos : 0 < Q := by linarith
  have hv := Real.sqrt_nonneg Q
  have v := Real.sq_sqrt pos.le
  have u := Real.sq_sqrt hP
  have jv := (Real.le_sqrt (by linarith : 0 ≤ j) pos.le).mpr hQ
  have gap : 1 ≤ 2 * Real.sqrt Q * (Real.sqrt Q - Real.sqrt P) := by
    nlinarith [sq_nonneg (Real.sqrt Q - Real.sqrt P)]
  rw [← mul_div_assoc, mul_one, div_le_iff₀ pos]
  nlinarith only [hj, jv, mul_le_mul_of_nonneg_left gap hv,
    congrArg (fun x : ℝ => x * (Real.sqrt Q - Real.sqrt P)) v]

theorem OMA.solution : OMA.R_oeis_a262707_R1.H2 := by
  let p := Nat.nth Nat.Prime
  let f : ℕ → ℝ := fun i => 1 / (p i : ℝ)
  let s : ℕ → ℕ := fun i => (i+2)^2
  let d : ℕ → ℝ := fun i => Real.sqrt (p (s i) : ℝ) - Real.sqrt (p (s i - 1) : ℝ)
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprime (i) : 0 < (p i : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime i).pos
  have div : ¬ Summable f := by
    intro h
    let r : Nat.Primes → ℕ := fun q => Nat.count Nat.Prime q.val
    have hr (q : Nat.Primes) : p (r q) = q.val := Nat.nth_count q.property
    have hinj : Function.Injective r := by
      intro a b hab
      exact Subtype.ext ((hr a).symm.trans ((congrArg p hab).trans (hr b)))
    apply Nat.Primes.not_summable_one_div
    simpa only [Function.comp_def, f, hr] using h.comp_injective hinj
  have inc : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact Nat.pow_lt_pow_left (by omega : i+2 < i+1+2) (by decide : 2 ≠ 0)
  have bd : SuccDiffBounded 2 s := by
    intro i
    simp only [s, nsmul_eq_mul, Nat.cast_id]
    ring_nf
    omega
  have mono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n _ h
    exact one_div_le_one_div_of_le (hprime m) (by exact_mod_cast hp.monotone h)
  have pos (i : ℕ) : 0 ≤ f i := one_div_nonneg.mpr (hprime i).le
  have ds : ¬ Summable d := by
    intro hd
    apply div
    apply (summable_schlomilch_iff_of_nonneg pos mono
      (show ∀ i, 0 < s i from fun i => by unfold s; positivity) inc (by decide : 2 ≠ 0) bd).mp
    refine Summable.of_nonneg_of_le ?_ ?_ (hd.mul_left (6 : ℝ))
    · intro i
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (inc i.lt_succ_self).le)) (pos _)
    · intro i
      have hsi : 0 < s i := by unfold s; positivity
      have hlt := hp (show s i - 1 < s i by omega)
      have he : (s (i+1) : ℝ) - s i = 2*((i:ℝ)+2)+1 := by
        dsimp [s]
        push_cast
        ring
      rw [he]
      apply gap_comparison (hprime _).le
      · exact_mod_cast Nat.succ_le_of_lt hlt
      · linarith [Nat.cast_nonneg (α := ℝ) i]
      · have hbound : (s i : ℝ) ≤ p (s i) := by
          exact_mod_cast (Nat.le_trans (Nat.le_add_right (s i) 2) (Nat.add_two_le_nth_prime (s i)))
        simpa [s] using hbound
  have dn (i) : 0 ≤ d i := sub_nonneg.mpr (Real.sqrt_le_sqrt
    (by exact_mod_cast hp.monotone (Nat.sub_le (s i) 1)))
  intro C
  exact eventually_atTop.1 (((not_summable_iff_tendsto_nat_atTop_of_nonneg dn).mp ds).eventually
    (eventually_gt_atTop C))

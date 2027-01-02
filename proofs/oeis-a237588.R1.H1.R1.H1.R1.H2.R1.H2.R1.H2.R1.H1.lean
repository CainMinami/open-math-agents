import OMAReductions.R_oeis_a237588_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a237588.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

The odd squares in the window divisible by `3` are `729` and `1089`.
-/

namespace P_oeis_a237588_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

/-- Sum of the divisors `i ≤ k` of `n`, by plain recursion so that the kernel can run it. -/
def sd (n k : ℕ) : ℕ :=
  Nat.rec 0 (fun i s => cond (Nat.beq (n % (i + 1)) 0) (s + (i + 1)) s) k

lemma sd_succ (n k : ℕ) :
    sd n (k + 1) = cond (Nat.beq (n % (k + 1)) 0) (sd n k + (k + 1)) (sd n k) := rfl

lemma sd_eq (n k : ℕ) : sd n k = ∑ i ∈ Finset.range k, if (1 + i) ∣ n then 1 + i else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sd_succ, Finset.sum_range_succ, ← ih, Nat.add_comm 1 k]
    by_cases h : (k + 1) ∣ n
    · have : Nat.beq (n % (k + 1)) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd h
      rw [this, if_pos h]; rfl
    · have : Nat.beq (n % (k + 1)) 0 = false := by
        rw [Bool.eq_false_iff]; intro hh
        rw [Nat.beq_eq] at hh
        exact h (Nat.dvd_of_mod_eq_zero hh)
      rw [this, if_neg h]; rfl

lemma sum_divisors (n : ℕ) : ∑ d ∈ n.divisors, d = sd n n := by
  rw [sd_eq, Nat.divisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range]
  rfl



end P_oeis_a237588_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a237588_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro n h1 h2 ho _ ⟨r, rfl⟩ h3 _ _ _ h
  have hr1 : 24 < r := by nlinarith
  have hr2 : r < 35 := by nlinarith
  have h4 : r = 27 ∨ r = 33 := by
    have h5 : 3 ∣ r := (Nat.Prime.dvd_mul Nat.prime_three).1 h3 |>.elim id id
    have h6 : Odd r := (Nat.odd_mul.1 ho).1
    obtain ⟨j, rfl⟩ := h6
    omega
  unfold OMA.S_oeis_a237588.a at h
  rw [ArithmeticFunction.sigma_one_apply, P_oeis_a237588_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.sum_divisors] at h
  rcases h4 with rfl | rfl
  · have : P_oeis_a237588_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.sd (27 * 27) (27 * 27) = 1093 := by decide +kernel
    rw [this] at h; norm_num at h
  · have : P_oeis_a237588_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.sd (33 * 33) (33 * 33) = 1729 := by decide +kernel
    rw [this] at h; norm_num at h

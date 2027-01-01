import OMAReductions.R_oeis_a215699_c2_R1

/-!
Split the prime count into a square-root test and a restriction on the
residue classes of possible prime divisors. The logarithmic integral
is removed separately. This leaves a density estimate for survivors
of a sieve involving only the prime 2 and primes congruent to 1 mod 1024.
-/

namespace OMA.R_oeis_a215699_c2_R1_H1_R1

open OMA.S_oeis_a215699_c2 Filter
open scoped Topology

def H1 : Prop :=
  ∀ b : ℕ, 1 < b →
    ((1 + b ^ 512).Prime ↔ ∀ p : ℕ, p.Prime → p ≤ b ^ 256 → ¬ p ∣ 1 + b ^ 512)

def H2 : Prop :=
  ∀ b p : ℕ, p.Prime → p ∣ 1 + b ^ 512 → p = 2 ∨ 1024 ∣ p - 1

def H3 : Prop :=
  Tendsto (fun x : ℝ => li x / (x / Real.log x)) atTop (𝓝 1)

def H4 : Prop :=
  ∃ c : ℝ, |c - 146271 / 10 ^ 7| ≤ 1 / 10 ^ 7 ∧
    Tendsto
      (fun n : ℕ => (((Finset.Icc 2 (10 ^ n - 1)).filter fun b : ℕ =>
        ((Finset.Icc 2 (b ^ 256)).filter fun p =>
          p.Prime ∧ (p = 2 ∨ 1024 ∣ p - 1) ∧ p ∣ 1 + b ^ 512) = ∅).card : ℝ) /
        ((10 : ℝ) ^ n / Real.log ((10 : ℝ) ^ n))) atTop (𝓝 c)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a215699_c2_R1.H1 := by
  intro htest horder hli hsieve
  obtain ⟨c, hc, hcount⟩ := hsieve
  refine ⟨c, by linarith [(abs_le.mp hc).2], hc, ?_⟩
  have heq (n : ℕ) : a n = ((Finset.Icc 2 (10 ^ n - 1)).filter fun b : ℕ =>
      ((Finset.Icc 2 (b ^ 256)).filter fun p =>
          p.Prime ∧ (p = 2 ∨ 1024 ∣ p - 1) ∧ p ∣ 1 + b ^ 512) = ∅).card := by
    unfold a
    apply congrArg Finset.card
    ext b
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro hb
    rw [htest b (Finset.mem_Icc.mp hb).1, Finset.filter_eq_empty_iff]
    constructor
    · rintro h p hp ⟨hp', _, hd⟩
      exact h p hp' (Finset.mem_Icc.mp hp).2 hd
    · intro h p hp hle hd
      exact h (Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩) ⟨hp, horder b p hp hd, hd⟩
  simp only [heq]
  have hseq := (show Tendsto (fun x : ℝ => li x / (x / Real.log x)) atTop (𝓝 1)
      from hli).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10))
  have h := hcount.div hseq (by norm_num)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht : 1 < (10 : ℝ)^n := one_lt_pow₀ (by norm_num) hn.ne'
  have hd : (10 : ℝ)^n / Real.log ((10 : ℝ)^n) ≠ 0 :=
    (div_pos (by positivity) (Real.log_pos ht)).ne'
  exact div_div_div_cancel_right₀ hd _ _

end OMA.R_oeis_a215699_c2_R1_H1_R1

import OMAReductions.R_oeis_a215962_R1

/-!
Split the prime count into a square-root test and a restriction on the
residue classes of possible prime divisors. The logarithmic integral
is removed separately. This leaves a density estimate for survivors
of a sieve involving only the prime 2 and primes congruent to 1 mod 32768.
-/

namespace OMA.R_oeis_a215962_R1_H1_R1

open OMA.S_oeis_a215962 Filter Asymptotics

def H1 : Prop :=
  ∀ b : ℕ, 1 < b →
    ((1 + b ^ 16384).Prime ↔ ∀ p : ℕ, p.Prime → p ≤ b ^ 8192 → ¬ p ∣ 1 + b ^ 16384)

def H2 : Prop :=
  ∀ b p : ℕ, p.Prime → p ∣ 1 + b ^ 16384 → p = 2 ∨ 32768 ∣ p - 1

def H3 : Prop :=
  IsEquivalent atTop Li (fun x : ℝ => x / Real.log x)

def H4 : Prop :=
  ∃ c : ℝ, |c - 0.000488872| ≤ 1 / 10 ^ 9 ∧
    IsEquivalent atTop
      (fun n : ℕ => (((Finset.Ioo 1 (10 ^ n)).filter fun b : ℕ =>
        ((Finset.Icc 2 (b ^ 8192)).filter fun p =>
          p.Prime ∧ (p = 2 ∨ 32768 ∣ p - 1) ∧ p ∣ 1 + b ^ 16384) = ∅).card : ℝ))
      (fun n : ℕ => c * ((10 : ℝ) ^ n / Real.log ((10 : ℝ) ^ n)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a215962_R1.H1 := by
  intro htest horder hli hsieve
  obtain ⟨c, hc, hcount⟩ := hsieve
  refine ⟨c, by linarith [(abs_le.mp hc).2], hc, ?_⟩
  have heq (n : ℕ) : a n = ((Finset.Ioo 1 (10 ^ n)).filter fun b : ℕ =>
      ((Finset.Icc 2 (b ^ 8192)).filter fun p =>
          p.Prime ∧ (p = 2 ∨ 32768 ∣ p - 1) ∧ p ∣ 1 + b ^ 16384) = ∅).card := by
    unfold a
    apply congrArg Finset.card
    ext b
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro hb
    rw [htest b (Finset.mem_Ioo.mp hb).1, Finset.filter_eq_empty_iff]
    constructor
    · rintro h p hp ⟨hp', _, hd⟩
      exact h p hp' (Finset.mem_Icc.mp hp).2 hd
    · intro h p hp hle hd
      exact h (Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩) ⟨hp, horder b p hp hd, hd⟩
  simp only [heq]
  have hseq := (show IsEquivalent atTop Li (fun x : ℝ => x / Real.log x) from hli).comp_tendsto
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10))
  exact hcount.trans ((IsEquivalent.refl (u := fun _ : ℕ => c)).mul hseq.symm)

end OMA.R_oeis_a215962_R1_H1_R1

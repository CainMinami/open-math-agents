import OMAReductions.R_oeis_a215050_R1
import Mathlib

/-! # A sieve for even bases and a logarithmic normalization -/

namespace OMA.R_oeis_a215050_R1_H1_R1

open Filter MeasureTheory Topology OMA.S_oeis_a215050


/-- The logarithmic integral agrees asymptotically with the elementary scale. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => li ((10:ℝ)^n) * ((n:ℝ) * Real.log 10 / (10:ℝ)^n))
    atTop (𝓝 1)

/-- Count only even bases and exclude divisors in one progression. -/
def H2 : Prop :=
  ∀ n : ℕ, a n = ((Finset.Icc 1 ((10^n-1)/2)).filter fun j : ℕ =>
    ∀ q ∈ Finset.Icc 2 ((2*j)^8), q.Prime → q%32 = 1 → ¬ q ∣ 1+(2*j)^16).card

/-- Density estimate for the integers surviving the sieve. -/
def H3 : Prop :=
  let S := fun n : ℕ => (Finset.Icc 1 ((10^n-1)/2)).filter fun j : ℕ =>
    ∀ q ∈ Finset.Icc 2 ((2*j)^8), q.Prime → q%32 = 1 → ¬ q ∣ 1+(2*j)^16
  ∃ C : ℝ, |C - 229464 / 10 ^ 6| ≤ 1 / 10 ^ 6 ∧
    Tendsto (fun n : ℕ => ((S n).card : ℝ) * ((n:ℝ) * Real.log 10 / (10:ℝ)^n))
      atTop (𝓝 C)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a215050_R1.H1 := by
  intro hli heq hs
  unfold H1 at hli
  unfold H2 at heq
  obtain ⟨C,hc,h⟩ := hs
  have hcount : Tendsto (fun n : ℕ => (a n : ℝ) * ((n:ℝ) * Real.log 10 / (10:ℝ)^n))
      atTop (𝓝 C) := by
    simp_rw [heq]
    exact h
  refine ⟨C, by linarith [(abs_le.mp hc).2], hc, ?_⟩
  have ht := hcount.div hli (one_ne_zero : (1:ℝ) ≠ 0)
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 10)
  have hf : (n:ℝ) * Real.log 10 / (10:ℝ)^n ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hf


end OMA.R_oeis_a215050_R1_H1_R1

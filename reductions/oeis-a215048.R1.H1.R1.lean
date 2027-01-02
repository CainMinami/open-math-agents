import OMAReductions.R_oeis_a215048_R1

/-!
# Quartic prime counts and the product of local densities

Normalize the count by log(x)/x, and compare it with the finite
Bateman-Horn product for 1 + b^4, including the factor 1/4 from the degree.
The product is truncated at n for x = 10^n. The convergence with a
numerical enclosure and the vanishing discrepancy are open questions.
-/

open Finset Filter Topology OMA.S_oeis_a215048

namespace OMA.R_oeis_a215048_R1_H1_R1

def H1 : Prop :=
  Tendsto (fun x : ℝ => li x * Real.log x / x) atTop (𝓝 1)

def H2 : Prop := ∀ n : ℕ, a n = ((Icc 2 (10^n-1)).filter (fun b : ℕ => Even b ∧ (1+b^4).Prime)).card

def H3 : Prop :=
  let P := (fun n : ℕ => (1/4 : ℝ) * ∏ p ∈ (range n).filter Nat.Prime,
    ((p : ℝ) - (((range p).filter fun r => p ∣ 1+r^4).card : ℝ)) / ((p : ℝ)-1))
  ∃ C : ℝ, |C - 66974/10^5| ≤ 1/10^5 ∧ Tendsto P atTop (𝓝 C)

def H4 : Prop :=
  let P := (fun n : ℕ => (1/4 : ℝ) * ∏ p ∈ (range n).filter Nat.Prime,
    ((p : ℝ) - (((range p).filter fun r => p ∣ 1+r^4).card : ℝ)) / ((p : ℝ)-1))
  Tendsto (fun n : ℕ =>
    (((Icc 2 (10^n-1)).filter (fun b : ℕ => Even b ∧ (1+b^4).Prime)).card : ℝ) * Real.log (10^n) / 10^n - P n) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a215048_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨C,hC,hP⟩ := h₃
  refine ⟨C,by linarith [(abs_le.mp hC).2],hC,?_⟩
  let P := (fun n : ℕ => (1/4 : ℝ) * ∏ p ∈ (range n).filter Nat.Prime,
    ((p : ℝ) - (((range p).filter fun r => p ∣ 1+r^4).card : ℝ)) / ((p : ℝ)-1))
  have hd : Tendsto (fun n : ℕ => (a n : ℝ) * Real.log (10^n) / 10^n - P n) atTop (𝓝 0) := by
    unfold H2 at h₂
    simp_rw [h₂]
    exact h₄
  have hc : Tendsto (fun n : ℕ => (a n : ℝ) * Real.log (10^n) / 10^n) atTop (𝓝 C) := by
    change Tendsto P atTop (𝓝 C) at hP
    simpa using hd.add hP
  have hm : Tendsto (fun n : ℕ => li (10^n) * Real.log (10^n) / 10^n) atTop (𝓝 1) :=
    Tendsto.comp h₁ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<10))
  have hh := hc.div hm (by norm_num)
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hlog : Real.log ((10 : ℝ)^n) ≠ 0 :=
    (Real.log_pos (one_lt_pow₀ (by norm_num) hn.ne')).ne'
  have hpow : (10:ℝ)^n ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hpow, mul_div_mul_right _ _ hlog]

end OMA.R_oeis_a215048_R1_H1_R1

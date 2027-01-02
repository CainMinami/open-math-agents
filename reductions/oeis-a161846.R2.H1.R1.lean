import OMAReductions.R_oeis_a161846_R2
import Mathlib

/-!
For the dyadic subsequence in #429104 by @kumagi, separate a
smoothed limit from control of neighboring samples. The first
difference at index i occurs i+1 times in the sum of deviations
from the last sample. This gives a sufficient Tauberian condition
without prescribing the value of the limit.

Source: https://oeis.org/A161846 (Daniel Tisdale).
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a161846_R2_H1_R1

open Filter Topology Finset OMA.S_oeis_a161846

private lemma telescope (u : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range N, u i) + (∑ i ∈ range N, ((i:ℝ)+1)*(u (i+1)-u i)) =
      (N:ℝ)*u N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    linarith

private lemma transfer (u : ℕ → ℝ) (L : ℝ)
    (avg : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ range N, u i) atTop (𝓝 L))
    (slow : Tendsto (fun i : ℕ => ((i:ℝ)+1)*(u (i+1)-u i)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 L) := by
  have h := avg.add slow.cesaro
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : (N:ℝ) ≠ 0 := by positivity
  change (N:ℝ)⁻¹ * (∑ i ∈ range N, u i) +
    (N:ℝ)⁻¹ * (∑ i ∈ range N, ((i:ℝ)+1)*(u (i+1)-u i)) = u N
  rw [← mul_add, telescope, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Convergence after averaging the dyadic samples. -/
def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ i ∈ range N, ratio (2^i)) atTop (𝓝 L)

/-- Adjacent dyadic samples differ by little-o of the reciprocal index. -/
def H2 : Prop :=
  Tendsto (fun i : ℕ => ((i:ℝ)+1) * (ratio (2^(i+1)) - ratio (2^i))) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a161846_R2.H1 := by
  rintro ⟨L,hL⟩ h
  exact ⟨L,transfer (fun i => ratio (2^i)) L hL h⟩

end OMA.R_oeis_a161846_R2_H1_R1

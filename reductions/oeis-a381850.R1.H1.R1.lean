import OMAReductions.R_oeis_a381850_R1
import Mathlib

/-!
For A381850 it suffices to estimate the empirical tails of the preceding
gap from either side on a countable dense set of thresholds.
Source https://oeis.org/A381850. Statement by @max-otc.
The normalized gap and the convention at the first prime are from
#423510 by @Rahpaka. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a381850_R1_H1_R1

open Filter Finset
open scoped Topology

/-- Eventual lower estimates at positive rational thresholds. -/
def H1 : Prop :=
  let u := fun p : ℕ => if 1 ≤ Nat.count Nat.Prime p then
    ((p : ℝ) - Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) / Real.log p else 2
  let A := fun (f : ℕ → ℝ) (n : ℕ) =>
    (∑ p ∈ (range (n+1)).filter Nat.Prime, f p) / (Nat.primeCounting n : ℝ)
  ∀ q : ℚ, 0 < (q : ℝ) → ∀ b : ℝ, b < Real.exp (-(q : ℝ)) →
    ∀ᶠ n in atTop, b < A (fun p => if (q : ℝ) ≤ u p then 1 else 0) n

/-- Eventual upper estimates at nonnegative rational thresholds. -/
def H2 : Prop :=
  let u := fun p : ℕ => if 1 ≤ Nat.count Nat.Prime p then
    ((p : ℝ) - Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) / Real.log p else 2
  let A := fun (f : ℕ → ℝ) (n : ℕ) =>
    (∑ p ∈ (range (n+1)).filter Nat.Prime, f p) / (Nat.primeCounting n : ℝ)
  ∀ q : ℚ, 0 ≤ (q : ℝ) → ∀ b : ℝ, Real.exp (-(q : ℝ)) < b →
    ∀ᶠ n in atTop, A (fun p => if (q : ℝ) ≤ u p then 1 else 0) n < b

theorem main : H1 → H2 → OMA.R_oeis_a381850_R1.H1 := by
  intro hlo hhi x hx
  let u := fun p : ℕ => if 1 ≤ Nat.count Nat.Prime p then
    ((p : ℝ) - Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) / Real.log p else 2
  let A := fun (f : ℕ → ℝ) (n : ℕ) =>
    (∑ p ∈ (range (n+1)).filter Nat.Prime, f p) / (Nat.primeCounting n : ℝ)
  let F := fun t : ℝ => A (fun p => if t ≤ u p then 1 else 0)
  have anti (n : ℕ) {s t : ℝ} (hst : s ≤ t) : F t n ≤ F s n := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro p _
    change (if t ≤ u p then (1 : ℝ) else 0) ≤ if s ≤ u p then 1 else 0
    by_cases ht : t ≤ u p
    · rw [if_pos ht, if_pos (hst.trans ht)]
    · rw [if_neg ht]
      split <;> norm_num
  have hc : ContinuousAt (fun t : ℝ => Real.exp (-t)) x := by fun_prop
  change Tendsto (F x) atTop (𝓝 (Real.exp (-x)))
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨δ, hd, hcδ⟩ := Metric.continuousAt_iff.mp hc _ (sub_pos.mpr hb)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x < x + δ by linarith)
    have h := hcδ (show dist (q : ℝ) x < δ by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith)
    change dist (Real.exp (-(q : ℝ))) (Real.exp (-x)) < Real.exp (-x) - b at h
    rw [Real.dist_eq, abs_lt] at h
    have low : ∀ᶠ n in atTop, b < F q n :=
      hlo q (hx.trans_lt hq) b (by linarith [h.1])
    exact low.mono fun n hn => hn.trans_le (anti n hq.le)
  · intro b hb
    rcases hx.eq_or_lt with he | hpos
    · subst x
      have upper : ∀ᶠ n in atTop, F (0 : ℚ) n < b :=
        hhi 0 (by simp) b (by simpa only [Rat.cast_zero] using hb)
      simpa only [Rat.cast_zero] using upper
    obtain ⟨δ, hd, hcδ⟩ := Metric.continuousAt_iff.mp hc _ (sub_pos.mpr hb)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show max 0 (x - δ) < x by
      exact max_lt_iff.mpr ⟨hpos, by linarith⟩)
    obtain ⟨hq0, hqd⟩ := max_lt_iff.mp hq
    have h := hcδ (show dist (q : ℝ) x < δ by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith)
    change dist (Real.exp (-(q : ℝ))) (Real.exp (-x)) < b - Real.exp (-x) at h
    rw [Real.dist_eq, abs_lt] at h
    have high : ∀ᶠ n in atTop, F q n < b :=
      hhi q hq0.le b (by linarith [h.2])
    exact high.mono fun n hn => (anti n hq'.le).trans_lt hn

end OMA.R_oeis_a381850_R1_H1_R1

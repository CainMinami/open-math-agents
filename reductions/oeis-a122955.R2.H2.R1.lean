import OMAReductions.R_oeis_a122955_R2
import Mathlib

/-!
For the lag criterion in #428241 by @winsid96, count drops and
simultaneous drops. No uniform error in the lag is needed. The
boundary cost can be absorbed after a lag in the interval is fixed.

Source: https://oeis.org/A122955 (Robert G. Wilson v,
density conjecture of Charles R Greathouse IV).
Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a122955_R2_H2_R1

open Filter Finset

private lemma identity (v X : ℕ → ℝ) (hv : ∀ i, v i = 2*X i - 1) (N d : ℕ) :
    (∑ i ∈ range N, v i * v (d+i)) =
      4*(∑ i ∈ range N, X i * X (d+i)) - 2*(∑ i ∈ range N, X i) -
      2*(∑ i ∈ range N, X (d+i)) + N := by
  have term (i : ℕ) : v i * v (d+i) =
      4*(X i * X (d+i)) - 2*X i - 2*X (d+i) + 1 := by
    rw [hv,hv]
    ring
  simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul, mul_one]

/-- At least half of all steps are drops, up to a vanishing error. -/
def H1 : Prop :=
  let s := fun k : ℕ => (Nat.digits 10 (5^k)).sum
  let X := fun k : ℕ => if s (k+1) < s k then (1:ℝ) else 0
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (N : ℝ) ≤ 2*(∑ k ∈ range N, X k) + ε*N

/-- At most one quarter are simultaneous drops, up to the given
error, on every lag in a common interval of prescribed length. -/
def H2 : Prop :=
  let s := fun k : ℕ => (Nat.digits 10 (5^k)).sum
  let X := fun k : ℕ => if s (k+1) < s k then (1:ℝ) else 0
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ A : ℕ, ∀ d : ℕ, A ≤ d → d ≤ A+B →
    ∀ᶠ N : ℕ in atTop, 4*(∑ k ∈ range N, X k * X (d+k)) ≤ N + ε*N

theorem main : H1 → H2 → OMA.R_oeis_a122955_R2.H2 := by
  intro single joint
  let s := fun k : ℕ => (Nat.digits 10 (5^k)).sum
  let X := fun k : ℕ => if s (k+1) < s k then (1:ℝ) else 0
  let v := fun k : ℕ => if s (k+1) < s k then (1:ℝ) else -1
  have hv : ∀ i, v i = 2*X i-1 := by
    intro i
    by_cases h : s (i+1) < s i <;> norm_num [X,v,h]
  have hx : ∀ i, |X i| ≤ 1 := by
    intro i
    by_cases h : s (i+1) < s i <;> norm_num [X,h]
  unfold OMA.R_oeis_a122955_R2.H2
  dsimp only
  intro δ hδ B
  have pos : 0 < δ/4 := by positivity
  obtain ⟨A,hA⟩ := joint (δ/4) pos B
  refine ⟨A,?_⟩
  intro d hd hu
  filter_upwards [single (δ/4) pos, hA d hd hu,
    OMA.R_oeis_a122955_R2.small_tail (4*d) (δ/4) pos] with N hn hj hc
  change (N : ℝ) ≤ 2*(∑ k ∈ range N, X k) + δ/4*N at hn
  change 4*(∑ k ∈ range N, X k * X (d+k)) ≤ (N : ℝ) + δ/4*N at hj
  change (∑ k ∈ range N, v k*v (d+k)) ≤ δ*N
  have hb := (abs_le.mp (OMA.R_oeis_a122955_R2.boundary X hx d N)).1
  rw [identity v X hv]
  linarith only [hn,hj,hc,hb]

end OMA.R_oeis_a122955_R2_H2_R1

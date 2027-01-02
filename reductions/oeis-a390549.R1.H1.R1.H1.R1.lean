import OMAReductions.R_oeis_a390549_R1_H1_R1
import Mathlib

/-!
Average translates on each dyadic block before estimating the sign sum.
The diagonal costs one unit per translate since the harmonic mass of
[M,2M) is at most one. The off-diagonal hypothesis is one-sided.
Taking m^4 shifts on [2^m,2^(m+1)) makes both the square-root bound and
the boundary losses summable. The resulting upper bound at dyadic
endpoints suffices for all positive log-log coefficients.
-/

namespace OMA.R_oeis_a390549_R1_H1_R1_H1_R1
open Finset Filter OMA.S_oeis_a390549

def H1 : Prop :=
  ∀ f : ℕ → ℝ, (∀ b, |f b| ≤ 1) →
  ∀ M h : ℕ, 0 < M → 0 < h → ∀ s C : ℝ, 0 < s → (h:ℝ) = s^2 → 0 ≤ C →
    (∀ i ∈ range h, ∀ j ∈ range h, i ≠ j →
      (∑ b ∈ Ico M (2*M), f (b+i) * f (b+j) / b) ≤ C / h) →
    (∑ b ∈ Ico M (2*M), f b / b) ≤ (C+2)/s + 2*h/M

def H2 : Prop :=
  ∀ f : ℕ → ℝ, ∀ D : ℝ, 0 ≤ D →
    (∀ m : ℕ, 1 ≤ m →
      (∑ b ∈ Ico (2^m) (2*2^m), f b / b) ≤
        D * (1 / (m:ℝ)^2) + 2 * ((m:ℝ)^4 * (1/2:ℝ)^m)) →
    ∃ B : ℝ, ∀ k : ℕ, 1 ≤ k → (∑ b ∈ Icc 2 (2^k-1), f b / b) ≤ B

def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 0 ≤ C ∧
    ∀ m : ℕ, 1 ≤ m → ∀ i ∈ range (m^4), ∀ j ∈ range (m^4), i ≠ j →
      (∑ b ∈ Ico (2^m) (2*2^m),
        (-1:ℝ)^(Q n (b+i)).primeFactorsList.length *
        (-1:ℝ)^(Q n (b+j)).primeFactorsList.length / b) ≤ C / (m^4:ℕ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a390549_R1_H1_R1.H1 := by
  intro avg dyadic corr n hn c hc Y
  let f := fun b => (-1:ℝ)^(Q n b).primeFactorsList.length
  obtain ⟨C,hC,corrs⟩ := corr n hn
  have small : ∀ b, |f b| ≤ 1 := fun b => (abs_neg_one_pow _).le
  obtain ⟨B,bound⟩ := dyadic f (C+2) (by positivity) (by
    intro m hm
    have ar := avg f small (2^m) (m^4) (by positivity) (by positivity) ((m:ℝ)^2) C
      (by positivity) (by push_cast; ring) hC (corrs m hm)
    refine ar.trans_eq ?_
    push_cast
    rw [div_pow, one_pow]
    ring)
  have t : Tendsto (fun X : ℕ => Real.log (Real.log (X:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (eventually_ge_atTop (B/c)))
  obtain ⟨k,hk,large⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
      (eventually_ge_atTop (N+Y+1)))).exists
  refine ⟨2^k-1,by omega,(bound k hk).trans ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ hc).mp (hN _ (by omega))

end OMA.R_oeis_a390549_R1_H1_R1_H1_R1

import OMAStatements.S_oeis_a355702
import Mathlib

/-!
A quantitative obstruction to missing even one label.
If m is missed, all later labels in its factor-count class must be smaller
than m. This forces a positive proportion on the scale N/log N of the
first N labels to lie above N. Only a subsequence of small excesses is needed.
-/

namespace OMA.R_oeis_a355702_R2
open OMA.S_oeis_a355702 Finset Filter Real

/-- The range is downward closed inside each factor-count class. -/
def H1 : Prop :=
  (∀ n, 0 < a n) ∧ Function.Injective a ∧ a 0 = 1 ∧
  ∀ m n : ℕ, 0 < m → m ≤ a n → m.primeFactorsList.length = (a n).primeFactorsList.length →
    ∃ j, a j = m

/-- Multiplying primes by a fixed factor supplies missing values.
This counting estimate applies to any injective enumeration. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, (∀ n, 0 < f n) → Function.Injective f → ∀ m : ℕ, 1 < m →
    (∀ n, m ≤ f n → m.primeFactorsList.length ≠ (f n).primeFactorsList.length) →
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, (N/d).primeCounting ≤
      m + ((range N).filter (fun i => N < f i)).card

/-- A fixed dilation of the primes still gives the prime-counting scale
after discarding any fixed number of elements. -/
def H3 : Prop :=
  ∀ d m : ℕ, 0 < d → ∀ᶠ N : ℕ in atTop,
    (N:ℝ) ≤ 8*d*((((N/d).primeCounting:ℝ) - m)*log N)

/-- Along some unbounded sequence of prefixes the excess above the
prefix length is negligible on the scale N/log N. -/
def H4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    (((range N).filter (fun i => N < a i)).card:ℝ) * log N < ε*N

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a355702.main := by
  rintro ⟨pos,inj,start,h⟩ count lower excess
  refine ⟨pos,inj,fun m hm => ?_⟩
  by_cases ho : m = 1
  · exact ⟨0,start.trans ho.symm⟩
  by_contra bad
  obtain ⟨d,hd,hc⟩ := count a pos inj m (by omega) (fun i hi he => bad (h m i hm hi he))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (lower d m hd)
  obtain ⟨N,hN,hs⟩ := excess (1/(8*d)) (by positivity) (B+1)
  have hlog := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega))
  have hu : ((N/d).primeCounting:ℝ) - m ≤ ((range N).filter (fun i => N < a i)).card := by
    have he : ((N/d).primeCounting:ℝ) ≤ m + (((range N).filter (fun i => N < a i)).card:ℝ) := by
      exact_mod_cast hc N
    linarith
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)] at hs
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hlog)
    (show (0:ℝ) ≤ 8*d by positivity)
  linarith [hB N (by omega)]

end OMA.R_oeis_a355702_R2


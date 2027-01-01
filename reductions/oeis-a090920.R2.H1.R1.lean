import OMAReductions.R_oeis_a090920_R2
import Mathlib

/-!
A090920. An integer certificate for the lower bound in #426164 by
@MonMothma1ABY. With z = 3n and v a surviving concatenation, compare
z^r with powers of 2 and (v/z)^r with powers of n. The precision r can
depend on n. All comparisons in the remaining condition use naturals.

Source https://oeis.org/A090920. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a090920_R2_H1_R1
open OMA.S_oeis_a090920 Finset

def H1 : Prop := ∀ n z v r a b : ℕ, 1 < n → 0 < z → 0 < v →
  2^a ≤ z^r → z^r * n^b ≤ v^r →
    69 * (a : ℝ) * b * Real.log n ≤
      100 * (r : ℝ)^2 * (Real.log z * (Real.log v - Real.log z))

def H2 : Prop := ∀ n : ℕ, 400 ≤ n → ¬ (10*n+1).Prime →
  let z := 3*n
  let v (j : ℕ) := concat n (n*j+1)
  let S := (range n).filter fun j => (v j).Coprime z.factorial
  ∃ (r a : ℕ) (b : ℕ → ℕ), 0 < r ∧ 2^a ≤ z^r ∧
    (∀ j ∈ S, z^r * n^(b j) ≤ (v j)^r) ∧
    300 * r^2 * n^2 ≤ 276 * n.totient * a * ∑ j ∈ S, b j

theorem weight_bound : H1 := by
  intro n z v r a b hn hz hv ha hb
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlog := (Real.log_pos hn').le
  have htwo : 69 ≤ 100 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have low : (2 : ℝ)^a ≤ (z : ℝ)^r := by exact_mod_cast ha
  have high : (z : ℝ)^r * (n : ℝ)^b ≤ (v : ℝ)^r := by exact_mod_cast hb
  have e := Real.log_le_log (by positivity) low
  rw [Real.log_pow, Real.log_pow] at e
  have f := Real.log_le_log (by positivity) high
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow] at f
  have u : 69 * (a : ℝ) ≤ 100 * r * Real.log z := by
    linarith only [e, mul_le_mul_of_nonneg_right htwo (Nat.cast_nonneg (α := ℝ) a)]
  have w : (b : ℝ) * Real.log n ≤ r * (Real.log v - Real.log z) := by
    linarith only [f]
  have both := mul_le_mul u w (by positivity) ((by positivity : 0 ≤ 69 * (a : ℝ)).trans u)
  linarith only [both]

theorem main : H1 → H2 → OMA.R_oeis_a090920_R2.H1 := by
  intro rule cert n hn hc
  let z := 3*n
  let v (j : ℕ) := concat n (n*j+1)
  let S := (range n).filter fun j => (v j).Coprime z.factorial
  let W (j : ℕ) := Real.log z * (Real.log (v j) - Real.log z)
  obtain ⟨r, a, b, hr, ha, hb, bound⟩ := cert n hn hc
  have cmp : 300 * (r : ℝ)^2 * (n : ℝ)^2 ≤
      276 * (n.totient : ℝ) * a * ∑ j ∈ S, (b j : ℝ) := by
    change 300 * r^2 * n^2 ≤ 276 * n.totient * a * ∑ j ∈ S, b j at bound
    exact_mod_cast bound
  have pos : 1 < n := by omega
  have zpos : 0 < z := by unfold z; omega
  have term : ∀ j ∈ S, 69 * (a : ℝ) * b j * Real.log n ≤ 100 * (r : ℝ)^2 * W j := by
    intro j hj
    have vp : 0 < v j := by unfold v concat; omega
    exact rule n z (v j) r a (b j) pos zpos vp ha (hb j hj)
  have total := sum_le_sum term
  rw [← sum_mul, ← mul_sum, ← mul_sum] at total
  have logpos : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast pos : 1 < (n : ℝ))).le
  have u := mul_le_mul_of_nonneg_right cmp logpos
  have w := mul_le_mul_of_nonneg_left total (show 0 ≤ 4 * (n.totient : ℝ) by positivity)
  change 3 * (n : ℝ)^2 * Real.log n ≤ 4 * (n.totient : ℝ) * ∑ j ∈ S, W j
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 100 * (r : ℝ)^2 by positivity)).mp
  linarith only [u, w]

end OMA.R_oeis_a090920_R2_H1_R1

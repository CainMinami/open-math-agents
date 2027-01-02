import OMAStatements.S_oeis_a338075_c2

namespace OMA.S_oeis_a338075_c2
open PowerSeries Nat

private theorem fac (i : ℕ) (h : i ≠ 0) : i.factorial = i * (i-1).factorial := by
  cases i with
  | zero => contradiction
  | succ i => exact factorial_succ i

private theorem count (i j k : ℕ) :
    b i j k * i.factorial * j.factorial * k.factorial = (i+j+k).factorial := by
  by_cases h : i+j+k = 0
  · rw [b]
    simp [show i = 0 by omega, show j = 0 by omega, show k = 0 by omega]
  have hi : (if i = 0 then 0 else b (i-1) j k) * i.factorial * j.factorial * k.factorial =
      i * (i+j+k-1).factorial := by
    split
    · subst i; simp
    · rw [fac i (by assumption), show i+j+k-1 = i-1+j+k by omega, ← count (i-1) j k]
      ring
  have hj : (if j = 0 then 0 else b i (j-1) k) * i.factorial * j.factorial * k.factorial =
      j * (i+j+k-1).factorial := by
    split
    · subst j; simp
    · rw [fac j (by assumption), show i+j+k-1 = i+(j-1)+k by omega, ← count i (j-1) k]
      ring
  have hk : (if k = 0 then 0 else b i j (k-1)) * i.factorial * j.factorial * k.factorial =
      k * (i+j+k-1).factorial := by
    split
    · subst k; simp
    · rw [fac k (by assumption), show i+j+k-1 = i+j+(k-1) by omega, ← count i j (k-1)]
      ring
  rw [b, if_neg h, zero_add, fac _ h]
  simp only [add_mul, hi, hj, hk]
termination_by i+j+k
decreasing_by all_goals omega

private def d (n : ℕ) : ℚ := b n n n

private theorem diag (n : ℕ) :
    d n * (n.factorial : ℚ)^3 = ((3*n).factorial : ℚ) := by
  unfold d
  rw [show 3*n = n+n+n by omega, ← count]
  push_cast
  ring

private theorem ratio (n : ℕ) :
    ((n : ℚ)+1)^2 * d (n+1) - (27*(n : ℚ)^2+27*n+6)*d n = 0 := by
  have e := diag (n+1)
  rw [show 3*(n+1) = 3*n+2+1 by omega, factorial_succ (3*n+2),
    factorial_succ (3*n+1), factorial_succ (3*n), factorial_succ n] at e
  push_cast at e
  rw [← diag] at e
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  apply mul_left_cancel₀ (show ((n : ℚ)+1)*(n.factorial : ℚ)^3 ≠ 0 by positivity)
  linear_combination e

private theorem gf : PowerSeries.mk d = legendre (-1/3) 54 := by
  ext n
  simp only [legendre, coeff_mk]
  induction n with
  | zero => simp [d, show b 0 0 0 = 1 by rw [b]; simp]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, ← mul_div_assoc]
    apply (eq_div_iff (by positivity)).2
    linear_combination ratio n

private theorem shift (n : ℕ) : a (n+1) = d (n+1) + d n := by
  simp [a, d]

end OMA.S_oeis_a338075_c2

open OMA.S_oeis_a338075_c2 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a338075_c2.main := by
  constructor
  · rw [← gf, add_mul, one_mul]
    ext n
    cases n with
    | zero => simp [a, d]
    | succ n => simp [shift]
  · intro n
    rw [shift (n+3), shift (n+2), shift (n+1), shift n]
    push_cast
    have h1 := ratio (n+1)
    have h2 := ratio (n+2)
    have h3 := ratio (n+3)
    push_cast at h1 h2 h3
    linear_combination ratio n + 3*h1 + 3*h2 + h3

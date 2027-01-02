import OMAStatements.S_oeis_a295317_c3
import Mathlib
-- ID: oeis-a295317-c3
-- UTC: 2027-01-02T09:01:19Z
-- SHA: 1b0a88fb6325e1a58889e38b5271145f86ca7dda
-- Model: GPT-6

open OMA.S_oeis_a295317_c3 Finset PowerSeries

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a295317_c3.main := by
  have formula (n : ℕ) :
      a n = ∑ i ∈ Icc 1 ((n-1)/2), i * (n-i) * (i%2) := by
    have e : a n = ∑ i ∈ (Icc 1 ((n-1)/2)).filter (fun i => i%2 = 1), i * (n-i) := by
      unfold a
      apply sum_bij (fun t _ => t.1)
      · rintro ⟨x,y⟩ h
        simp [parts2] at h ⊢
        omega
      · rintro ⟨x,y⟩ h ⟨z,w⟩ g eq
        simp [parts2] at h g eq ⊢
        omega
      · intro i h
        refine ⟨(i,n-i), ?_, rfl⟩
        simp [parts2] at h ⊢
        omega
      · rintro ⟨x,y⟩ h
        simp [parts2] at h
        change x*y = x*(n-x)
        rw [show n-x=y by omega]
    rw [e, sum_filter]
    apply sum_congr rfl
    intro i _
    split <;>
      first | rw [show i%2 = 1 by omega, mul_one] | rw [show i%2 = 0 by omega, mul_zero]
  let K (n : ℕ) := (n+1)/4
  have oddSum (n : ℕ) : (a n : ℤ) =
      ∑ j ∈ range (K n), (2*(j:ℤ)+1)*(n-(2*(j:ℤ)+1)) := by
    unfold a
    rw [Nat.cast_sum]
    symm
    apply sum_bij (fun j _ => (2*j+1,n-(2*j+1)))
    · intro j h
      simp [parts2,K] at h ⊢
      omega
    · intro j _ i _ eq
      simp at eq
      omega
    · rintro ⟨x,y⟩ h
      refine ⟨x/2, ?_, ?_⟩ <;> simp [parts2,K] at h ⊢ <;> omega
    · intro j h
      simp [K] at h
      change _ = (((2*j+1)*(n-(2*j+1)) : ℕ) : ℤ)
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      ring
  have closed (n : ℕ) : 3*(a n : ℤ) =
      3*n*(K n : ℤ)^2 - 4*(K n : ℤ)^3 + K n := by
    rw [oddSum]
    generalize K n = k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  have diff (n : ℕ) : (a (n+12) : ℤ) - 3*a (n+8) + 3*a (n+4) - a n = 16 := by
    have h := closed (n+12)
    have g := closed (n+8)
    have f := closed (n+4)
    rw [show K (n+12) = K n + 3 by unfold K; omega] at h
    rw [show K (n+8) = K n + 2 by unfold K; omega] at g
    rw [show K (n+4) = K n + 1 by unfold K; omega] at f
    push_cast at h g f
    apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
    linear_combination (norm := ring) h - 3*g + 3*f - closed n
  have recEq (n : ℕ) (hn : 13 ≤ n) :
      (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) +
        3 * a (n - 9) + a (n - 12) - a (n - 13) := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+13 := ⟨n-13,by omega⟩
    simp only [Nat.reduceSubDiff]
    have h := diff (m+1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h
    linarith only [h, diff m]
  refine ⟨formula, ?_, fun n h => recEq n h.le⟩
  let F := PowerSeries.mk (fun n => (a n : ℤ))
  change F * _ = _
  have expansion : F * ((1-X)^4 * (1+X)^3 * (1+X^2)^3) =
      F - F*X^1 - (3:ℕ) • (F*X^4) + (3:ℕ) • (F*X^5) +
      (3:ℕ) • (F*X^8) - (3:ℕ) • (F*X^9) - F*X^12 + F*X^13 := by
    simp only [nsmul_eq_mul]
    ring
  have numerator : (X : PowerSeries ℤ)^3 *
      (2 + X + X^2 + X^3 + 7*X^4 + X^5 + X^6 + X^7 + X^8) =
      (2:ℕ) • X^3 + X^4 + X^5 + X^6 + (7:ℕ) • X^7 + X^8 + X^9 + X^10 + X^11 := by
    simp only [nsmul_eq_mul]
    ring
  rw [expansion,numerator]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow]
  simp only [
    nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hn : 13 ≤ n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 8 ≤ n by omega), if_pos (show 9 ≤ n by omega), if_pos (show 12 ≤ n by omega), if_pos (show 13 ≤ n by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega), if_neg (show n ≠ 8 by omega), if_neg (show n ≠ 9 by omega), if_neg (show n ≠ 10 by omega), if_neg (show n ≠ 11 by omega)]
    linarith only [recEq n hn]
  · interval_cases n <;> simp only [formula] <;> decide +kernel

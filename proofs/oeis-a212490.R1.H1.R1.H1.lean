import OMAReductions.R_oeis_a212490_R1_H1_R1
import Mathlib

open LucasLehmer

private lemma trace_closed {K : Type*} [Field K] (z : K) (hz : z^2 = 3) (i : ℕ) :
    (s i : K) = (2+z)^(2^i) + (2-z)^(2^i) := by
  have hm : (2+z)*(2-z) = 1 := by linear_combination -hz
  induction i with
  | zero => simp [s]; ring
  | succ i ih =>
    have ht := congrArg (fun t : K => t^(2^i)) hm
    simp only [mul_pow, one_pow] at ht
    rw [s, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, ih, pow_succ 2 i, pow_mul, pow_mul]
    linear_combination 2 * ht

private lemma order_trace {K : Type*} [Field K] {z : K} (hz : z^2 = 3)
    (h2 : (2:K) ≠ 0) (i : ℕ) (h : (s i : K) = 0) :
    orderOf (2+z) = 2^(i+2) := by
  have hm : (2+z)*(2-z) = 1 := by linear_combination -hz
  have ht := congrArg (fun t : K => t^(2^i)) hm
  simp only [mul_pow, one_pow] at ht
  rw [trace_closed z hz] at h
  have he : (2+z)^(2^(i+1)) = -1 := by
    rw [pow_succ 2 i, pow_mul]
    linear_combination (2+z)^(2^i) * h - ht
  apply orderOf_eq_prime_pow (p := 2) (n := i+1)
  · rw [he]
    intro hh
    apply h2
    linear_combination -hh
  · rw [pow_succ 2 (i+1), pow_mul, he]
    norm_num

private lemma divisor_bound (i q : ℕ) (hq : q.Prime) (hq2 : 2 < q)
    (hd : (q:ℤ) ∣ s i) : 2^(i+2) ≤ q+1 := by
  let : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0 < 2)
  have h2 : (2:K) ≠ 0 := by
    have hh : ¬ q ∣ 2 := fun h => (Nat.le_of_dvd (by decide) h).not_gt hq2
    simpa using mt (CharP.cast_eq_zero_iff K q 2).mp hh
  have horder := order_trace hz h2 i ((CharP.intCast_eq_zero_iff K q _).mpr hd)
  have hzq : (frobenius K q z)^2 = z^2 := by
    rw [← map_pow, hz]
    exact map_ofNat (frobenius K q) 3
  have ha : (2+z)^q = 2 + frobenius K q z := by
    rw [← frobenius_def, map_add, map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzq with he|he
  · rw [he] at ha
    have hne : 2+z ≠ 0 := by
      intro hzero
      have hu : (2+z)*(2-z) = 1 := by linear_combination -hz
      rw [hzero,zero_mul] at hu
      exact zero_ne_one hu
    have hu : (2+z)^(q-1) = 1 := by
      apply mul_right_cancel₀ hne
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), ha, one_mul]
    have hb := Nat.le_of_dvd (by omega : 0 < q-1) (orderOf_dvd_of_pow_eq_one hu)
    omega
  · rw [he, ← sub_eq_add_neg] at ha
    have hu : (2+z)^(q+1) = 1 := by
      rw [pow_succ, ha]
      linear_combination -hz
    rw [← horder]
    exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hu)

theorem OMA.solution : OMA.R_oeis_a212490_R1_H1_R1.H1 := divisor_bound

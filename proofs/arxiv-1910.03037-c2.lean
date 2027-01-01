import OMAStatements.S_arxiv_1910_03037_c2
import Mathlib

namespace OMA.P_arxiv_1910_03037_c2

/-- The derivative of a `d`-th power vanishes when the characteristic divides `d`. -/
lemma deriv_pow_zero {k : Type} [Field k] (p : ℕ) [CharP k p] (d : ℕ) (hd : p ∣ d)
    (u : PowerSeries k) : PowerSeries.derivative k (u ^ d) = 0 := by
  rw [PowerSeries.derivative_pow]
  have h : ((d : ℕ) : PowerSeries k) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := k)), (CharP.cast_eq_zero_iff k p d).mpr hd, map_zero]
  rw [h, zero_mul, zero_mul]

/-- The derivative of `1 + X^m` is nonzero when the characteristic does not divide `m`. -/
lemma deriv_ne_zero {k : Type} [Field k] (p : ℕ) [CharP k p] (m : ℕ) (hm : ¬ p ∣ m)
    (hm1 : 1 ≤ m) :
    PowerSeries.derivative k (1 + PowerSeries.X ^ m) ≠ 0 := by
  intro h
  have h2 := congrArg (PowerSeries.coeff (m - 1)) h
  rw [PowerSeries.coeff_derivative, map_zero] at h2
  have e : m - 1 + 1 = m := by omega
  rw [e, map_add, PowerSeries.coeff_X_pow_self, PowerSeries.coeff_one] at h2
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, if_false, zero_add, one_mul] at h2
  have hc : ((m - 1 : ℕ) : k) + 1 = (m : k) := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, e]
  rw [hc] at h2
  exact hm ((CharP.cast_eq_zero_iff k p m).mp h2)

end OMA.P_arxiv_1910_03037_c2

open OMA.P_arxiv_1910_03037_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037_c2.main := by
  intro k _ p hp _ d hd N
  have hp2 : 2 ≤ p := hp.out.two_le
  refine ⟨1 + PowerSeries.X ^ (p * N + 1), ?_, ?_, ?_⟩
  · intro i hi
    rw [map_add, PowerSeries.coeff_X_pow]
    have : i ≠ p * N + 1 := by
      have : N ≤ p * N := Nat.le_mul_of_pos_left N (by omega)
      omega
    simp [this]
  · rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero]
  · intro u hu
    have hnd : ¬ p ∣ p * N + 1 := by
      intro h
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p N)).mp h
      have : p = 1 := Nat.dvd_one.mp h1
      omega
    apply deriv_ne_zero (k := k) p (p * N + 1) hnd (by omega)
    rw [← hu]
    exact deriv_pow_zero (k := k) p d hd u

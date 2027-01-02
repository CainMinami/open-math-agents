import OMAStatements.S_oeis_a253687_c2

namespace OMA.P_oeis_a253687_c2

open OMA.S_oeis_a253687_c2 PowerSeries

lemma d_add (n : ℕ) (h : 6 ≤ n) : d (n + 4) = d n := by
  unfold d
  have : (n + 4) % 4 = n % 4 := by omega
  rw [this]
  simp only [show ¬ n + 4 < 3 by omega, show ¬ n + 4 < 4 by omega, show ¬ n + 4 < 5 by omega,
    show ¬ n + 4 < 6 by omega, show ¬ n < 3 by omega, show ¬ n < 4 by omega,
    show ¬ n < 5 by omega, show ¬ n < 6 by omega, if_false]

lemma a_s (n : ℕ) : a (n + 1) = a n + b (n + 1) := rfl
lemma b_s (n : ℕ) : b (n + 2) = b (n + 1) + d (n + 2) := rfl

/-- The recurrence from n = 10 on. -/
lemma recur (k : ℕ) : (a (k + 10) : ℤ) =
    2 * a (k + 9) - a (k + 8) + a (k + 6) - 2 * a (k + 5) + a (k + 4) := by
  have h1 := a_s (k + 9)
  have h2 := a_s (k + 8)
  have h3 := a_s (k + 5)
  have h4 := a_s (k + 4)
  have h5 := b_s (k + 8)
  have h6 := b_s (k + 4)
  have h7 := d_add (k + 6) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7
  omega

lemma den : ((X - 1) ^ 3 * (X + 1) * (X ^ 2 + 1) : PowerSeries ℤ) =
    X ^ 6 - 2 * X ^ 5 + X ^ 4 - X ^ 2 + 2 * X - 1 := by ring

lemma num : (X * (4 * X ^ 8 - 2 * X ^ 6 - 5 * X ^ 5 - 6 * X ^ 4 - 5 * X ^ 3 - 3 * X ^ 2 - 2 * X - 1)
    : PowerSeries ℤ) =
    C 4 * X ^ 9 - C 2 * X ^ 7 - C 5 * X ^ 6 - C 6 * X ^ 5 - C 5 * X ^ 4 - C 3 * X ^ 3 - C 2 * X ^ 2
      - C 1 * X ^ 1 := by
  simp only [map_ofNat, map_one]; ring

lemma den' (f : PowerSeries ℤ) : f * (X ^ 6 - 2 * X ^ 5 + X ^ 4 - X ^ 2 + 2 * X - 1) =
    f * X ^ 6 - C 2 * (f * X ^ 5) + f * X ^ 4 - f * X ^ 2 + C 2 * (f * X ^ 1) - f := by
  simp only [map_ofNat]; ring

end OMA.P_oeis_a253687_c2

open OMA.S_oeis_a253687_c2 OMA.P_oeis_a253687_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a253687_c2.main := by
  constructor
  · rw [den, num, den']
    ext n
    simp only [map_sub, map_add, coeff_C_mul_X_pow]
    simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk]
    rcases lt_or_ge n 10 with h | h
    · interval_cases n <;> simp [a, b, d]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      have := recur k
      simp only [show 6 ≤ k + 10 by omega, show 5 ≤ k + 10 by omega, show 4 ≤ k + 10 by omega,
        show 2 ≤ k + 10 by omega, show 1 ≤ k + 10 by omega, if_true,
        show k + 10 - 6 = k + 4 by omega, show k + 10 - 5 = k + 5 by omega,
        show k + 10 - 4 = k + 6 by omega, show k + 10 - 2 = k + 8 by omega,
        show k + 10 - 1 = k + 9 by omega, show k + 10 ≠ 9 by omega, show k + 10 ≠ 7 by omega,
        show k + 10 ≠ 6 by omega, show k + 10 ≠ 5 by omega, show k + 10 ≠ 4 by omega,
        show k + 10 ≠ 3 by omega, show k + 10 ≠ 2 by omega, show k + 10 ≠ 1 by omega, if_false]
      linarith
  · rintro n (rfl | h)
    · simp [a, b, d]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 10 ≤ n from h)
      exact recur k

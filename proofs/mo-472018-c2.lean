import OMAStatements.S_mo_472018_c2

open Polynomial OMA.S_mo_472018_c2

namespace MO472018

private theorem oddR (k : ℕ) : R (2 * k + 1) = X * R k := by
  rw [R, if_pos (by omega), show (2 * k + 1) / 2 = k by omega]

private theorem evenR (k : ℕ) :
    R (2 * k) = X * ((R k).comp (X + 1) - R k) := by
  cases k with
  | zero => simp [R]
  | succ k =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, R, if_neg (by omega),
        show (2 * k + 1 + 1) / 2 = k + 1 by omega]

/-- The second conjecture holds independently of the offset in the first. -/
theorem polynomial_recurrence (m k : ℕ) (hm : 0 < m) :
    R (2 ^ m * (2 * k + 1)) = R (2 ^ m * k) + R (2 ^ (m - 1) * (2 * k + 1)) +
      R (2 ^ (m - 1) * (4 * k + 1)) := by
  obtain _ | m := m
  · omega
  simp only [Nat.add_sub_cancel]
  clear hm
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, one_mul, show 4 * k = 2 * (2 * k) by omega,
      oddR, evenR, mul_comp, X_comp]
    ring
  | succ m ih =>
    have step (i n : ℕ) : R (2 ^ (i + 1) * n) =
        X * ((R (2 ^ i * n)).comp (X + 1) - R (2 ^ i * n)) := by
      rw [pow_succ', mul_assoc, evenR]
    conv_lhs => rw [step (m + 1), ih]
    conv_rhs => rw [step (m + 1), step m (2 * k + 1), step m (4 * k + 1)]
    simp only [add_comp]
    ring

private theorem Rtwo : R 2 = X ^ 2 + X ^ 2 + X := by
  have h₀ : R 0 = X := by rw [R]
  have h₁ : R 1 = X * X := (oddR 0).trans (by rw [h₀])
  have h := evenR 1
  rw [h₁, mul_comp, X_comp] at h
  norm_num at h
  rw [h]
  ring

private theorem counterexample (a : ℕ → ℤ) (ha : IsA329369 a) :
    b a 2 0 1 = 7 ∧ a 3 = 1 := by
  obtain ⟨h₀, ho, he⟩ := ha
  have h₁ : a 1 = 1 := (ho 0).trans h₀
  have h₂ : a 2 = 3 := by
    simpa [h₀, h₁] using he 1 0 (by decide)
  have hc : (R 2).coeff 2 = 2 := by
    rw [Rtwo]
    norm_num [coeff_X_pow, coeff_X]
  have hd : (R 2).natDegree = 2 := by
    apply le_antisymm
    · rw [Rtwo]
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le <;> simp
      · simp
    · exact le_natDegree_of_ne_zero (by rw [hc]; decide)
  refine ⟨?_, (ho 1).trans h₁⟩
  rw [b, hd, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  norm_num [Rtwo, coeff_X_pow, coeff_X, h₁, h₂]

end MO472018

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472018_c2.main) := by
  rintro ⟨⟨a, ha⟩, h, _⟩
  obtain ⟨hb, h₃⟩ := MO472018.counterexample a ha
  have eq : b a 2 0 1 = a 3 := h a ha 2 0 1
  omega

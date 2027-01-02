import OMAStatements.S_oeis_a115047_c2

open OMA.S_oeis_a115047_c2 Finset

private lemma factor (m j : ℕ) (hj : j ≤ m) :
    m + 3 ∣ (m + 4).choose (j + 2) * (j + 1) * (m - j + 1) := by
  have h := Nat.choose_mul_succ_eq (m + 2) (j + 1)
  rw [show m + 2 + 1 - (j + 1) = m - j + 2 by omega] at h
  have e : (j + 1) * (m - j + 1) + (m + 3) = (j + 2) * (m - j + 2) := by
    generalize hx : m - j = k
    rw [show m = j + k by omega]
    ring
  apply (Nat.dvd_add_iff_left (dvd_mul_left (m + 3) ((m + 4).choose (j + 2)))).mpr
  rw [mul_assoc, ← mul_add, e, ← mul_assoc, ← Nat.add_one_mul_choose_eq (m + 3) (j + 1),
    mul_assoc, ← h]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

private lemma exactDiv (m : ℕ) (f : ℕ → ℕ) (hp : (m + 4).Prime) :
    2 * (m + 3) ∣ numerator m f := by
  let t := fun j => m.choose j * (m + 4).choose (j + 2) *
    f j * f (m - j) * (j + 1) * (m - j + 1)
  let u := fun j => if j < m - j then t j else 0
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := odd
  have eq : numerator m f = 2 * ∑ j ∈ range (m + 1), u j := by
    rw [two_mul]
    conv_rhs => lhs; rw [← sum_range_reflect u (m + 1)]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    change t j = u (m - j) + u j
    have sym : t (m - j) = t j := by
      have hc := Nat.choose_symm (show j + 2 ≤ m + 4 by omega)
      rw [show m + 4 - (j + 2) = m - j + 2 by omega] at hc
      unfold t
      rw [Nat.choose_symm (show j ≤ m by omega), hc, show m - (m - j) = j by omega]
      ring
    simp only [u, sym, show m - (m - j) = j by omega]
    split_ifs <;> omega
  rw [eq]
  apply mul_dvd_mul_left
  apply Finset.dvd_sum
  intro j hj
  rw [mem_range] at hj
  unfold u
  split
  · have hd := factor m j (by omega)
    unfold t
    convert dvd_mul_of_dvd_right hd (m.choose j * f j * f (m - j)) using 1
    ring
  · exact dvd_zero _

private lemma primeDiv (m : ℕ) (f : ℕ → ℕ) (hp : (m + 4).Prime) :
    m + 4 ∣ numerator m f / (2 * (m + 3)) := by
  have hd : m + 4 ∣ numerator m f := by
    apply Finset.dvd_sum
    intro j hj
    rw [mem_range] at hj
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact dvd_mul_of_dvd_right (hp.dvd_choose_self (by omega) (by omega)) _
  have h :
    m + 4 ∣ 2 * (m + 3) * (numerator m f / (2 * (m + 3))) := by
      rw [Nat.mul_div_cancel' (exactDiv m f hp)]
      exact hd
  exact (hp.dvd_mul.mp h).resolve_left fun h' =>
    (hp.dvd_mul.mp h').elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

theorem OMA.solution : type_of% @OMA.S_oeis_a115047_c2.main := by
  intro p h hp
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 4 := ⟨p - 4, by omega⟩
  rw [show m + 4 - 3 = m + 1 by omega, b, if_neg (by omega)]
  exact primeDiv m _ hp

import OMAStatements.S_mo_325563

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_mo_325563_proof

open OMA.S_mo_325563 Finset

lemma q0 : q ≠ 0 := RatFunc.X_ne_zero

lemma qne {z : ℤ} (hz : z ≠ 0) : 1 - q ^ z ≠ 0 := fun h => by
  obtain ⟨n, hn, h⟩ :=
    (isOfFinOrder_iff_zpow_eq_one.2 ⟨z, hz, (sub_eq_zero.1 h).symm⟩).exists_pow_eq_one
  exact RatFunc.transcendental_X ⟨_, Polynomial.X_pow_sub_C_ne_zero hn (1 : ℚ), by simpa [q, sub_eq_zero] using h⟩

lemma h1q : 1 - q ≠ 0 := by simpa using qne one_ne_zero

lemma qn_ne {z : ℤ} (hz : z ≠ 0) : qn z ≠ 0 := div_ne_zero (qne hz) h1q

lemma qn_neg (z : ℤ) : qn (-z) = -(q ^ (-z) * qn z) := by
  grind [qn, zpow_neg, zpow_ne_zero, q0]

lemma qbin_nat (x : ℤ) (b : ℕ) :
    qbin x b = (∏ l ∈ range b, qn (x - l)) / ∏ l ∈ range b, qn (l + 1) := by
  simp [qbin, qn, ← prod_div_distrib, div_div_div_cancel_right₀ h1q]

lemma qbin_shift (x : ℤ) (b : ℕ) :
    qn (b + 1) * qn (x + 1) * qbin x (b + 1) = qn (x - b + 1) * qn (x - b) * qbin (x + 1) b := by
  have h := (prod_range_succ' (fun l : ℕ => qn (x + 1 - l)) b).symm.trans (prod_range_succ _ _)
  simp at h
  have := qn_ne (z := b + 1) (by omega)
  have : ∏ l ∈ range b, qn (l + 1) ≠ 0 := prod_ne_zero_iff.2 fun l _ => qn_ne (by omega)
  rw [← Nat.cast_add_one, qbin_nat, qbin_nat, prod_range_succ, prod_range_succ]
  grind

def a (i k : ℤ) : ℤ := (i - k) * (i - k - 1) / 2

def c (m k : ℕ) : ℤ :=
  (((m / 2 : ℕ) : ℤ) - k) * (((m / 2 : ℕ) : ℤ) + (if m % 2 = 0 then 5 else 7) - 3 * k) / 2

noncomputable def t (i m k : ℕ) : K :=
  q ^ a i k * qbin (i + k + -m) (i - k + 1) * (q ^ c m k * (qn m / qn (m - k)) * qbin (m - k) k)

lemma step (i m k : ℕ) (hk : k + 1 < m) :
    qn (m - 1 - i) * qn (i + 1) * t i m k =
      qn (m - k) * qn k * t i m k - qn (m - (k + 1 : ℕ)) * qn (k + 1 : ℕ) * t i m (k + 1) := by
  have hid : qn (m - 1 - i) * qn (i + 1) =
      qn (m - k) * qn k + q ^ (k : ℤ) * qn (i + 1 - k) * qn (m - 1 - i - k) := by
    have := h1q
    have := q0
    simp only [qn, zpow_sub₀ q0, zpow_add₀ q0, zpow_one]
    field_simp
    ring
  rw [hid]
  obtain hik | hik := Nat.lt_or_ge i k
  · obtain h | h : (i : ℤ) + 1 - k = 0 ∨ (i : ℤ) - k + 1 < 0 := by omega
    all_goals simp (disch := omega) [t, qbin, qn, h]
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hik
    have ha : a (k + b : ℕ) (k + 1) = a (k + b : ℕ) k + (1 - b) := by
      unfold a
      rw [← Int.add_mul_ediv_left _ _ two_ne_zero]
      push_cast
      ring_nf
    have hc : c m (k + 1) = c m k + (3 * k - m - 1) := by
      unfold c
      rw [show (if m % 2 = 0 then (5 : ℤ) else 7) = 2 * m - 4 * (m / 2 : ℕ) + 5 by split <;> omega,
        ← Int.add_mul_ediv_left _ _ two_ne_zero]
      push_cast
      ring_nf
    have hp : q ^ (1 - b : ℤ) * q ^ (3 * k - m - 1 : ℤ) = q ^ (k : ℤ) * q ^ (-(k + b + k - m + 1 : ℤ)) *
        q ^ (-((m : ℤ) - 2 * k - 1)) * q ^ (-((m : ℤ) - 2 * k)) := by
      simp only [← zpow_add₀ q0]
      congr 1
      omega
    have := qbin_shift (k + b + k - m) b
    have := qbin_shift (m - k - 1) k
    have := qn_neg (k + b + k - m + 1)
    have := qn_neg (m - 2 * k - 1)
    have := qn_neg (m - 2 * k)
    have := qn_ne (z := (m : ℤ) - k) (by omega)
    have := qn_ne (z := (m : ℤ) - k - 1) (by omega)
    simp only [t, Nat.cast_add_one, ha, hc, zpow_add₀ q0]
    grind

end OMA_mo_325563_proof

open OMA.S_mo_325563 OMA_mo_325563_proof Finset in
theorem OMA.solution : type_of% @OMA.S_mo_325563.main := by
  intro n m hnm hmn
  funext i
  have := i.is_lt
  refine (Fin.sum_univ_eq_sum_range (t i m) n).trans ?_
  refine (mul_eq_zero.1 ?_).resolve_left
    (mul_ne_zero (qn_ne (z := m - 1 - i.val) (by omega)) (qn_ne (z := i.val + 1) (by omega)))
  rw [mul_sum, sum_congr rfl fun k hk => step i m k (by simp at hk; omega),
    sum_range_sub' fun k : ℕ => qn (m - k) * qn k * t i m k]
  have : qbin (m - n) n = 0 := by
    rw [← Nat.cast_sub (by omega), qbin_nat,
      prod_eq_zero (mem_range.2 (show m - n < n by omega)) (by simp [qn]), zero_div]
  simp [t, this, qn]

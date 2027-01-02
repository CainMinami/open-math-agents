import OMAStatements.S_oeis_a366133_c2

namespace OMA.S_oeis_a366133_c2

private theorem deriv_dvd (n : ℕ) (a : ℕ → ℤ)
    (ha : ∀ j, (n.choose j : ℤ) ∣ a j) (k : ℕ) :
    (n.choose k : ℤ) ∣ derivRow n a k := by
  apply Finset.dvd_sum
  intro j hj
  have h : k < j := (Finset.mem_Ioc.mp hj).1
  apply dvd_mul_of_dvd_left
  refine dvd_trans ?_ (mul_dvd_mul_right (ha j) (j.choose k : ℤ))
  rw [← Nat.cast_mul, Nat.choose_mul h.le, Nat.cast_mul]
  exact dvd_mul_right _ _

private theorem row_dvd (n r : ℕ) : ∀ k, (n.choose k : ℤ) ∣ iterateRow n r k := by
  have base (k : ℕ) : (n.choose k : ℤ) ∣ (if k = n then 1 else 0 : ℤ) := by
    by_cases h : k = n <;> simp [h]
  induction r with
  | zero => exact base
  | succ r ih =>
    intro k
    rw [iterateRow]
    exact dvd_add (dvd_add (base k) (deriv_dvd n _ ih k))
      (deriv_dvd n _ (deriv_dvd n _ ih) k)

private theorem coprime_dvd (n k : ℕ) (hk : 0 < k) (hc : n.Coprime k) :
    (n : ℤ) ∣ triangle n k := by
  have hd : n ∣ n.choose k * k := by
    cases n with
    | zero => simp [Nat.choose_eq_zero_of_lt hk]
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        rw [← Nat.add_one_mul_choose_eq]
        exact dvd_mul_right _ _
  have h : n ∣ n.choose k := hc.dvd_of_dvd_mul_right hd
  exact dvd_trans (Int.natCast_dvd_natCast.mpr h) (row_dvd n n k)

end OMA.S_oeis_a366133_c2

open OMA.S_oeis_a366133_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a366133_c2.main := by
  constructor
  · intro p k hp hk hkp
    exact coprime_dvd p k hk (hp.coprime_iff_not_dvd.mpr
      (fun h => (Nat.not_le_of_lt hkp) (Nat.le_of_dvd hk h)))
  · intro m k hk _ ho
    exact coprime_dvd _ k hk ((Nat.coprime_two_left.mpr ho).pow_left m)

import OMAStatements.S_mo_365623_c2

namespace OMA.P_mo_365623_c2

open OMA.S_mo_365623_c2

private lemma prime_dvd_choose_pow {p r k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hk2 : k < p ^ r) :
    p ∣ (p ^ r).choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : k * (p ^ r).choose k = p ^ r * (p ^ r - 1).choose (k - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (p ^ r - 1) (k - 1)
    have hr : 1 ≤ p ^ r := by omega
    rw [Nat.sub_add_cancel hr, Nat.sub_add_cancel hk1] at h1
    linarith
  have hch_pos : 0 < (p ^ r).choose k := Nat.choose_pos (le_of_lt hk2)
  have hch'_pos : 0 < (p ^ r - 1).choose (k - 1) := Nat.choose_pos (by omega)
  have hv_lt : padicValNat p k < r := by
    by_contra hge
    push Not at hge
    have hdvd : p ^ r ∣ k := by
      have h1 : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
      exact dvd_trans (Nat.pow_dvd_pow p hge) h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hv_eq : padicValNat p (k * (p ^ r).choose k) =
      padicValNat p (p ^ r * (p ^ r - 1).choose (k - 1)) := by
    rw [hmul]
  rw [padicValNat.mul (by omega) hch_pos.ne',
    padicValNat.mul (pow_pos hp.pos r).ne' hch'_pos.ne',
    padicValNat.prime_pow] at hv_eq
  have hv_pos : 1 ≤ padicValNat p ((p ^ r).choose k) := by omega
  have h1 : p ^ 1 ∣ (p ^ r).choose k := dvd_trans (Nat.pow_dvd_pow p hv_pos) pow_padicValNat_dvd
  simpa using h1

private lemma not_admitsOne_prime_pow (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) :
    ¬ AdmitsOne (p ^ r) := by
  rintro ⟨S, hS, hsum⟩
  have hdvd : (p : ℤ) ∣ signedSum (p ^ r) S := by
    unfold signedSum
    refine Finset.dvd_sum fun k hk => ?_
    have hk_mem := Finset.mem_Ico.mp (hS hk)
    have hp_dvd : p ∣ (p ^ r).choose k := prime_dvd_choose_pow hp hk_mem.1 hk_mem.2
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hp_dvd) _
  rw [hsum] at hdvd
  have h1 : p ∣ 1 := Int.ofNat_dvd.mp hdvd
  have := Nat.le_of_dvd one_pos h1
  have := hp.two_le
  omega

theorem main :
    (∀ p r : ℕ, p.Prime → 1 ≤ r → ¬ AdmitsOne (p ^ r)) ∧
    ¬ (∀ i : ℕ, 3 ≤ i → Odd i → AdmitsOne i) := by
  refine ⟨not_admitsOne_prime_pow, fun h => ?_⟩
  have h3 := not_admitsOne_prime_pow 3 1 Nat.prime_three le_rfl
  rw [pow_one] at h3
  exact h3 (h 3 le_rfl ⟨1, rfl⟩)

end OMA.P_mo_365623_c2

theorem OMA.solution : type_of% @OMA.S_mo_365623_c2.main :=
  OMA.P_mo_365623_c2.main

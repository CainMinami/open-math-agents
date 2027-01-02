import OMAReductions.R_oeis_a114784_R2_H1_R1_H1_R1

-- Credit: @kumagi
-- Exact returns for A114784, using the decimal identities of
-- @MonMothma1ABY (#402974) and our recurrence from #428516.
open OMA.S_oeis_a114784 OMA.R_oeis_a114784_R2_H1_R1 OMA.R_oeis_a114784_R2_H1_R1_H1_R1

namespace A114784Returns

theorem repunit (q j : ℕ) :
    q ∣ (10^j-1)/9 ↔ orderOf (10 : ZMod (9*q)) ∣ j := by
  have h : 1 ≤ (10:ℕ)^j := Nat.one_le_pow j 10 (by decide)
  have e : 9 * ((10^j-1)/9) = 10^j-1 := by have := exact_geom j; omega
  rw [← Nat.mul_dvd_mul_iff_left (by decide : 0 < 9), e,
    ← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff, orderOf_dvd_iff_pow_eq_one]
  push_cast
  exact eq_comm

/-- Retain the factor nine, since the divisor may be a multiple of three. -/
theorem returns {p k q : ℕ} (hp : p.Coprime 10) (hk : q ∣ prefixed k p) (j : ℕ) :
    q ∣ prefixed (k+j) p ↔ orderOf (10 : ZMod (9*q)) ∣ j := by
  rw [← repunit]
  refine ⟨fun hl => (recurrence hp hk hl).1, fun hr => ?_⟩
  have h := shift_scaled p k j
  have e : 10^j-1 = 9*((10^j-1)/9) := by have := exact_geom j; omega
  rw [e, mul_left_comm _ 9, ← mul_add] at h
  rw [Nat.mul_left_cancel (by decide : 0 < 9) h]
  exact dvd_add hk (dvd_mul_of_dvd_right hr _)

theorem positive_period {p k q : ℕ} (hp : p.Coprime 10) (hk : q ∣ prefixed k p) :
    0 < orderOf (10 : ZMod (9*q)) := by
  have hc : q.Coprime 10 := (coprime_ten p k hp).of_dvd_left hk
  have hq : q ≠ 0 := by
    rintro rfl
    exact absurd hc (by decide)
  let _ : NeZero (9*q) := ⟨by omega⟩
  have hu : IsUnit (10 : ZMod (9*q)) := by
    have h : Nat.Coprime 10 (9*q) := Nat.Coprime.mul_right (by decide) hc.symm
    simpa using (ZMod.unitOfCoprime 10 h).isUnit
  exact hu.isOfFinOrder.orderOf_pos

/-- Exact sieve count for a length interval beginning at any hit. -/
theorem hits {p k q : ℕ} (hp : p.Coprime 10) (hk : q ∣ prefixed k p) (J : ℕ) :
    ((Finset.range (J+1)).filter (fun j => q ∣ prefixed (k+j) p)).card =
      J / orderOf (10 : ZMod (9*q)) + 1 := by
  let T := orderOf (10 : ZMod (9*q))
  have ht : 0 < T := positive_period hp hk
  have hset : (Finset.range (J+1)).filter (fun j => q ∣ prefixed (k+j) p) =
      (Finset.range (J/T+1)).image (fun i => i*T) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, returns hp hk, Finset.mem_image]
    constructor
    · rintro ⟨hj, i, rfl⟩
      refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ?_), mul_comm _ _⟩
      rw [Nat.le_div_iff_mul_le ht, mul_comm]
      exact hj
    · rintro ⟨i,hi,rfl⟩
      have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact ⟨(Nat.le_div_iff_mul_le ht).mp h, dvd_mul_left _ _⟩
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right ht h),
    Finset.card_range]

/-- A common divisor forces a multiplicative gap for the whole candidate,
even for composite q and for k = 0. -/
theorem growth {p k l q : ℕ} (hp : p.Coprime 10) (hkl : k < l)
    (hk : q ∣ prefixed k p) (hl : q ∣ prefixed l p) :
    (2*q+1) * prefixed k p < prefixed l p := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hkl.le
  have hj : 0 < j := by omega
  have dvd := (repunit q j).mpr ((returns hp hk j).mp hl)
  have hr : 0 < (10^j-1)/9 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ j by omega)
    rw [pow_one] at h
    omega
  have le := Nat.le_of_dvd hr dvd
  have lt := Nat.mul_lt_mul_of_pos_right (digit_upper p k) hr
  rw [(recurrence hp hk hl).2]
  have h := Nat.mul_le_mul_left (prefixed k p) le
  nlinarith only [h,lt]

end A114784Returns

theorem OMA.solution : OMA.R_oeis_a114784_R2_H1_R1_H1_R1.H1 := by
  intro p k l q d hp hkl hk hl lo
  rw [pow_succ]
  apply le_trans _ (A114784Returns.growth hp hkl hk hl).le
  rw [mul_comm (q^d)]
  exact Nat.mul_le_mul (by omega) lo

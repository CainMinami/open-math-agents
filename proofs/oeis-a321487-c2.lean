import OMAStatements.S_oeis_a321487_c2

open Finset OMA.S_oeis_a321487_c2

private lemma expandCube {R : Type} [CommRing R] (a b : R) (hb : b ^ 3 = 0) (m : ℕ) :
    2 * (a + b) ^ (m + 2) = 2 * a ^ (m + 2) +
      2 * (m + 2 : R) * b * a ^ (m + 1) +
      (m + 2 : R) * (m + 1) * b ^ 2 * a ^ m := by
  induction m with
  | zero => norm_num; ring
  | succ m ih =>
    push_cast
    linear_combination (a + b) * ih + ((m : R) + 2) * (m + 1) * a ^ m * hb

private lemma lowerSum (n : ℕ) (hn : 1 < n) (hc : n.Coprime (2 ^ n - 2))
    (h2 : Nat.Coprime 2 n) :
    n ∣ ∑ k ∈ Ico 1 n, k ^ (n - 1) := by
  have : NeZero n := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 2 h2
  let S := ∑ x : ZMod n, x ^ (n - 1)
  have hs : (2 : ZMod n) ^ (n - 1) * S = S := by
    let e : ZMod n ≃ ZMod n :=
      { toFun := fun x => (u : ZMod n) * x
        invFun := fun x => (↑u⁻¹ : ZMod n) * x
        left_inv := by intro x; simp [← mul_assoc]
        right_inv := by intro x; simp [← mul_assoc] }
    have h := Equiv.sum_comp e (fun x => x ^ (n - 1))
    change (∑ x : ZMod n, ((u : ZMod n) * x) ^ (n - 1)) = S at h
    simpa only [S, u, ZMod.coe_unitOfCoprime, Nat.cast_ofNat, mul_pow, mul_sum] using h
  have hz : S = 0 := by
    have hu := (ZMod.unitOfCoprime _ hc.symm).isUnit
    rw [ZMod.coe_unitOfCoprime] at hu
    apply hu.mul_right_inj.mp
    rw [mul_zero, Nat.cast_sub (show 2 ≤ 2 ^ n from by
      simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hn.le)]
    push_cast
    rw [sub_mul, show (2 : ZMod n) ^ n = 2 * 2 ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn.le], mul_assoc, hs, sub_self]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [sum_Ico_eq_sub _ hn.le, sum_range_one, Nat.cast_zero, zero_pow (by omega : n - 1 ≠ 0),
    sub_zero, ← hz]
  unfold S
  apply sum_bij (fun (i : ℕ) _ => (i : ZMod n))
  · simp
  · intro i hi j hj h
    simpa [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val h
  · intro x _
    exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  · intros; rfl

private lemma paired (n : ℕ) (hn : 1 < n) (ho : Odd n) (k : ℕ) (hk : k < n) :
    2 * ((k : ZMod (n ^ 3)) ^ n + ((↑(n - k) : ZMod (n ^ 3))) ^ n) =
      2 * (n : ZMod (n ^ 3)) ^ 2 * k ^ (n - 1) := by
  have he : Even (n - 1) := by
    rw [Nat.odd_iff] at ho; rw [Nat.even_iff]; omega
  have hb : (n : ZMod (n ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have h := expandCube (-(k : ZMod (n ^ 3))) n hb (n - 2)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega,
    ho.neg_pow, he.neg_pow, Nat.cast_sub (by omega : 2 ≤ n)] at h
  push_cast at h
  rw [Nat.cast_sub hk.le, sub_eq_neg_add]
  linear_combination h + ((n : ZMod (n ^ 3)) - 1) * (-(k : ZMod (n ^ 3))) ^ (n - 2) * hb

theorem OMA.solution : type_of% @OMA.S_oeis_a321487_c2.main := by
  rintro n ⟨hn, hc⟩
  have h2 : Nat.Coprime 2 n :=
    (hc.of_dvd_right (show 2 ∣ 2 ^ n - 2 from Nat.dvd_sub
      (dvd_pow_self 2 (by omega : n ≠ 0)) (dvd_refl 2))).symm
  have ho : Odd n := Nat.coprime_two_left.mp h2
  have ha : A121707 n := by
    refine ⟨hn, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    let R := ZMod (n ^ 3)
    have hr : (∑ k ∈ Ico 1 n, (↑(n - k) : R) ^ n) = ∑ k ∈ Ico 1 n, (k : R) ^ n := by
      apply sum_bij (fun i _ => n - i)
      · simp only [mem_Ico]; intros; omega
      · simp only [mem_Ico]; intros; omega
      · intro j hj
        simp only [mem_Ico] at *
        exact ⟨n - j, by omega, by omega⟩
      · intros; rfl
    have h := sum_congr (s₁ := Ico 1 n) rfl
      (fun k hk => paired n hn ho k (mem_Ico.mp hk).2)
    rw [← mul_sum, sum_add_distrib, hr, ← mul_sum] at h
    have hz : (n : R) ^ 2 * (∑ k ∈ Ico 1 n, (k : R) ^ (n - 1)) = 0 := by
      norm_cast
      rw [ZMod.natCast_eq_zero_iff, pow_succ]
      exact Nat.mul_dvd_mul_left _ (lowerSum n hn hc h2)
    rw [mul_assoc, hz, mul_zero, ← two_mul] at h
    have hu := (ZMod.unitOfCoprime 2 (h2.pow_right 3)).isUnit
    rw [ZMod.coe_unitOfCoprime, Nat.cast_ofNat] at hu
    exact hu.mul_right_inj.mp ((hu.mul_right_inj.mp (h.trans (mul_zero _).symm)).trans
      (mul_zero _).symm)
  exact ⟨ha, fun h => h.2, fun h => ⟨ha, h⟩⟩

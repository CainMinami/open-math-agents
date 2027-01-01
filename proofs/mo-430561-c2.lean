import OMAStatements.S_mo_430561_c2
open Polynomial OMA.S_mo_430561_c2

private lemma linearize {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (F : R[X]) (t x : A) (ht : t ^ 2 = 0) :
    aeval (t * x) F = aeval (0 : A) F + (aeval t F - aeval (0 : A) F) * x := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg, map_add, map_add]; ring
  | monomial n a =>
    simp only [aeval_monomial, mul_pow]
    match n with
    | 0 => simp
    | 1 => simp [mul_assoc]
    | n + 2 => simp [pow_add, ht]

private noncomputable def onPoints {R : Type} [CommRing R] {F : R[X]} (h : additiveOn R F)
    (A : Type) [CommRing A] [Algebra R A] : A →+ A :=
  AddMonoidHom.mk' (fun x : A => aeval x F) (h A)


private lemma scaled_pow {A : Type} [CommRing A] {p m : ℕ} (hp : Nat.Prime p)
    (hz : (p : A) ^ (m + 1) = 0) (x y : A) :
    (p : A) ^ m * (x + y) ^ p = (p : A) ^ m * x ^ p + (p : A) ^ m * y ^ p := by
  rw [add_pow, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have he : ∑ i ∈ Finset.range p, (p : A) ^ m *
      (x ^ i * y ^ (p - i) * (p.choose i : A)) = (p : A) ^ m * y ^ p := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos)]
    · simp
    · intro i hi hi0
      obtain ⟨k, hk⟩ := hp.dvd_choose_self hi0 (Finset.mem_range.mp hi)
      rw [hk, Nat.cast_mul]
      calc
        _ = (p : A) ^ (m + 1) * (x ^ i * y ^ (p - i) * k) := by ring
        _ = 0 := by rw [hz, zero_mul]
  rw [he]
  simp [add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_430561_c2.main := by
  intro p m hp hm R instR hchar
  let : NeZero p := ⟨hp.ne_zero⟩
  have hz (A : Type) [CommRing A] [Algebra R A] : (p : A) ^ (m + 1) = 0 := by
    simpa only [map_natCast, Nat.cast_pow, map_pow, map_zero] using congrArg (algebraMap R A) (CharP.cast_eq_zero R (p ^ (m + 1)))
  have hn : (p : R) ^ m ≠ 0 := by
    rw [← Nat.cast_pow, Ne, CharP.cast_eq_zero_iff R (p ^ (m + 1))]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _) (Nat.pow_lt_pow_right hp.one_lt (by omega))
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ hinj
    have hk : (p : K) = 0 := eq_zero_of_pow_eq_zero (hz K)
    have hlt : p < p ^ (m + 1) := by
      simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < m + 1 by omega)
    have he : (p : ZMod (p ^ (m + 1))) = 0 := by
      apply hinj
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hk]
    exact Nat.not_dvd_of_pos_of_lt hp.pos hlt
      ((CharP.cast_eq_zero_iff _ (p ^ (m + 1)) p).mp he)
  · intro F hadd h1 A _ _
    have hA : aeval (1 : A) F = 0 := by
      simpa [h1] using (aeval_algebraMap_apply A (1 : R) F)
    have hmul (x : A) : aeval ((p : A) ^ m * x) F = (p : A) ^ m * aeval x F := by
      have h := map_nsmul (onPoints hadd A) (p ^ m) x
      simp only [nsmul_eq_mul, Nat.cast_pow] at h
      exact h
    have ht : ((p : A) ^ m) ^ 2 = 0 := by
      rw [← pow_mul, show m * 2 = m + 1 + (m - 1) by omega, pow_add, hz A, zero_mul]
    have h0 : aeval (0 : A) F = 0 := map_zero (onPoints hadd A)
    have hpt : aeval ((p : A) ^ m) F = 0 := by simpa [hA] using hmul 1
    have killed (x : A) : (p : A) ^ m * aeval x F = 0 := by
      rw [← hmul, linearize F _ x ht, h0, hpt]
      ring
    refine ⟨killed, ?_⟩
    rintro hinj ⟨x, hx⟩
    apply hn
    apply hinj
    simpa [hx] using killed x
  · let F : R[X] := C ((p : R) ^ m) * (X ^ p - X)
    have hadd : additiveOn R F := by
      intro A _ _ x y
      simp only [F, map_mul, map_pow, map_natCast, map_sub, aeval_X]
      rw [mul_sub, scaled_pow hp (hz A)]
      ring
    refine ⟨?_, hadd, ?_⟩
    · intro he
      have hc := congrArg (fun f : R[X] => f.coeff p) he
      simp only [coeff_C_mul, coeff_sub, coeff_X_pow, coeff_X, coeff_zero] at hc
      exact hn (by simpa [hp.one_lt.ne] using hc)
    · intro A _ _ x e he _ _
      rw [hadd A, add_eq_left]
      change onPoints hadd A (∑ i, (i.val : A) * e i) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [← nsmul_eq_mul, map_nsmul]
      have hi : onPoints hadd A (e i) = 0 := by
        change aeval (e i) F = 0
        simp [F, IsIdempotentElem.pow_eq (he i) hp.ne_zero]
      rw [hi, smul_zero]

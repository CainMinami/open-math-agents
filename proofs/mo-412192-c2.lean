import OMAStatements.S_mo_412192_c2

open OMA.S_mo_412192_c2 PowerSeries

namespace JTrace

private lemma coeff_two_mul (f g : PowerSeries ℤ) :
    coeff 2 (f * g) = constantCoeff f * coeff 2 g + coeff 1 f * coeff 1 g +
      coeff 2 f * constantCoeff g := by
  have hd : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [coeff_mul, hd]
  simp [coeff_zero_eq_constantCoeff_apply, add_assoc]

private lemma second_power (f : PowerSeries ℤ) (h : constantCoeff f = 1) (n : ℕ) :
    2 * coeff 2 (f ^ n) =
      2 * n * coeff 2 f + (n : ℤ) * (n - 1) * coeff 1 f ^ 2 := by
  induction n with
  | zero => norm_num [coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_two_mul, coeff_one_pow, map_pow, h, one_pow, one_pow,
      Nat.cast_succ]
    linear_combination ih

private lemma delta_coeffs :
    constantCoeff deltaUnit = 1 ∧ coeff 1 deltaUnit = -24 ∧ coeff 2 deltaUnit = 252 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deltaUnit, constantCoeff_mk]
    simp
  · rw [deltaUnit, coeff_mk, coeff_one_pow]
    norm_num [Finset.prod_range_succ, coeff_one, coeff_X]
  · rw [deltaUnit, coeff_mk, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, zero_add, pow_one]
    let f : PowerSeries ℤ := (1 - X) * (1 - X ^ 2)
    have hf : constantCoeff f = 1 := by simp [f]
    have hf1 : coeff 1 f = -1 := by
      norm_num [f, coeff_one_mul, coeff_one, coeff_X_pow, coeff_X]
    have hf2 : coeff 2 f = -1 := by
      norm_num [f, coeff_two_mul, coeff_one, coeff_X_pow, coeff_X]
    have h := second_power f hf 24
    norm_num [hf1, hf2] at h
    change coeff 2 (f ^ 24) = 252
    omega

private lemma eis_coeffs :
    constantCoeff eisenstein4 = 1 ∧ coeff 1 eisenstein4 = 240 ∧
      coeff 2 eisenstein4 = 2160 := by
  norm_num [eisenstein4, constantCoeff_mk, coeff_mk, Nat.prime_two.divisors]

private lemma j_coeffs : coeff 1 qJ = 744 ∧ coeff 2 qJ = 196884 := by
  obtain ⟨d0, d1, d2⟩ := delta_coeffs
  obtain ⟨e0, e1, e2⟩ := eis_coeffs
  let u := invOfUnit deltaUnit 1
  have hu : deltaUnit * u = 1 := mul_invOfUnit _ _ (by simpa using d0)
  have u0 : constantCoeff u = 1 := by simp [u, constantCoeff_invOfUnit]
  have u1 : coeff 1 u = 24 := by
    have h := congrArg (coeff 1) hu
    norm_num [coeff_one_mul, d0, d1, u0, coeff_one] at h
    omega
  have u2 : coeff 2 u = 324 := by
    have h := congrArg (coeff 2) hu
    norm_num [coeff_two_mul, d0, d1, d2, u0, u1, coeff_one] at h
    omega
  change coeff 1 (eisenstein4 ^ 3 * u) = _ ∧ coeff 2 (eisenstein4 ^ 3 * u) = _
  rw [show eisenstein4 ^ 3 = eisenstein4 * eisenstein4 * eisenstein4 by ring]
  norm_num [coeff_two_mul, coeff_one_mul, e0, e1, e2, u0, u1, u2]

private lemma fibre_poly (J : ℂ) :
    (fibre J).toPoly = (Polynomial.X + Polynomial.C 256) ^ 3 -
      Polynomial.C J * Polynomial.X ^ 2 := by
  simp only [fibre, Cubic.toPoly, map_sub, map_mul, map_one, map_pow, map_ofNat]
  ring

private lemma zero_fibre :
    twoNeighbours 0 = Multiset.replicate 3 (16 * (16 - 1) ^ 3) := by
  rw [twoNeighbours, Cubic.roots, fibre_poly, map_zero, zero_mul, sub_zero,
    Polynomial.roots_pow, Polynomial.roots_X_add_C, Multiset.nsmul_singleton,
    Multiset.map_replicate]
  congr 1
  norm_num [targetJ]

/-- 对三个根使用 Vieta 公式，保留重根。 -/
private lemma trace_formula (J : ℂ) :
    (twoNeighbours J).sum = (J - ((coeff 1 qJ : ℤ) : ℂ)) ^ 2 +
      3 * ((coeff 1 qJ : ℤ) : ℂ) - 2 * ((coeff 2 qJ : ℤ) : ℂ) := by
  have ha : (fibre J).a ≠ 0 := one_ne_zero
  obtain ⟨x, y, z, hr⟩ := (Cubic.splits_iff_roots_eq_three
    (φ := RingHom.id ℂ) ha).mp (IsAlgClosed.splits _)
  have hs := Cubic.b_eq_three_roots ha hr
  have hp := Cubic.c_eq_three_roots ha hr
  have hq := Cubic.d_eq_three_roots ha hr
  change (fibre J).roots = {x, y, z} at hr
  simp only [fibre, RingHom.id_apply, one_mul] at hs hp hq
  have hxyz : x * y * z ≠ 0 := by
    rw [← neg_neg (x * y * z), ← hq]
    norm_num
  obtain ⟨hxy, hz⟩ := mul_ne_zero_iff.mp hxyz
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  have hi : 1 / x + 1 / y + 1 / z = -(3 / 256 : ℂ) := by
    field_simp
    linear_combination -256 * hp + 3 * hq
  have expand (t : ℂ) (ht : t ≠ 0) :
      targetJ t = t ^ 2 + 48 * t + 768 + 4096 * (1 / t) := by
    unfold targetJ
    field_simp
    ring
  rw [twoNeighbours, hr, j_coeffs.1, j_coeffs.2]
  change (Multiset.map targetJ (x ::ₘ y ::ₘ {z})).sum = _
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_singleton,
    expand x hx, expand y hy, expand z hz]
  push_cast
  calc
    _ = (x + y + z) ^ 2 - 2 * (x * y + x * z + y * z) +
        48 * (x + y + z) + 3 * 768 + 4096 * (1 / x + 1 / y + 1 / z) := by ring
    _ = _ := by rw [← neg_neg (x + y + z), ← hs, ← hp, hi]; ring

private lemma factor_from_trace (a b : ℤ)
    (h : ∀ J : ℂ, (twoNeighbours J).sum = (J - a) ^ 2 + 3 * a - 2 * b) :
    a ^ 2 + 3 * a - 2 * b = 3 * (16 * (16 - 1) ^ 3) := by
  have h0 := (h 0).symm
  rw [zero_fibre, Multiset.sum_replicate, nsmul_eq_mul, zero_sub, neg_sq] at h0
  exact_mod_cast h0

private lemma prime_support (p : ℕ) (hp : p.Prime) :
    p ∣ ((3 * (16 * (16 - 1) ^ 3) : ℤ).natAbs) ↔ p = 2 ∨ p = 3 ∨ p = 5 := by
  change p ∣ 3 * (2 ^ 4 * (3 * 5) ^ 3) ↔ _
  have hp4 (n : ℕ) : p ∣ n ^ 4 ↔ p ∣ n :=
    ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩
  have hp3 (n : ℕ) : p ∣ n ^ 3 ↔ p ∣ n :=
    ⟨hp.dvd_of_dvd_pow, fun h => dvd_pow h (by decide)⟩
  rw [hp.dvd_mul, hp.dvd_mul, hp4, hp3, hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)]
  tauto

end JTrace

open JTrace

theorem OMA.solution : type_of% @OMA.S_mo_412192_c2.main := by
  have h := factor_from_trace (coeff 1 qJ) (coeff 2 qJ) trace_formula
  refine ⟨j_coeffs.1, j_coeffs.2, trace_formula, zero_fibre, h, ?_⟩
  intro p hp
  rw [h]
  exact prime_support p hp

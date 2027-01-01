import OMAStatements.S_mo_262250_c2

namespace Counter262250

private lemma short {q x y z : ℤ} (hq : 0 < q)
    (hy : |y| ≤ q) (hz : |z| ≤ q)
    (h : (q+1)^2*x + ((q+1)^2+1)*y + ((q+1)^2+(q+1))*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have dy : q+1 ∣ y := by
    refine ⟨-((q+1)*(x+y+z)+z), ?_⟩
    linear_combination h
  rw [abs_le] at hy hz
  have ey := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dy (by omega)
  subst y
  have e : (q+1)*(x+z)+z = 0 := by
    apply mul_left_cancel₀ (show q+1 ≠ 0 by omega)
    linear_combination h
  have dz : q+1 ∣ z := ⟨-(x+z), by linear_combination e⟩
  have ez := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dz (by omega)
  subst z
  simp [show q+1 ≠ 0 by omega] at e
  exact ⟨e,rfl,rfl⟩

private lemma liftDiff {q p x y : ℤ} (hq : 0 < q) (hp : (q+2)*q^2 < p)
    (hx : |x| ≤ q^2) (hy : |y| ≤ q^2) (h : y ≡ x*(q+1) [ZMOD p]) :
    y = x*(q+1) := by
  have hb := mul_le_mul_of_nonneg_right hx (show 0 ≤ q+1 by omega)
  have ha := abs_sub (x*(q+1)) y
  rw [abs_mul, abs_of_pos (show 0 < q+1 by omega)] at ha
  have ht : |x*(q+1)-y| < p := by nlinarith
  rw [abs_lt] at ht
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp h) (by omega)
  omega

private lemma impossible {q p m r s u : ℤ} (hq : 0 < q) (hp : (q+2)*q^2 < p)
    (hm : q < m) (hm' : m < p-q)
    (hr : 0 ≤ r ∧ r ≤ q^2) (hs : 0 ≤ s ∧ s ≤ q^2) (hu : 0 ≤ u ∧ u ≤ q^2)
    (er : r ≡ m*(q+1)^2 [ZMOD p])
    (es : s ≡ m*((q+1)^2+1) [ZMOD p])
    (eu : u ≡ m*((q+1)^2+(q+1)) [ZMOD p]) : False := by
  have ht : s-r ≡ m [ZMOD p] := by
    simpa only [mul_add, mul_one, add_sub_cancel_left] using es.sub er
  have hv : u-r ≡ m*(q+1) [ZMOD p] := by
    simpa only [mul_add, add_sub_cancel_left] using eu.sub er
  have eq := liftDiff hq hp (x := s-r) (y := u-r) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    (hv.trans (ht.mul_right _).symm)
  have small : |s-r| ≤ q := by
    have b : |u-r| ≤ q^2 := by rw [abs_le]; omega
    rw [eq, abs_mul, abs_of_pos (show 0 < q+1 by omega)] at b
    by_contra! hn
    nlinarith
  rw [abs_le] at small
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp ht) (by omega)
  omega

end Counter262250

open Counter262250

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262250_c2.main) := by
  intro H
  obtain ⟨N, hN⟩ := H 3 (1/2) 1 1 2 1 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let q := N + 5
  have hq : 5 ≤ q := by unfold q; omega
  have hpos : 0 < q := by omega
  obtain ⟨p, prime, pl, pu⟩ := Nat.exists_prime_lt_and_le_two_mul ((q+2)*q^2) (by positivity)
  let a : Fin 3 → ℕ := ![(q+1)^2, (q+1)^2+1, (q+1)^2+(q+1)]
  have root : ((↑(q^2 : ℕ) : ℝ) ^ (1/2 : ℝ)) = q := by
    rw [← Real.sqrt_eq_rpow, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  have scale : (↑(q^2 : ℕ) : ℝ) ^ ((↑(1 : ℕ) : ℝ) + 1/2) = ↑(q^2*q : ℕ) := by
    rw [Real.rpow_add (by positivity), root, Nat.cast_one, Real.rpow_one, Nat.cast_mul]
  have bounds : ∀ i, 1 * (↑(q^2 : ℕ) : ℝ) ≤ (a i : ℝ) ∧
      (a i : ℝ) ≤ 2 * ↑(q^2 : ℕ) := by
    intro i
    suffices q^2 ≤ a i ∧ a i ≤ 2*q^2 by rw [one_mul]; exact_mod_cast this
    fin_cases i <;> simp [a] <;> constructor <;> nlinarith
  have rel : ∀ d : Fin 3 → ℤ, (∑ i, (a i : ℤ) * d i) = 0 →
      (∀ i, ((|d i| : ℤ) : ℝ) ≤ (↑(q^2 : ℕ) : ℝ) ^ (1/2 : ℝ)) → ∀ i, d i = 0 := by
    intro d hd hb
    rw [root] at hb
    simp [Fin.sum_univ_succ, a] at hd
    have h := short (q := (q : ℤ)) (x := d 0) (y := d 1) (z := d 2)
      (by omega) (by exact_mod_cast hb 1) (by exact_mod_cast hb 2) (by linear_combination hd)
    intro i
    fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  have lo : q^2*q ≤ p := by nlinarith
  have hi : p ≤ 3*(q^2*q) := by nlinarith [Nat.mul_le_mul_right (q^2) hq]
  obtain ⟨m, hm, hm', res⟩ := hN (q^2) (by unfold q; nlinarith) (by positivity) a p
    bounds rel prime (by rw [scale, one_mul]; exact_mod_cast lo)
    (by rw [scale]; exact_mod_cast hi)
  rw [Nat.cast_one, add_sub_cancel_right, root] at hm hm'
  rw [pow_one] at res
  let r (i : Fin 3) : ℤ := ↑(m * a i % p)
  have rb (i) : 0 ≤ r i ∧ r i ≤ (q : ℤ)^2 := by
    unfold r
    exact ⟨by positivity, by exact_mod_cast res i⟩
  have re (i) : r i ≡ (m : ℤ) * ↑(a i) [ZMOD (p : ℤ)] := by
    unfold r Int.ModEq
    rw [Int.natCast_emod, Int.emod_emod, Nat.cast_mul]
  apply impossible (q := (q : ℤ)) (m := (m : ℤ)) (p := (p : ℤ))
    (by omega) (by exact_mod_cast pl) (by exact_mod_cast hm)
    (by rw [lt_sub_iff_add_lt] at hm' ⊢; exact_mod_cast hm') (rb 0) (rb 1) (rb 2)
  · simpa [a] using re 0
  · simpa [a] using re 1
  · simpa [a] using re 2

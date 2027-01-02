import OMAStatements.S_oeis_a268137

/-!
Write `s n` for the sum of the Delannoy numbers with indices less than `n`.
The average is the integer determinant
`(d (n + 1) - d n) * s (n + 1) - d (n + 1) * d n`.
We prove this by telescoping, then evaluate the determinant modulo 2 and at primes.
-/

namespace Proof_S_oeis_a268137

open Finset
open OMA.S_oeis_a268137 (D R a)

private def ch (n k : ℕ) : ℤ := n.choose k
-- H is the summand of the running total of the rows B.
private def B (n j : ℕ) : ℤ := ch n j * ch (n+j) j
private def H (n j : ℕ) : ℤ := ch (2*j) j * ch (n+j) (2*j+1)
private def d (n : ℕ) : ℤ := ∑ j ∈ range (n+1), B n j
private def s (n : ℕ) : ℤ := ∑ k ∈ range n, d k

private lemma ch_diag (n k : ℕ) :
    ((k : ℤ)+1) * ch (n+1) (k+1) = ((n : ℤ)+1) * ch n k := by
  unfold ch
  rw [mul_comm]
  exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm

private lemma ch_right (n k : ℕ) :
    ((k : ℤ)+1) * ch n (k+1) = ((n : ℤ)-k) * ch n k := by
  have h := ch_diag n k
  rw [show ch (n+1) (k+1) = ch n k + ch n (k+1) by simp [ch, Nat.choose_succ_succ']] at h
  linear_combination h

private lemma ch_up (n k : ℕ) :
    ((n : ℤ)+1-k) * ch (n+1) k = ((n : ℤ)+1) * ch n k := by
  have h := ch_right (n+1) k
  push_cast at h
  linear_combination ch_diag n k - h

-- The common ratio of the summands in j.
private lemma step (n m j : ℕ) :
    ((j : ℤ)+1)^2 * (ch n (j+1) * ch (m+(j+1)) (j+1)) =
      ((n : ℤ)-j)*((m : ℤ)+j+1)*(ch n j * ch (m+j) j) := by
  have h : ((j : ℤ)+1) * ch (m+(j+1)) (j+1) = ((m : ℤ)+j+1) * ch (m+j) j := by
    exact_mod_cast ch_diag (m+j) j
  linear_combination ((j : ℤ)+1) * ch (m+(j+1)) (j+1) * ch_right n j + ((n : ℤ)-j) * ch n j * h

private lemma B_back (n j : ℕ) :
    ((n : ℤ)+j+1) * B n j = ((n : ℤ)+1-j) * B (n+1) j := by
  have h := ch_up (n+j) j
  push_cast at h
  unfold B
  rw [Nat.add_right_comm n 1 j]
  linear_combination -ch (n+j+1) j * ch_up n j - ch n j * h

private lemma B_cent (n j : ℕ) : B n j = ch (n+j) (2*j) * ch (2*j) j := by
  have h := Nat.choose_mul (n := n+j) (s := j) (show j ≤ 2*j by omega)
  rw [Nat.add_sub_cancel, show 2*j-j = j by omega] at h
  unfold B ch
  rw [mul_comm]
  exact_mod_cast h.symm

private lemma H_B (n j : ℕ) :
    (2*(j : ℤ)+1) * H (n+1) j = ((n : ℤ)+1-j) * B (n+1) j := by
  have h := ch_diag (n+j) (2*j)
  push_cast at h
  unfold H
  rw [Nat.add_right_comm n 1 j]
  linear_combination ch (2*j) j * h - ((n : ℤ)+j+1) * B_cent n j + B_back n j

private lemma H_succ (n j : ℕ) : H (n+1) j = H n j + B n j := by
  simp only [H, B_cent, ch, Nat.add_right_comm n 1 j, Nat.choose_succ_succ', Nat.cast_add]
  ring

private lemma s_succ (n : ℕ) : s (n+1) = s n + d n := sum_range_succ _ _

private lemma s_eq (n : ℕ) : s n = ∑ j ∈ range n, H n j := by
  induction n with
  | zero => simp [s]
  | succ n ih =>
    have h : H n n = 0 := by
      simp [H, ch, Nat.choose_eq_zero_of_lt (show n+n < 2*n+1 by omega)]
    simp [s_succ, ih, H_succ, sum_add_distrib, sum_range_succ (H n), h, d]

private lemma tail {k m : ℕ} (h : k ≤ m) : ∑ j ∈ range m, B k (j+1) = d k - 1 := by
  have e : d k = ∑ j ∈ range (m+1), B k j :=
    sum_subset (range_mono (by omega)) fun j _ hj => by
      simp [B, ch, Nat.choose_eq_zero_of_lt (show k < j by rw [mem_range] at hj; omega)]
  simp [e, sum_range_succ', B, ch]

private lemma d_rec (n : ℕ) :
    ((n : ℤ)+2) * d (n+2) + ((n : ℤ)+1) * d n =
      3*(2*(n : ℤ)+3)*d (n+1) := by
  have he (j : ℕ) :
      ((n : ℤ)+2) * B (n+2) (j+1) + ((n : ℤ)+1) * B n (j+1) =
        (2*(n : ℤ)+3) * (B (n+1) (j+1) + 2*B (n+1) j) := by
    apply mul_left_cancel₀ (show ((j : ℤ)+1)^2 ≠ 0 by positivity)
    have h2 := step (n+2) (n+2) j
    have h1 := step (n+1) (n+1) j
    have k1 := B_back (n+1) j
    have k0 := B_back n j
    unfold B at k1 k0 ⊢
    push_cast at h2 h1 k1
    linear_combination ((n : ℤ)+2)*h2 - ((n : ℤ)+2)*((n : ℤ)+j+3)*k1 + ((n : ℤ)+1)*step n n j +
      ((n : ℤ)+1)*((n : ℤ)-j)*k0 - (2*(n : ℤ)+3)*h1
  have hs := sum_congr (s₁ := range (n+2)) rfl (fun j _ => he j)
  simp only [mul_add, sum_add_distrib, ← mul_sum] at hs
  rw [tail le_rfl, tail (by omega), tail (by omega), ← d] at hs
  linear_combination hs

private lemma R_coeff (n j : ℕ) :
    (B (n+1) (j+1) : ℚ) / (2*((j : ℚ)+1)-1) =
      2*(2*(n : ℚ)+3)*H (n+1) j +
      ((n : ℚ)+1)*B n (j+1) -
      ((n : ℚ)+2)*B (n+1) (j+1) := by
  have h := H_B n j
  have h' := B_back n (j+1)
  have hs := step (n+1) (n+1) j
  unfold B at h h' ⊢
  qify at h h' hs ⊢
  rw [div_eq_iff (show 2*((j : ℚ)+1)-1 ≠ 0 by ring_nf; positivity)]
  apply mul_left_cancel₀ (show (n : ℚ)+j+2 ≠ 0 by positivity)
  linear_combination 2*(2*(n : ℚ)+3)*hs - 2*(2*(n : ℚ)+3)*((n : ℚ)+j+2)*h -
    ((n : ℚ)+1)*(2*(j : ℚ)+1)*h'

private lemma d_cast (n : ℕ) : (d n : ℚ) = D n := by
  simp [d, D, B, ch]

private lemma R_eq (n : ℕ) :
    R (n+1) = 2*(2*(n : ℚ)+3)*s (n+1) + ((n : ℚ)+1)*D n - ((n : ℚ)+2)*D (n+1) := by
  have h := sum_congr (s₁ := range (n+1)) rfl (fun j _ => R_coeff n j)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Int.cast_sum] at h
  rw [← s_eq, tail n.le_succ, tail le_rfl] at h
  rw [R, sum_range_succ']
  simp [B, ch, d_cast] at h ⊢
  linear_combination h

private def value (n : ℕ) : ℤ := (d (n+1) - d n) * s (n+1) - d (n+1) * d n

private lemma a_value (n : ℕ) : a (n+1) = value n := by
  have h : ∑ k ∈ range (n+1), D k * R k = ((n : ℚ)+1) * value n := by
    induction n with
    | zero => norm_num [value, s, d, B, ch, D, R, sum_range_succ]
    | succ n ih =>
      have hd := d_rec n
      qify [d_cast] at hd
      rw [sum_range_succ, ih, R_eq]
      simp only [value, s_succ (n+1)]
      push_cast [d_cast]
      linear_combination -(s (n+1) : ℚ)*hd
  rw [a, h, Nat.cast_succ]
  field_simp

private lemma d_mod_two (n : ℕ) : (d n : ZMod 2) = 1 := by
  have h (j : ℕ) : (B n (j+1) : ZMod 2) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ 2).2 (Nat.two_dvd_centralBinom_succ j)
    simp_all [B_cent, ch, Nat.centralBinom]
  have e := congrArg (Int.cast : ℤ → ZMod 2) (tail n.le_refl)
  push_cast [h, sum_const_zero] at e
  linear_combination -e

private lemma odd_value (n : ℕ) : Odd (value n) := by
  rw [← ZMod.intCast_eq_one_iff_odd]
  simp [value, d_mod_two]

private def w (n j : ℕ) : ℤ := ch n j * ch (n+1+j) j

private lemma H_link (n j : ℕ) :
    (2*(j : ℤ)+1) * H (n+1) j = ((n : ℤ)+1) * w n j := by
  rw [H_B]
  unfold B w
  rw [Nat.add_right_comm n 1 j]
  linear_combination ch (n+j+1) j * ch_up n j

private abbrev Sq (n : ℕ) := ZMod ((n+1)^2)

private lemma cast_prime_sq (n : ℕ) : ((n : Sq n)+1)^2 = 0 := by
  exact_mod_cast ZMod.natCast_self ((n+1)^2)

private lemma unit_sq {n k : ℕ} (hp : (n+1).Prime) (hk : ¬ n+1 ∣ k) :
    IsUnit (k : Sq n) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).2 hk

private lemma w_mod (n : ℕ) (hp : (n+1).Prime) (j : ℕ) (hj : j ≤ n) :
    (w n j : Sq n) = (-1)^j := by
  induction j with
  | zero => simp [w, ch]
  | succ j ih =>
    have h := congrArg (Int.cast : ℤ → Sq n) (show ((j : ℤ)+1)^2 * w n (j+1) =
      ((n : ℤ)-j)*((n : ℤ)+1+j+1)*w n j from step n (n+1) j)
    have u := unit_sq hp (Nat.not_dvd_of_pos_of_lt j.succ_pos (Nat.succ_lt_succ hj))
    push_cast [ih (Nat.le_of_succ_le hj)] at h u
    apply (u.pow 2).mul_left_cancel
    linear_combination h + (-1 : Sq n)^j * cast_prime_sq n

private lemma H_pair (m j : ℕ) (hp : (2*m+1).Prime) (hj : j < m) :
    (H (2*m+1) j : Sq (2*m)) + H (2*m+1) (2*m-j) = 0 := by
  have ha := congrArg (Int.cast : ℤ → Sq (2*m)) (H_link (2*m) j)
  have hb := congrArg (Int.cast : ℤ → Sq (2*m)) (H_link (2*m) (2*m-j))
  have ua := unit_sq hp (Nat.not_dvd_of_pos_of_lt (n := 2*j+1) (by omega) (by omega))
  have ub := unit_sq hp (Nat.not_dvd_of_lt_of_lt_mul_succ (k := 1)
    (m := 2*(2*m-j)+1) (by omega) (by omega))
  have h0 := cast_prime_sq (2*m)
  push_cast [Nat.cast_sub (show j ≤ 2*m by omega), w_mod (2*m) hp j (by omega),
    w_mod (2*m) hp (2*m-j) (by omega)] at ha hb ua ub h0
  rw [neg_one_pow_congr (show Even (2*m-j) ↔ Even j by simp only [Nat.even_iff]; omega)] at hb
  apply (ua.mul ub).mul_left_cancel
  linear_combination (2*(2*(m : Sq (2*m))-j)+1)*ha + (2*(j : Sq (2*m))+1)*hb +
    2*(-1 : Sq (2*m))^j*h0

private lemma sum_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    ∑ j ∈ range (2*m+1), f j =
      f m + ∑ j ∈ range m, (f j + f (2*m-j)) := by
  rw [show 2*m+1 = m+1+m by omega, sum_range_add, sum_range_succ, sum_add_distrib,
    ← sum_range_reflect (fun j => f (m+1+j)),
    sum_congr (s₁ := range m) rfl fun j hj => congrArg f
      (show m+1+(m-1-j) = 2*m-j by rw [mem_range] at hj; omega)]
  ac_rfl

private lemma s_mod (m : ℕ) (hp : (2*m+1).Prime) :
    (s (2*m+1) : Sq (2*m)) = (-1)^m := by
  have h : H (2*m+1) m = w (2*m) m := by
    unfold H w ch
    rw [Nat.choose_symm_add]
  rw [s_eq, Int.cast_sum, sum_pairs, sum_eq_zero fun j hj => H_pair m j hp (mem_range.1 hj),
    add_zero, h, w_mod _ hp _ (by omega)]

-- The interior binomial terms in d(p) and d(p - 1) cancel in their sum modulo p².
private lemma B_prime_dvd {n j : ℕ} (hp : (n+1).Prime) (hj : 0 < j) (hj' : j < n+1) :
    ((n : ℤ)+1) ∣ B (n+1) j := by
  unfold B ch
  exact_mod_cast (hp.dvd_choose_self hj.ne' hj').mul_right _

private lemma B_pair_mod {n j : ℕ} (hp : (n+1).Prime) (hj : 0 < j) (hj' : j < n+1) :
    (B (n+1) j : Sq n) + B n j = 0 := by
  obtain ⟨t, ht⟩ := B_prime_dvd hp hj hj'
  have hu := unit_sq hp (Nat.not_dvd_of_lt_of_lt_mul_succ (k := 1) (m := n+1+j)
    (by omega) (by omega))
  have hb := congrArg (Int.cast : ℤ → Sq n) (B_back n j)
  push_cast [ht] at hu hb ⊢
  apply hu.mul_left_cancel
  linear_combination hb + 2*(t : Sq n)*cast_prime_sq n

private lemma d_prime (n : ℕ) (hp : (n+1).Prime) (he : Even n) :
    ∃ t : Sq n, (d (n+1) : Sq n) = 3 + ((n : Sq n)+1)*t ∧
      (d n : Sq n) = 1 - ((n : Sq n)+1)*t := by
  have hl : B (n+1) (n+1) = 2*w n n := by
    simp [B, w, ch, show n+1+(n+1) = 2*n+1+1 by omega, show n+1+n = 2*n+1 by omega,
      Nat.choose_succ_succ' (2*n+1), Nat.choose_symm_half]
    ring
  obtain ⟨t, ht⟩ : ((n : ℤ)+1) ∣ ∑ j ∈ range n, B (n+1) (j+1) :=
    dvd_sum fun j hj => B_prime_dvd hp j.succ_pos (Nat.succ_lt_succ (mem_range.1 hj))
  have h : ∑ j ∈ range n, ((B (n+1) (j+1) : Sq n) + B n (j+1)) = 0 :=
    sum_eq_zero fun j hj => B_pair_mod hp j.succ_pos (Nat.succ_lt_succ (mem_range.1 hj))
  have h1 := tail (le_refl (n+1))
  simp only [sum_add_distrib, ← Int.cast_sum, ht, tail (le_refl n)] at h
  rw [sum_range_succ, ht, hl] at h1
  apply_fun (Int.cast : ℤ → Sq n) at h1
  push_cast [w_mod n hp n le_rfl, he.neg_one_pow] at h h1
  exact ⟨t, by linear_combination -h1, by linear_combination h⟩

private lemma prime_value (m : ℕ) (hp : (2*m+1).Prime) :
    (Odd m → (value (2*m) : Sq (2*m)) = -5) ∧
    (Even m → (value (2*m) : ZMod (2*m+1)) = -1) := by
  obtain ⟨t, h1, h0⟩ := d_prime (2*m) hp (even_two_mul m)
  have hv : (value (2*m) : Sq (2*m)) =
      (2+2*(((2*m : ℕ) : Sq (2*m))+1)*t)*(-1)^m - 3 + 2*(((2*m : ℕ) : Sq (2*m))+1)*t := by
    simp only [value, Int.cast_sub, Int.cast_mul, h1, h0, s_mod m hp]
    linear_combination t^2 * cast_prime_sq (2*m)
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [hm.neg_one_pow] at hv
    linear_combination hv
  · rw [hm.neg_one_pow] at hv
    have hz : (2*m : ZMod (2*m+1)) + 1 = 0 := by exact_mod_cast ZMod.natCast_self (2*m+1)
    have := congrArg (ZMod.castHom (dvd_pow_self _ two_ne_zero) (ZMod (2*m+1))) hv
    simp only [map_add, map_sub, map_mul, map_natCast, map_intCast, map_ofNat, map_one,
      Nat.cast_mul, Nat.cast_ofNat, hz] at this
    linear_combination this

private lemma congr_witness (n q : ℕ) (c : ℤ) (h : (value n : ZMod q) = c) :
    ∃ m : ℤ, a (n+1) = c + q*m := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub c _ q).1 h.symm
  exact ⟨m, by rw [a_value, eq_add_of_sub_eq' hm]; push_cast; rfl⟩

private lemma prime_congruences (p : ℕ) (hp : p.Prime) :
    (p % 4 = 3 → ∃ m : ℤ, a p = -5 + (p : ℚ)^2*m) ∧
    (p % 4 ≠ 3 → ∃ m : ℤ, a p = -1 + (p : ℚ)*m) := by
  rcases hp.eq_two_or_odd' with rfl | ⟨m, rfl⟩
  · exact ⟨by omega, fun _ => ⟨1, by norm_num [a, D, R, sum_range_succ, Nat.choose]⟩⟩
  · have hv := prime_value m hp
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · exact_mod_cast congr_witness (2*m) ((2*m+1)^2) (-5)
        (by exact_mod_cast hv.1 (Nat.odd_iff.2 (by omega)))
    · exact_mod_cast congr_witness (2*m) (2*m+1) (-1)
        (by exact_mod_cast hv.2 (Nat.even_iff.2 (by omega)))

end Proof_S_oeis_a268137

theorem OMA.solution : type_of% @OMA.S_oeis_a268137.main := by
  open Proof_S_oeis_a268137 in
  refine ⟨fun n hn => ?_, prime_congruences⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨value k, odd_value k, a_value k⟩

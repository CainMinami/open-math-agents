import OMAStatements.S_mo_70345_c2
section
open OMA.S_mo_70345_c2

private lemma evenSum (f : ℝ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (2*k), f (sample i) = k * (f 1 + f 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [sample, Nat.add_mod]
    ring

private lemma exactEven (k : ℕ) : exactSS (2*k) = (k : ℝ)/2 := by
  simp only [exactSS, evenSum (fun x => x)]
  rw [evenSum (fun x => (x - _) ^ 2)]
  rcases eq_or_ne k 0 with rfl | h
  · simp
  push_cast
  field_simp
  ring

variable {p : ℕ} {r : ℝ → ℝ} (hr : Nearest p r)
include hr

private lemma monoR : Monotone r := monotone_iff_forall_lt.2 fun a b h => by
  by_contra! h'
  nlinarith [sq_le_sq.2 ((hr a).2 _ (hr b).1), sq_le_sq.2 ((hr b).2 _ (hr a).1),
    mul_pos (sub_pos.2 h') (sub_pos.2 h)]

private lemma fixedR {x : ℝ} (hx : Binary p x) : r x = x := by
  simpa [sub_eq_zero] using (hr x).2 _ hx

private lemma binState : ∀ n, Binary p (online r n).1 ∧ Binary p (online r n).2
  | 0 => let h : Binary p 0 := ⟨0,0,by norm_num,by norm_num⟩; ⟨h,h⟩
  | _+1 => ⟨(hr _).1,(hr _).1⟩

private lemma clip {x a b : ℝ} (ha : r a = a) (hb : r b = b) (h : a ≤ x ∧ x ≤ b) :
    a ≤ r x ∧ r x ≤ b :=
  ⟨ha.ge.trans (monoR hr h.1), (monoR hr h.2).trans_eq hb⟩

private lemma cap : r (16 * 2^p + 4) ≤ 16 * 2^p := by
  obtain ⟨⟨m,e,hm,he⟩,h⟩ := hr (16 * 2^p + 4)
  have hn := h (16 * 2^p) ⟨2^p,4,by simp,by push_cast; ring⟩
  norm_num [abs_le] at hn
  rcases le_or_gt e 4 with h | h
  · have := mul_le_mul (abs_le.1 hm).2 (zpow_le_zpow_right₀ one_le_two h) (by positivity) (by positivity)
    norm_num at this
    linarith
  obtain ⟨k,rfl⟩ := Int.le.dest h.le
  rw [zpow_add₀ two_ne_zero,zpow_natCast] at he
  norm_num at he
  have : m * 2^k ≤ (2:ℤ)^p := Int.lt_add_one_iff.1 (by rify; linarith)
  rify at this
  linarith

variable (hp : 2 ≤ p)
include hp

private lemma fx {x : ℝ} (m e : ℤ) (h : x = m * 2^e := by norm_num)
    (hm : |(m : ℝ)| ≤ 4 := by norm_num) : r x = x :=
  fixedR hr ⟨m,e,hm.trans (by linarith [pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) hp]),h⟩

private lemma bounds (n : ℕ) (μ : ℝ) (hm : 0 ≤ μ ∧ μ ≤ 3) :
    0 ≤ correction r n μ ∧ correction r n μ ≤ 4 := by
  have z : r 0 = 0 := fx hr hp 0 0
  have f : r 4 = 4 := fx hr hp 4 0
  have hd := clip hr (a := -2) (b := 2) (x := sample n - μ) (fx hr hp (-2) 0) (fx hr hp 2 0)
    (by unfold sample; split <;> constructor <;> linarith)
  have hw := clip hr z (fx hr hp 1 0 : r 1 = 1) (x := (n : ℝ)/(n+1))
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hs := clip hr z f (x := r (sample n - μ)^2) ⟨sq_nonneg _, by nlinarith [hd.1,hd.2]⟩
  exact clip hr z f ⟨mul_nonneg hw.1 hs.1, by nlinarith [hw.2, hs.1, hs.2]⟩

private lemma meanBound (n : ℕ) : 0 ≤ (online r n).1 ∧ (online r n).1 ≤ 3 := by
  induction n with
  | zero => norm_num [online]
  | succ n ih =>
    have z : r 0 = 0 := fx hr hp 0 0
    refine clip hr z (fx hr hp 3 0) ?_
    set m := (online r n).1
    have hx : 1 ≤ sample n ∧ sample n ≤ 2 := by unfold sample; split <;> norm_num
    set t := sample n - m
    have hd := fixedR hr (hr t).1
    have he : |r t - t| ≤ 1 := by
      rcases le_total 0 t with h | h
      · refine ((hr t).2 _ (hr 1).1).trans ?_
        rw [(fx hr hp 1 0 : r 1 = 1), abs_le]
        constructor <;> linarith
      · refine ((hr t).2 _ (hr (-1)).1).trans ?_
        rw [(fx hr hp (-1) 0 : r (-1) = -1), abs_le]
        constructor <;> linarith
    rw [abs_le] at he
    have hn : (1:ℝ) ≤ n+1 := by simp
    rcases le_total 0 (r t) with h | h
    · have := clip hr z hd (x := r t/(n+1)) ⟨by positivity, div_le_self h hn⟩
      constructor <;> linarith
    · have := clip hr hd z (x := r t/(n+1))
        ⟨by simpa [neg_div] using div_le_self (neg_nonneg.2 h) hn,
          div_nonpos_of_nonpos_of_nonneg h (by positivity)⟩
      constructor <;> linarith

private lemma accBound (n : ℕ) : (online r n).2 ≤ 16 * 2^p := by
  induction n with
  | zero => simp [online]
  | succ n ih => exact (monoR hr (add_le_add ih (bounds hr hp _ _ (meanBound hr hp _)).2)).trans (cap hr)

private lemma accMono : Monotone (fun n => (online r n).2) :=
  monotone_nat_of_le_succ fun n => (fixedR hr (binState hr n).2).ge.trans
    (monoR hr (le_add_of_nonneg_right (bounds hr hp _ _ (meanBound hr hp _)).1))

private lemma lattice (n : ℕ) (hn : 2 ≤ n) :
    ∃ z : ℤ, (online r n).2 * 2^(p+1) = z := by
  have h2 : (online r 2).2 = 1/2 := by
    norm_num [online, sample, correction, (fx hr hp 0 0 : r 0 = 0), (fx hr hp 1 0 : r 1 = 1),
      (fx hr hp 1 (-1) : r (1/2) = _)]
  obtain ⟨m,e,hm,he⟩ := (binState hr n).2
  have h : (2:ℝ)^(-1:ℤ) ≤ 2^((p:ℤ)+e) := by
    simpa [zpow_add₀] using h2.ge.trans ((accMono hr hp hn).trans
      (he.le.trans (mul_le_mul_of_nonneg_right (abs_le.1 hm).2 (by positivity))))
  rw [zpow_le_zpow_iff_right₀ one_lt_two] at h
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e + (p+1) by omega)
  refine ⟨m * 2^k, ?_⟩
  rw [he, mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, Nat.cast_add_one, hk]
  simp

private lemma smallStep (n : ℕ) (hn : 1 ≤ n)
    (hc : correction r n (online r n).1 < 1/32) :
    |r (sample n - (online r n).1)| < 1/4 ∧ |sample n - (online r n).1| < 1/4 := by
  set t := sample n - (online r n).1
  have h : |r t| < 1/4 := by
    by_contra! he
    have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.2 hn
    have hw : 1/2 ≤ r ((n:ℝ)/(n+1)) := (fx hr hp 1 (-1)).ge.trans (monoR hr (by
      rw [le_div_iff₀ (by positivity)]; linarith))
    have hs : 1/16 ≤ r (r t^2) :=
      (fx hr hp 1 (-4)).ge.trans (monoR hr (by nlinarith [sq_abs (r t)]))
    exact hc.not_ge ((fx hr hp 1 (-5)).ge.trans (monoR hr
      (by nlinarith [mul_le_mul hw hs (by norm_num) (by linarith)])))
  have b : r (1/4) = 1/4 := fx hr hp 1 (-2)
  have c : r (-(1/4)) = -(1/4) := fx hr hp (-1) (-2)
  rw [abs_lt] at h
  exact ⟨abs_lt.2 h, abs_lt.2 ⟨(monoR hr).reflect_lt (c.trans_lt h.1),
    (monoR hr).reflect_lt (h.2.trans_eq b.symm)⟩⟩

private lemma frequent (n : ℕ) (hn : 2 ≤ n) :
    ∃ i ∈ Finset.Icc n (n+1), 1/32 ≤ correction r i (online r i).1 := by
  by_contra! H
  obtain ⟨hd,hx⟩ := smallStep hr hp n (by omega) (H n (by simp))
  have hy := (smallStep hr hp (n+1) (by omega) (H _ (by simp))).2
  have hn' : (2:ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  rw [abs_lt] at hd
  set m := (online r n).1
  set q := r (r (sample n - m) / (n+1 : ℝ))
  have hq : |q| ≤ 1/8 := abs_le.2 (clip hr (fx hr hp (-1) (-3)) (fx hr hp 1 (-3))
    ⟨(le_div_iff₀ (by positivity)).2 (by linarith), (div_le_iff₀ (by positivity)).2 (by linarith)⟩)
  have ht : |(online r (n+1)).1 - (m + q)| ≤ 1/8 :=
    ((hr (m + q)).2 m (binState hr n).1).trans (by simpa using hq)
  unfold sample at hx hy
  split_ifs at hx hy <;> first | omega | linarith [abs_le.1 ht, abs_le.1 hq, abs_lt.1 hx, abs_lt.1 hy]

omit hr in
private lemma existsRound (x : ℝ) : ∃ z, Binary p z ∧ ∀ y, Binary p y → |z-x| ≤ |y-x| := by
  obtain ⟨q,rfl⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
  obtain ⟨e,he⟩ : ∃ e : ℤ, q + e = Int.log 2 |x| := ⟨_,add_sub_cancel _ _⟩
  obtain ⟨u,hx⟩ : ∃ u, x = u * (2:ℝ)^e := ⟨x / 2^e,(div_mul_cancel₀ x (by positivity)).symm⟩
  have key (k : ℤ) : |(round u : ℝ) * 2^e - x| ≤ |k * 2^e - x| := by
    rw [hx,← sub_mul,← sub_mul,abs_mul,abs_mul,abs_sub_comm,abs_sub_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_right (round_le u k) (abs_nonneg _)
  have h2 := Int.lt_zpow_succ_log_self (R := ℝ) one_lt_two |x|
  norm_num [← he,zpow_add₀] at h2
  refine ⟨round u * 2^e,⟨round u,e,?_,rfl⟩,?_⟩
  · have hu : |u| < 2^(q+1) := by
      rw [hx,abs_mul,abs_zpow,abs_two] at h2
      exact lt_of_mul_lt_mul_right (h2.trans_eq (by ring)) (by positivity)
    have : |round u| < 2^(q+1) + 1 := by
      rify
      linarith [abs_sub_abs_le_abs_sub (round u : ℝ) u, abs_sub_comm u (round u), abs_sub_round u]
    exact_mod_cast Int.lt_add_one_iff.1 this
  rintro y ⟨m,e',hm,rfl⟩
  rcases le_or_gt e e' with h | h
  · obtain ⟨k,rfl⟩ := Int.le.dest h
    refine (key (m * 2^k)).trans_eq ?_
    push_cast
    rw [zpow_add₀ two_ne_zero,zpow_natCast]
    ring_nf
  rcases eq_or_ne x 0 with h0 | h0
  · exact (key 0).trans (by simp [h0]; positivity)
  have h1 := Int.zpow_log_le_self (R := ℝ) one_lt_two (abs_pos.2 h0)
  norm_num [← he,zpow_add₀] at h1
  have hy : |(m:ℝ) * 2^e'| ≤ 2^q * 2^e := by
    rw [abs_mul,abs_zpow,abs_two]
    refine (mul_le_mul hm (zpow_le_zpow_right₀ one_le_two (show e' ≤ e - 1 by omega))
      (by positivity) (by positivity)).trans_eq ?_
    rw [zpow_sub_one₀ two_ne_zero,pow_succ]; ring
  refine le_trans ?_ ((abs_sub_abs_le_abs_sub x _).trans_eq (abs_sub_comm _ _))
  rcases abs_cases x with ⟨h,-⟩ | ⟨h,-⟩ <;> [refine (key (2^q)).trans ?_; refine (key (-2^q)).trans ?_] <;>
    rw [h] at h1 ⊢ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

omit hp hr in
theorem OMA.solution : type_of% @OMA.S_mo_70345_c2.main := by
  intro p hp
  refine ⟨Classical.skolem.1 (existsRound hp), fun r hr => ⟨exactEven, ?_⟩⟩
  obtain ⟨k,hk⟩ := lattice hr hp 2 le_rfl
  obtain ⟨u,⟨N,hN,hu⟩,hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z : ℤ => ∃ n, 2 ≤ n ∧ (online r n).2 * 2^(p+1) = z)
    ⟨16 * 2^p * 2^(p+1), fun z ⟨n,_,hz⟩ => by
      exact_mod_cast hz ▸ mul_le_mul_of_nonneg_right (accBound hr hp n) (by positivity)⟩
    ⟨k,2,le_rfl,hk⟩
  refine ⟨N, fun n hn => ⟨le_antisymm ?_ (accMono hr hp hn), frequent hr hp n (hN.trans hn)⟩⟩
  obtain ⟨j,hj⟩ := lattice hr hp n (hN.trans hn)
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^(p+1) by positivity)
  rw [hj,hu]
  exact_mod_cast hmax j ⟨n,hN.trans hn,hj⟩
end

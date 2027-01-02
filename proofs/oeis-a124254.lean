import OMAStatements.S_oeis_a124254

namespace OMA.A124254Proof

open OMA.S_oeis_a124254

lemma core (U V N R S : ℝ) (hS1 : 1 ≤ S) (hS2 : S ≤ N - 1) (hV : 0 ≤ V)
    (hz : (U - N) ^ 2 + V ^ 2 ≤ N * R) (hNR : 1 ≤ N * R) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (t * U - S) ^ 2 + (t * V - 1) ^ 2 ≤ N * R := by
  by_cases h : S ≤ U
  · have hU : 0 < U := by linarith
    have h1 := (div_le_one hU).2 h
    refine ⟨S / U, by positivity, h1, ?_⟩
    have hX0 : 0 ≤ S / U * V := by positivity
    have hX1 := mul_le_of_le_one_left hV h1
    have hV2 : V ^ 2 ≤ N * R := by nlinarith
    rw [div_mul_cancel₀ S hU.ne']
    rcases le_total (S / U * V) 1 with hx | hx <;> nlinarith
  · exact ⟨1, zero_le_one, le_rfl, by nlinarith⟩

lemma multiple (a b c e : ℤ) (hg : Int.gcd a b = 1) (h : a * e - b * c = 0) :
    ∃ m : ℤ, c = m * a ∧ e = m * b := by
  obtain ⟨u, v, h1⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
  exact ⟨c * u + e * v, by linear_combination -c * h1 - v * h, by linear_combination -e * h1 + u * h⟩

lemma visible_of (n : ℕ) (hn : 2 ≤ n) (a b : ℤ) (hg : Int.gcd a b = 1)
    (hN : a ^ 2 + b ^ 2 < (n : ℤ) ^ 2) : IsVisible n (a, b) := by
  have hq0 : (a, b) ≠ 0 := fun h => by simp_all [Prod.ext_iff]
  refine ⟨hq0, (a, b), by simp [trunk], ?_⟩
  rintro ⟨c, e⟩ hp0 hpq t ht0 ht1 hmem
  simp only [trunk, Set.mem_ofPred_eq] at hmem
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hNpos : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    have : 0 < a ^ 2 + b ^ 2 := by
      rw [Ne, Prod.mk_eq_zero, not_and_or] at hq0
      rcases hq0 with h | h <;> positivity
    exact_mod_cast Int.add_one_le_of_lt this
  have hR : ((a : ℝ) ^ 2 + b ^ 2) * (1 / (n : ℝ)) ^ 2 < 1 := by
    rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast hN
  suffices 1 ≤ ((a : ℝ) ^ 2 + b ^ 2) * ((t * a - c) ^ 2 + (t * b - e) ^ 2) by
    linarith [mul_le_mul_of_nonneg_left hmem (zero_le_one.trans hNpos)]
  by_cases hV : a * e - b * c = 0
  · obtain ⟨m, rfl, rfl⟩ := multiple a b c e hg hV
    have htm : (1 : ℝ) ≤ (t - m) ^ 2 := by
      have hm0 : m ≠ 0 := by rintro rfl; simp at hp0
      have hm1 : m ≠ 1 := by rintro rfl; simp at hpq
      rcases (show m ≤ -1 ∨ 2 ≤ m by omega) with h | h <;> rify at h <;> nlinarith
    push_cast
    rw [show (t * a - m * a) ^ 2 + (t * b - m * b) ^ 2 = (t - m) ^ 2 * ((a : ℝ) ^ 2 + b ^ 2) by ring]
    exact one_le_mul_of_one_le_of_one_le hNpos (one_le_mul_of_one_le_of_one_le htm hNpos)
  · have hV1 : (1 : ℝ) ≤ ((a : ℝ) * e - b * c) ^ 2 := by
      exact_mod_cast Int.add_one_le_of_lt (sq_pos_of_ne_zero hV)
    linarith [sq_nonneg (t * ((a : ℝ) ^ 2 + b ^ 2) - (a * c + b * e))]

lemma hidden_nonprim (n : ℕ) (a b : ℤ) (hq : (a, b) ≠ 0) (hg : Int.gcd a b ≠ 1) :
    ¬ IsVisible n (a, b) := by
  rintro ⟨-, ⟨x, y⟩, hz, hvis⟩
  obtain ⟨g, a0, b0, hg0, h1, rfl, rfl⟩ := Int.exists_gcd_one' (m := a) (n := b)
    (Int.gcd_pos_iff.2 (not_and_or.1 fun h => hq (by simp [h])))
  have hgR : (1 : ℝ) ≤ g := Nat.one_le_cast.2 hg0
  refine hvis (a0, b0) ?_ ?_ (1 / g) (by positivity) ((div_le_one (by positivity)).2 hgR) ?_
  · rintro ⟨⟩; simp at hq
  · intro h
    simp only [Prod.mk.injEq] at h
    exact hg (by rwa [← h.1, ← h.2])
  · simp only [trunk, Set.mem_ofPred_eq] at hz ⊢
    push_cast at hz
    refine le_trans ?_ hz
    rw [show (x - a0 * g) ^ 2 + (y - b0 * g) ^ 2 =
        (g : ℝ) ^ 2 * ((1 / g * x - a0) ^ 2 + (1 / g * y - b0) ^ 2) by field_simp]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hgR)

lemma hidden_far (n : ℕ) (hn : 2 ≤ n) (a b : ℤ) (hg : Int.gcd a b = 1)
    (hN : (n : ℤ) ^ 2 ≤ a ^ 2 + b ^ 2) : ¬ IsVisible n (a, b) := by
  rintro ⟨-, ⟨x, y⟩, hz, hvis⟩
  simp only [trunk, Set.mem_ofPred_eq] at hz
  set N : ℤ := a ^ 2 + b ^ 2 with hNdef
  have hN4 : 4 ≤ N := le_trans (by exact_mod_cast Nat.pow_le_pow_left hn 2) hN
  obtain ⟨u, v, h1⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
  obtain ⟨c, e, hcross, hdot⟩ : ∃ c e, a * e - b * c = 1 ∧ a * c + b * e = (b * u - a * v) % N :=
    ⟨-v - (b * u - a * v) / N * a, u - (b * u - a * v) / N * b, by linear_combination h1,
      by rw [Int.emod_def, hNdef]; ring⟩
  set s := (b * u - a * v) % N
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hs1 : s < N := Int.emod_lt_of_pos _ (by omega)
  have hsne : s ≠ 0 := fun h0 => by
    have hid : N * (c ^ 2 + e ^ 2) = 1 := by
      rw [hNdef]; linear_combination (a * c + b * e) * hdot.trans h0 + (a * e - b * c + 1) * hcross
    have := Int.eq_one_of_mul_eq_one_right (by omega) hid
    omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hNr : (N : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by simp [N]
  have hNpos : (0 : ℝ) < (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [← hNr]; exact_mod_cast (by omega : 0 < N)
  have hNR : 1 ≤ (N : ℝ) * (1 / (n : ℝ)) ^ 2 := by
    rw [div_pow, one_pow, mul_one_div, one_le_div (by positivity)]
    exact_mod_cast hN
  set U : ℝ := a * x + b * y with hU
  set V : ℝ := a * y - b * x with hV'
  have hz' : (U - N) ^ 2 + V ^ 2 ≤ (N : ℝ) * (1 / (n : ℝ)) ^ 2 := by
    rw [hNr, hU, hV']; linarith [mul_le_mul_of_nonneg_left hz hNpos.le]
  have fin (c' e' : ℤ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hne : a * e' - b * c' ≠ 0)
      (h : (t * U - (a * c' + b * e' : ℤ)) ^ 2 + (t * V - (a * e' - b * c' : ℤ)) ^ 2
        ≤ (N : ℝ) * (1 / (n : ℝ)) ^ 2) : False := by
    refine hvis (c', e') (by rintro ⟨⟩; exact hne (by ring)) (by rintro ⟨⟩; exact hne (by ring))
      t ht0 ht1 ?_
    simp only [trunk, Set.mem_ofPred_eq]
    rw [hNr, hU, hV'] at h; push_cast at h
    exact le_of_mul_le_mul_left (by linear_combination h) hNpos
  rcases le_or_gt 0 V with hV | hV
  · obtain ⟨t, ht0, ht1, ht⟩ := core U V N _ s (by exact_mod_cast (by omega : 1 ≤ s))
      (by exact_mod_cast (by omega : s ≤ N - 1)) hV hz' hNR
    exact fin c e t ht0 ht1 (by omega) (by rw [hdot, hcross]; exact_mod_cast ht)
  · obtain ⟨t, ht0, ht1, ht⟩ := core U (-V) N _ (N - s : ℤ) (by exact_mod_cast (by omega : 1 ≤ N - s))
      (by exact_mod_cast (by omega : N - s ≤ N - 1)) (by linarith) (by rwa [neg_sq]) hNR
    have hdot' : a * (a - c) + b * (b - e) = N - s := by rw [← hdot, hNdef]; ring
    have hcross' : a * (b - e) - b * (a - c) = -1 := by linear_combination -hcross
    exact fin (a - c) (b - e) t ht0 ht1 (by omega)
      (by rw [hdot', hcross']; push_cast at ht ⊢; linear_combination ht)

noncomputable def box (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ), -(n : ℤ)) (n, n)).filter fun q => Int.gcd q.1 q.2 = 1 ∧ q.1 ^ 2 + q.2 ^ 2 < (n : ℤ) ^ 2

lemma mem_box (n : ℕ) (q : ℤ × ℤ) :
    q ∈ box n ↔ Int.gcd q.1 q.2 = 1 ∧ q.1 ^ 2 + q.2 ^ 2 < (n : ℤ) ^ 2 := by
  refine Finset.mem_filter.trans (and_iff_right_of_imp fun h => Finset.mem_Icc.2 ?_)
  have h1 := abs_le_of_sq_le_sq' (a := q.1) (b := (n : ℤ)) (by linarith [sq_nonneg q.2, h.2]) (by positivity)
  have h2 := abs_le_of_sq_le_sq' (a := q.2) (b := (n : ℤ)) (by linarith [sq_nonneg q.1, h.2]) (by positivity)
  exact ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩

lemma count (n : ℕ) (hn : 2 ≤ n) :
    (box n).card = 8 * ((box n).filter fun q => 0 < q.1 ∧ q.1 ≤ q.2).card := by
  let f (q : ℤ × ℤ) : ℕ := if 0 < q.1 ∧ 0 ≤ q.2 then 1 else 0
  let g (q : ℤ × ℤ) : ℕ := if 0 < q.1 ∧ q.1 ≤ q.2 then 1 else 0
  let r (q : ℤ × ℤ) : ℤ × ℤ := (-q.2, q.1)
  have hr (f : ℤ × ℤ → ℕ) : ∑ q ∈ box n, f (r q) = ∑ q ∈ box n, f q :=
    Finset.sum_equiv ((Equiv.prodComm _ _).trans (.prodCongr (.neg _) (.refl _)))
      (by simp [mem_box, Int.gcd_comm, add_comm]) fun _ _ => rfl
  have hs : ∑ q ∈ box n, g q.swap = ∑ q ∈ box n, g q :=
    Finset.sum_equiv (.prodComm _ _) (by simp [mem_box, Int.gcd_comm, add_comm]) fun _ _ => rfl
  have h1 := Finset.sum_congr rfl (show ∀ q ∈ box n, 1 = f q + f (r q) + f (r (r q)) + f (r (r (r q))) by
    rintro ⟨x, y⟩ hq
    have : ¬(x = 0 ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp [mem_box] at hq
    simp only [f, r]; split_ifs <;> omega)
  have h2 := Finset.sum_congr rfl (show ∀ q ∈ box n,
      f q + (if q = (1, 1) then 1 else 0) = g q + g q.swap + (if q = (1, 0) then 1 else 0) by
    rintro ⟨x, y⟩ hq
    have h : y = 0 ∨ y = x → x.natAbs = 1 := by
      rintro (rfl | rfl) <;> simpa using ((mem_box _ _).1 hq).1
    simp only [f, g, Prod.swap_prod_mk, Prod.mk.injEq]
    split_ifs <;> omega)
  have hn' : 2 < (n : ℤ) ^ 2 := by nlinarith [show (2 : ℤ) ≤ n by omega]
  have m (k : ℤ) (hk : k ^ 2 ≤ 1) : (1, k) ∈ box n :=
    (mem_box _ _).2 ⟨Int.one_gcd, by simp; omega⟩
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hs, Finset.sum_ite_eq',
    if_pos (m 1 (by simp)), if_pos (m 0 (by simp))] at h1 h2
  have := hr f
  have := hr fun q => f (r q)
  have := hr fun q => f (r (r q))
  rw [Finset.card_filter]
  change _ = 8 * ∑ q ∈ box n, g q
  omega

lemma vis_iff (n : ℕ) (hn : 2 ≤ n) (q : ℤ × ℤ) : IsVisible n q ↔ q ∈ box n := by
  obtain ⟨a, b⟩ := q
  rw [mem_box]
  refine ⟨fun h => ?_, fun h => visible_of n hn a b h.1 h.2⟩
  have hg : Int.gcd a b = 1 := by_contra fun hg => hidden_nonprim n a b h.1 hg h
  exact ⟨hg, lt_of_not_ge fun hN => hidden_far n hn a b hg hN h⟩

end OMA.A124254Proof

open OMA.S_oeis_a124254 in
theorem OMA.solution : type_of% @OMA.S_oeis_a124254.main := by
  intro n hn
  unfold a
  rw [show {q | IsVisible n q} = OMA.A124254Proof.box n from Set.ext (OMA.A124254Proof.vis_iff n hn),
    Set.ncard_coe_finset, OMA.A124254Proof.count n hn, Nat.mul_div_cancel_left _ (by norm_num),
    ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun xy _ => (xy.1, xy.2)) (fun xy h => ?_)
    (fun _ _ _ _ h => by simpa [Prod.ext_iff] using h) ?_
  · simp [OMA.A124254Proof.mem_box]
    exact ⟨⟨h.2.2.1, by exact_mod_cast h.2.2.2⟩, by exact_mod_cast h.1, by exact_mod_cast h.2.1⟩
  · rintro ⟨a, b⟩ h
    simp [OMA.A124254Proof.mem_box] at h
    obtain ⟨⟨hg, hN⟩, ha, hab⟩ := h
    lift a to ℕ using by omega
    lift b to ℕ using by omega
    exact ⟨(a, b), ⟨by exact_mod_cast ha, by exact_mod_cast hab, hg, by exact_mod_cast hN⟩, rfl⟩

-- The statement statements/oeis-a124254.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).

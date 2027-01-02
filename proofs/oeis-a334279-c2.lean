import OMAStatements.S_oeis_a334279_c2

/-! Sorting the colourings by the set of pairs that get one colour gives
`P = ∑ j, C(n,j) (x)_(2n-j)` with falling factorials `(x)_m`. The three coefficients are read off:
the first is an inclusion-exclusion count of permutations, the second a count of quadruples. -/

namespace OMA.P_oeis_a334279_c2

open OMA.S_oeis_a334279_c2 Finset Polynomial

/-! ### The chromatic polynomial -/

abbrev V (n : ℕ) (J : Finset (Fin n)) := {x : Fin n × Bool // x.1 ∈ J → x.2 = false}

lemma card_V (n : ℕ) (J : Finset (Fin n)) : Fintype.card (V n J) = 2 * n - J.card := by
  have h : (univ.filter fun x : Fin n × Bool => x.1 ∈ J → x.2 = false) = (J.image (·, true))ᶜ := by
    ext ⟨i, b⟩; cases b <;> simp
  rw [Fintype.card_subtype, h, card_compl, card_image_of_injective _ (Prod.mk_left_injective _)]
  simp [mul_comm]

lemma count_col (n q : ℕ) : Nat.card ((crossGraph n).Coloring (Fin q)) =
    ∑ j ∈ range (n + 1), n.choose j * q.descFactorial (2 * n - j) := by
  classical
  let r (J : Finset (Fin n)) (x : Fin n × Bool) : V n J :=
    ⟨(x.1, if x.1 ∈ J then false else x.2), fun h => if_pos h⟩
  have hr (J : Finset (Fin n)) (x : V n J) : r J x.1 = x :=
    Subtype.ext (Prod.ext rfl (ite_eq_right_iff.mpr fun h => (x.2 h).symm))
  have hr' (J : Finset (Fin n)) (i) : r J (i, false) = r J (i, true) ↔ i ∈ J := by
    by_cases h : i ∈ J <;> simp [r, h]
  let F (p : Σ J : Finset (Fin n), V n J ↪ Fin q) : (crossGraph n).Coloring (Fin q) :=
    ⟨fun x => p.2 (r p.1 x), fun h e => h (congrArg (·.1.1) (p.2.injective e))⟩
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩), Nat.card_sigma]
  · simp_rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, card_V, Fintype.card_fin]
    rw [← powerset_univ, sum_powerset_apply_card fun c => q.descFactorial (2 * n - c)]
    simp
  · rintro ⟨J, g⟩ ⟨J', g'⟩ h
    have h x : g (r J x) = g' (r J' x) := DFunLike.congr_fun h x
    obtain rfl : J = J' := by
      ext i
      rw [← hr' J, ← hr' J', ← g.injective.eq_iff, ← g'.injective.eq_iff, h, h]
    exact congrArg _ (DFunLike.ext _ _ fun x => by simpa only [hr] using h x.1)
  · intro c
    refine ⟨⟨univ.filter fun i => c (i, false) = c (i, true), ⟨fun x => c x.1, ?_⟩⟩, ?_⟩
    · rintro ⟨⟨i, a⟩, hx⟩ ⟨⟨j, b⟩, hy⟩ (h : c (i, a) = c (j, b))
      obtain rfl : i = j := not_not.mp fun hij =>
        c.valid (show (crossGraph n).Adj (i, a) (j, b) from hij) h
      refine Subtype.ext (Prod.ext rfl ?_)
      cases a <;> cases b <;> first | rfl | simp [h] at hx hy
    · refine DFunLike.ext _ _ fun ⟨i, b⟩ => ?_
      by_cases h : c (i, false) = c (i, true) <;> cases b <;> simp [F, r, h] <;>
        first | exact h | rfl

noncomputable abbrev d (m : ℕ) : ℤ[X] := descPochhammer ℤ m

lemma chrom (n : ℕ) (P : ℤ[X]) (h : IsChromatic n P) (k : ℕ) :
    P.coeff k = ∑ j ∈ range (n + 1), (n.choose j : ℤ) * (d (2 * n - j)).coeff k := by
  have e : P = ∑ j ∈ range (n + 1), C (n.choose j : ℤ) * d (2 * n - j) := by
    refine eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_)
    rintro _ ⟨q, rfl⟩
    simp [h q, count_col, -Nat.card_eq_fintype_card, eval_finsetSum,
      descPochhammer_eval_eq_descFactorial]
  conv_lhs => rw [e]
  simp only [finsetSum_coeff, coeff_C_mul]

/-! ### Coefficients of falling factorials -/

lemma d_c0 (m : ℕ) : (d (m + 1)).coeff 0 = 0 := by simp [coeff_zero_eq_eval_zero]

lemma d_c (m k : ℕ) : (d (m + 1)).coeff (k + 1) = (d m).coeff k - m * (d m).coeff (k + 1) := by
  rw [d, descPochhammer_succ_right, ← C_eq_natCast, coeff_mul_X_sub_C, mul_comm (m : ℤ)]

lemma d_c1 (m : ℕ) : (d (m + 1)).coeff 1 = (-1) ^ m * (m.factorial : ℤ) := by
  induction m with
  | zero => simp [d]
  | succ m ih =>
    rw [d_c, d_c0, ih, Nat.factorial_succ]; push_cast; ring

lemma d_big (m k : ℕ) (h : m < k) : (d m).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by simpa)

lemma d_top (m : ℕ) : (d m).coeff m = 1 := by
  simpa using (monic_descPochhammer ℤ m).coeff_natDegree

lemma d_top1 (m : ℕ) : 2 * (d (m + 1)).coeff m = -((m + 1) * m : ℤ) := by
  induction m with
  | zero => rw [d_c0]; simp
  | succ m ih => rw [d_c, d_top]; push_cast; linear_combination ih

lemma d_top2 (m : ℕ) : 24 * (d (m + 2)).coeff m = ((m + 2) * (m + 1) * m * (3 * m + 5) : ℤ) := by
  induction m with
  | zero => rw [d_c0]; simp
  | succ m ih =>
    have := d_top1 (m + 1)
    rw [d_c]; push_cast at this ⊢; linear_combination ih - 12 * (m + 2 : ℤ) * this

/-! ### First coefficient -/

lemma card_fix (k : ℕ) (t : Finset (Fin k)) :
    (univ.filter fun s : Equiv.Perm (Fin k) => ∀ i ∈ t, s i = i).card = (k - t.card).factorial := by
  classical
  have h := Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ tᶜ))
  rw [Fintype.card_perm, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_subtype] at h
  simpa using h.symm

lemma evens (m : ℕ) : (univ.filter fun i : Fin (2 * m + 1) => Even i.val).card = m + 1 := by
  rw [card_filter, Fin.sum_univ_eq_sum_range fun i => if Even i then 1 else 0]
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih]; simp [parity_simps]

lemma first (m : ℕ) : (a161131 (2 * m + 1) : ℤ) =
    ∑ j ∈ range (m + 2), (m + 1).choose j * ((-1) ^ j * ((2 * m + 1 - j).factorial : ℤ)) := by
  classical
  have e (t : Finset (Fin (2 * m + 1))) :
      (t.inf fun i => univ.filter fun s : Equiv.Perm (Fin (2 * m + 1)) => s i = i) =
        univ.filter fun s => ∀ i ∈ t, s i = i := by
    ext; simp [mem_inf]
  have h := inclusion_exclusion_card_inf_compl (univ.filter fun i : Fin (2 * m + 1) => Even i.val)
    fun i => univ.filter fun s : Equiv.Perm (Fin (2 * m + 1)) => s i = i
  simp only [e, card_fix] at h
  rw [sum_powerset_apply_card fun c => (-1 : ℤ) ^ c * ((2 * m + 1 - c).factorial : ℤ), evens] at h
  simp only [nsmul_eq_mul] at h
  rw [← h, a161131, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2
  ext; simp [mem_inf]

/-! ### Second coefficient -/

lemma far (g : ℕ → ℤ) (r : ℕ) (hr : 0 < r) (hg : ∀ x < r, g x = 0) (n : ℕ) :
    ∑ a ∈ range (r + n), ∑ b ∈ range (r + n), g (Nat.dist a b) =
      ∑ c ∈ range (n + 1), 2 * c * g (r + n - c) := by
  induction n with
  | zero =>
    simp
    exact sum_eq_zero fun a ha => sum_eq_zero fun b hb =>
      hg _ (by simp at ha hb; simp only [Nat.dist]; omega)
  | succ n ih =>
    have h : ∑ a ∈ range (r + n), g (Nat.dist a (r + n)) = ∑ c ∈ range (n + 1), g (r + n - c) := by
      rw [← sum_subset (range_mono (show n + 1 ≤ r + n by omega))]
      · refine sum_congr rfl fun a ha => congrArg g ?_
        simp at ha; simp only [Nat.dist]; omega
      · intro a ha h
        simp at ha h
        exact hg _ (by simp only [Nat.dist]; omega)
    simp only [← add_assoc, sum_range_succ _ (r + n), sum_add_distrib, Nat.dist_comm (r + n),
      Nat.dist_self, ih, h, hg 0 hr]
    rw [sum_range_succ' _ (n + 1)]
    simp [mul_add, add_mul, sum_add_distrib, ← mul_sum]
    ring

lemma quad (m : ℕ) : 3 * (a212689 (2 * m + 1) : ℤ) =
    (m + 1) * m * (6 * (m + 1) ^ 2 - 10 * (m + 1) + 5) := by
  classical
  set k := 2 * m + 1 with hk
  let g : ℕ → ℤ := fun D =>
    ∑ y ∈ range k, ∑ z ∈ range k, if k + Nat.dist y z < 2 * D then 1 else 0
  have h1 : (a212689 k : ℤ) = ∑ a ∈ range (m + 1 + m), ∑ b ∈ range (m + 1 + m), g (Nat.dist a b) := by
    rw [a212689, Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole,
      show m + 1 + m = k by omega]
    simp only [Fintype.sum_prod_type, sum_range, g]
  have h2 : ∀ N ≤ m + 1, 3 * ∑ c ∈ range N, 2 * (c : ℤ) * g (m + 1 + m - c) =
      3 * (k : ℤ) ^ 2 * N * (N - 1) - 6 * N ^ 2 * (N - 1) ^ 2 - 2 * N * (N - 1) * (2 * N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro hN
      have h3 := far (fun x => 1 - if k + x < 2 * (m + 1 + m - N) then 1 else 0) (k - 2 * N)
        (by omega) (fun x hx => by rw [if_pos (by omega), sub_self]) (2 * N)
      have h4 (M : ℕ) : ∑ c ∈ range (M + 1), 2 * (c : ℤ) = M * (M + 1) := by
        induction M with
        | zero => simp
        | succ M ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [show k - 2 * N + 2 * N = k by omega, sum_congr (s₂ := range (2 * N + 1)) rfl (g := fun c : ℕ => 2 * (c : ℤ))
        fun c hc => by rw [if_neg (by simp at hc; omega), sub_zero, mul_one]] at h3
      simp only [sum_sub_distrib, h4, sum_const, card_range, nsmul_eq_mul, mul_one] at h3
      have h5 : g (m + 1 + m - N) = k ^ 2 - 2 * N * (2 * N + 1) := by
        push_cast at h3; linear_combination -h3
      rw [sum_range_succ, mul_add, ih (by omega), h5]; push_cast; ring
  rw [h1, far g _ m.succ_pos fun x hx => sum_eq_zero fun y _ => sum_eq_zero fun z _ =>
    if_neg (by omega), h2 _ le_rfl, hk]
  push_cast; ring

end OMA.P_oeis_a334279_c2

open OMA.S_oeis_a334279_c2 OMA.P_oeis_a334279_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a334279_c2.main := by
  intro n hn P hP
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  show P.coeff 1 = -(a161131 (2 * m + 1) : ℤ) ∧ P.coeff (2 * m) = a212689 (2 * m + 1) ∧
    P.coeff (2 * m + 1) = -(a046092 m : ℤ)
  have hc := chrom _ P hP
  have hc' : ∀ k, 2 * m ≤ k → P.coeff k = (d (2 * m + 2)).coeff k +
      (m + 1) * (d (2 * m + 1)).coeff k + ((m + 1).choose 2 : ℤ) * (d (2 * m)).coeff k := by
    intro k hk
    refine (hc k).trans ((sum_congr_of_eq_on_inter (s₂ := range 3) (fun j h h' => ?_)
      (fun j _ h => ?_) fun _ _ _ => rfl).trans ?_)
    · rw [d_big _ _ (by simp at h h'; omega), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by simp at h; omega), Nat.cast_zero, zero_mul]
    · simp [sum_range_succ, mul_add_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, first, ← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [show 2 * (m + 1) - j = (2 * m + 1 - j) + 1 by omega, d_c1,
      neg_one_pow_congr (show Even (2 * m + 1 - j) ↔ Even (j + 1) by
        simp only [Nat.even_iff]; omega), pow_succ]
    ring
  · have h1 := d_top2 (2 * m)
    have h2 := d_top1 (2 * m)
    have h3 := Nat.add_one_mul_choose_eq m 1
    apply_fun (Nat.cast : ℕ → ℤ) at h3
    push_cast [Nat.choose_one_right] at h1 h2 h3
    rw [hc' _ le_rfl, d_top]
    refine mul_left_cancel₀ (by norm_num : (24 : ℤ) ≠ 0) ?_
    linear_combination h1 + 12 * (m + 1 : ℤ) * h2 - 12 * h3 - 8 * quad m
  · have h2 := d_top1 (2 * m + 1)
    rw [hc' _ (by omega), d_top, d_big (2 * m) _ (by omega), a046092]
    push_cast at h2 ⊢
    refine mul_left_cancel₀ two_ne_zero ?_
    linear_combination h2

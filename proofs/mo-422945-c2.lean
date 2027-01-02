import OMAStatements.S_mo_422945_c2

open Polynomial Matrix OMA.S_mo_422945_c2

private lemma scalar_bound (x : ℝ) (hx : -(1 / 4 : ℝ) ≤ x) (hne : x ≠ 1) :
    |x| < Real.exp (x - 1) := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hne)]
  rw [abs_of_neg h, sub_eq_add_neg, Real.exp_add, Real.exp_neg, ← div_eq_mul_inv]
  apply (lt_div_iff₀ (Real.exp_pos 1)).2
  have ht := mul_lt_mul_of_pos_left Real.exp_one_lt_three (neg_pos.mpr h)
  linarith [Real.add_one_le_exp x]

private lemma product_bound (s : Multiset ℝ) (hs : ∀ x ∈ s, -(1 / 4 : ℝ) ≤ x) :
    |s.prod| ≤ Real.exp (s.sum - s.card) ∧
    (|s.prod| = Real.exp (s.sum - s.card) → ∀ x ∈ s, x = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨ha, hs⟩ := Multiset.forall_mem_cons.mp hs
    obtain ⟨hb, he⟩ := ih hs
    rw [Multiset.prod_cons, abs_mul, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, show a + s.sum - ((s.card : ℝ) + 1) =
        (a - 1) + (s.sum - s.card) by ring, Real.exp_add, Multiset.forall_mem_cons]
    by_cases h : a = 1
    · subst a
      simpa using And.intro hb he
    have ht := (mul_le_mul_of_nonneg_left hb (abs_nonneg a)).trans_lt
      (mul_lt_mul_of_pos_right (scalar_bound a ha h) (Real.exp_pos _))
    exact ⟨ht.le, fun e => (ht.ne e).elim⟩

theorem OMA.solution : type_of% @OMA.S_mo_422945_c2.main := by
  intro n A ht hs hx
  let f := algebraMap ℚ ℝ
  let B := shifted A
  have hB : B = f.mapMatrix (A + 1) := rfl
  have tr : B.trace = (n : ℝ) := by
    have h : B.trace = f (A + 1).trace := by
      simp [Matrix.trace, B, shifted, f, Matrix.diag_apply]
    rw [h, Matrix.trace_add, ht]
    simp
  have card : B.charpoly.roots.card = n := by
    rw [← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hd : B.det = ((A + 1).det : ℝ) := by
    rw [hB, ← RingHom.map_det]
    simp [f]
  obtain ⟨hb, he⟩ := product_bound B.charpoly.roots hx
  rw [← Matrix.trace_eq_sum_roots_charpoly_of_splits hs, tr, card, sub_self,
    Real.exp_zero, ← Matrix.det_eq_prod_roots_charpoly_of_splits hs, hd] at hb he
  refine ⟨by exact_mod_cast hb, ?_, ?_⟩
  · intro e
    have hr : B.charpoly.roots = Multiset.replicate n 1 :=
      Multiset.eq_replicate.mpr ⟨card, he (by simp [e])⟩
    have hp : B.charpoly = (X - 1) ^ n := by
      rw [hs.eq_prod_roots_of_monic B.charpoly_monic, hr]
      simp
    have hc := B.aeval_self_charpoly
    rw [hp, map_pow, map_sub, aeval_X, map_one, hB, map_add, map_one,
      add_sub_cancel_right, ← map_pow] at hc
    refine ⟨n, ?_⟩
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hc
    change f ((A ^ n) i j) = 0 at hij
    simpa [f] using hij
  · intro hn
    have hp := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
      (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn))
    have h := Matrix.eval_charpoly A (-1)
    rw [hp, eval_pow, eval_X, map_neg, map_one,
      show -1 - A = -(A + 1) by abel, Matrix.det_neg] at h
    exact mul_left_cancel₀ (by simp : (-1 : ℚ) ^ Fintype.card (Fin n) ≠ 0)
      (h.symm.trans (mul_one _).symm)

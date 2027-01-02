import OMAStatements.S_mo_111344_c2
open OMA.S_mo_111344_c2
open scoped NNReal
noncomputable section
private def spike (i : ℕ) (a : ℝ) : SeqR := fun n => if n = i then a else 0
private theorem smoothSpike (i : ℕ) (a : ℝ) : Smooth (spike i a) := by
  intro s
  apply summable_of_ne_finset_zero (s := {i})
  intro n hn
  simp [term, spike, show n ≠ i by simpa using hn]

private theorem down (s : ℕ) (x : SeqR) (n : ℕ) : term s x n ≤ term (s+1) x n := by
  unfold term
  rw [pow_succ _ s, mul_right_comm, mul_pow (_ * x n) ((n : ℝ) + 1)]
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private theorem lower (s : ℕ) (x : SeqR) (h : H (s+1) x) : H s x :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (down s x) h

private theorem inclusion (s : ℕ) : BoundedAt (s+1) s id := by
  refine ⟨lower s, fun _ _ _ _ => rfl, fun _ _ _ => rfl, 1, ?_⟩
  intro x hx h
  exact ((show Summable _ from lower s x hx).tsum_le_tsum (down s x) hx).trans h

private theorem series : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
  simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))

private theorem major (x : SeqR) (n : ℕ) :
    ‖x n‖ ≤ term 1 x n + 1 / ((n : ℝ) + 1)^2 := by
  rw [Real.norm_eq_abs, term, pow_one]
  field_simp
  have h := sq_nonneg (((n : ℝ)+1)^2 * |x n| - 1)
  rw [sub_sq, mul_pow, sq_abs] at h
  nlinarith [mul_nonneg (sq_nonneg ((n : ℝ)+1)) (abs_nonneg (x n))]

private theorem absSum (x : SeqR) (hx : H 2 x) : Summable (fun n => ‖x n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (major x)
    (Summable.add (lower 1 x hx) series)

private def rankOne (x : SeqR) := spike 0 (∑' n, x n)

private theorem first : FirstOrder rankOne := by
  refine ⟨⟨fun x _ => smoothSpike 0 _ 1, ?_, ?_, ?_⟩, fun x _ => smoothSpike 0 _⟩
  · intro x y hx hy
    funext n
    simp only [rankOne, spike, Pi.add_apply, (absSum x hx).of_norm.tsum_add (absSum y hy).of_norm]
    split <;> simp
  · intro a x _
    funext n
    simp only [rankOne, spike, Pi.smul_apply, smul_eq_mul, tsum_mul_left]
    split <;> simp
  · refine ⟨(1 + ∑' n : ℕ, 1 / ((n : ℝ)+1)^2)^2, ?_⟩
    intro x hx h
    have h1 : Summable (term 1 x) := lower 1 x hx
    have hb := (norm_tsum_le_tsum_norm (absSum x hx)).trans
      ((absSum x hx).tsum_le_tsum (major x) (h1.add series))
    rw [h1.tsum_add series, Real.norm_eq_abs] at hb
    rw [tsum_eq_single 0 (fun n hn => by simp [term, rankOne, spike, hn])]
    simp only [term, rankOne, spike, if_true, Nat.cast_zero, zero_add, one_pow, one_mul]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans
      (add_le_add ((h1.tsum_le_tsum (down 1 x) hx).trans h) le_rfl)) 2

private theorem impossible (x : SeqR) (hx : H 0 x) (h : ∀ n, x n = 1) : False := by
  have ht : Summable (term 0 x) := hx
  have he : term 0 x = fun _ => 1 := by ext n; simp [term, h]
  rw [he] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht.tendsto_atTop_zero)

private theorem noAdj : ¬ ∃ B, Adj rankOne B ∧ ∀ y, Smooth y → H 0 (B y) := by
  rintro ⟨B, hb, hm⟩
  apply impossible _ (hm _ (smoothSpike 0 1))
  intro i
  have h := hb _ _ (smoothSpike i 1) (smoothSpike 0 1)
  have hs : ∑' n, spike i 1 n = 1 := by
    rw [tsum_eq_single i (fun n hn => by simp [spike, hn])]
    simp [spike]
  unfold pairing rankOne at h
  rw [hs, tsum_eq_single 0 (fun n hn => by simp [spike, hn]),
    tsum_eq_single i (fun n hn => by simp [spike, hn])] at h
  simpa [spike] using h.symm

theorem OMA.solution : type_of% @OMA.S_mo_111344_c2.main := by
  refine ⟨⟨rankOne, first, noAdj⟩, ⟨id, id, ⟨inclusion 1, fun _ h => h⟩,
    inclusion 0, fun _ h => h, fun _ _ _ _ => rfl, Set.injOn_id _, ?_⟩, ?_⟩
  · intro h
    let y : SeqR := fun n => 1 / ((n : ℝ) + 1)
    have hy : H 0 y := by
      unfold H
      convert series using 1
      funext n
      simp [term, y, div_pow]
    obtain ⟨x, hx, he⟩ := h hy
    change x = y at he
    subst x
    have ht : Summable (term 1 y) := lower 1 y hx
    have he : term 1 y = fun _ => 1 := by
      ext n
      simp only [term, y, pow_one]
      field_simp
    rw [he] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht.tendsto_atTop_zero)
  · intro E F _ _ _ _ _ _ T
    constructor
    · intro h
      let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective T
        (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
      refine ⟨h.2.denseRange, ‖e.symm.toContinuousLinearMap‖₊, fun x => ?_⟩
      have hb := e.symm.toContinuousLinearMap.le_opNorm (e x)
      change ‖e.symm (e x)‖ ≤ _ at hb
      rw [e.symm_apply_apply] at hb
      exact hb
    · rintro ⟨hd, C, hc⟩
      have ha := T.antilipschitz_of_bound (K := C) hc
      refine ⟨ha.injective, fun y => ?_⟩
      have hy := hd y
      rw [(ha.isClosed_range T.uniformContinuous).closure_eq] at hy
      exact hy
end

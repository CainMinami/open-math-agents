import OMAStatements.S_mo_408793_c2

open MeasureTheory Filter MvPolynomial Set
open scoped Topology ENNReal

namespace GridVolume

open OMA.S_mo_408793_c2

variable {n : ℕ}

private lemma scale_pos (k : ℕ) : 0 < (scale k : ℝ) := by
  unfold scale
  positivity

private noncomputable def idx (k : ℕ) (x : Fin n → ℝ) : Fin n → ℤ :=
  fun i => ⌊x i * scale k⌋

private noncomputable def corner (k : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (idx k x i : ℝ) / scale k

private def cell (k : ℕ) (z : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi univ fun i => Ico ((z i : ℝ) / scale k) (((z i : ℝ) + 1) / scale k)

private lemma mem_cell (k : ℕ) (x : Fin n → ℝ) (z : Fin n → ℤ) :
    x ∈ cell k z ↔ idx k x = z := by
  simp only [cell, Set.mem_pi, mem_univ, true_implies, mem_Ico, div_le_iff₀ (scale_pos k),
    lt_div_iff₀ (scale_pos k), funext_iff, idx, Int.floor_eq_iff]

private lemma cell_meas (k : ℕ) (z : Fin n → ℤ) : MeasurableSet (cell k z) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

private lemma volume_cell (k : ℕ) (z : Fin n → ℤ) :
    volume (cell k z) = ENNReal.ofReal (1 / (scale k : ℝ)) ^ n := by
  unfold cell
  rw [Real.volume_pi_Ico]
  simp only [← sub_div, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private def cover (P : Finset (MvPolynomial (Fin n) ℤ)) (m k : ℕ) : Set (Fin n → ℝ) :=
  ⋃ z ∈ samples P m k, cell k z

private lemma cover_meas (P : Finset (MvPolynomial (Fin n) ℤ)) (m k : ℕ) :
    MeasurableSet (cover P m k) :=
  (samples P m k).finite_toSet.measurableSet_biUnion fun z _ => cell_meas k z

private lemma volume_cover (P : Finset (MvPolynomial (Fin n) ℤ)) (m k : ℕ) :
    volume (cover P m k) = ENNReal.ofReal (density P m k : ℝ) := by
  have hd : (↑(samples P m k) : Set (Fin n → ℤ)).PairwiseDisjoint (cell k) := by
    intro z _ w _ hzw
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    exact hzw (((mem_cell k x z).mp hx).symm.trans ((mem_cell k x w).mp hy))
  unfold cover density
  rw [measure_biUnion_finset hd (fun z _ => cell_meas k z)]
  simp only [volume_cell, Finset.sum_const, nsmul_eq_mul]
  push_cast
  have h := scale_pos k
  rw [show ((samples P m k).card : ℝ) / (scale k : ℝ) ^ n =
      (samples P m k).card * (1 / (scale k : ℝ)) ^ n by rw [div_pow, one_pow, ← mul_div_assoc, mul_one],
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity)]

private lemma cast_eval (p : MvPolynomial (Fin n) ℤ) (x : Fin n → ℚ) :
    ((aeval x p : ℚ) : ℝ) = aeval (fun i => (x i : ℝ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private def box (n m : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, -(m : ℝ) ≤ x i) ∧ (∀ i, x i < m)}

private lemma mem_cover (P : Finset (MvPolynomial (Fin n) ℤ)) (m k : ℕ)
    (x : Fin n → ℝ) :
    x ∈ cover P m k ↔ x ∈ box n m ∧
      ∀ p ∈ P, -(1 / ((k : ℝ) + 1)) ≤ aeval (corner k x) p := by
  have hmem : x ∈ cover P m k ↔ idx k x ∈ samples P m k := by
    simp only [cover, mem_iUnion, mem_cell, exists_prop, exists_eq_right']
  rw [hmem, samples, Finset.mem_filter, Finset.mem_Icc]
  apply and_congr
  · simp only [Pi.le_def, idx, Int.le_floor, Int.le_sub_one_iff, Int.floor_lt,
      Int.cast_mul, Int.cast_neg, Int.cast_natCast, mul_le_mul_iff_left₀ (scale_pos k),
      mul_lt_mul_iff_left₀ (scale_pos k), box, mem_ofPred_eq]
  · apply forall_congr'
    intro p
    apply forall_congr'
    intro _
    rw [← Rat.cast_le (K := ℝ), cast_eval]
    unfold corner
    simp

private lemma smooth (p : MvPolynomial (Fin n) ℤ) :
    ContDiff ℝ 1 (fun x : Fin n → ℝ => aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (contDiff_apply ℝ ℝ i)

private lemma corner_dist (k : ℕ) (x : Fin n → ℝ) :
    dist (corner k x) x ≤ 1 / (scale k : ℝ) := by
  have hk := scale_pos k
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  have h := (Int.floor_eq_iff (a := x i * (scale k : ℝ))).mp rfl
  unfold corner idx
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hk).mpr h.1)),
    sub_le_iff_le_add, ← add_div, le_div_iff₀ hk, add_comm 1]
  exact h.2.le

private lemma corner_tendsto (x : Fin n → ℝ) :
    Tendsto (fun k => corner k x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun k => 1 / (scale k : ℝ)) atTop (𝓝 0) := by
    simpa [scale, div_pow] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) (fun k => corner_dist k x)

/- 在固定点附近，多项式的变化量至多是网格步长的常数倍。
   因而即使多项式在该点为零，带误差的检验最终也会通过。 -/
private lemma test_eventually (p : MvPolynomial (Fin n) ℤ) (x : Fin n → ℝ) :
    ∀ᶠ k : ℕ in atTop, (-(1 / ((k : ℝ) + 1)) ≤ aeval (corner k x) p ↔ 0 ≤ aeval x p) := by
  by_cases hx : 0 ≤ aeval x p
  · obtain ⟨K, t, ht, hLip⟩ := (smooth p).contDiffAt (x := x) |>.exists_lipschitzOnWith
    have hK : ∀ᶠ k : ℕ in atTop, (K : ℝ) ≤ (k : ℝ) + 1 :=
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop _)
    filter_upwards [(corner_tendsto x).eventually ht, hK] with k hk hk'
    refine iff_of_true ?_ hx
    have h := (hLip.dist_le_mul x (mem_of_mem_nhds ht) (corner k x) hk).trans
      (mul_le_mul_of_nonneg_left ((dist_comm _ _).le.trans (corner_dist k x)) K.coe_nonneg)
    have hbound : (K : ℝ) * (1 / (scale k : ℝ)) ≤ 1 / ((k : ℝ) + 1) := by
      simp only [scale, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      field_simp
      exact hk'
    rw [Real.dist_eq] at h
    have hh := (abs_le.mp (h.trans hbound)).2
    linarith
  · have h := ((smooth p).continuous.continuousAt (x := x)).tendsto.comp (corner_tendsto x)
    have h' : Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    filter_upwards [h.eventually_lt h' (lt_of_not_ge hx)] with k hk
    exact iff_of_false (not_le_of_gt hk) hx


private def region (P : Finset (MvPolynomial (Fin n) ℤ)) : Set (Fin n → ℝ) :=
  {x | ∀ p ∈ P, 0 ≤ aeval x p}

private def piece (P : Finset (MvPolynomial (Fin n) ℤ)) (m : ℕ) : Set (Fin n → ℝ) :=
  box n m ∩ region P

private lemma box_bound (n m : ℕ) :
    box n m ⊆ Icc (fun _ => -(m : ℝ)) (fun _ => (m : ℝ)) :=
  fun _ hx => ⟨hx.1, fun i => (hx.2 i).le⟩

private lemma piece_finite (P : Finset (MvPolynomial (Fin n) ℤ)) (m : ℕ) :
    volume (piece P m) ≠ ∞ :=
  (lt_of_le_of_lt (measure_mono (Subset.trans inter_subset_left (box_bound n m)))
    isCompact_Icc.measure_lt_top).ne

private lemma inner_limit (P : Finset (MvPolynomial (Fin n) ℤ)) (m : ℕ) :
    Tendsto (fun k => ENNReal.ofReal (density P m k : ℝ)) atTop (𝓝 (volume (piece P m))) := by
  simp_rw [← volume_cover]
  refine tendsto_measure_of_tendsto_indicator atTop (cover_meas P m)
    (B := Icc (fun _ : Fin n => -(m : ℝ)) (fun _ => (m : ℝ)))
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne ?_ ?_
  · exact Eventually.of_forall fun k x hx => box_bound n m ((mem_cover P m k x).mp hx).1
  · intro x
    have h : ∀ᶠ k : ℕ in atTop, ∀ p ∈ P,
        (-(1 / ((k : ℝ) + 1)) ≤ aeval (corner k x) p ↔ 0 ≤ aeval x p) :=
      (eventually_all_finset P).mpr fun p _ => test_eventually p x
    filter_upwards [h] with k hk
    rw [mem_cover]
    exact and_congr Iff.rfl (forall_congr' fun p => forall_congr' (hk p))

private lemma outer_limit (P : Finset (MvPolynomial (Fin n) ℤ)) :
    Tendsto (fun m => volume (piece P m)) atTop (𝓝 (volume (region P))) := by
  have hm : Monotone (piece P) := by
    intro i j hij x hx
    have h : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact ⟨⟨fun u => (neg_le_neg h).trans (hx.1.1 u),
      fun u => (hx.1.2 u).trans_le h⟩, hx.2⟩
  have he : (⋃ m, piece P m) = region P := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨m, hm'⟩ := mem_iUnion.mp hx
      exact hm'.2
    · have h : ∀ᶠ m : ℕ in atTop, ∀ i, |x i| < (m : ℝ) :=
        eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
      obtain ⟨m, hm'⟩ := h.exists
      exact mem_iUnion.mpr ⟨m, ⟨fun i => (abs_lt.mp (hm' i)).1.le,
        fun i => (abs_lt.mp (hm' i)).2⟩, hx⟩
  have h := tendsto_measure_iUnion_atTop (μ := volume) hm
  rw [he] at h
  exact h

private lemma density_nn (P : Finset (MvPolynomial (Fin n) ℤ)) (m k : ℕ) :
    0 ≤ (density P m k : ℝ) := by
  unfold density
  positivity

private lemma real_inner_limit (P : Finset (MvPolynomial (Fin n) ℤ)) (m : ℕ) :
    Tendsto (fun k => (density P m k : ℝ)) atTop (𝓝 (volume (piece P m)).toReal) := by
  refine ((ENNReal.tendsto_toReal (piece_finite P m)).comp (inner_limit P m)).congr' ?_
  exact Eventually.of_forall fun k => ENNReal.toReal_ofReal (density_nn P m k)

end GridVolume

open GridVolume

theorem OMA.solution : type_of% @OMA.S_mo_408793_c2.main := by
  intro a
  constructor
  · rintro ⟨ha, n, hn, P, hP⟩
    change volume (region P) = ENNReal.ofReal a at hP
    refine ⟨n, hn, P, fun m => (volume (piece P m)).toReal, real_inner_limit P, ?_⟩
    have h := outer_limit P
    rw [hP] at h
    have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
    rw [ENNReal.toReal_ofReal ha] at ht
    exact ht
  · rintro ⟨n, hn, P, b, hb, ha⟩
    have hnn : ∀ m, 0 ≤ b m :=
      fun m => ge_of_tendsto (hb m) (Eventually.of_forall (density_nn P m))
    refine ⟨ge_of_tendsto ha (Eventually.of_forall hnn), n, hn, P, ?_⟩
    have he : ∀ m, volume (piece P m) = ENNReal.ofReal (b m) :=
      fun m => tendsto_nhds_unique (inner_limit P m) (ENNReal.tendsto_ofReal (hb m))
    have h := outer_limit P
    simp_rw [he] at h
    exact tendsto_nhds_unique h (ENNReal.tendsto_ofReal ha)

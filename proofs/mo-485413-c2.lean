import OMAStatements.S_mo_485413_c2

open OMA.S_mo_485413_c2 Matrix MeasureTheory Filter Topology

namespace TracePowers

/- 下界使用 Nathaniel Johnston 在原帖指出的 Frobenius 内积估计。
对每对转置位置应用 2ab ≤ a² + b²，再交换求和次序。 -/
theorem lower_bound {d : ℕ} (A : Mat d) (s : ℕ) :
    (A ^ (2*s)).trace ≤ froSq (A ^ s) := by
  rw [two_mul, pow_add]
  let B := A ^ s
  have h : (∑ i, ∑ j, (B i j * B j i + B i j * B j i)) ≤
      ∑ i, ∑ j, ((B i j)^2 + (B j i)^2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg (B i j - B j i)]
  have swap : (∑ i, ∑ j, (B j i)^2) = ∑ i, ∑ j, (B i j)^2 := Finset.sum_comm
  simp only [Finset.sum_add_distrib] at h
  rw [swap] at h
  change (B * B).trace ≤ froSq B
  simp only [trace, diag_apply, mul_apply, froSq]
  linarith

/- 固定 d = 3。只要 t = tr A > 0 且 b = ((tr A)² - tr(A²))/2 > t²，
每个 s ≥ 1 对应的三个迹 tr(A^s)、tr(A^(s+1))、tr(A^(s+3)) 中必有负值。
满足条件的样本构成与 s 无关的非空开集，故三个失败概率之和有统一正下界。 -/
private lemma walk_three (w : Sample 3) :
    walk w = proj (w 0) * (proj (w 1) * proj (w 2)) := by
  simp [walk, List.ofFn_succ]

private lemma singular (v : Sphere 3) : (proj v).det = 0 := by
  let u : Fin 3 → ℝ := fun i => v.val i
  have hn : ‖v.val‖ = 1 := by simp
  have hu : u ⬝ᵥ u = 1 := by
    simpa [dotProduct, u, pow_two, hn] using (EuclideanSpace.real_norm_sq_eq v.val).symm
  have hz : proj v *ᵥ u = 0 := by
    change (1 - vecMulVec u u : Mat 3) *ᵥ u = 0
    rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, hu]
    simp
  have hne : u ≠ 0 := by
    intro h
    simp [h] at hu
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz
    (i := i) (mem_nonZeroDivisors_of_ne_zero hi)

private lemma det_walk (w : Sample 3) : (walk w).det = 0 := by
  rw [walk_three, det_mul, singular, zero_mul]

private noncomputable def coeff (A : Mat 3) : ℝ :=
  (A.trace ^ 2 - (A ^ 2).trace) / 2

set_option maxHeartbeats 1600000 in
private lemma cubic (A : Mat 3) :
    A ^ 3 = A.trace • (A ^ 2) - coeff A • A + A.det • (1 : Mat 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coeff, trace_fin_three, det_fin_three, pow_succ, mul_apply,
      Fin.sum_univ_succ] <;> ring

private lemma recurrence (A : Mat 3) (hd : A.det = 0) (n : ℕ) :
    (A ^ (n+3)).trace =
      A.trace * (A ^ (n+2)).trace - coeff A * (A ^ (n+1)).trace := by
  rw [pow_add, cubic, hd, zero_smul, add_zero, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, ← pow_add, ← pow_succ, trace_sub, trace_smul, trace_smul]
  rfl

private def region : Set (Sample 3) :=
  {w | 0 < (walk w).trace ∧ (walk w).trace ^ 2 < coeff (walk w)}

private lemma region_open : IsOpen region := by
  have hp (i : Fin 3) : Continuous (fun w : Sample 3 => proj (w i)) := by
    apply continuous_matrix
    intro j k
    simp only [proj, Matrix.sub_apply, vecMulVec_apply]
    fun_prop
  have hw : Continuous (fun w : Sample 3 => walk w) := by
    simp_rw [walk_three]
    exact (hp 0).mul ((hp 1).mul (hp 2))
  have hc : Continuous (fun w : Sample 3 => coeff (walk w)) :=
    ((hw.matrix_trace.pow 2).sub ((hw.pow 2).matrix_trace)).div_const _
  exact (isOpen_lt continuous_const hw.matrix_trace).inter
    (isOpen_lt (hw.matrix_trace.pow 2) hc)

private instance : IsFiniteMeasure (area 3) := by unfold area; infer_instance
private instance : (area 3).IsOpenPosMeasure := by
  exact Measure.pi.isOpenPosMeasure (α := fun _ : Fin 3 => Sphere 3)
    (fun _ => (volume : Measure (Space 3)).toSphere)

private noncomputable def unitTriple (x y z : ℝ) (h : x^2 + y^2 + z^2 = 1) :
    Sphere 3 :=
  ⟨WithLp.toLp 2 ![x,y,z], by
    rw [Metric.mem_sphere, dist_zero_right]
    let v : Space 3 := WithLp.toLp 2 ![x,y,z]
    change ‖v‖ = 1
    have hv : ‖v‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [v, Fin.sum_univ_succ, add_assoc] using h
    nlinarith [norm_nonneg v]⟩

private noncomputable def witness : Sample 3 :=
  ![unitTriple (399/401) (40/401) 0 (by norm_num),
    unitTriple 0 (399/401) (40/401) (by norm_num),
    unitTriple (40/401) 0 (399/401) (by norm_num)]

set_option maxHeartbeats 2000000 in
private lemma region_nonempty : region.Nonempty := by
  refine ⟨witness, ?_⟩
  change 0 < (walk witness).trace ∧ (walk witness).trace ^ 2 < coeff (walk witness)
  rw [walk_three]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [coeff, trace_fin_three, sq, mul_apply, Fin.sum_univ_three,
    h02, h12, h02.symm, h12.symm, Matrix.cons_val_two,
    proj, Matrix.one_apply, vecMulVec_apply, witness, unitTriple]

/- 递推两次得 x(n+3) = (t²-b) x(n+1) - tb x(n)。
由 x(0) > 0 倒推可知，相邻两项不可能同时为零。 -/
private lemma oscillation (x : ℕ → ℝ) (t b : ℝ) (ht : 0 < t) (hb : t^2 < b)
    (hx : 0 < x 0) (hr : ∀ n, x (n+2) = t * x (n+1) - b * x n) (n : ℕ) :
    x n < 0 ∨ x (n+1) < 0 ∨ x (n+3) < 0 := by
  have bp : 0 < b := lt_of_le_of_lt (sq_nonneg t) hb
  have nz (k : ℕ) : x k = 0 → x (k+1) = 0 → False := by
    induction k with
    | zero => exact fun h _ => hx.ne' h
    | succ k ih =>
      intro h1 h2
      have h := hr k
      rw [h1, h2, mul_zero, zero_sub] at h
      exact ih ((mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left bp.ne') h1
  by_cases ha : x n < 0
  · exact Or.inl ha
  by_cases hc : x (n+1) < 0
  · exact Or.inr (Or.inl hc)
  right; right
  have he : x (n+3) = (t^2-b) * x (n+1) - t*b * x n := by
    rw [hr (n+1), hr n]
    ring
  rw [he, sub_neg]
  rcases (le_of_not_gt ha).eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hb)
      (lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm (nz n h.symm)))
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.le)
      (le_of_not_gt hc)) (mul_pos (mul_pos ht bp) h)

private lemma cover (n : ℕ) :
    region ⊆ failures 3 (n+1) ∪ failures 3 (n+2) ∪ failures 3 (n+4) := by
  intro w hw
  obtain ⟨ht, hb⟩ := hw
  let x (k : ℕ) := ((walk w) ^ (k+1)).trace
  have hx : 0 < x 0 := by simpa [x] using ht
  have hf (k : ℕ) (h : x k < 0) : w ∈ failures 3 (k+1) := by
    apply lt_of_lt_of_le h
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases oscillation x _ _ ht hb hx (recurrence _ (det_walk w)) n with h|h|h
  · exact Or.inl (Or.inl (hf n h))
  · exact Or.inl (Or.inr (hf (n+1) h))
  · exact Or.inr (hf (n+3) h)

private lemma mass_pos : 0 < (area 3).real region :=
  ENNReal.toReal_pos (region_open.measure_pos (area 3) region_nonempty).ne'
    (measure_ne_top _ _)

private lemma lower_sum (n : ℕ) :
    (area 3).real region / (area 3).real Set.univ ≤
      failureProb 3 (n+1) + failureProb 3 (n+2) + failureProb 3 (n+4) := by
  unfold failureProb
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ measureReal_nonneg
  exact (measureReal_mono (cover n)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))

theorem large_power_fails : ¬ Tendsto (failureProb 3) atTop (𝓝 0) := by
  intro h
  have ht (k : ℕ) : Tendsto (fun n => failureProb 3 (n+k)) atTop (𝓝 0) :=
    h.comp (tendsto_add_atTop_nat k)
  have hp : 0 < (area 3).real Set.univ :=
    lt_of_lt_of_le mass_pos (measureReal_mono (Set.subset_univ _))
  have hle := ge_of_tendsto (((ht 1).add (ht 2)).add (ht 4))
    (Eventually.of_forall lower_sum)
  exact (div_pos mass_pos hp).not_ge (by simpa using hle)

end TracePowers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485413_c2.main) := by
  intro h
  exact TracePowers.large_power_fails (h.2.2 3 (by decide))

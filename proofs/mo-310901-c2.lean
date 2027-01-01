import OMAStatements.S_mo_310901_c2

open MeasureTheory Metric Filter Topology
open OMA.S_mo_310901_c2

namespace OMA.S_mo_310901_c2

variable {n K : ℕ} [NeZero K] {U : Matrix (Fin K) (Fin K) ℝ} {d : Fin K → ℝ}

private lemma rad_nn (U : Matrix (Fin K) (Fin K) ℝ) (d : Fin K → ℝ) :
    0 ≤ radius U d := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (width U d)
  rw [radius, hi, width]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma norm_bound (x : Blocks n K) :
    ‖rotateScale U d x‖ ≤ radius U d * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (rad_nn U d) (norm_nonneg x))).2
  intro i
  calc
    _ ≤ ∑ j, ‖(U i j * d j) • x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |U i j * d j| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ = width U d i * ‖x‖ := by rw [width, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.le_sup' (width U d) (Finset.mem_univ i)) (norm_nonneg x)

private lemma norm_unit {x : Blocks n K} (hx : ‖x‖ ≤ 1) :
    ‖rotateScale U d x‖ ≤ radius U d :=
  (norm_bound x).trans (mul_le_of_le_one_right (rad_nn U d) hx)

private lemma dist_bound {x y : Blocks n K} {ε : ℝ} (h : dist x y ≤ ε) :
    dist (rotateScale U d x) (rotateScale U d y) ≤ radius U d * ε := by
  have e : rotateScale U d x - rotateScale U d y = rotateScale U d (x - y) := by
    ext i : 1
    simp [rotateScale, smul_sub, Finset.sum_sub_distrib]
  rw [dist_eq_norm, e]
  rw [dist_eq_norm] at h
  exact (norm_bound _).trans (mul_le_mul_of_nonneg_left h (rad_nn U d))

omit [NeZero K] in
private lemma exists_mesh {ε : ℝ} (he : 0 < ε) :
    ∃ F : Finset (Blocks n K), mesh ε F := by
  obtain ⟨s, hs, hf, hc⟩ := finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : Blocks n K) 1).totallyBounded ε he
  refine ⟨hf.toFinset, ?_, ?_⟩
  · intro x hx
    simpa using hs (hf.mem_toFinset.mp hx)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hc (by simpa using hx : x ∈ closedBall 0 1))
    exact ⟨y, hf.mem_toFinset.mpr hy, (mem_ball.mp hxy).le⟩

private lemma mesh_upper {m : ℕ} {c : Fin m → Blocks n K}
    (hc : ∀ x : Blocks n K, ‖x‖ ≤ 1 → ∃ j, dist (rotateScale U d x) (c j) ≤ 1)
    {ε : ℝ} {F : Finset (Blocks n K)} (hF : mesh ε F) :
    0 < count U d ε F m := by
  classical
  obtain ⟨z, hz, _⟩ := hF.2 0 (by simp)
  have approx (j : Fin m) : ∃ p : ↥F × ↥F,
      (∃ x : Blocks n K, ‖x‖ ≤ 1 ∧ dist (rotateScale U d x) (c j) ≤ 1) →
      dist (c j) (rotateScale U d p.1.val + p.2.val) ≤ (radius U d + 1) * ε := by
    by_cases h : ∃ x : Blocks n K, ‖x‖ ≤ 1 ∧ dist (rotateScale U d x) (c j) ≤ 1
    · obtain ⟨x, hx, hxj⟩ := h
      obtain ⟨a, ha, hxa⟩ := hF.2 x hx
      obtain ⟨b, hb, hb'⟩ := hF.2 (c j - rotateScale U d x)
        (by rw [← dist_eq_norm, dist_comm]; exact hxj)
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), fun _ => ?_⟩
      have hl := dist_add_add_le (rotateScale U d x) (c j - rotateScale U d x)
        (rotateScale U d a) b
      rw [add_sub_cancel] at hl
      rw [add_mul, one_mul]
      exact hl.trans (add_le_add (dist_bound hxa) hb')
    · exact ⟨(⟨z, hz⟩, ⟨z, hz⟩), fun hx => (h hx).elim⟩
  choose f hf using approx
  apply Finset.card_pos.mpr
  refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro x
  obtain ⟨j, hj⟩ := hc x.val (hF.1 _ x.property)
  exact ⟨j, (dist_triangle _ (c j) _).trans
    (add_le_add hj (hf j ⟨_, hF.1 _ x.property, hj⟩))⟩

/- 若 m 个中心不足以覆盖，紧致性保证在半径 1 附近略微放大球仍然无法覆盖。 -/
private lemma mesh_lower {m : ℕ}
    (h : ¬ ∃ c : Fin m → Blocks n K, ∀ x : Blocks n K, ‖x‖ ≤ 1 →
      ∃ j, dist (rotateScale U d x) (c j) ≤ 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ F : Finset (Blocks n K), mesh ε F →
      ¬ 0 < count U d ε F m := by
  classical
  let C := ↥(closedBall (0 : Blocks n K) (radius U d + 1))
  let S : Set (ℝ × (Fin m → C)) := {p | ∀ x : Blocks n K, ‖x‖ ≤ 1 →
    ∃ j, dist (rotateScale U d x) (p.2 j).val ≤
      radius U d * p.1 + (1 + (radius U d + 1) * p.1)}
  have hs : IsClosed S := by
    unfold S C
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    refine isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iUnion_of_finite fun j => isClosed_le ?_ ?_
    · fun_prop
    · fun_prop
  have h0 : (0 : ℝ) ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨r, c⟩, hr, rfl⟩
    apply h
    refine ⟨fun i => (c i).val, fun x hx => ?_⟩
    simpa using hr x hx
  have ho := (isClosedMap_fst_of_compactSpace _ hs).isOpen_compl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds h0)] with ε he
  intro F hF hm
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hm
  have ht := (Finset.mem_filter.mp hf).2
  have hb (i : Fin m) :
      rotateScale U d (f i).1.val + (f i).2.val ∈ closedBall 0 (radius U d + 1) := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_unit (hF.1 _ (f i).1.property)) (hF.1 _ (f i).2.property))
  apply he
  refine ⟨(ε, fun i => ⟨_, hb i⟩), ?_, rfl⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hF.2 x hx
  obtain ⟨j, hj⟩ := ht ⟨y, hy⟩
  exact ⟨j, (dist_triangle _ (rotateScale U d y) _).trans
    (add_le_add (dist_bound hxy) hj)⟩

section Volume

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma ball_lower {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (c : Fin m → E)
    (hc : closedBall (0 : E) R ⊆ ⋃ i, closedBall (c i) 1) :
    R ^ Module.finrank ℝ E ≤ (m : ℝ) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hp : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  apply le_of_mul_le_mul_right _ hp
  rw [← μ.addHaar_real_closedBall' 0 hR]
  refine (measureReal_mono hc
    (isCompact_iUnion fun i => isCompact_closedBall (c i) 1).measure_lt_top.ne).trans ?_
  refine (measureReal_iUnion_fintype_le (μ := μ) (fun i => closedBall (c i) 1)).trans ?_
  simp [μ.addHaar_real_closedBall_center]

private lemma separated_bound {R : ℝ} (hR : 0 ≤ R) (s : Finset E)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 < dist x y) :
    (s.card : ℝ) ≤ (2 * R + 1) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hp : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  have hdis : (↑s : Set E).PairwiseDisjoint (fun x => closedBall x (1/2)) := by
    intro x hx y hy hxy
    apply closedBall_disjoint_closedBall
    linarith [hd x hx y hy hxy]
  have hs' : (⋃ x ∈ s, closedBall x (1/2)) ⊆ closedBall (0 : E) (R + 1/2) := by
    refine Set.iUnion₂_subset fun x hx => closedBall_subset_closedBall' ?_
    rw [dist_zero_right]
    linarith [hs x hx]
  have h := measureReal_mono (μ := μ) hs' (isCompact_closedBall _ _).measure_lt_top.ne
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_closedBall)
    (fun _ _ => (isCompact_closedBall _ _).measure_lt_top.ne)] at h
  have ha : (0 : ℝ) ≤ 1/2 := by norm_num
  simp only [μ.addHaar_real_closedBall' _ ha, μ.addHaar_real_closedBall' _ (add_nonneg hR ha),
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  apply le_of_mul_le_mul_right _ (show 0 < (1/2 : ℝ) ^ Module.finrank ℝ E by positivity)
  rw [← mul_pow, show (2 * R + 1) * (1/2) = R + 1/2 by ring]
  exact le_of_mul_le_mul_right h hp

private lemma ball_upper (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 ≤ R) :
    ∃ s : Finset E, (s.card : ℝ) ≤ (2 * R + 1) ^ Module.finrank ℝ E ∧
      ∀ x : E, ‖x‖ ≤ R → ∃ y ∈ s, dist x y ≤ 1 := by
  classical
  let P := fun k : ℕ => ∃ s : Finset E, s.card = k ∧ (∀ x ∈ s, ‖x‖ ≤ R) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 < dist x y
  obtain ⟨b, hb⟩ := exists_nat_gt ((2 * R + 1) ^ Module.finrank ℝ E)
  have hp : P 0 := ⟨∅, by simp⟩
  obtain ⟨s, heq, hs, hd⟩ := Nat.findGreatest_spec (Nat.zero_le b) hp
  refine ⟨s, separated_bound hR s hs hd, ?_⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun hx' => by have := h x hx'; rw [dist_self] at this; linarith
  have hcard : s.card < b := by
    exact_mod_cast (separated_bound hR s hs hd).trans_lt hb
  apply Nat.findGreatest_is_greatest (P := P) (n := b)
    (show Nat.findGreatest P b < s.card + 1 by omega) hcard
  refine ⟨insert x s, Finset.card_insert_of_notMem hxs, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact hs y hy
  · intro y hy z hz hyz
    rcases Finset.mem_insert.mp hy with rfl | hys <;>
      rcases Finset.mem_insert.mp hz with rfl | hzs
    · exact (hyz rfl).elim
    · exact h _ hzs
    · rw [dist_comm]; exact h _ hys
    · exact hd y hys z hzs hyz

end Volume

/- 按最大行和所在行的符号选取平行的输入向量，使对应块上的投影包含整个半径 R 的球。 -/
private lemma projection_lower [NeZero n] {m : ℕ} {c : Fin m → Blocks n K}
    (hc : ∀ x : Blocks n K, ‖x‖ ≤ 1 → ∃ j, dist (rotateScale U d x) (c j) ≤ 1) :
    radius U d ^ n ≤ (m : ℝ) := by
  have hr := rad_nn U d
  rcases hr.eq_or_lt with h | h
  · rw [← h, zero_pow (NeZero.ne n)]
    positivity
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (width U d)
  have hrow : radius U d = width U d i := hi
  suffices hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (radius U d) ⊆
      ⋃ j, closedBall (c j i) 1 by
    simpa using ball_lower hr (fun j => c j i) hsub
  intro y hy
  rw [mem_closedBall, dist_zero_right] at hy
  let v := (radius U d)⁻¹ • y
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
    exact (inv_mul_le_iff₀ h).mpr (by simpa using hy)
  let x : Blocks n K := fun j => if U i j * d j < 0 then -v else v
  have hx : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    dsimp [x]
    split <;> simpa using hv
  have he : rotateScale U d x i = y := by
    calc
      _ = ∑ j, |U i j * d j| • v := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [x]
        split
        · rename_i hj
          rw [abs_of_neg hj, neg_smul, smul_neg]
        · rename_i hj
          rw [abs_of_nonneg (le_of_not_gt hj)]
      _ = radius U d • v := by rw [← Finset.sum_smul, hrow, width]
      _ = y := smul_inv_smul₀ h.ne' y
  obtain ⟨j, hj⟩ := hc x hx
  refine Set.mem_iUnion.mpr ⟨j, mem_closedBall.mpr ?_⟩
  rw [← he]
  exact (dist_le_pi_dist _ _ i).trans hj

end OMA.S_mo_310901_c2

theorem OMA.solution : type_of% @OMA.S_mo_310901_c2.main := by
  classical
  intro n K _ _ U _ d _
  let P := fun m : ℕ => ∃ c : Fin m → Blocks n K, ∀ x : Blocks n K, ‖x‖ ≤ 1 →
    ∃ j, dist (rotateScale U d x) (c j) ≤ 1
  obtain ⟨s, hs, hcover⟩ := ball_upper (Blocks n K) (rad_nn U d)
  have hP : P s.card := by
    refine ⟨fun i => (s.equivFin.symm i).val, fun x hx => ?_⟩
    obtain ⟨y, hy, hy'⟩ := hcover _ (norm_unit hx)
    refine ⟨s.equivFin ⟨y, hy⟩, ?_⟩
    simpa using hy'
  have hex : ∃ m, P m := ⟨_, hP⟩
  let N := Nat.find hex
  have hmin : ∀ {m}, P m → N ≤ m := fun {_} hm => Nat.find_min' hex hm
  have hn : P N := Nat.find_spec hex
  obtain ⟨c, hc⟩ := hn
  have hl := projection_lower hc
  refine ⟨N, ⟨⟨c, hc⟩, fun _ hm => hmin hm⟩, ?_, hl, ?_, ?_⟩
  · have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ m ∈ Set.Iio N, ∀ F : Finset (Blocks n K),
        mesh ε F → ¬ 0 < count U d ε F m := by
      refine (eventually_all_finite (Set.finite_Iio N)).2 ?_
      intro m hm
      exact mesh_lower (fun h => (not_le.mpr (show m < N from hm)) (hmin h))
    filter_upwards [hall, self_mem_nhdsWithin] with ε he he'
    refine ⟨exists_mesh he', fun F hF => ⟨mesh_upper hc hF, ?_⟩⟩
    intro m hm
    exact le_of_not_gt fun h => he m h F hF hm
  · have hdim : Module.finrank ℝ (Blocks n K) = K * n := by
      simp [Blocks, Module.finrank_pi_fintype]
    rw [hdim] at hs
    exact (Nat.cast_le.mpr (hmin hP)).trans hs
  · constructor
    · intro hN
      rw [hN, Nat.cast_one] at hl
      exact le_of_not_gt fun h => (one_lt_pow₀ h (NeZero.ne n)).not_ge hl
    · intro hr
      obtain ⟨j, _⟩ := hc 0 (by simp)
      refine le_antisymm (hmin ?_) (Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt))
      exact ⟨fun _ => 0, fun x hx => ⟨0, by rw [dist_zero_right]; exact (norm_unit hx).trans hr⟩⟩

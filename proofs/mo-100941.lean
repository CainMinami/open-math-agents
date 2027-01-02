import OMAStatements.S_mo_100941
section
open OMA.S_mo_100941 Set MeasureTheory Real

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev pt (x y : ℝ) : Plane := !₂[x, y]

lemma pt_eta (z : Plane) : pt (z 0) (z 1) = z := by
  ext i; fin_cases i <;> rfl

lemma iso_h (y : ℝ) : Isometry (pt · y) :=
  .of_dist_eq fun x t => by simp [EuclideanSpace.dist_eq]

lemma iso_v (x : ℝ) : Isometry (pt x) :=
  .of_dist_eq fun y t => by simp [EuclideanSpace.dist_eq]

def frame : Set Plane :=
  (pt · 0) '' Icc 0 102 ∪ pt 0 '' Icc 0 2 ∪ pt 2 '' Icc 0 2 ∪ pt 100 '' Icc 0 2 ∪
    pt 102 '' Icc 0 2 ∪ (pt · 2) '' Icc 0 2 ∪ (pt · 2) '' Icc 100 102

lemma con {f : ℝ → Plane} (hf : Isometry f) {a b : ℝ} (h : a ≤ b) : IsConnected (f '' Icc a b) :=
  (isConnected_Icc h).image _ hf.continuous.continuousOn

lemma len {f : ℝ → Plane} (hf : Isometry f) (a b : ℝ) :
    μH[1] (f '' Icc a b) = ENNReal.ofReal (b - a) := by
  rw [hf.hausdorffMeasure_image (.inl zero_le_one), hausdorffMeasure_real, volume_Icc]

lemma frame_connected : IsConnected frame := by
  refine .union ⟨pt 100 2, ?_, ?_⟩ (.union ⟨pt 0 2, ?_, ?_⟩ (.union ⟨pt 102 0, ?_, ?_⟩
    (.union ⟨pt 100 0, ?_, ?_⟩ (.union ⟨pt 2 0, ?_, ?_⟩ (.union ⟨pt 0 0, ?_, ?_⟩
      (con (iso_h _) ?_) (con (iso_v _) ?_)) (con (iso_v _) ?_)) (con (iso_v _) ?_))
    (con (iso_v _) ?_)) (con (iso_h _) ?_)) (con (iso_h _) ?_) <;> norm_num

lemma frame_length : μH[1] frame ≤ ENNReal.ofReal 114 := by
  unfold frame
  repeat grw [measure_union_le]
  norm_num [len (iso_h _), len (iso_v _)]

lemma outside_line {f : ℝ → Plane} (hf : Isometry f) (hK : ∀ t, f t ∉ frame) (t : ℝ) :
    f t ∉ inside frame := fun hi =>
  NormedSpace.unbounded_univ ℝ ℝ <| (hf.antilipschitz.isBounded_preimage hi.2).subset fun x _ =>
    (isPreconnected_range hf.continuous).subset_connectedComponentIn (mem_range_self t)
      (range_subset_iff.2 hK) (mem_range_self x)

lemma inside_box {x y : ℝ} (hz : pt x y ∈ inside frame) : x ∈ Icc 0 102 ∧ y ∈ Icc 0 2 := by
  constructor <;> by_contra hn
  · exact outside_line (iso_v x) (fun t ht => by simp [frame] at ht hn; grind) y hz
  · exact outside_line (iso_h y) (fun t ht => by simp [frame] at ht hn; grind) x hz

lemma wall_mem (a : ℝ) (ha : a = 1 ∨ a = 101) {x y : ℝ} (hz : max |x - a| |y - 1| = 1) :
    pt x y ∈ frame := by
  simp [frame]
  grind -ring (splits := 30)

lemma dist_pt_le (x y a b : ℝ) : dist (pt x y) (pt a b) ≤ |x - a| + |y - b| :=
  (dist_triangle _ (pt a y) _).trans_eq
    (congr_arg₂ (· + ·) ((iso_h y).dist_eq _ _) ((iso_v a).dist_eq _ _))

lemma center_inside (a : ℝ) (ha : a = 1 ∨ a = 101) : pt a 1 ∈ inside frame := by
  have hn : pt a 1 ∈ frameᶜ := by
    simp [frame]
    grind
  refine ⟨hn, (Metric.isBounded_iff_subset_closedBall (pt a 1)).2 ⟨2, fun z hz => ?_⟩⟩
  have hlt : max |z 0 - a| |z 1 - 1| < 1 := by
    by_contra! hge
    obtain ⟨w, hw, hwa⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn hn) hz (f := fun w : Plane => max |w 0 - a| |w 1 - 1|)
      (by fun_prop) ⟨by simp, hge⟩
    exact connectedComponentIn_subset _ _ hw (pt_eta w ▸ wall_mem a ha hwa)
  rw [max_lt_iff] at hlt
  rw [← pt_eta z]
  exact (dist_pt_le _ _ a 1).trans (by linarith [hlt.1, hlt.2])

lemma outer_ge : 50 ≤ outRadius (inside frame) := by
  refine le_csInf ⟨104, pt 0 0, fun z hz => ?_⟩ fun r ⟨c, hc⟩ => ?_
  · rw [← pt_eta z] at hz ⊢
    have := inside_box hz
    simp at this
    exact (dist_pt_le _ _ 0 0).trans (by grind)
  · have := (dist_triangle_right (pt 1 1) (pt 101 1) c).trans
      (add_le_add (hc (center_inside 1 (.inl rfl))) (hc (center_inside 101 (.inr rfl))))
    norm_num [(iso_h 1).dist_eq, Real.dist_eq] at this
    linarith

lemma inner_le : inRadius (inside frame) ≤ 3 := by
  refine csSup_le ⟨0, pt 0 0, by simp⟩ fun r ⟨c, hc⟩ => ?_
  by_contra! hr
  rw [← pt_eta c] at hc
  have h1 := inside_box (hc (Metric.mem_ball_self (by linarith)))
  have h2 := inside_box (x := c 0) (y := c 1 + 3) (hc (by simpa [(iso_v _).dist_eq]))
  linarith [h1.2.1, h2.2.2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100941.main) := by
  intro h
  have hi := h frame frame_connected (frame_length.trans_lt ENNReal.ofReal_lt_top)
    ⟨_, center_inside 1 (.inl rfl)⟩
  have : 0 ≤ π * (volume (inside frame)).toReal := by positivity
  nlinarith [pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal (by norm_num)
    frame_length) 2, mul_le_mul pi_gt_three.le
    (show 47 ≤ outRadius (inside frame) - inRadius (inside frame) by linarith [outer_ge, inner_le])
    (by norm_num) pi_pos.le]
end

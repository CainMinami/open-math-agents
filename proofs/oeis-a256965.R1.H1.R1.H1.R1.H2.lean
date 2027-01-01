import OMAReductions.R_oeis_a256965_R1_H1_R1_H1_R1

/-!
# Dense null directions in the planar Besicovitch projection theorem

A planar set of finite length which meets every Lipschitz arc in length zero has null
projections in a dense set of directions. The proof gives almost every direction near a
given one. It follows the classical argument of Besicovitch and Federer (Mattila, Geometry of
Sets and Measures in Euclidean Spaces, chapter 18; Falconer, The Geometry of Fractal Sets,
chapter 6), in four steps.

1. For a fixed direction, almost every value of the projection has a fibre without
   accumulation points (`fibre`) and finite upper density of the projected measure.
2. For a fixed base point, a Lebesgue density argument in the slope variable shows that at
   almost every such direction the mass of narrow cones is negligible (`good_thin`).
3. For a fixed direction, points with negligible narrow cones form a null set, since the part
   without cone neighbours lies on a Lipschitz arc (`cone_bound`, `thin_null`).
4. Fubini exchanges the base point and the direction, first for compact sets.
-/

namespace OMA.Proj
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal

abbrev P := EuclideanSpace ℝ (Fin 2)

/-- Vitali covering estimate for a measure pulled along a map to the line. -/
lemma cover {Ω ι : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (f : Ω → ℝ) (A : Set ι)
    (x d : ι → ℝ) (O : Set ℝ) (κ : ℝ≥0∞) (R : ℝ)
    (h0 : ∀ i ∈ A, 0 < d i) (hR : ∀ i ∈ A, d i ≤ R)
    (hO : ∀ i ∈ A, closedBall (x i) (d i) ⊆ O)
    (hν : ∀ i ∈ A, ν (f ⁻¹' closedBall (x i) (5 * d i)) ≤ κ * ENNReal.ofReal (d i)) :
    ν {w | ∃ i ∈ A, f w ∈ closedBall (x i) (d i)} ≤ κ * volume O := by
  obtain ⟨u, hu, hd, hc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall A x d R hR 5 (by norm_num)
  have cu : u.Countable := hd.countable_of_nonempty_interior (by
    intro i hi
    rw [Real.closedBall_eq_Icc, interior_Icc]
    have := h0 i (hu hi)
    exact nonempty_Ioo.mpr (by linarith))
  calc ν {w | ∃ i ∈ A, f w ∈ closedBall (x i) (d i)}
      ≤ ν (⋃ i ∈ u, f ⁻¹' closedBall (x i) (5 * d i)) := by
        apply measure_mono
        rintro w ⟨i, hi, hw⟩
        obtain ⟨j, hj, hij⟩ := hc i hi
        exact mem_iUnion₂.mpr ⟨j, hj, hij hw⟩
    _ ≤ ∑' i : u, ν (f ⁻¹' closedBall (x i) (5 * d i)) := measure_biUnion_le ν cu _
    _ ≤ ∑' i : u, κ * volume (closedBall (x i) (d i)) := by
        apply ENNReal.tsum_le_tsum
        intro i
        refine (hν i (hu i.2)).trans (mul_le_mul_right ?_ _)
        rw [Real.volume_closedBall]
        exact ENNReal.ofReal_le_ofReal (by linarith [h0 i (hu i.2)])
    _ = κ * volume (⋃ i ∈ u, closedBall (x i) (d i)) := by
        rw [ENNReal.tsum_mul_left, measure_biUnion cu hd (fun i _ => measurableSet_closedBall)]
    _ ≤ κ * volume O := by
        gcongr
        exact iUnion₂_subset fun i hi => hO i (hu hi)

/-- An orthonormal frame, in the form used below. -/
structure Frame (v v' : P) : Prop where
  nv : ‖v‖ = 1
  nv' : ‖v'‖ = 1
  dec : ∀ z : P, z = inner ℝ v z • v + inner ℝ v' z • v'

/-- Second coordinate. -/
noncomputable def co (v' : P) (z : P) : ℝ := inner ℝ v' z

/-- Projection in a direction with slope `t`. -/
noncomputable def pr (v v' : P) (t : ℝ) (z : P) : ℝ := inner ℝ v z + t * inner ℝ v' z

/-- A truncated open cone around the fibre of `pr t` through `z`. -/
def cone (v v' z : P) (t s r : ℝ) : Set P :=
  {w | |pr v v' t w - pr v v' t z| < s * |co v' w - co v' z| ∧ |co v' w - co v' z| < r}

variable {v v' : P}

lemma pr_cont : Continuous fun x : ℝ × P => pr v v' x.1 x.2 := by
  unfold pr; fun_prop

lemma co_cont : Continuous (co v') := by unfold co; fun_prop

lemma pr_lip (hF : Frame v v') {t : ℝ} (ht : |t| ≤ 1) : LipschitzWith 2 (pr v v' t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h1 := abs_real_inner_le_norm v (x - y)
  have h2 := abs_real_inner_le_norm v' (x - y)
  rw [hF.nv, one_mul] at h1
  rw [hF.nv', one_mul] at h2
  have e : pr v v' t x - pr v v' t y = inner ℝ v (x - y) + t * inner ℝ v' (x - y) := by
    simp only [pr, inner_sub_right]; ring
  rw [Real.dist_eq, e, dist_eq_norm]
  have h3 : |t * inner ℝ v' (x - y)| ≤ ‖x - y‖ := by
    rw [abs_mul]
    calc |t| * |inner ℝ v' (x - y)| ≤ 1 * ‖x - y‖ :=
          mul_le_mul ht h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h4 := abs_add_le (inner ℝ v (x - y)) (t * inner ℝ v' (x - y))
  change _ ≤ (2 : ℝ) * _
  linarith

lemma pr_vol (hF : Frame v v') {t : ℝ} (ht : |t| ≤ 1) (S : Set P) :
    volume (pr v v' t '' S) ≤ 2 * μH[1] S := by
  have h := (pr_lip hF ht).hausdorffMeasure_image_le (d := 1) zero_le_one S
  rw [hausdorffMeasure_real] at h
  simpa using h

/-- A set with the reverse Lipschitz bound lies on a Lipschitz arc. -/
lemma graph (S : Set P) (hF : Frame v v') (t s c r : ℝ) (hs : 0 < s) (hr : 0 < r)
    (hc : ∀ z ∈ S, pr v v' t z ∈ Icc c (c + r))
    (h : ∀ z ∈ S, ∀ w ∈ S, s * |co v' w - co v' z| ≤ |pr v v' t w - pr v v' t z|) :
    ∃ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f ∧ S ⊆ f '' Icc 0 1 := by
  classical
  let β : ℝ → ℝ := fun x => if hx : ∃ z ∈ S, pr v v' t z = x then co v' hx.choose else 0
  have hβ : ∀ z ∈ S, β (pr v v' t z) = co v' z := by
    intro z hz
    have hx : ∃ y ∈ S, pr v v' t y = pr v v' t z := ⟨z, hz, rfl⟩
    have e : β (pr v v' t z) = co v' hx.choose := dif_pos hx
    have h1 := h z hz _ hx.choose_spec.1
    rw [hx.choose_spec.2, sub_self, abs_zero] at h1
    have h2 : |co v' hx.choose - co v' z| ≤ 0 := by
      by_contra! h3
      have := mul_pos hs h3
      linarith
    rw [e]
    linarith [abs_nonpos_iff.mp h2]
  have lip : LipschitzOnWith (Real.toNNReal s⁻¹) β (pr v v' t '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hβ z hz, hβ w hw, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hs.le)]
    rw [inv_mul_eq_div, le_div_iff₀ hs, mul_comm]
    exact h w hw z hz
  obtain ⟨g, hg, hgβ⟩ := lip.extend_real
  have l1 : LipschitzWith (Real.toNNReal r) (fun u : ℝ => c + r * u) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hr.le]
    rw [show c + r * x - (c + r * y) = r * (x - y) by ring, abs_mul, abs_of_pos hr]
  have l2 := hg.comp l1
  have l3 : ∀ x : P, LipschitzWith ‖x‖₊ (fun u : ℝ => u • x) := by
    intro x
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm, dist_eq_norm]
    rfl
  have l4 := (l3 v).comp l1
  have l5 := (l3 (v' - t • v)).comp l2
  refine ⟨_, _, l4.add l5, ?_⟩
  intro z hz
  have hz' := hc z hz
  refine ⟨(pr v v' t z - c) / r, ⟨div_nonneg (by linarith [hz'.1]) hr.le,
    (div_le_one hr).mpr (by linarith [hz'.2])⟩, ?_⟩
  have e : c + r * ((pr v v' t z - c) / r) = pr v v' t z := by field_simp; ring
  simp only [Function.comp, e]
  rw [← hgβ (mem_image_of_mem _ hz), hβ z hz]
  conv_rhs => rw [hF.dec z]
  simp only [pr, co, smul_sub, smul_smul, add_smul]
  rw [mul_comm t]
  abel

/-- If all narrow cones at points of `A` carry little mass, and `μ` ignores Lipschitz arcs,
then `A` carries little mass. -/
lemma cone_bound (hF : Frame v v') (μ : Measure P)
    (hμ : ∀ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f → μ (f '' Icc 0 1) = 0)
    (A : Set P) (t s r ε c : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hr : 0 < r) (hε : 0 ≤ ε)
    (hA : ∀ z ∈ A, ∀ ρ, 0 < ρ → ρ < r → μ (cone v v' z t s ρ) ≤ ENNReal.ofReal (ε * s * ρ))
    (hb : ∀ z ∈ A, ∀ w ∈ A, |co v' w - co v' z| ≤ r / 4)
    (hc : ∀ z ∈ A, pr v v' t z ∈ Icc c (c + r)) :
    μ A ≤ ENNReal.ofReal (2100 * ε * r) := by
  classical
  let q := pr v v' t
  let b := co v'
  let T : P → Set P := fun z => {w | w ∈ A ∧ |q w - q z| < s / 16 * |b w - b z|}
  let A' := {z | z ∈ A ∧ (T z).Nonempty}
  have null : μ (A \ A') = 0 := by
    obtain ⟨f, M, hf, hsub⟩ := graph (A \ A') hF t (s / 16) c r (by positivity) hr
      (fun z hz => hc z hz.1) (by
        intro z hz w hw
        by_contra! hlt
        exact hz.2 ⟨hz.1, w, hw.1, hlt⟩)
    exact measure_mono_null hsub (hμ f M hf)
  have pick : ∀ z ∈ A', ∃ y ∈ T z, ∀ w ∈ T z, |b w - b z| ≤ 2 * |b y - b z| := by
    intro z hz
    let H := (fun w => |b w - b z|) '' T z
    have hH : H.Nonempty := hz.2.image _
    have hB : BddAbove H := ⟨r / 4, by rintro _ ⟨w, hw, rfl⟩; exact hb z hz.1 w hw.1⟩
    obtain ⟨w, hw⟩ := hz.2
    have pos : 0 < |b w - b z| := by
      by_contra! h
      have h0 := abs_nonneg (q w - q z)
      have h1 := hw.2
      have : s / 16 * |b w - b z| ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
    have sp : 0 < sSup H := pos.trans_le (le_csSup hB ⟨w, hw, rfl⟩)
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hH (show sSup H / 2 < sSup H by linarith)
    refine ⟨y, hy, fun w hw => ?_⟩
    have := le_csSup hB ⟨w, hw, rfl⟩
    dsimp only at this hlt ⊢
    linarith
  choose! y hy hmax using pick
  let g : P → ℝ := fun z => |b (y z) - b z|
  have gpos : ∀ z ∈ A', 0 < g z := by
    intro z hz
    by_contra! h
    have h0 := abs_nonneg (q (y z) - q z)
    have h1 := (hy z hz).2
    have : s / 16 * |b (y z) - b z| ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have gle : ∀ z ∈ A', g z ≤ r / 4 := fun z hz => hb z hz.1 _ (hy z hz).1
  have qm : Continuous q := by change Continuous (pr v v' t); unfold pr; fun_prop
  have dle : ∀ z ∈ A', s * g z / 100 ≤ r := by
    intro z hz
    have := gle z hz
    have := gpos z hz
    nlinarith
  have key := cover (μ.restrict A) q A' q (fun z => s * g z / 100) (Icc (c - r) (c + 2 * r))
    (ENNReal.ofReal (700 * ε)) r (fun z hz => by have := gpos z hz; positivity) dle
    (by
      intro z hz x hx
      rw [Real.closedBall_eq_Icc] at hx
      have h1 := hc z hz.1
      have h2 := dle z hz
      exact ⟨by linarith [hx.1, h1.1], by linarith [hx.2, h1.2]⟩)
    (by
      intro z hz
      have gp := gpos z hz
      have gl := gle z hz
      rw [Measure.restrict_apply (qm.measurable measurableSet_closedBall)]
      have sub : q ⁻¹' closedBall (q z) (5 * (s * g z / 100)) ∩ A ⊆
          cone v v' z t s (7 / 2 * g z) ∪ cone v v' (y z) t s (7 / 2 * g z) := by
        rintro w ⟨hw, hwA⟩
        have hw1 : |q w - q z| ≤ s * g z / 20 := by
          have : |q w - q z| ≤ 5 * (s * g z / 100) := by
            simpa [Real.dist_eq] using hw
          linarith
        have sg : 0 < s * g z := mul_pos hs gp
        have far : |b w - b z| ≤ 2 * g z := by
          by_contra! hlt
          have : w ∈ T z := by
            refine ⟨hwA, ?_⟩
            have : s / 16 * (2 * g z) < s / 16 * |b w - b z| :=
              mul_lt_mul_of_pos_left hlt (by positivity)
            linarith
          exact absurd (hmax z hz w this) (not_le.mpr hlt)
        have hy2 : |q (y z) - q z| < s / 16 * g z := (hy z hz).2
        have tri : g z ≤ |b w - b z| + |b w - b (y z)| := by
          have := abs_sub_le (b (y z)) (b w) (b z)
          rw [abs_sub_comm (b (y z)) (b w)] at this
          change |b (y z) - b z| ≤ _
          linarith
        have tri2 : |b w - b (y z)| ≤ |b w - b z| + g z := by
          have := abs_sub_le (b w) (b z) (b (y z))
          rw [abs_sub_comm (b z) (b (y z))] at this
          exact this
        have tri3 : |q w - q (y z)| ≤ |q w - q z| + |q (y z) - q z| := by
          have := abs_sub_le (q w) (q z) (q (y z))
          rwa [abs_sub_comm (q z) (q (y z))] at this
        rcases le_total (g z / 2) |b w - b z| with h | h
        · left
          refine ⟨?_, ?_⟩
          · change |q w - q z| < s * |b w - b z|
            have := mul_le_mul_of_nonneg_left h hs.le
            linarith
          · change |b w - b z| < _
            linarith
        · right
          have h' : g z / 2 ≤ |b w - b (y z)| := by linarith
          refine ⟨?_, ?_⟩
          · change |q w - q (y z)| < s * |b w - b (y z)|
            have := mul_le_mul_of_nonneg_left h' hs.le
            linarith
          · change |b w - b (y z)| < _
            linarith
      have b1 := hA z hz.1 (7 / 2 * g z) (by linarith) (by linarith)
      have b2 := hA (y z) (hy z hz).1 (7 / 2 * g z) (by linarith) (by linarith)
      refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add b1 b2).trans ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith))
  have low : μ A' ≤ (μ.restrict A) {w | ∃ i ∈ A', q w ∈ closedBall (q i) (s * g i / 100)} := by
    refine le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)
    intro z hz
    exact ⟨⟨z, hz, mem_closedBall_self (by have := gpos z hz; positivity)⟩, hz.1⟩
  calc μ A ≤ μ (A' ∪ (A \ A')) := measure_mono (fun z hz => by
        by_cases h : z ∈ A'
        · exact .inl h
        · exact .inr ⟨hz, h⟩)
    _ ≤ μ A' + μ (A \ A') := measure_union_le _ _
    _ = μ A' := by rw [null, add_zero]
    _ ≤ _ := low.trans key
    _ = _ := by
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

/-- For every direction the values with an accumulating fibre form a null set. -/
lemma fibre (hF : Frame v v') {t : ℝ} (ht : |t| ≤ 1) (K : Set P) (hK : MeasurableSet K)
    (hfin : μH[1] K ≠ ∞) :
    volume (pr v v' t '' {z | z ∈ K ∧ ∀ δ : ℝ, 0 < δ → ∃ w ∈ K, co v' w ≠ co v' z ∧
      |co v' w - co v' z| < δ ∧ pr v v' t w = pr v v' t z}) = 0 := by
  classical
  let strip : ℕ → ℤ → Set P := fun n k => K ∩ {z | ⌊((n : ℝ) + 1) * co v' z⌋ = k}
  have ms : ∀ n k, MeasurableSet (strip n k) := by
    intro n k
    refine hK.inter ?_
    have : Measurable fun z : P => ⌊((n : ℝ) + 1) * co v' z⌋ :=
      Int.measurable_floor.comp ((co_cont.measurable).const_mul _)
    exact this (measurableSet_singleton k)
  let H : ℕ → ℤ → Set ℝ := fun n k => toMeasurable volume (pr v v' t '' strip n k)
  let G : ℕ → ℝ → ℝ≥0∞ := fun n x => ∑' k, (H n k).indicator 1 x
  have mG : ∀ n, Measurable (G n) := fun n =>
    Measurable.tsum fun k => measurable_one.indicator (measurableSet_toMeasurable _ _)
  have iG : ∀ n, ∫⁻ x, G n x ≤ 2 * μH[1] K := by
    intro n
    rw [lintegral_tsum fun k => (measurable_one.indicator
      (measurableSet_toMeasurable _ _)).aemeasurable]
    calc ∑' k, ∫⁻ x, (H n k).indicator 1 x = ∑' k, volume (pr v v' t '' strip n k) := by
          congr 1; ext k
          rw [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
      _ ≤ ∑' k, 2 * μH[1] (strip n k) := ENNReal.tsum_le_tsum fun k => pr_vol hF ht _
      _ = 2 * μH[1] (⋃ k, strip n k) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion _ (ms n)]
          intro i j hij
          refine Set.disjoint_left.mpr fun z hz hz' => hij ?_
          exact hz.2.symm.trans hz'.2
      _ ≤ 2 * μH[1] K := by
          gcongr
          exact iUnion_subset fun k => inter_subset_left
  have fin : ∫⁻ x, liminf (fun n => G n x) atTop ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := 2) (by simp) hfin)
      ((lintegral_liminf_le mG).trans ?_)
    exact (liminf_le_liminf (Eventually.of_forall iG)).trans (by simp)
  have ae := ae_lt_top (Measurable.liminf mG) fin
  refine measure_mono_null ?_ (ae_iff.mp ae)
  rintro _ ⟨z, ⟨hz, acc⟩, rfl⟩
  simp only [mem_ofPred_eq, not_lt, top_le_iff]
  let B := co v' '' {w | w ∈ K ∧ pr v v' t w = pr v v' t z}
  have inf : B.Infinite := by
    intro hB
    have h1 : (B \ {co v' z}).Finite := hB.sdiff
    have h2 : IsOpen ((B \ {co v' z})ᶜ) := h1.isClosed.isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp h2 (co v' z) (fun h => h.2 rfl)
    obtain ⟨w, hw, hne, hlt, he⟩ := acc δ hδ
    exact hball (show co v' w ∈ ball (co v' z) δ from by rwa [mem_ball, Real.dist_eq])
      ⟨⟨w, ⟨hw, he⟩, rfl⟩, hne⟩
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro N
  obtain ⟨m, hm⟩ := exists_nat_ge N
  obtain ⟨T, hT, card⟩ := inf.exists_subset_card_eq m
  apply le_liminf_of_le (by isBoundedDefault)
  have sep : ∀ᶠ n : ℕ in atTop, ∀ x ∈ T, ∀ x' ∈ T, x ≠ x' → 1 < ((n : ℝ) + 1) * |x - x'| := by
    rw [Finset.eventually_all]
    intro x _
    rw [Finset.eventually_all]
    intro x' _
    by_cases e : x = x'
    · simp [e]
    have p : 0 < |x - x'| := abs_pos.mpr (sub_ne_zero.mpr e)
    have : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * |x - x'|) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const p
    filter_upwards [this.eventually_gt_atTop 1] with n hn _ using hn
  filter_upwards [sep] with n hn
  let φ : ℝ → ℤ := fun x => ⌊((n : ℝ) + 1) * x⌋
  have inj : Set.InjOn φ T := by
    intro x hx x' hx' e
    by_contra hne
    have h1 := hn x hx x' hx' hne
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor e
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at h2
    linarith
  calc (N : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hm
    _ = ∑ k ∈ T.image φ, (1 : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_image_of_injOn inj, card]; simp
    _ ≤ ∑ k ∈ T.image φ, (H n k).indicator 1 (pr v v' t z) := by
        apply Finset.sum_le_sum
        intro k hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨w, ⟨hw, he⟩, rfl⟩ := hT hx
        rw [indicator_of_mem]
        · rfl
        · exact subset_toMeasurable _ _ ⟨w, ⟨hw, rfl⟩, he⟩
    _ ≤ G n (pr v v' t z) := ENNReal.sum_le_tsum _


/-- `z` is isolated in its fibre at scale `1 / (n + 1)`, with cone mass at most linear. -/
def Good (v v' : P) (K : Set P) (μ : Measure P) (n : ℕ) (z : P) (t : ℝ) : Prop :=
  (∀ w ∈ K, co v' w ≠ co v' z → |co v' w - co v' z| < 1 / ((n : ℝ) + 1) →
    pr v v' t w ≠ pr v v' t z) ∧
  ∀ s r : ℝ, 0 < s → s < 1 / ((n : ℝ) + 1) → 0 < r → r < 1 / ((n : ℝ) + 1) →
    μ (cone v v' z t s r) ≤ ENNReal.ofReal (n * s * r)

/-- Narrow cones at `z` have relative mass tending to zero, uniformly in the length. -/
def Thin (v v' : P) (μ : Measure P) (n : ℕ) (z : P) (t : ℝ) : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, ∀ s r : ℝ, 0 < s → s < 1 / ((j : ℝ) + 1) → 0 < r → r < 1 / ((n : ℝ) + 1) →
    μ (cone v v' z t s r) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1) * s * r)

lemma cone_closed (μ : Measure P) [IsFiniteMeasure μ] (s r : ℝ) (c : ℝ≥0∞) :
    IsClosed {x : P × ℝ | μ (cone v v' x.1 x.2 s r) ≤ c} := by
  have o : IsOpen {y : (P × ℝ) × P | y.2 ∈ cone v v' y.1.1 y.1.2 s r} := by
    have o1 : IsOpen {y : (P × ℝ) × P | |pr v v' y.1.2 y.2 - pr v v' y.1.2 y.1.1| <
        s * |co v' y.2 - co v' y.1.1|} := by
      unfold pr co
      exact isOpen_lt (by fun_prop) (by fun_prop)
    have o2 : IsOpen {y : (P × ℝ) × P | |co v' y.2 - co v' y.1.1| < r} := by
      unfold co
      exact isOpen_lt (by fun_prop) (by fun_prop)
    exact o1.inter o2
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx' : c < μ (cone v v' x.1 x.2 s r) := not_le.mp hx
  have ox : IsOpen (cone v v' x.1 x.2 s r) := o.preimage (Continuous.prodMk_right x)
  obtain ⟨L, hL, cL, hlt⟩ := ox.exists_lt_isCompact hx'
  have ev := cL.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun x w => w ∈ cone v v' x.1 x.2 s r) (fun w hw => o.mem_nhds (hL hw))
  filter_upwards [ev] with x' h
  exact not_le.mpr (hlt.trans_le (measure_mono h))

lemma good_meas (K : Set P) (hK : IsCompact K) (μ : Measure P) [IsFiniteMeasure μ] (n : ℕ) :
    MeasurableSet {x : P × ℝ | Good v v' K μ n x.1 x.2} := by
  have e : {x : P × ℝ | Good v v' K μ n x.1 x.2} =
      (⋂ m : ℕ, {x : P × ℝ | ∀ w ∈ K, ¬ (1 / ((m : ℝ) + 1) ≤ |co v' w - co v' x.1| ∧
        |co v' w - co v' x.1| ≤ 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1) ∧
        pr v v' x.2 w = pr v v' x.2 x.1)}) ∩
      ⋂ (s : ℝ) (r : ℝ) (_ : 0 < s ∧ s < 1 / ((n : ℝ) + 1) ∧ 0 < r ∧ r < 1 / ((n : ℝ) + 1)),
        {x : P × ℝ | μ (cone v v' x.1 x.2 s r) ≤ ENNReal.ofReal (n * s * r)} := by
    ext x
    simp only [Good, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun m w hw h => ?_, fun s r h => h2 s r h.1 h.2.1 h.2.2.1 h.2.2.2⟩
      have p : 0 < 1 / ((m : ℝ) + 1) := by positivity
      refine h1 w hw (fun e => ?_) (by linarith [h.2.1]) h.2.2
      rw [e, sub_self, abs_zero] at h
      linarith [h.1]
    · rintro ⟨h1, h2⟩
      refine ⟨fun w hw hne hlt he => ?_, fun s r a b c d => h2 s r ⟨a, b, c, d⟩⟩
      have p : 0 < |co v' w - co v' x.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min p (sub_pos.mpr hlt))
      have a := (lt_min_iff.mp hm).1
      have b := (lt_min_iff.mp hm).2
      exact h1 m w hw ⟨a.le, by linarith, he⟩
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.iInter fun m => IsOpen.measurableSet ?_)
    (IsClosed.measurableSet ?_)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    refine hK.eventually_forall_of_forall_eventually (x₀ := x)
      (P := fun x w => ¬ (1 / ((m : ℝ) + 1) ≤ |co v' w - co v' x.1| ∧
        |co v' w - co v' x.1| ≤ 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1) ∧
        pr v v' x.2 w = pr v v' x.2 x.1)) (fun w hw => ?_)
    refine IsOpen.mem_nhds ?_ (hx w hw)
    rw [← isClosed_compl_iff]
    simp only [compl_ofPred, not_not]
    have c1 : IsClosed {y : (P × ℝ) × P | 1 / ((m : ℝ) + 1) ≤ |co v' y.2 - co v' y.1.1|} := by
      unfold co
      exact isClosed_le (by fun_prop) (by fun_prop)
    have c2 : IsClosed {y : (P × ℝ) × P | |co v' y.2 - co v' y.1.1| ≤
        1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)} := by
      unfold co
      exact isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {y : (P × ℝ) × P | pr v v' y.1.2 y.2 = pr v v' y.1.2 y.1.1} := by
      unfold pr
      exact isClosed_eq (by fun_prop) (by fun_prop)
    exact c1.inter (c2.inter c3)
  · exact isClosed_iInter fun s => isClosed_iInter fun r => isClosed_iInter fun _ =>
      cone_closed μ s r _

lemma thin_meas (μ : Measure P) [IsFiniteMeasure μ] (n : ℕ) :
    MeasurableSet {x : P × ℝ | Thin v v' μ n x.1 x.2} := by
  have e : {x : P × ℝ | Thin v v' μ n x.1 x.2} =
      ⋂ k : ℕ, ⋃ j : ℕ, ⋂ (s : ℝ) (r : ℝ)
        (_ : 0 < s ∧ s < 1 / ((j : ℝ) + 1) ∧ 0 < r ∧ r < 1 / ((n : ℝ) + 1)),
        {x : P × ℝ | μ (cone v v' x.1 x.2 s r) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1) * s * r)} := by
    ext x
    simp only [Thin, mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro h k
      obtain ⟨j, hj⟩ := h k
      exact ⟨j, fun s r h => hj s r h.1 h.2.1 h.2.2.1 h.2.2.2⟩
    · intro h k
      obtain ⟨j, hj⟩ := h k
      exact ⟨j, fun s r a b c d => hj s r ⟨a, b, c, d⟩⟩
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j => IsClosed.measurableSet
    (isClosed_iInter fun s => isClosed_iInter fun r => isClosed_iInter fun _ =>
      cone_closed μ s r _)

/-- Slope of the line from `z` to `w`. -/
noncomputable def slo (v v' z w : P) : ℝ :=
  -((inner ℝ v w - inner ℝ v z) / (co v' w - co v' z))

lemma slo_eq (z w : P) (h : co v' w ≠ co v' z) (t : ℝ) :
    pr v v' t w - pr v v' t z = (t - slo v v' z w) * (co v' w - co v' z) := by
  have h' : co v' w - co v' z ≠ 0 := sub_ne_zero.mpr h
  have e : slo v v' z w * (co v' w - co v' z) = -(inner ℝ v w - inner ℝ v z) := by
    unfold slo; field_simp
  rw [sub_mul, e]
  simp only [pr, co]; ring

/-- The density argument in the slope variable. -/
lemma good_thin (K : Set P) (hK : IsCompact K) (μ : Measure P) [IsFiniteMeasure μ]
    (hμ : μ Kᶜ = 0) (n : ℕ) (z : P) :
    ∀ᵐ t : ℝ, Good v v' K μ n z t → Thin v v' μ n z t := by
  let C : Set ℝ := {t | Good v v' K μ n z t}
  have mC : MeasurableSet C := (good_meas K hK μ n).preimage measurable_prodMk_left
  filter_upwards [ae_imp_of_ae_restrict
    (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) C)] with t ht hG k
  have ht := ht hG
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let η : ℝ := 1 / (((k : ℝ) + 1) * (12 * n + 1))
  have ηpos : 0 < η := by positivity
  have η1 : η ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith [mul_nonneg hk hn]
  have ηn : 12 * n * η ≤ 1 / ((k : ℝ) + 1) := by
    have : 12 * (n : ℝ) * η = (12 * n / (12 * n + 1)) * (1 / ((k : ℝ) + 1)) := by
      simp only [η]; field_simp
    rw [this]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have lt1 : ENNReal.ofReal (1 - η / 8) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith)
  obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually_const_lt lt1)
  have hρ : 0 < ρ := hρ
  have δpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min (half_pos hρ) δpos)
  refine ⟨j, fun s r hs hsj hr hrn => ?_⟩
  have hs1 : s < ρ / 2 := hsj.trans (lt_min_iff.mp hj).1
  have hs2 : s < 1 / ((n : ℝ) + 1) := hsj.trans (lt_min_iff.mp hj).2
  have dens : ENNReal.ofReal (1 - η / 8) <
      volume (C ∩ closedBall t (2 * s)) / volume (closedBall t (2 * s)) :=
    hsub ⟨by linarith, by linarith⟩
  have small : volume (closedBall t (2 * s) \ C) < ENNReal.ofReal (η * s) := by
    by_contra! hge
    have h1 : ENNReal.ofReal (1 - η / 8) * volume (closedBall t (2 * s)) <
        volume (C ∩ closedBall t (2 * s)) := by
      refine (ENNReal.lt_div_iff_mul_lt (.inl ?_) (.inl ?_)).mp dens
      · rw [Real.volume_closedBall]; simp [hs]
      · rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
    rw [Real.volume_closedBall, ← ENNReal.ofReal_mul (by linarith)] at h1
    have h2 := ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top hge h1
    rw [inter_comm, measure_sdiff_add_inter _ mC, Real.volume_closedBall,
      ← ENNReal.ofReal_add (by positivity) (by nlinarith)] at h2
    exact absurd h2 (not_lt.mpr (ENNReal.ofReal_le_ofReal (by nlinarith [mul_pos ηpos hs])))
  obtain ⟨O, hO, oO, vO⟩ := Set.exists_isOpen_lt_of_lt _ _ small
  have ne : (Oᶜ).Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    simp at vO
  let D : ℝ → ℝ := fun x => infDist x Oᶜ
  let A : Set ℝ := {x | x ∈ O ∧ |x - t| < s}
  have Dpos : ∀ x ∈ A, 0 < D x := fun x hx =>
    (oO.isClosed_compl.notMem_iff_infDist_pos ne).mp (fun h => h hx.1)
  have Dle : ∀ x ∈ A, 2 * D x < η * s := by
    intro x hx
    have h1 : ball x (D x) ⊆ O := ball_infDist_compl_subset
    have h2 := (measure_mono h1).trans_lt vO
    rw [Real.volume_ball] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h2
  have ηs : η * s ≤ s := mul_le_of_le_one_left hs.le η1
  let R : Set P := {w | 0 < |co v' w - co v' z| ∧ |co v' w - co v' z| < r}
  have mR : MeasurableSet R := by
    have c : Continuous fun w => |co v' w - co v' z| := (co_cont.sub continuous_const).abs
    exact ((isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)).measurableSet
  have key := cover (μ.restrict R) (slo v v' z) A id (fun x => D x / 6) O
    (ENNReal.ofReal (12 * n * r)) s (fun x hx => by have := Dpos x hx; positivity)
    (fun x hx => by linarith [Dle x hx, Dpos x hx])
    (fun x hx => (closedBall_subset_ball (show D x / 6 < D x by linarith [Dpos x hx])).trans
      ball_infDist_compl_subset)
    (by
      intro x hx
      obtain ⟨o, ho, hxo⟩ := oO.isClosed_compl.exists_infDist_eq_dist ne x
      have hxo : D x = |x - o| := hxo
      have dp := Dpos x hx
      have dl := Dle x hx
      have oC : o ∈ C := by
        by_contra h
        refine ho (hO ⟨?_, h⟩)
        rw [mem_closedBall, Real.dist_eq]
        have := abs_sub_le o x t
        rw [abs_sub_comm o x] at this
        linarith [hx.2]
      rw [Measure.restrict_apply' mR]
      have sub : slo v v' z ⁻¹' closedBall (id x) (5 * (D x / 6)) ∩ R ⊆
          cone v v' z o (2 * D x) r := by
        rintro w ⟨hw, hw1, hw2⟩
        refine ⟨?_, hw2⟩
        rw [slo_eq z w (fun e => by simp [e] at hw1), abs_mul]
        refine mul_lt_mul_of_pos_right ?_ hw1
        have hw : |slo v v' z w - x| ≤ 5 * (D x / 6) := by
          simpa only [mem_preimage, mem_closedBall, Real.dist_eq, id] using hw
        have := abs_sub_le o x (slo v v' z w)
        rw [abs_sub_comm o x, abs_sub_comm x (slo v v' z w)] at this
        linarith
      refine (measure_mono sub).trans ((oC.2 (2 * D x) r (by linarith) (by linarith) hr hrn).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl))
  have low : μ (cone v v' z t s r) ≤
      (μ.restrict R) {w | ∃ i ∈ A, slo v v' z w ∈ closedBall (id i) (D i / 6)} := by
    rw [Measure.restrict_apply' mR]
    calc μ (cone v v' z t s r) ≤ μ ((cone v v' z t s r ∩ K) ∪ Kᶜ) :=
          measure_mono fun w hw => by
            by_cases h : w ∈ K
            · exact .inl ⟨hw, h⟩
            · exact .inr h
      _ ≤ μ (cone v v' z t s r ∩ K) + μ Kᶜ := measure_union_le _ _
      _ = μ (cone v v' z t s r ∩ K) := by rw [hμ, add_zero]
      _ ≤ _ := by
        apply measure_mono
        rintro w ⟨⟨h1, h2⟩, hw⟩
        have p : 0 < |co v' w - co v' z| := by
          by_contra! h
          have := abs_nonneg (pr v v' t w - pr v v' t z)
          have := mul_nonpos_of_nonneg_of_nonpos hs.le h
          linarith
        have hne : co v' w ≠ co v' z := fun e => by simp [e] at p
        have h3 : |slo v v' z w - t| < s := by
          rw [slo_eq z w hne, abs_mul] at h1
          rw [abs_sub_comm]
          exact lt_of_mul_lt_mul_right h1 (abs_nonneg _)
        have h4 : slo v v' z w ∉ C := fun hC => hC.1 w hw hne (h2.trans hrn) (by
          have := slo_eq (v := v) z w hne (slo v v' z w)
          rw [sub_self, zero_mul] at this
          linarith)
        have h5 : slo v v' z w ∈ A := by
          refine ⟨hO ⟨?_, h4⟩, h3⟩
          rw [mem_closedBall, Real.dist_eq]; linarith
        exact ⟨⟨_, h5, mem_closedBall_self (by have := Dpos _ h5; positivity)⟩, p, h2⟩
  calc μ (cone v v' z t s r) ≤ ENNReal.ofReal (12 * n * r) * volume O := low.trans key
    _ ≤ ENNReal.ofReal (12 * n * r) * ENNReal.ofReal (η * s) := by gcongr
    _ = ENNReal.ofReal (12 * n * η * (s * r)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc (1 / ((k : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_right ηn (by positivity)

/-- For each direction the thin points form a null set. -/
lemma thin_null (hF : Frame v v') (μ : Measure P)
    (hμ : ∀ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f → μ (f '' Icc 0 1) = 0) (n : ℕ) (t : ℝ) :
    μ {z | Thin v v' μ n z t} = 0 := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by positivity
  let Q : ℤ × ℤ → Set P := fun i => {z | co v' z ∈ Icc (i.1 * (r / 4)) (i.1 * (r / 4) + r / 4) ∧
    pr v v' t z ∈ Icc (i.2 * r) (i.2 * r + r)}
  have box : ∀ i, μ ({z | Thin v v' μ n z t} ∩ Q i) = 0 := by
    intro i
    have bd : ∀ k : ℕ, μ ({z | Thin v v' μ n z t} ∩ Q i) ≤
        ENNReal.ofReal (2100 * (1 / ((k : ℝ) + 1)) * r) := by
      intro k
      let A : ℕ → Set P := fun j => {z | z ∈ Q i ∧ ∀ s r' : ℝ, 0 < s → s < 1 / ((j : ℝ) + 1) →
        0 < r' → r' < r → μ (cone v v' z t s r') ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1) * s * r')}
      have mono : Monotone A := by
        intro j j' hj z hz
        refine ⟨hz.1, fun s r' h1 h2 => hz.2 s r' h1 (h2.trans_le ?_)⟩
        exact Nat.one_div_le_one_div hj
      have sub : {z | Thin v v' μ n z t} ∩ Q i ⊆ ⋃ j, A j := by
        rintro z ⟨hz, hzQ⟩
        obtain ⟨j, hj⟩ := hz k
        exact mem_iUnion.mpr ⟨j, hzQ, hj⟩
      refine (measure_mono sub).trans ?_
      rw [mono.measure_iUnion]
      refine iSup_le fun j => ?_
      have p : (0 : ℝ) < 1 / (((j + 1 : ℕ) : ℝ) + 1) := by positivity
      refine cone_bound hF μ hμ (A j) t (1 / (((j + 1 : ℕ) : ℝ) + 1)) r (1 / ((k : ℝ) + 1))
        (i.2 * r) p ?_ hr (by positivity) ?_ ?_ (fun z hz => hz.1.2)
      · exact (div_le_one (by positivity)).mpr (by push_cast; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])
      · intro z hz ρ h1 h2
        exact hz.2 _ ρ p (Nat.one_div_lt_one_div (Nat.lt_succ_self j)) h1 h2
      · intro z hz w hw
        have a := hz.1.1
        have b := hw.1.1
        exact abs_le.mpr ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩
    have lim : Tendsto (fun k : ℕ => ENNReal.ofReal (2100 * (1 / ((k : ℝ) + 1)) * r)) atTop
        (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2100 |>.mul_const r
      rw [mul_zero, zero_mul] at h
      simpa using ENNReal.tendsto_ofReal h
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' lim bd)
  have grid : ∀ (h : ℝ), 0 < h → ∀ x : ℝ, x ∈ Icc (⌊x / h⌋ * h) (⌊x / h⌋ * h + h) := by
    intro h hh x
    have h1 := (le_div_iff₀ hh).mp (Int.floor_le (x / h))
    have h2 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h))
    exact ⟨h1, by linarith⟩
  refine measure_mono_null (fun z hz => ?_) (measure_iUnion_null box)
  exact mem_iUnion.mpr ⟨(⌊co v' z / (r / 4)⌋, ⌊pr v v' t z / r⌋), hz,
    grid _ (by positivity) _, grid _ hr _⟩

/-- Compact case. -/
lemma compact_case (hF : Frame v v') (K : Set P) (hK : IsCompact K) (hfin : μH[1] K ≠ ∞)
    (hμ : ∀ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f → μH[1] (K ∩ f '' Icc 0 1) = 0) :
    ∀ᵐ t : ℝ, |t| ≤ 1 → volume (pr v v' t '' K) = 0 := by
  let μ : Measure P := μH[1].restrict K
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have μK : μ Kᶜ = 0 := by
    rw [Measure.restrict_apply hK.measurableSet.compl]; simp
  have arcs : ∀ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f → μ (f '' Icc 0 1) = 0 := by
    intro f M hf
    rw [Measure.restrict_apply (isCompact_Icc.image hf.continuous).measurableSet, inter_comm]
    exact hμ f M hf
  have fub : ∀ᵐ t : ℝ, ∀ n, ∀ᵐ z ∂μ, Good v v' K μ n z t → Thin v v' μ n z t := by
    rw [ae_all_iff]
    intro n
    refine (Measure.ae_ae_comm (p := fun (z : P) (t : ℝ) =>
      Good v v' K μ n z t → Thin v v' μ n z t) ?_).mp
      (Eventually.of_forall fun z => good_thin K hK μ μK n z)
    have : {x : P × ℝ | Good v v' K μ n x.1 x.2 → Thin v v' μ n x.1 x.2} =
        {x : P × ℝ | Good v v' K μ n x.1 x.2}ᶜ ∪ {x : P × ℝ | Thin v v' μ n x.1 x.2} := by
      ext x; simp [imp_iff_not_or]
    rw [this]
    exact (good_meas K hK μ n).compl.union (thin_meas μ n)
  filter_upwards [fub] with t h ht
  let N : Set P := {z | z ∈ K ∧ ∃ n, Good v v' K μ n z t}
  have nN : μH[1] N = 0 := by
    have h1 : ∀ᵐ z ∂μ, ∀ n, ¬ Good v v' K μ n z t := by
      rw [ae_all_iff]
      intro n
      have h2 : ∀ᵐ z ∂μ, ¬ Thin v v' μ n z t := by
        rw [ae_iff]; simpa using thin_null hF μ arcs n t
      filter_upwards [h n, h2] with z a b c using b (a c)
    have h3 : μ N = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp h1)
      intro z hz hz'
      obtain ⟨n, hn⟩ := hz.2
      exact hz' n hn
    have h4 : μH[1] (N ∩ K) = 0 := by
      rw [← nonpos_iff_eq_zero, ← h3]; exact Measure.le_restrict_apply _ _
    rwa [inter_eq_left.mpr (fun z hz => hz.1)] at h4
  have cq : Continuous (pr v v' t) := by unfold pr; fun_prop
  let ν : Measure ℝ := μ.map (pr v v' t)
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have den : ∀ᵐ y : ℝ, ∃ n : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / ((n : ℝ) + 1) →
      ν (closedBall y ρ) ≤ ENNReal.ofReal (n * ρ) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, ν.rnDeriv_lt_top volume] with y h1 h2
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt h2.ne
    obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.eventually_lt_const hm)
    have hρ : 0 < ρ := hρ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hρ
    refine ⟨max j (2 * m), fun x hx hx' => ?_⟩
    have hx2 : x < ρ := hx'.trans ((Nat.one_div_le_one_div (le_max_left _ _)).trans_lt hj)
    have h3 : ν (closedBall y x) / volume (closedBall y x) < m := hsub ⟨hx, hx2⟩
    rw [Real.volume_closedBall] at h3
    have h4 := (ENNReal.div_lt_iff (.inl (by simp [hx])) (.inl ENNReal.ofReal_ne_top)).mp h3
    refine h4.le.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have : ((2 * m : ℕ) : ℝ) ≤ (max j (2 * m) : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at this ⊢
    nlinarith
  have z1 : volume (pr v v' t '' N) = 0 := by
    have := pr_vol hF ht N
    rw [nN, mul_zero] at this
    exact nonpos_iff_eq_zero.mp this
  have z2 := fibre hF ht K hK.measurableSet hfin
  refine measure_mono_null ?_ (measure_union_null (measure_union_null z1 z2) (ae_iff.mp den))
  rintro _ ⟨z, hz, rfl⟩
  by_contra hno
  simp only [mem_union, not_or] at hno
  obtain ⟨⟨a, b⟩, c⟩ := hno
  have b' : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ K, co v' w ≠ co v' z → |co v' w - co v' z| < δ →
      pr v v' t w ≠ pr v v' t z := by
    by_contra! hb
    exact b ⟨z, ⟨hz, hb⟩, rfl⟩
  have c' : ∃ n : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / ((n : ℝ) + 1) →
      ν (closedBall (pr v v' t z) ρ) ≤ ENNReal.ofReal (n * ρ) := by
    by_contra hc; exact c hc
  obtain ⟨δ, hδ, iso⟩ := b'
  obtain ⟨n, hn⟩ := c'
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine a ⟨z, ⟨hz, max m n, fun w hw hne hlt => iso w hw hne
    (hlt.trans ((Nat.one_div_le_one_div (le_max_left _ _)).trans_lt hm)), ?_⟩, rfl⟩
  intro s r hs hs' hr hr'
  have one : 1 / (((max m n : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    Nat.one_div_le_one_div (le_max_right _ _)
  have le1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have srl : s * r < 1 / ((n : ℝ) + 1) := by nlinarith
  have sub : cone v v' z t s r ⊆ pr v v' t ⁻¹' closedBall (pr v v' t z) (s * r) := by
    rintro w ⟨h1, h2⟩
    rw [mem_preimage, mem_closedBall, Real.dist_eq]
    exact h1.le.trans (mul_le_mul_of_nonneg_left h2.le hs.le)
  refine (measure_mono sub).trans ?_
  rw [← Measure.map_apply cq.measurable measurableSet_closedBall]
  refine (hn (s * r) (mul_pos hs hr) srl).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc]
  have : (n : ℝ) ≤ (max m n : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
  gcongr

lemma measurable_case (hF : Frame v v') (E : Set P) (hE : MeasurableSet E) (hfin : μH[1] E ≠ ∞)
    (hμ : ∀ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f → μH[1] (E ∩ f '' Icc 0 1) = 0) :
    ∀ᵐ t : ℝ, |t| ≤ 1 → volume (pr v v' t '' E) = 0 := by
  let μ : Measure P := μH[1].restrict E
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have ex : ∀ n : ℕ, ∃ K ⊆ E, IsCompact K ∧ μ (E \ K) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
    fun n => hE.exists_isCompact_sdiff_lt (measure_ne_top _ _) (by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity)
  choose K KE cK hK using ex
  have rest : μH[1] (E \ ⋃ n, K n) = 0 := by
    have h : μ (E \ ⋃ n, K n) = 0 := by
      have lim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine nonpos_iff_eq_zero.mp (ge_of_tendsto' lim fun n => ?_)
      exact (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K n))).trans (hK n).le
    have h' := Measure.le_restrict_apply (μ := μH[1]) E (E \ ⋃ n, K n)
    rw [inter_eq_left.mpr sdiff_subset] at h'
    exact nonpos_iff_eq_zero.mp (h'.trans h.le)
  have all : ∀ᵐ t : ℝ, ∀ n, |t| ≤ 1 → volume (pr v v' t '' K n) = 0 := by
    rw [ae_all_iff]
    exact fun n => compact_case hF (K n) (cK n)
      (ne_top_of_le_ne_top hfin (measure_mono (KE n)))
      (fun f M hf => measure_mono_null (inter_subset_inter_left _ (KE n)) (hμ f M hf))
  filter_upwards [all] with t h ht
  have z1 : volume (pr v v' t '' (E \ ⋃ n, K n)) = 0 := by
    have := pr_vol hF ht (E \ ⋃ n, K n)
    rw [rest, mul_zero] at this
    exact nonpos_iff_eq_zero.mp this
  refine measure_mono_null ?_ (measure_union_null z1 (measure_iUnion_null fun n => h n ht))
  rintro _ ⟨z, hz, rfl⟩
  by_cases hz' : z ∈ ⋃ n, K n
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hz'
    exact .inr (mem_iUnion.mpr ⟨n, z, hn, rfl⟩)
  · exact .inl ⟨z, ⟨hz, hz'⟩, rfl⟩

/-- Every unit vector of the plane belongs to a frame. -/
lemma exists_frame (v : P) (hv : ‖v‖ = 1) : ∃ v' : P, Frame v v' := by
  have sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq v
    rw [hv, Fin.sum_univ_two] at this
    simpa using this.symm
  refine ⟨!₂[-v 1, v 0], hv, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
    simp; linarith
  · intro z
    ext i
    fin_cases i
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
      linear_combination (-z 0) * sq
    · simp [PiLp.inner_apply, Fin.sum_univ_two]
      linear_combination (-z 1) * sq

open scoped Pointwise in
/-- Almost every direction near `v` gives a null projection, hence some direction does. -/
theorem projection (E : Set P) (hE : MeasurableSet E) (hfin : μH[1] E ≠ ∞)
    (hμ : ∀ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f → μH[1] (E ∩ f '' Icc 0 1) = 0)
    (v : P) (hv : ‖v‖ = 1) (r : ℝ) (hr : 0 < r) :
    ∃ w : P, ‖w‖ = 1 ∧ dist w v < r ∧ volume ((fun x : P => inner ℝ w x) '' E) = 0 := by
  obtain ⟨v', hF⟩ := exists_frame v hv
  let u : ℝ → P := fun t => v + t • v'
  have u0 : u 0 = v := by simp [u]
  have cu : Continuous u := by fun_prop
  have cw : ContinuousAt (fun t => ‖u t‖⁻¹ • u t) 0 :=
    (cu.norm.continuousAt.inv₀ (by rw [u0, hv]; exact one_ne_zero)).smul cu.continuousAt
  have w0 : ‖u 0‖⁻¹ • u 0 = v := by rw [u0, hv]; simp
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), dist (‖u t‖⁻¹ • u t) v < r ∧ u t ≠ 0 ∧ |t| ≤ 1 := by
    have h1 := Metric.tendsto_nhds.mp cw r hr
    simp only [w0] at h1
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), u t ≠ 0 := cu.continuousAt.eventually_ne (by
      rw [u0]; rintro rfl; simp at hv)
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 :=
      continuous_abs.continuousAt.eventually_lt_const (by simp)
    filter_upwards [h1, h2, h3] with t a b c using ⟨a, b, c.le⟩
  obtain ⟨t, ht, h1, h2, h3⟩ :=
    (Measure.dense_of_ae (measurable_case hF E hE hfin hμ)).inter_nhds_nonempty ev
  refine ⟨‖u t‖⁻¹ • u t, ?_, h1, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h2)]
  have e : (fun x : P => inner ℝ (‖u t‖⁻¹ • u t) x) '' E =
      ‖u t‖⁻¹ • (pr v v' t '' E) := by
    rw [← image_smul, image_image]
    apply image_congr
    intro x _
    simp only [u, pr, real_inner_smul_left, inner_add_left, smul_eq_mul]
  rw [e, Measure.addHaar_smul, ht h3, mul_zero]

end OMA.Proj

theorem OMA.solution : OMA.R_oeis_a256965_R1_H1_R1_H1_R1.H2 := by
  intro E hE hfin hμ v hv r hr
  exact OMA.Proj.projection E hE hfin hμ v hv r hr

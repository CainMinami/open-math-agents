import OMAStatements.S_mo_432910_c2

open OMA.S_mo_432910_c2 Set InnerProductGeometry
open scoped Topology RealInnerProductSpace

namespace ConeExamples

lemma comparison_eq {p x y : ℂ} (hx : x ≠ p) (hy : y ≠ p) :
    comparison p x y = angle (x - p) (y - p) := by
  have h := EuclideanGeometry.law_cos x p y
  change dist x y * dist x y = dist x p * dist x p + dist y p * dist y p -
    2 * dist x p * dist y p * Real.cos (angle (x - p) (y - p)) at h
  have hd : 0 < 2 * dist x p * dist y p :=
    mul_pos (mul_pos (by norm_num) (dist_pos.mpr hx)) (dist_pos.mpr hy)
  unfold comparison
  rw [show (dist x p ^ 2 + dist y p ^ 2 - dist x y ^ 2) /
        (2 * dist x p * dist y p) = Real.cos (angle (x - p) (y - p)) from
        (div_eq_iff hd.ne').2 (by linarith only [h])]
  exact Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)

lemma cbb (X : Set ℂ) : CBBZero X := by
  intro p _ x _ y _ z _ hx hy hz
  rw [comparison_eq hx hy, comparison_eq hy hz, comparison_eq hz hx, angle_comm (z - p)]
  have h := angle_le_angle_add_angle (x - p) (-(y - p)) (z - p)
  rw [angle_neg_right, angle_neg_left] at h
  linarith

lemma straight {X : Set ℂ} (g : ℝ → ℂ) (L : ℝ) (hg : FromZero X g L) :
    ∃ v ∈ velocities X, ∀ t ∈ Icc 0 L, g t = t • v := by
  obtain ⟨hl, h0, hm, hd⟩ := hg
  have zl : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hl.le
  have ll : L ∈ Icc 0 L := right_mem_Icc.mpr hl.le
  have hn : ‖g L‖ = L := by
    simpa [h0, Real.norm_of_nonneg hl.le] using hd L ll 0 zl
  let v := L⁻¹ • g L
  have hv : ‖v‖ = 1 := by
    rw [show v = _ from rfl, norm_smul, hn, norm_inv, Real.norm_of_nonneg hl.le,
      inv_mul_cancel₀ hl.ne']
  have he : ∀ t ∈ Icc 0 L, g t = t • v := by
    intro t ht
    have h : g t = AffineMap.lineMap (g 0) (g L) (t / L) := by
      apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
      · rw [hd _ zl _ ht, hd _ zl _ ll, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub,
          abs_neg, abs_neg, abs_of_nonneg ht.1, abs_of_nonneg hl.le, div_mul_cancel₀ _ hl.ne']
      · rw [hd _ ht _ ll, hd _ zl _ ll, Real.dist_eq, Real.dist_eq, zero_sub,
          abs_neg, abs_of_nonneg hl.le, abs_of_nonpos (sub_nonpos.mpr ht.2),
          sub_mul, div_mul_cancel₀ _ hl.ne']
        ring
    rw [h, h0, AffineMap.lineMap_apply_module, smul_zero, zero_add, div_eq_mul_inv, mul_smul]
  refine ⟨v, ⟨hv, L, hl, zero_smul _ _, ?_, ?_⟩, he⟩
  · intro t ht
    simpa only [← he t ht] using hm ht
  · intro s hs t ht
    change dist (s • v) (t • v) = dist s t
    rw [← he s hs, ← he t ht]
    exact hd s hs t ht

/- 两个反例在原点的方向都来自这对相对的扇区。 -/
def sectors : Set ℂ := {z | |z.im| ≤ |z.re|}

lemma zero_mem : (0 : ℂ) ∈ sectors := by simp [sectors]

lemma sectors_closed : IsClosed sectors :=
  isClosed_le Complex.continuous_im.abs Complex.continuous_re.abs

lemma scale {z : ℂ} (hz : z ∈ sectors) (t : ℝ) : t • z ∈ sectors := by
  simp only [sectors, mem_ofPred_eq, Complex.smul_im, Complex.smul_re, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

lemma unscale {z : ℂ} {t : ℝ} (ht : 0 < t) (h : t • z ∈ sectors) : z ∈ sectors := by
  simpa [smul_smul, ht.ne'] using scale h t⁻¹

lemma axis_zero {z : ℂ} (h : z ∈ sectors) (hz : z.re = 0) : z = 0 := by
  have hi : |z.im| ≤ |z.re| := h
  rw [hz, abs_zero, abs_nonpos_iff] at hi
  exact Complex.ext hz hi

lemma dimension {X : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hs : sectors ∩ Metric.ball 0 r ⊆ X) : dimH X = 2 := by
  let p : ℂ := ((r / 2 : ℝ) : ℂ)
  have hp : 0 < r / 2 := half_pos hr
  have hball : p ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_of_nonneg hp.le]
    exact half_lt_self hr
  have hsec : sectors ∈ 𝓝 p := by
    have ho := isOpen_lt Complex.continuous_im.abs Complex.continuous_re.abs
    have h : p ∈ {z : ℂ | |z.im| < |z.re|} := by simp [p, abs_of_pos hp, hp]
    exact Filter.mem_of_superset (ho.mem_nhds h)
      (fun z hz => show |z.im| ≤ |z.re| from le_of_lt hz)
  have hx := Filter.mem_of_superset (Filter.inter_mem hsec (Metric.isOpen_ball.mem_nhds hball)) hs
  rw [Real.dimH_of_mem_nhds hx, Complex.finrank_real_complex]
  norm_num

lemma unit_ray {X : Set ℂ} (hs : sectors ⊆ X) {v : ℂ} (hu : ‖v‖ = 1)
    (hv : v ∈ sectors) : v ∈ velocities X := by
  refine ⟨hu, 1, zero_lt_one, zero_smul _ _, fun t _ => hs (scale hv t), ?_⟩
  intro s _ t _
  simp only [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one]

structure Heading where
  vec : ℂ
  unit : ‖vec‖ = 1
  mem : vec ∈ sectors

lemma Heading.nz (a : Heading) : a.vec ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [a.unit]; norm_num)

noncomputable instance : MetricSpace Heading where
  dist a b := angle a.vec b.vec
  dist_self a := angle_self a.nz
  dist_comm a b := angle_comm a.vec b.vec
  dist_triangle a b c := angle_le_angle_add_angle a.vec b.vec c.vec
  eq_of_dist_eq_zero := by
    intro a b h
    have he := eq_of_angle_eq_zero_of_norm_eq (x := a.vec) (y := b.vec) h
      (a.unit.trans b.unit.symm)
    cases a
    cases b
    congr

lemma compact_heading : CompactSpace Heading := by
  let S := Metric.sphere (0 : ℂ) 1 ∩ sectors
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right sectors_closed
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  let f : S → Heading := fun v =>
    ⟨v.val, by simpa [Metric.mem_sphere] using v.property.1, v.property.2⟩
  have hf : Continuous f := by
    apply continuous_iff_continuous_dist.mpr
    rw [continuous_iff_continuousAt]
    intro p
    have ht : Continuous (fun q : S × S => (q.1.val, q.2.val)) := by fun_prop
    exact (continuousAt_angle (x := (p.1.val, p.2.val)) (f p.1).nz (f p.2).nz).comp
      (f := fun q : S × S => (q.1.val, q.2.val)) (x := p) ht.continuousAt
  have hsur : Function.Surjective f := by
    intro a
    exact ⟨⟨a.vec, by simpa [Metric.mem_sphere] using a.unit, a.mem⟩, rfl⟩
  exact hsur.compactSpace hf

def east : Heading := ⟨1, norm_one, by simp [sectors]⟩
def west : Heading := ⟨-1, by simp, by simp [sectors]⟩

lemma antipodal : dist east west = Real.pi :=
  angle_self_neg_of_nonzero (one_ne_zero : (1 : ℂ) ≠ 0)

lemma no_path : ¬ Joined east west := by
  rintro ⟨p⟩
  have hc : Continuous (fun t => dist east (p t)) := continuous_const.dist p.continuous
  have h : Real.pi / 2 ∈ Icc (dist east (p 0)) (dist east (p 1)) := by
    rw [p.source, p.target, dist_self, antipodal]
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc h
  change angle (1 : ℂ) (p t).vec = Real.pi / 2 at ht
  have hi := (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr ht
  rw [Complex.inner, map_one, mul_one] at hi
  exact (p t).nz (axis_zero (p t).mem hi)

lemma angle_not_intrinsic : ¬ Intrinsic (univ : Set Heading) := by
  intro h
  obtain ⟨L, _, hl, f, h0, hL, _, hd⟩ := h east (mem_univ _) west (mem_univ _) 1 zero_lt_one
  have hc : Convex ℝ (Icc 0 L) := convex_Icc ..
  have hp := hc.isPathConnected ⟨0, left_mem_Icc.mpr hl⟩
  have hj : JoinedIn (Icc 0 L) 0 L :=
    hp.joinedIn 0 (left_mem_Icc.mpr hl) L (right_mem_Icc.mpr hl)
  apply no_path
  rw [← h0, ← hL]
  exact (hj.map_continuousOn (LipschitzOnWith.mk_one hd).continuousOn).joined

lemma example_of_rays {X : Set ℂ} (hs : sectors ⊆ X)
    (hr : ∀ v : ℂ, ∀ L : ℝ, 0 < L → (∀ t ∈ Icc 0 L, t • v ∈ X) → v ∈ sectors) :
    ExampleAtZero X := by
  let := compact_heading
  have hv : velocities X = {v | ‖v‖ = 1 ∧ |v.im| ≤ |v.re|} := by
    ext v
    constructor
    · rintro ⟨hu, L, hl, _, hm, _⟩
      exact ⟨hu, hr v L hl (fun _ ht => hm ht)⟩
    · rintro ⟨hu, hm⟩
      exact unit_ray hs hu hm
  refine ⟨hs zero_mem, dimension zero_lt_one (fun _ h => hs h.1),
    fun r hr' => dimension hr' (fun _ h => ⟨hs h.1, h.2⟩),
    cbb X, hv, straight, Heading, inferInstance, inferInstance, Heading.vec, ?_, ?_,
    ⟨east, west, antipodal, no_path⟩, angle_not_intrinsic⟩
  · ext v
    rw [hv]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a.unit, a.mem⟩
    · rintro ⟨hu, hm⟩
      exact ⟨⟨v, hu, hm⟩, rfl⟩
  · intro a b s t hs' ht'
    rw [comparison_eq (smul_ne_zero hs'.ne' a.nz) (smul_ne_zero ht'.ne' b.nz),
      sub_zero, sub_zero, angle_smul_left_of_pos _ _ hs', angle_smul_right_of_pos _ _ ht']
    rfl

/- 两个闭扇区道路连通。上边界上分居两侧的点之间的路径必经原点。 -/
lemma sectors_connected : IsPathConnected sectors := by
  have h : StarConvex ℝ (0 : ℂ) sectors := by
    intro z hz a b _ _ _
    rw [smul_zero, zero_add]
    exact scale hz b
  exact h.isPathConnected zero_mem

lemma sectors_not_intrinsic : ¬ Intrinsic sectors := by
  intro H
  let x : ℂ := -1 + Complex.I
  let y : ℂ := 1 + Complex.I
  have hx : x ∈ sectors := by simp [x, sectors]
  have hy : y ∈ sectors := by simp [y, sectors]
  have hd : dist x y = 2 := by
    rw [dist_eq_norm, show x - y = -(2 : ℂ) by unfold x y; ring, norm_neg, Complex.norm_two]
  have hx2 : ‖x‖ ^ 2 = 2 := by norm_num [x, Complex.sq_norm, Complex.normSq_apply]
  have hy2 : ‖y‖ ^ 2 = 2 := by norm_num [y, Complex.sq_norm, Complex.normSq_apply]
  have hx' : 5/4 < ‖x‖ := by nlinarith [norm_nonneg x]
  have hy' : 5/4 < ‖y‖ := by nlinarith [norm_nonneg y]
  obtain ⟨L, hL, hl, f, f0, fL, hm, hf⟩ := H x hx y hy (1/2) (by norm_num)
  have hc : ContinuousOn (fun t => (f t).re) (Icc 0 L) :=
    Complex.continuous_re.comp_continuousOn (LipschitzOnWith.mk_one hf).continuousOn
  have hz : (0 : ℝ) ∈ Icc (f 0).re (f L).re := by
    rw [f0, fL]
    norm_num [x, y]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hl hc hz
  have ht0 := axis_zero (hm ht) he
  have h1 := hf 0 (left_mem_Icc.mpr hl) t ht
  have h2 := hf L (right_mem_Icc.mpr hl) t ht
  rw [ht0, f0, dist_zero_right, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1] at h1
  rw [ht0, fL, dist_zero_right, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2
  linarith

lemma closed_example :
    ExampleAtZero sectors ∧ IsComplete sectors ∧ IsPathConnected sectors ∧ ¬ Intrinsic sectors := by
  refine ⟨example_of_rays (Subset.refl _) ?_, sectors_closed.isComplete, sectors_connected,
    sectors_not_intrinsic⟩
  exact fun _ _ hl h => unscale hl (h _ (right_mem_Icc.mpr hl.le))

/- 按弧长参数化折线并估计其长度。 -/
lemma join_curves {X : Set ℂ} {x y z : ℂ} {A B : ℝ}
    (h : ShortCurve X x y A) (k : ShortCurve X y z B) : ShortCurve X x z (A + B) := by
  obtain ⟨ha, f, f0, fa, fm, fd⟩ := h
  obtain ⟨hb, g, g0, gb, gm, gd⟩ := k
  let p (t : ℝ) := if t ≤ A then f t else g (t - A)
  have left {t : ℝ} (ht : t ≤ A) : p t = f t := if_pos ht
  have right {t : ℝ} (ht : A ≤ t) : p t = g (t - A) := by
    rcases ht.eq_or_lt with rfl | hlt
    · simp [p, fa, g0]
    · exact if_neg hlt.not_ge
  have sub {t : ℝ} (ht : t ∈ Icc 0 (A+B)) (ht' : A ≤ t) : t - A ∈ Icc 0 B :=
    ⟨sub_nonneg.mpr ht', by linarith [ht.2]⟩
  have cross {s t : ℝ} (hs : s ∈ Icc 0 (A+B)) (ht : t ∈ Icc 0 (A+B))
      (hsa : s ≤ A) (hat : A ≤ t) : dist (p s) (p t) ≤ dist s t := by
    rw [left hsa, right hat]
    have h1 := fd s ⟨hs.1, hsa⟩ A (right_mem_Icc.mpr ha)
    have h2 := gd 0 (left_mem_Icc.mpr hb) (t - A) (sub ht hat)
    rw [fa, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsa)] at h1
    rw [g0, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hat)] at h2
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsa.trans hat))]
    linarith [dist_triangle (f s) y (g (t - A))]
  refine ⟨add_nonneg ha hb, p, (left ha).trans f0, ?_, ?_, ?_⟩
  · rw [right (le_add_of_nonneg_right hb), add_sub_cancel_left, gb]
  · intro t ht
    rcases le_total t A with hta | hat
    · rw [left hta]
      exact fm ⟨ht.1, hta⟩
    · rw [right hat]
      exact gm (sub ht hat)
  · intro s hs t ht
    rcases le_total s A with hsa | has <;> rcases le_total t A with hta | hat
    · rw [left hsa, left hta]
      exact fd _ ⟨hs.1, hsa⟩ _ ⟨ht.1, hta⟩
    · exact cross hs ht hsa hat
    · rw [dist_comm, dist_comm s]
      exact cross ht hs hta has
    · rw [right has, right hat]
      simpa only [dist_sub_right] using gd _ (sub hs has) _ (sub ht hat)

def Link (X : Set ℂ) (x y : ℂ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • y ∈ X

lemma Link.rev {X : Set ℂ} {x y : ℂ} (h : Link X x y) : Link X y x := by
  intro a b ha hb hab
  rw [add_comm]
  exact h b a hb ha ((add_comm _ _).trans hab)

lemma Link.curve {X : Set ℂ} {x y : ℂ} (h : Link X x y) : ShortCurve X x y (dist x y) := by
  rcases eq_or_ne x y with rfl | hn
  · have hx : x ∈ X := by simpa using h 1 0 (by norm_num) le_rfl (by norm_num)
    exact ⟨dist_nonneg, fun _ => x, rfl, rfl, fun _ _ => hx,
      fun _ _ _ _ => by simp⟩
  have hp := dist_pos.mpr hn
  refine ⟨hp.le, fun t => AffineMap.lineMap x y (t / dist x y), by simp,
    by simp [hp.ne'], ?_, ?_⟩
  · intro t ht
    change AffineMap.lineMap x y (t / dist x y) ∈ X
    rw [AffineMap.lineMap_apply_module]
    exact h _ _ (sub_nonneg.mpr ((div_le_one hp).mpr ht.2)) (div_nonneg ht.1 hp.le)
      (sub_add_cancel _ _)
  · intro s _ t _
    rw [dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos hp, div_mul_cancel₀ _ hp.ne']

/- 将 ℚ² 水平平移 √2，再添入经过任意两个不同格点的直线。除实轴外
这些直线都避开原点，故扇区外的每条射线与其并集至多有可数个交点。 -/
def mesh : Set ℂ :=
  sectors ∪ {z | (∃ q : ℚ, z.im = q) ∨
    ∃ a b : ℚ, z.re = Real.sqrt 2 + b + (a : ℝ) * z.im}

def Node (z : ℂ) : Prop :=
  (∃ q : ℚ, z.im = q) ∧ ∃ b : ℚ, z.re = Real.sqrt 2 + b

lemma rays_in_mesh (v : ℂ) (L : ℝ) (hl : 0 < L)
    (h : ∀ t ∈ Icc 0 L, t • v ∈ mesh) : v ∈ sectors := by
  by_contra hv
  have hi : v.im ≠ 0 := by
    intro he
    apply hv
    change |v.im| ≤ |v.re|
    rw [he, abs_zero]
    exact abs_nonneg _
  let horiz (q : ℚ) : ℝ := q / v.im
  let other (p : ℚ × ℚ) : ℝ :=
    (Real.sqrt 2 + p.2) / (v.re - (p.1 : ℝ) * v.im)
  have hsub : Ioo 0 L ⊆ range horiz ∪ range other := by
    intro t ht
    rcases h t ⟨ht.1.le, ht.2.le⟩ with hs | ⟨q, hq⟩ | ⟨a, b, he⟩
    · exact (hv (unscale ht.1 hs)).elim
    · simp only [Complex.smul_im, smul_eq_mul] at hq
      exact Or.inl ⟨q, (div_eq_iff hi).mpr hq.symm⟩
    · simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at he
      have he' : Real.sqrt 2 + b = t * (v.re - (a : ℝ) * v.im) := by linarith
      have hn : v.re - (a : ℝ) * v.im ≠ 0 := by
        intro heq
        rw [heq, mul_zero] at he'
        apply irrational_sqrt_two.ne_rat (-b)
        rw [Rat.cast_neg]
        linarith
      exact Or.inr ⟨(a,b), (div_eq_iff hn).mpr he'⟩
  exact hl.not_ge (Cardinal.Real.Ioo_countable_iff.mp
    (((countable_range horiz).union (countable_range other)).mono hsub))

lemma distance_bound (z w : ℂ) : dist z w ≤ |z.re - w.re| + |z.im - w.im| := by
  simpa [dist_eq_norm] using Complex.norm_le_abs_re_add_abs_im (z - w)

lemma mesh_not_complete : ¬ IsComplete mesh := by
  intro hc
  have all_mem (z : ℂ) : z ∈ mesh := by
    rw [← hc.isClosed.closure_eq]
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show z.im < z.im + ε by linarith)
    let w : ℂ := ⟨z.re, q⟩
    refine ⟨w, Or.inr (Or.inl ⟨q, rfl⟩), (distance_bound z w).trans_lt ?_⟩
    change |z.re - z.re| + |z.im - (q : ℝ)| < ε
    rw [sub_self, abs_zero, abs_of_neg (sub_neg.mpr hq)]
    linarith
  have h := rays_in_mesh Complex.I 1 zero_lt_one (fun _ _ => all_mem _)
  norm_num [sectors] at h

lemma horizontal {z w : ℂ} {q : ℚ} (hz : z.im = q) (hw : w.im = q) : Link mesh z w := by
  intro a b _ _ hab
  refine Or.inr (Or.inl ⟨q, ?_⟩)
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, hz, hw, ← add_mul, hab, one_mul]

lemma oblique {z w : ℂ} {m c : ℚ}
    (hz : z.re = Real.sqrt 2 + c + (m : ℝ) * z.im)
    (hw : w.re = Real.sqrt 2 + c + (m : ℝ) * w.im) : Link mesh z w := by
  intro a b _ _ hab
  refine Or.inr (Or.inr ⟨m, c, ?_⟩)
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, hz, hw]
  linear_combination (Real.sqrt 2 + (c : ℝ)) * hab

lemma nodes_link {z w : ℂ} (hz : Node z) (hw : Node w) : Link mesh z w := by
  obtain ⟨⟨p, hp⟩, c, hc⟩ := hz
  obtain ⟨⟨q, hq⟩, d, hd⟩ := hw
  by_cases h : q = p
  · exact horizontal hp (h ▸ hq)
  let m := (d - c) / (q - p)
  have hm : (m : ℝ) * ((q : ℝ) - p) = (d : ℝ) - c := by
    exact_mod_cast (show m * (q - p) = d - c from div_mul_cancel₀ _ (sub_ne_zero.mpr h))
  apply oblique (m := m) (c := c - m * p)
  · rw [hc, hp, Rat.cast_sub, Rat.cast_mul]
    ring
  · rw [hd, hq, Rat.cast_sub, Rat.cast_mul]
    linarith

lemma same_sector {z w : ℂ}
    (h : (|z.im| ≤ z.re ∧ |w.im| ≤ w.re) ∨ (|z.im| ≤ -z.re ∧ |w.im| ≤ -w.re)) :
    Link mesh z w := by
  intro a b ha hb _
  apply Or.inl
  change |(a • z + b • w).im| ≤ |(a • z + b • w).re|
  simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases h with ⟨hz, hw⟩ | ⟨hz, hw⟩
  · exact (add_le_add (mul_le_mul_of_nonneg_left hz ha)
      (mul_le_mul_of_nonneg_left hw hb)).trans (le_abs_self _)
  · apply le_trans _ (neg_le_abs _)
    rw [neg_add, ← mul_neg, ← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hw hb)

lemma near_sector_node {z : ℂ} (hz : z ∈ sectors) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℂ, Node w ∧ Link mesh z w ∧ dist z w < ε := by
  change |z.im| ≤ |z.re| at hz
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show z.im < z.im + ε / 4 by linarith)
  have hi : |z.im - (q : ℝ)| < ε / 4 := by
    rw [abs_of_neg (sub_neg.mpr hq)]
    linarith
  have hqabs : |(q : ℝ)| < |z.im| + ε / 4 := by
    exact abs_lt.mpr ⟨by linarith [neg_le_abs z.im], by linarith [le_abs_self z.im]⟩
  rcases le_total 0 z.re with hr | hr
  · rw [abs_of_nonneg hr] at hz
    obtain ⟨c, hc, hc'⟩ := exists_rat_btwn
      (show z.re + ε / 4 - Real.sqrt 2 < z.re + ε / 2 - Real.sqrt 2 by linarith)
    let w : ℂ := ⟨Real.sqrt 2 + c, q⟩
    refine ⟨w, ⟨⟨q, rfl⟩, c, rfl⟩, same_sector (Or.inl ⟨hz, ?_⟩),
      (distance_bound z w).trans_lt ?_⟩
    · change |(q : ℝ)| ≤ Real.sqrt 2 + c
      linarith
    · change |z.re - (Real.sqrt 2 + c)| + |z.im - (q : ℝ)| < ε
      rw [abs_of_neg (show z.re - (Real.sqrt 2 + c) < 0 by linarith)]
      linarith
  · rw [abs_of_nonpos hr] at hz
    obtain ⟨c, hc, hc'⟩ := exists_rat_btwn
      (show z.re - ε / 2 - Real.sqrt 2 < z.re - ε / 4 - Real.sqrt 2 by linarith)
    let w : ℂ := ⟨Real.sqrt 2 + c, q⟩
    refine ⟨w, ⟨⟨q, rfl⟩, c, rfl⟩, same_sector (Or.inr ⟨hz, ?_⟩),
      (distance_bound z w).trans_lt ?_⟩
    · change |(q : ℝ)| ≤ -(Real.sqrt 2 + c)
      linarith
    · change |z.re - (Real.sqrt 2 + c)| + |z.im - (q : ℝ)| < ε
      rw [abs_of_pos (show 0 < z.re - (Real.sqrt 2 + c) by linarith)]
      linarith

lemma near_node {z : ℂ} (hz : z ∈ mesh) {ε : ℝ} (he : 0 < ε) :
    ∃ w : ℂ, Node w ∧ Link mesh z w ∧ dist z w < ε := by
  rcases hz with hs | ⟨q, hq⟩ | ⟨m, c, hc⟩
  · exact near_sector_node hs he
  · obtain ⟨c, hc, hc'⟩ := exists_rat_btwn
      (show z.re - Real.sqrt 2 < z.re + ε - Real.sqrt 2 by linarith)
    let w : ℂ := ⟨Real.sqrt 2 + c, q⟩
    refine ⟨w, ⟨⟨q, rfl⟩, c, rfl⟩, horizontal hq rfl, (distance_bound z w).trans_lt ?_⟩
    change |z.re - (Real.sqrt 2 + c)| + |z.im - (q : ℝ)| < ε
    rw [hq, sub_self, abs_zero, abs_of_neg (show z.re - (Real.sqrt 2 + c) < 0 by linarith)]
    linarith
  · have hp : 0 < |(m : ℝ)| + 1 := by positivity
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn
      (show z.im < z.im + ε / (|(m : ℝ)| + 1) from lt_add_of_pos_right _ (div_pos he hp))
    let w : ℂ := ⟨Real.sqrt 2 + c + (m : ℝ) * q, q⟩
    refine ⟨w, ⟨⟨q, rfl⟩, c + m * q, ?_⟩, oblique hc rfl, (distance_bound z w).trans_lt ?_⟩
    · change Real.sqrt 2 + c + (m : ℝ) * q = Real.sqrt 2 + ↑(c + m * q)
      rw [Rat.cast_add, Rat.cast_mul, add_assoc]
    · change |z.re - (Real.sqrt 2 + c + (m : ℝ) * q)| + |z.im - (q : ℝ)| < ε
      rw [hc, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_neg (sub_neg.mpr hq)]
      have hlt := (lt_div_iff₀ hp).mp (show (q : ℝ) - z.im < ε / (|(m : ℝ)| + 1) by linarith)
      linarith

/- 将两端接到附近的格点，再连接这两个格点，超出直线距离的长度可任意小。 -/
lemma mesh_intrinsic : Intrinsic mesh := by
  intro x hx y hy ε he
  have he' : 0 < ε / 4 := by linarith
  obtain ⟨u, hu, hxu, du⟩ := near_node hx he'
  obtain ⟨v, hv, hyv, dv⟩ := near_node hy he'
  refine ⟨_, ?_, join_curves (join_curves hxu.curve (nodes_link hu hv).curve) hyv.rev.curve⟩
  have h1 := dist_triangle u x y
  have h2 := dist_triangle u y v
  rw [dist_comm u x] at h1
  rw [dist_comm v y]
  linarith

lemma mesh_example : ExampleAtZero mesh ∧ Intrinsic mesh ∧ ¬ IsComplete mesh :=
  ⟨example_of_rays (fun _ h => Or.inl h) rays_in_mesh, mesh_intrinsic, mesh_not_complete⟩

end ConeExamples

open ConeExamples

theorem OMA.solution : type_of% @OMA.S_mo_432910_c2.main :=
  ⟨⟨sectors, closed_example⟩, ⟨mesh, mesh_example⟩⟩

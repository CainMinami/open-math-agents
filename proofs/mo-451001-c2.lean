import OMAStatements.S_mo_451001_c2

open OMA.S_mo_451001_c2 Set Filter Metric Real
open scoped Topology NNReal
noncomputable section
namespace TorusFlow

/- 有界 C¹ 向量场的全局解。利用紧球上的唯一性，拼接对称区间上的 Picard 解。 -/
section Global

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : E → E} {f g : ℝ → E}

lemma uniqueI (hv : ContDiff ℝ 1 v) {a b u : ℝ} (hu : u ∈ Ioo a b)
    (fc : ContinuousOn f (Icc a b)) (gc : ContinuousOn g (Icc a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (v (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v (g t)) t)
    (he : f u = g u) : EqOn f g (Ioo a b) := by
  obtain ⟨r, hr⟩ := ((isCompact_Icc.image_of_continuousOn fc).union
    (isCompact_Icc.image_of_continuousOn gc)).isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := hv.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E) r) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => v) (s := fun _ => closedBall 0 r)
    (fun _ _ => hK) hu
    (fun t ht => ⟨hf t ht, hr (.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩)⟩)
    (fun t ht => ⟨hg t ht, hr (.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩)⟩) he

lemma unique (hv : ContDiff ℝ 1 v) (hf : ∀ t, HasDerivAt f (v (f t)) t)
    (hg : ∀ t, HasDerivAt g (v (g t)) t) {u : ℝ} (he : f u = g u) : f = g := by
  funext t
  exact uniqueI hv (a := min t u - 1) (b := max t u + 1) (by constructor <;> grind)
    (continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt).continuousOn
    (fun s _ => hf s) (fun s _ => hg s) he (show t ∈ _ by constructor <;> grind)

lemma completeFlow (hv : ContDiff ℝ 1 v) {L : ℝ} (hb : ∀ x, ‖v x‖ ≤ L) (x : E) :
    ∃ f : ℝ → E, f 0 = x ∧ ∀ t, HasDerivAt f (v (f t)) t := by
  have hL := (norm_nonneg _).trans (hb x)
  have localSol (r : ℝ) : ∃ f : ℝ → E, f 0 = x ∧
      ContinuousOn f (Icc (-|r|) |r|) ∧
      ∀ t ∈ Ioo (-|r|) |r|, HasDerivAt f (v (f t)) t := by
    let R : ℝ≥0 := ⟨L * |r|, mul_nonneg hL (abs_nonneg _)⟩
    obtain ⟨K, hK⟩ := hv.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall x R) (isCompact_closedBall _ _)
    let z : Icc (-|r|) |r| := ⟨0, neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    have hp : IsPicardLindelof (fun _ => v) z x R 0 ⟨L, hL⟩ K :=
      ⟨fun _ _ => hK, fun _ _ => continuousOn_const, fun _ _ y _ => hb y, by simp [z, R]; exact le_rfl⟩
    obtain ⟨f, h0, hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨f, h0, fun t ht => (hd t ht).continuousWithinAt,
      fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose p p0 pc pd using localSol
  let q (t : ℝ) := |t| + 1
  have qpos (t : ℝ) : 0 < q t := by unfold q; positivity
  let w (t : ℝ) := p (q t) t
  refine ⟨w, p0 _, fun t => ?_⟩
  have inside (t : ℝ) : t ∈ Ioo (-|q t|) |q t| := by
    rw [abs_of_pos (qpos t)]
    unfold q
    constructor <;> linarith [le_abs_self t, neg_le_abs t]
  have ht := inside t
  apply (pd _ t ht).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  let r := min |q s| |q t|
  have hr : 0 < r := lt_min (abs_pos.mpr (qpos s).ne') (abs_pos.mpr (qpos t).ne')
  have sub1 : Icc (-r) r ⊆ Icc (-|q s|) |q s| :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have sub2 : Icc (-r) r ⊆ Icc (-|q t|) |q t| :=
    Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  apply uniqueI hv (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩)
    ((pc (q s)).mono sub1) ((pc (q t)).mono sub2)
    (fun u hu => pd _ u (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hu))
    (fun u hu => pd _ u (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hu))
    ((p0 _).trans (p0 _).symm)
  exact ⟨neg_lt.mp (lt_min (neg_lt.mp (inside s).1) (neg_lt.mp hs.1)),
    lt_min (inside s).2 hs.2⟩

end Global

/- 两个圆的圆心均为 (2,2)。径向阻尼使半径趋向 1。当两个正弦分量
同时为零时，公共角速度因子为零。 -/
section Formula
variable {R : Type} [CommRing R]

def rad (x y : R) := (x - 2)^2 + (y - 2)^2
def r₁ (x : Fin 4 → R) := rad (x 0) (x 1)
def r₂ (x : Fin 4 → R) := rad (x 2) (x 3)
def energy (x : Fin 4 → R) := (r₁ x - 1)^2 + (r₂ x - 1)^2
def factor (x : Fin 4 → R) := (x 0 * x 1 * x 2 * x 3)^2
def spin (x : Fin 4 → R) := (x 1 - 2)^2 + (x 3 - 2)^2

def field (a : R) (x : Fin 4 → R) : Fin 4 → R :=
  fun i => factor x *
    ![(1 - r₁ x) * (x 0 - 2) - spin x * (x 1 - 2),
      (1 - r₁ x) * (x 1 - 2) + spin x * (x 0 - 2),
      (1 - r₂ x) * (x 2 - 2) - a * spin x * (x 3 - 2),
      (1 - r₂ x) * (x 3 - 2) + a * spin x * (x 2 - 2)] i

end Formula

open MvPolynomial

def V : State → State := field (√2)
def F : Fin 4 → Poly := field (C (√2)) X
def P : Poly := factor X * energy X
def A : Set State := {x | energy x = 0}
def point (a b : ℝ) : State := ![2 + cos a, 2 + sin a, 2 + cos b, 2 + sin b]

lemma evalF (x : State) : (fun i => eval x (F i)) = V x := by
  ext i
  fin_cases i <;> simp [F, V, field, factor, r₁, r₂, rad, spin]

lemma evalP (x : State) : eval x P = factor x * energy x := by
  simp [P, energy, factor, r₁, r₂, rad]

lemma Fsmooth : ContDiff ℝ 1 V := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [V, field, factor, r₁, r₂, rad, spin] <;> fun_prop

lemma eCont : Continuous (energy : State → ℝ) := by
  unfold energy r₁ r₂ rad
  fun_prop

lemma A_iff {x : State} : x ∈ A ↔ r₁ x = 1 ∧ r₂ x = 1 := by
  change (r₁ x - 1)^2 + (r₂ x - 1)^2 = 0 ↔ _
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (r₁ x - 1), sq_nonneg (r₂ x - 1)]
  · rintro ⟨h, k⟩
    simp [h, k]

lemma point_mem (a b : ℝ) : point a b ∈ A := by
  rw [A_iff]
  simp [r₁, r₂, rad, point, cos_sq_add_sin_sq]

lemma polar {x y : ℝ} (h : rad x y = 1) :
    ∃ a : ℝ, 2 + cos a = x ∧ 2 + sin a = y := by
  let z : ℂ := ⟨x - 2, y - 2⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def]
    have : Complex.normSq z = 1 := by
      simpa [Complex.normSq_apply, z, rad, sq] using h
    rw [this, Real.sqrt_one]
  refine ⟨z.arg, ?_, ?_⟩
  · have he := Complex.norm_mul_cos_arg z
    rw [hz, one_mul] at he
    rw [he]
    dsimp [z]; ring
  · have he := Complex.norm_mul_sin_arg z
    rw [hz, one_mul] at he
    rw [he]
    dsimp [z]; ring

lemma A_rep {x : State} (hx : x ∈ A) : ∃ a b, x = point a b := by
  obtain ⟨h, k⟩ := A_iff.mp hx
  obtain ⟨a, ha, ha'⟩ := polar h
  obtain ⟨b, hb, hb'⟩ := polar k
  refine ⟨a, b, ?_⟩
  ext i
  fin_cases i <;> simp [point, ha, ha', hb, hb']

def K : Set State := {x | energy x ≤ 1 / 4}

lemma A_sub_K : A ⊆ K := by
  intro x hx
  change energy x ≤ 1 / 4
  rw [show energy x = 0 from hx]
  norm_num

lemma small_radii {x : State} (hx : x ∈ K) :
    (0 < r₁ x ∧ r₁ x < 2) ∧ (0 < r₂ x ∧ r₂ x < 2) := by
  change (r₁ x - 1)^2 + (r₂ x - 1)^2 ≤ 1 / 4 at hx
  have aux (r s : ℝ) (h : (r-1)^2 + (s-1)^2 ≤ 1 / 4) : 0 < r ∧ r < 2 := by
    constructor <;> nlinarith [sq_nonneg (s-1), sq_nonneg r, sq_nonneg (r-2)]
  exact ⟨aux _ _ hx, aux _ _ (by rw [add_comm]; exact hx)⟩

lemma coords {x : State} (hx : x ∈ K) (i : Fin 4) : 0 < x i ∧ x i ≤ 4 := by
  have aux (a b : ℝ) (h : rad a b < 2) : 0 < a ∧ a ≤ 4 := by
    unfold rad at h
    constructor <;> nlinarith [sq_nonneg (b-2), sq_nonneg a, sq_nonneg (a-4)]
  have ⟨h,k⟩ := small_radii hx
  fin_cases i
  · exact aux _ _ h.2
  · exact aux _ (x 0) (by unfold rad; rw [add_comm]; exact h.2)
  · exact aux _ _ k.2
  · exact aux _ (x 2) (by unfold rad; rw [add_comm]; exact k.2)

lemma factor_pos {x : State} (hx : x ∈ K) : 0 < factor x := by
  have h (i) := (coords hx i).1
  exact pow_pos (mul_pos (mul_pos (mul_pos (h 0) (h 1)) (h 2)) (h 3)) _

lemma K_ball : K ⊆ closedBall (0 : State) 4 := by
  intro x hx
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  intro i
  rw [Real.norm_eq_abs, abs_of_pos (coords hx i).1]
  exact (coords hx i).2

lemma K_compact : IsCompact K :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_le eCont continuous_const) K_ball

lemma A_compact : IsCompact A :=
  K_compact.of_isClosed_subset (isClosed_eq eCont continuous_const) A_sub_K

lemma solve_iff {γ : ℝ → State} {t : ℝ} :
    Solves F γ t ↔ HasDerivAt γ (V (γ t)) t := by
  unfold Solves
  rw [evalF]

/- 在环面的覆盖空间中以角位移为参数，沿斜率 √2 的直线运动。 -/
def line (a b s : ℝ) := point (a + s) (b + √2 * s)
def speed (a b s : ℝ) := factor (line a b s) * spin (line a b s)

lemma line_mem (a b s : ℝ) : line a b s ∈ A := point_mem _ _

lemma line_smooth (a b : ℝ) : ContDiff ℝ 1 (line a b) := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [line, point] <;> fun_prop

lemma speed_smooth (a b : ℝ) : ContDiff ℝ 1 (speed a b) := by
  have hs : ContDiff ℝ 1 (fun x : State => factor x * spin x) := by
    unfold factor spin
    fun_prop
  exact hs.comp (line_smooth a b)

lemma clock_flow (a b s : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = s ∧ ∀ t, HasDerivAt u (speed a b (u t)) t := by
  have hc : Continuous (fun x : State => factor x * spin x) := by
    unfold factor spin
    fun_prop
  obtain ⟨L, hL⟩ := A_compact.exists_bound_of_continuousOn hc.continuousOn
  exact completeFlow (speed_smooth a b) (fun t => hL _ (line_mem a b t)) s

lemma trace_orbit {a b : ℝ} {u : ℝ → ℝ}
    (h : ∀ t, HasDerivAt u (speed a b (u t)) t) : OrbitIn F A (line a b ∘ u) := by
  intro t
  refine ⟨solve_iff.mpr ?_, line_mem _ _ _⟩
  have hu := (h t).const_add a
  have hv := ((h t).const_mul (√2)).const_add b
  have ⟨hr, hs⟩ := A_iff.mp (line_mem a b (u t))
  rw [hasDerivAt_pi]
  intro i
  simp only [Function.comp_apply, V, field, hr, hs, sub_self, zero_mul, zero_sub, zero_add]
  fin_cases i
  · convert hu.cos.const_add 2 using 1
    all_goals simp [speed, line, point]
    <;> ring
  · convert hu.sin.const_add 2 using 1
    all_goals simp [speed, line, point]
    <;> ring
  · convert hv.cos.const_add 2 using 1
    all_goals simp [speed, line, point]
    <;> ring
  · convert hv.sin.const_add 2 using 1
    all_goals simp [speed, line, point]
    <;> ring

lemma invariant (x : State) (hx : x ∈ A) :
    ∃ γ, OrbitIn F A γ ∧ γ 0 = x := by
  obtain ⟨a, b, rfl⟩ := A_rep hx
  obtain ⟨u, h0, hd⟩ := clock_flow a b 0
  exact ⟨_, trace_orbit hd, by simp [line, h0]⟩

/- 两条半直线的像都稠密。固定第一角度，利用无理旋转的稠密性逼近第二角度。 -/
lemma visit (a M : ℝ) (U : Set Angle) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ s : ℝ, M < s ∧ (s : Angle) = (a : Angle) ∧ ((√2 * s : ℝ) : Angle) ∈ U := by
  let p := 2 * π
  have hp : 0 < p := Real.two_pi_pos
  let d := √2 * p
  have hd : DenseRange (fun n : ℕ => n • (d : Angle)) := by
    let factP : Fact (0 < p) := ⟨hp⟩
    change DenseRange (fun n : ℕ => n • (d : AddCircle p))
    apply denseRange_zsmul_iff_nsmul.mp
    change DenseRange (fun n : ℤ => n • (d : AddCircle p))
    rw [AddCircle.denseRange_zsmul_coe_iff]
    unfold d
    rw [mul_div_cancel_right₀ _ hp.ne']
    exact irrational_sqrt_two
  obtain ⟨k, hk⟩ := exists_nat_gt ((M - a) / p)
  let c := a + k * p
  have hc : M < c := by unfold c; linarith [(div_lt_iff₀ hp).mp hk]
  let b : Angle := ↑(√2 * c)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨n, hn⟩ := hd.exists_mem_open (hU.preimage (show
      Continuous (fun z : Angle => b + z) by fun_prop)) ⟨y - b, by simpa using hy⟩
  refine ⟨c + n * p, hc.trans_le (le_add_of_nonneg_right (by positivity)), ?_, ?_⟩
  · simp only [c, Angle.coe_add, Angle.natCast_mul_eq_nsmul, p, Angle.coe_two_pi,
      smul_zero, add_zero]
  · rw [show √2 * (c + (n:ℝ) * p) = √2 * c + n * d by unfold d; ring,
      Angle.coe_add, Angle.natCast_mul_eq_nsmul]
    exact hn

def angles (a b : Angle) : State := ![2 + a.cos, 2 + a.sin, 2 + b.cos, 2 + b.sin]

lemma angles_cont (a : Angle) : Continuous (angles a) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [angles] <;> first | exact continuous_const |
    exact continuous_const.add Angle.continuous_cos |
    exact continuous_const.add Angle.continuous_sin

lemma line_angle (s : ℝ) : line 0 0 s = angles s ((√2 * s : ℝ) : Angle) := by
  simp [line, point, angles]

lemma pos_dense {x : State} (hx : x ∈ A) {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ s > M, dist (line 0 0 s) x < δ := by
  obtain ⟨a, b, rfl⟩ := A_rep hx
  have he : angles a b = point a b := by simp [angles, point]
  obtain ⟨s, hs, ha, hb⟩ := visit a M _ (isOpen_ball.preimage (angles_cont a))
    ⟨(b : Angle), show angles a b ∈ ball (point a b) δ by rw [he]; exact mem_ball_self hδ⟩
  refine ⟨s, hs, ?_⟩
  rw [line_angle, ha]
  exact hb

lemma neg_dense {x : State} (hx : x ∈ A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s < 0, dist (line 0 0 s) x < δ := by
  obtain ⟨a, b, rfl⟩ := A_rep hx
  have he : angles a (- -(b : Angle)) = point a b := by simp [angles, point]
  obtain ⟨s, hs, ha, hb⟩ := visit (-a) 0 _
    (isOpen_ball.preimage ((angles_cont a).comp continuous_neg))
    ⟨-(b : Angle), show angles a (- -(b : Angle)) ∈ ball (point a b) δ by
      rw [he]; exact mem_ball_self hδ⟩
  refine ⟨-s, neg_lt_zero.mpr hs, ?_⟩
  rw [line_angle, Angle.coe_neg, ha, Angle.coe_neg, neg_neg, mul_neg, Angle.coe_neg]
  exact hb

/- 过原点的这条直线上，只有参数为零时角速度才为零。 -/
lemma speed_zero : speed 0 0 0 = 0 := by simp [speed, spin, line, point]

lemma speed_pos {s : ℝ} (hs : s ≠ 0) : 0 < speed 0 0 s := by
  apply mul_pos (factor_pos (A_sub_K (line_mem _ _ _)))
  have aux : 0 < sin s ^ 2 + sin (√2 * s) ^ 2 := by
    by_contra! h
    have h₁ : sin s = 0 := by nlinarith [sq_nonneg (sin (√2 * s))]
    have h₂ : sin (√2 * s) = 0 := by nlinarith [sq_nonneg (sin s)]
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h₁
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h₂
    have hm0 : (m : ℝ) ≠ 0 := by intro he; rw [he, zero_mul] at hm; exact hs hm.symm
    apply irrational_sqrt_two.ne_rational n m
    apply (eq_div_iff hm0).mpr
    apply mul_right_cancel₀ Real.pi_pos.ne'
    rw [mul_assoc, hm, hn]
  simpa [spin, line, point] using aux

variable {u : ℝ → ℝ}

lemma clock_mono (hd : ∀ t, HasDerivAt u (speed 0 0 (u t)) t) : Monotone u := by
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  by_cases he : u t = 0
  · rw [he, speed_zero]
  · exact (speed_pos he).le

lemma bounded_stop (hd : ∀ t, HasDerivAt u (speed 0 0 (u t)) t)
    (hb : BddAbove (range u)) : (⨆ t, u t) = 0 := by
  let S := ⨆ t, u t
  change S = 0
  by_contra hs
  have ht : Tendsto u atTop (𝓝 S) := tendsto_atTop_ciSup (clock_mono hd) hb
  let c := speed 0 0 S / 2
  have hc : 0 < c := half_pos (speed_pos hs)
  have he : ∀ᶠ t in atTop, c < speed 0 0 (u t) :=
    (((speed_smooth 0 0).continuous.tendsto S).comp ht).eventually
      (lt_mem_nhds (half_lt_self (speed_pos hs)))
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  have hdif : Differentiable ℝ u := fun t => (hd t).differentiableAt
  have hbound (t : ℝ) : u t ≤ S := le_ciSup hb t
  let z := (S - u T + 1) / c
  have hz : 0 ≤ z := div_nonneg (by linarith [hbound T]) hc.le
  have hest := (convex_Ici T).mul_sub_le_image_sub_of_le_deriv
    hdif.continuous.continuousOn hdif.differentiableOn (C := c)
    (fun t h => by rw [(hd t).deriv]; exact (hT t (interior_subset h)).le)
    T (mem_Ici.mpr le_rfl) (T + z) (mem_Ici.mpr (le_add_of_nonneg_right hz)) (le_add_of_nonneg_right hz)
  have hcz : c * z = S - u T + 1 := mul_div_cancel₀ _ hc.ne'
  linarith [hbound (T + z)]

lemma positive_dense (hd : ∀ t, HasDerivAt u (speed 0 0 (u t)) t) (hu : 0 < u 0)
    (T : ℝ) : closure ((line 0 0 ∘ u) '' Ici T) = A := by
  refine Subset.antisymm (closure_minimal (image_subset_iff.mpr fun t _ => line_mem _ _ _)
    A_compact.isClosed) ?_
  have hu' : ¬ BddAbove (range u) := by
    intro hb
    exact hu.not_ge ((le_ciSup hb 0).trans_eq (bounded_stop hd hb))
  intro x hx
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨s, hs, he⟩ := pos_dense hx hδ (u T)
  obtain ⟨y, ⟨t, rfl⟩, hy⟩ := not_bddAbove_iff.mp hu' s
  have htt : T ≤ t := le_of_not_gt (fun h => by linarith [clock_mono hd h.le])
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc htt hc.continuousOn
    (show s ∈ Icc (u T) (u t) from ⟨hs.le, hy.le⟩)
  exact ⟨line 0 0 s, ⟨w, hw.1, by simp [hw']⟩, by rwa [dist_comm]⟩

lemma negative_stop (hd : ∀ t, HasDerivAt u (speed 0 0 (u t)) t) (hu : u 0 < 0) :
    Tendsto (line 0 0 ∘ u) atTop (𝓝 (line 0 0 0)) := by
  have hb : BddAbove (range u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_contra! h
    have htt : 0 ≤ t := le_of_not_gt (fun h' => by linarith [clock_mono hd h'.le])
    have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    obtain ⟨w, _, hw⟩ := intermediate_value_Icc htt hc.continuousOn
      (show (0 : ℝ) ∈ Icc (u 0) (u t) from ⟨hu.le, h.le⟩)
    have hzero (s : ℝ) : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (speed 0 0 0) s := by
      rw [speed_zero]
      exact hasDerivAt_const _ _
    have he := unique (speed_smooth 0 0) hd hzero (u := w) hw
    exact hu.ne (congrFun he 0)
  have ht := tendsto_atTop_ciSup (clock_mono hd) hb
  rw [bounded_stop hd hb] at ht
  exact ((line_smooth 0 0).continuous.tendsto 0).comp ht

/- 在任意相对邻域内分别选取正、负参数的初值。前者反复接近环面的远端，
后者收敛于静止点，故两条轨道在任意晚的时段仍能分离。 -/
lemma sensitivity : Sensitive F A := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro x hx δ hδ
  obtain ⟨s, hs, hsx⟩ := pos_dense hx hδ 0
  obtain ⟨r, hr, hrx⟩ := neg_dense hx hδ
  obtain ⟨f, f0, fd⟩ := clock_flow 0 0 s
  obtain ⟨g, g0, gd⟩ := clock_flow 0 0 r
  let α := line 0 0 ∘ f
  let β := line 0 0 ∘ g
  have hα : OrbitIn F A α := trace_orbit fd
  have hβ : OrbitIn F A β := trace_orbit gd
  let y := point π 0
  let z := line 0 0 0
  have hyz : 2 ≤ dist y z := by
    apply le_trans _ (dist_le_pi_dist y z 0)
    norm_num [y, z, line, point, Real.dist_eq]
  have sep (T : ℝ) : ∃ t ≥ T, 1 < dist (α t) (β t) := by
    have ht : Tendsto β atTop (𝓝 z) := negative_stop gd (g0.trans_lt hr)
    obtain ⟨S, hS⟩ := eventually_atTop.1 (ht.eventually
      (ball_mem_nhds z (by norm_num : (0:ℝ) < 1/2)))
    have hy : y ∈ closure (α '' Ici (max S T)) := by
      rw [positive_dense fd (hs.trans_eq f0.symm)]
      exact point_mem _ _
    obtain ⟨_, ⟨t, ht, rfl⟩, hty⟩ := Metric.mem_closure_iff.mp hy (1/2) (by norm_num)
    obtain ⟨htS, htT⟩ := max_le_iff.mp (mem_Ici.mp ht)
    have htz : dist (β t) z < 1/2 := hS t htS
    exact ⟨t, htT, by linarith [dist_triangle y (α t) z, dist_triangle (α t) (β t) z]⟩
  refine ⟨α, β, hα, hβ, ?_, by simpa [α, f0] using hsx,
    by simpa [β, g0] using hrx, sep⟩
  intro heq
  have he := unique Fsmooth (fun t => solve_iff.mp (hα t).1)
    (fun t => solve_iff.mp (hβ t).1) heq
  obtain ⟨t, _, ht⟩ := sep 0
  norm_num [he] at ht

/- 先用紧支撑向量场得到全局解。能量单调不增，故从吸引邻域出发的轨道
在所有非负时刻都处于截断函数等于 1 的区域，满足原多项式方程。 -/
def cut : ContDiffBump (0 : State) := ⟨4, 5, by norm_num, by norm_num⟩
def W (x : State) := cut x • V x

lemma Wsmooth : ContDiff ℝ 1 W := cut.contDiff.smul Fsmooth

lemma Wfull {x : State} (hx : x ∈ K) : cut x = 1 :=
  cut.one_of_mem_closedBall (K_ball hx)

lemma W_flow (x : State) : ∃ f : ℝ → State, f 0 = x ∧ ∀ t, HasDerivAt f (W (f t)) t := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : State) cut.rOut).exists_bound_of_continuousOn
    Wsmooth.continuous.continuousOn
  refine completeFlow Wsmooth (L := max L 0) ?_ x
  intro y
  rcases le_total (dist y 0) cut.rOut with hy | hy
  · exact (hL y hy).trans (le_max_left _ _)
  · rw [W, cut.zero_of_le_dist hy, zero_smul, norm_zero]
    exact le_max_right _ _

def loss (x : State) : ℝ :=
  4 * cut x * factor x * (r₁ x * (r₁ x - 1)^2 + r₂ x * (r₂ x - 1)^2)

lemma loss_cont : Continuous loss := by
  have hc : Continuous cut := cut.contDiff.continuous (n := 1)
  unfold loss factor r₁ r₂ rad
  fun_prop

lemma loss_nn (x : State) : 0 ≤ loss x := by
  have hc := cut.nonneg' x
  unfold loss factor r₁ r₂ rad
  positivity

lemma loss_pos {x : State} (hx : x ∈ K) (he : 0 < energy x) : 0 < loss x := by
  obtain ⟨⟨hr, _⟩, hs, _⟩ := small_radii hx
  unfold loss
  rw [Wfull hx]
  refine mul_pos (mul_pos (by norm_num) (factor_pos hx)) ?_
  unfold energy at he
  rcases lt_or_ge 0 ((r₁ x - 1)^2) with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos hr h) (mul_nonneg hs.le (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hr.le (sq_nonneg _)) (mul_pos hs (by linarith))

lemma radial {x y : ℝ → ℝ} {t c m w : ℝ}
    (hx : HasDerivAt x (c * (m * ((1 - rad (x t) (y t)) * (x t - 2) - w * (y t - 2)))) t)
    (hy : HasDerivAt y (c * (m * ((1 - rad (x t) (y t)) * (y t - 2) + w * (x t - 2)))) t) :
    HasDerivAt (fun s => rad (x s) (y s))
      (2*c*m*(1 - rad (x t) (y t))*rad (x t) (y t)) t := by
  convert ((hx.sub_const 2).fun_pow 2).fun_add ((hy.sub_const 2).fun_pow 2) using 1 <;> try rfl
  simp [rad]
  ring

lemma energy_deriv {f : ℝ → State} {t : ℝ} (hd : HasDerivAt f (W (f t)) t) :
    HasDerivAt (energy ∘ f) (-loss (f t)) t := by
  have h := hasDerivAt_pi.mp hd
  have h₁ := radial (x := fun s => f s 0) (y := fun s => f s 1)
    (c := cut (f t)) (m := factor (f t)) (w := spin (f t)) (h 0) (h 1)
  have h₂ := radial (x := fun s => f s 2) (y := fun s => f s 3)
    (c := cut (f t)) (m := factor (f t)) (w := √2 * spin (f t)) (h 2) (h 3)
  convert ((h₁.sub_const 1).fun_pow 2).fun_add ((h₂.sub_const 1).fun_pow 2) using 1 <;> try rfl
  simp [loss, r₁, r₂]
  ring

lemma decreasing {f : ℝ → State} (hd : ∀ t, HasDerivAt f (W (f t)) t) :
    Antitone (energy ∘ f) := by
  apply antitone_of_deriv_nonpos (fun t => (energy_deriv (hd t)).differentiableAt)
  intro t
  rw [(energy_deriv (hd t)).deriv]
  exact neg_nonpos.mpr (loss_nn _)

lemma stays {f : ℝ → State} (hd : ∀ t, HasDerivAt f (W (f t)) t)
    (h0 : f 0 ∈ K) {t : ℝ} (ht : 0 ≤ t) : f t ∈ K :=
  (decreasing hd ht).trans h0

lemma attracted (B : Set State) (hB : IsOpen B) (hAB : A ⊆ B) :
    ∀ᶠ t : ℝ in atTop, ∀ f : ℝ → State, (∀ s, HasDerivAt f (W (f s)) s) →
      f 0 ∈ K → f t ∈ B := by
  by_cases h : (K ∩ Bᶜ).Nonempty
  · obtain ⟨y, hy, hmin⟩ := (K_compact.inter_right hB.isClosed_compl).exists_isMinOn
      h eCont.continuousOn
    have hypos : 0 < energy y := by
      have hyne : energy y ≠ 0 := fun he => hy.2 (hAB he)
      exact lt_of_le_of_ne (by unfold energy; positivity) hyne.symm
    let D := K ∩ {x | energy y ≤ energy x}
    have hD : IsCompact D := K_compact.inter_right (isClosed_le continuous_const eCont)
    obtain ⟨w, hw, hwmin⟩ := hD.exists_isMinOn ⟨y, hy.1, le_refl (energy y)⟩ loss_cont.continuousOn
    have hwpos := loss_pos hw.1 (hypos.trans_le hw.2)
    filter_upwards [eventually_ge_atTop (1 / loss w), eventually_ge_atTop 0] with t hwt ht
    intro f hd h0
    by_contra hn
    have he : energy y ≤ energy (f t) := hmin ⟨stays hd h0 ht, hn⟩
    have hdiff : Differentiable ℝ (energy ∘ f) :=
      fun s => (energy_deriv (hd s)).differentiableAt
    have hle (s : ℝ) (hs : s ∈ interior (Icc 0 t)) :
        deriv (energy ∘ f) s ≤ -loss w := by
      rw [(energy_deriv (hd s)).deriv]
      have hs' : s ∈ Icc 0 t := interior_subset hs
      exact neg_le_neg (hwmin (show f s ∈ D from
        ⟨stays hd h0 hs'.1, he.trans (decreasing hd hs'.2)⟩))
    have hest := (convex_Icc (0:ℝ) t).image_sub_le_mul_sub_of_deriv_le
      hdiff.continuous.continuousOn hdiff.differentiableOn hle
      0 (left_mem_Icc.mpr ht) t (right_mem_Icc.mpr ht) ht
    change energy (f 0) ≤ 1 / 4 at h0
    simp only [Function.comp_apply] at hest
    linarith [(div_le_iff₀ hwpos).mp hwt]
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    intro f hd h0
    by_contra hn
    exact h ⟨f t, stays hd h0 ht, hn⟩

lemma attraction : Attractor F A := by
  choose φ h0 hd using W_flow
  let U := {x : State | energy x < 1/4}
  have hU : U ⊆ K := fun x hx => (show energy x < 1/4 from hx).le
  refine ⟨A_compact, invariant, U, φ, isOpen_lt eCont continuous_const, ?_, ?_, ?_⟩
  · intro x hx
    change energy x < 1 / 4
    rw [show energy x = 0 from hx]
    norm_num
  · intro x hx
    refine ⟨h0 x, fun t ht => solve_iff.mpr ?_⟩
    have hK := stays (hd x) (by rw [h0]; exact hU hx) ht
    have he := hd x t
    rwa [W, Wfull hK, one_smul] at he
  · intro B hB hAB
    filter_upwards [attracted B hB hAB] with t ht
    intro x hx
    exact ht (φ x) (hd x) (by rw [h0]; exact hU hx)

lemma P_nonzero : P ≠ 0 := by
  intro he
  have h := evalP (fun _ => 2)
  norm_num [he, factor, energy, r₁, r₂, rad] at h

lemma P_zero {x : State} (hx : x ∈ A) : eval x P = 0 := by
  rw [evalP, show energy x = 0 from hx, mul_zero]

lemma common_variables (i : Fin 4) : X i ∣ P ∧ ∀ j, X i ∣ F j := by
  have h : (X i : Poly) ∣ X 0 * X 1 * X 2 * X 3 := by
    fin_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have hd : X i ∣ factor (X : Fin 4 → Poly) := dvd_pow h (by decide : 2 ≠ 0)
  unfold P F field
  exact ⟨dvd_mul_of_dvd_left hd _, fun _ => dvd_mul_of_dvd_left hd _⟩

lemma varies (i : Fin 4) : ∃ x ∈ A, ∃ y ∈ A, x i ≠ y i := by
  refine ⟨point 0 0, point_mem _ _, point (π/2) (π/2), point_mem _ _, ?_⟩
  fin_cases i <;> norm_num [point]

end TorusFlow

open TorusFlow

theorem OMA.solution : type_of% @OMA.S_mo_451001_c2.main := by
  obtain ⟨u, hu, hd⟩ := clock_flow 0 0 1
  refine ⟨F, A, line 0 0 ∘ u, P, attraction, sensitivity, trace_orbit hd,
    positive_dense hd (by rw [hu]; exact zero_lt_one), P_nonzero, ?_,
    fun _ hx => P_zero hx, common_variables, fun _ hx i => (coords (A_sub_K hx) i).1, varies⟩
  exact fun t => P_zero (line_mem _ _ _)


import OMAStatements.S_wp_eden_s_conjecture_c2

/-!
三维反例。吸引子是匀速旋转的闭圆盘，圆盘上所有轨道均 Lyapunov 稳定。
设 b 为 Real.smoothTransition，场在 ℂ × ℝ 的坐标 (w,z) 中满足
  w' = (i - b(|w|² - 4)) w
  z' = -(b(1 - |w|²) + b(z²)) z。
两个阻尼系数有界，先对收缩因子的负对数解常微分方程，得到完备流。
在吸引子 |w| ≤ 2、z = 0 上，每个正时间的指数为 0、0、-b(1 - |w|²)。
唯一平衡点的局部维数为二，半径一的稳定周期轨道上达到最大值三。
-/

open OMA.S_wp_eden_s_conjecture_c2 Filter Set Metric
open scoped Topology NNReal
noncomputable section
namespace RotDisk

/- 在紧时间区间上用两条轨迹的紧像取得共同的 Lipschitz 常数。 -/
lemma uniqueI {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : ContDiff ℝ 1 F) {f g : ℝ → E} {a b o : ℝ}
    (ho : o ∈ Ioo a b) (cf : ContinuousOn f (Icc a b)) (cg : ContinuousOn g (Icc a b))
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (F (f t)) t)
    (dg : ∀ t ∈ Ioo a b, HasDerivAt g (F (g t)) t)
    (he : f o = g o) : EqOn f g (Icc a b) := by
  have hc := (isCompact_Icc.image_of_continuousOn cf).union
    (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hF.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ =>
    f '' Icc a b ∪ g '' Icc a b) (fun _ _ => hL) ho cf df
    (fun t ht => Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩) cg dg
    (fun t ht => Or.inr ⟨t, Ioo_subset_Icc_self ht, rfl⟩) he

lemma unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : ContDiff ℝ 1 F) {f g : ℝ → E} {o : ℝ}
    (df : ∀ t, HasDerivAt f (F (f t)) t) (dg : ∀ t, HasDerivAt g (F (g t)) t)
    (he : f o = g o) : f = g := by
  funext t
  have ht : o ∈ Ioo (min o t - 1) (max o t + 1) := by simp only [mem_Ioo]; grind
  exact uniqueI hF ht
    (continuous_iff_continuousAt.mpr fun s => (df s).continuousAt).continuousOn
    (continuous_iff_continuousAt.mpr fun s => (dg s).continuousAt).continuousOn
    (fun s _ => df s) (fun s _ => dg s) he (show t ∈ _ by simp only [mem_Icc]; grind)

/-- 有界的对数收缩速率给出全实时间解。 -/
lemma globalODE {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (bd : ∀ x, ‖F x‖ ≤ 2) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧ ∀ t, HasDerivAt u (F (u t)) t := by
  have loc (r : ℝ) (hr : 0 < r) : ∃ u : ℝ → ℝ, u 0 = 0 ∧ ContinuousOn u (Icc (-r) r) ∧
      ∀ t ∈ Ioo (-r) r, HasDerivAt u (F (u t)) t := by
    let R : ℝ≥0 := ⟨2*r, by positivity⟩
    obtain ⟨L,hL⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall (0 : ℝ) R) (isCompact_closedBall _ _)
    let o : Icc (-r) r := ⟨0, by constructor <;> linarith⟩
    have h : IsPicardLindelof (fun _ => F) o 0 R 0 2 L :=
      ⟨fun _ _ => hL, fun _ _ => continuousOn_const, fun _ _ x _ => by simpa using bd x,
        by simp [o,R]; exact le_rfl⟩
    obtain ⟨u,hu,du⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u, hu, fun t ht => (du t ht).continuousWithinAt,
      fun t ht => (du t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hu cu du using loc
  have pos (t : ℝ) : 0 < |t| + 1 := by positivity
  let v := fun t => u (|t|+1) (pos t) t
  refine ⟨v, hu _ _, fun t => ?_⟩
  have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) := abs_lt.mp (by linarith)
  have hv : v =ᶠ[𝓝 t] u (|t|+1) (pos t) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs' : s ∈ Ioo (-(|s|+1)) (|s|+1) := abs_lt.mp (by linarith)
    have glue (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
        (hsa : s ∈ Ioo (-a) a) : u a ha s = u b hb s := by
      exact uniqueI hF (show (0 : ℝ) ∈ Ioo (-a) a from ⟨neg_neg_of_pos ha,ha⟩)
        (cu a ha) ((cu b hb).mono (Icc_subset_Icc (neg_le_neg hab) hab))
        (du a ha) (fun x hx => du b hb x (Ioo_subset_Ioo (neg_le_neg hab) hab hx))
        ((hu a ha).trans (hu b hb).symm) (Ioo_subset_Icc_self hsa)
    rcases le_total (|s|+1) (|t|+1) with h | h
    · exact glue _ _ (pos s) (pos t) h hs'
    · exact (glue _ _ (pos t) (pos s) h hs).symm
  rw [hv.eq_of_nhds]
  exact (du _ (pos t) t ht).congr_of_eventuallyEq hv

open Real (smoothTransition)
abbrev b := smoothTransition
lemma cb : ContDiff ℝ 1 b := Real.smoothTransition.contDiff (n := 1)

/-- 若初始模长为 x，随时间变为 exp(-s) x，则 s 的导数为 rate。 -/
def rate (a R x s : ℝ) : ℝ :=
  b a + b ((Real.exp (-s) * x)^2 - R^2)

lemma cr (a R x : ℝ) : ContDiff ℝ 1 (rate a R x) := by
  unfold rate
  exact contDiff_const.add (cb.comp (by fun_prop : ContDiff ℝ 1
    (fun s : ℝ => (Real.exp (-s) * x)^2 - R^2)))

open Real.smoothTransition (nonneg le_one monotone zero_of_nonpos pos_of_pos)
lemma solve (a R x : ℝ) : ∃ u : ℝ → ℝ, u 0 = 0 ∧ ∀ t, HasDerivAt u (rate a R x (u t)) t := by
  apply globalODE (cr a R x)
  intro s
  unfold rate b
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (nonneg _) (nonneg _))]
  exact (add_le_add (le_one _) (le_one _)).trans (by norm_num)

def u (a R x : ℝ) := (solve a R x).choose
lemma u0 (a R x : ℝ) : u a R x 0 = 0 := (solve a R x).choose_spec.1
lemma du (a R x t : ℝ) : HasDerivAt (u a R x) (rate a R x (u a R x t)) t :=
  (solve a R x).choose_spec.2 t

def m (a R x t : ℝ) := Real.exp (-u a R x t)
lemma mp (a R x t : ℝ) : 0 < m a R x t := Real.exp_pos _
lemma um (a R x : ℝ) : Monotone (u a R x) := by
  apply monotone_of_deriv_nonneg (fun t => (du a R x t).differentiableAt)
  intro t
  rw [(du a R x t).deriv]
  exact add_nonneg (nonneg _) (nonneg _)
lemma mm (a R x : ℝ) : Antitone (m a R x) :=
  fun _ _ h => Real.exp_le_exp.mpr (neg_le_neg (um a R x h))
lemma m0 (a R x : ℝ) : m a R x 0 = 1 := by simp [m,u0]
lemma ml (a R x : ℝ) {t : ℝ} (ht : 0 ≤ t) : m a R x t ≤ 1 :=
  (mm a R x ht).trans_eq (m0 a R x)

lemma stuck {R x t : ℝ} (h : (m 0 R x t * x)^2 ≤ R^2) :
    ∀ s, m 0 R x s = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun _ : ℝ => u 0 R x t) (rate 0 R x (u 0 R x t)) s := by
    have hh : rate 0 R x (u 0 R x t) = 0 := by
      exact add_eq_zero_iff_of_nonneg (nonneg _) (nonneg _) |>.mpr
        ⟨Real.smoothTransition.zero, zero_of_nonpos (sub_nonpos.mpr h)⟩
    rw [hh]
    exact hasDerivAt_const _ _
  have he := unique (cr 0 R x) (du 0 R x) hd (o := t) rfl
  intro s
  have eq := (congrFun he s).trans (congrFun he 0).symm
  unfold m
  rw [eq,u0,neg_zero,Real.exp_zero]

lemma fixed {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 2) (t : ℝ) : m 0 2 x t = 1 :=
  stuck (t := 0) (by rw [m0,one_mul]; nlinarith) t

lemma mean {a R x t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Ioo 0 t, u a R x t = (b a + b ((m a R x s * x)^2 - R^2)) * t := by
  have hc : Continuous (u a R x) := continuous_iff_continuousAt.mpr fun s =>
    (du a R x s).continuousAt
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope (u a R x)
    (fun s => rate a R x (u a R x s)) ht hc.continuousOn (fun s _ => du a R x s)
  rw [u0, sub_zero, sub_zero, eq_div_iff ht.ne'] at h
  exact ⟨s,hs,h.symm⟩

/-- 由中值定理给出模长进入 R + ε 内部的统一时间估计。 -/
lemma small {a R x t : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ R) (ht : 0 < t) {ε : ℝ} (he : 0 < ε)
    (hb : x < ε * (b (ε^2) * t)) : m a R x t * x < R + ε := by
  by_contra! h
  obtain ⟨s,hs,hu⟩ := mean (a := a) (R := R) (x := x) ht
  have hh := h.trans (mul_le_mul_of_nonneg_right (mm a R x hs.2.le) hx)
  have h1 : ε^2 ≤ (m a R x s * x)^2 - R^2 := by
    nlinarith [sq_le_sq₀ (by linarith : 0 ≤ R + ε) (by linarith : 0 ≤ m a R x s * x) |>.mpr hh]
  have h2 : b (ε^2) * t ≤ u a R x t := by
    rw [hu]
    exact mul_le_mul_of_nonneg_right
      ((Real.smoothTransition.monotone h1).trans (le_add_of_nonneg_left (nonneg _))) ht.le
  have h3 : ε ≤ m a R x t * x := by linarith
  rw [m, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)] at h3
  have h4 := Real.add_one_le_exp (u a R x t)
  exact hb.not_ge ((mul_le_mul_of_nonneg_left (by linarith : b (ε^2) * t ≤
    Real.exp (u a R x t)) he.le).trans h3)

abbrev P := ℂ × ℝ

def A (p : P) : ℝ := 1 - ‖p.1‖^2
def B (p : P) : ℝ := b (‖p.1‖^2 - 2^2)
def C (p : P) : ℝ := b (A p) + b (p.2^2)
def F (p : P) : P := ((Complex.I - (B p : ℂ)) * p.1, -C p * p.2)
def rot (t : ℝ) := Complex.exp (t * Complex.I)
def φ (t : ℝ) (p : P) : P :=
  (rot t * (m 0 2 ‖p.1‖ t : ℂ) * p.1, m (A p) 0 ‖p.2‖ t * p.2)

lemma ca : ContDiff ℝ 1 A :=
  contDiff_const.sub ((contDiff_fst : ContDiff ℝ 1 (fun p : P => p.1)).norm_sq ℝ)

lemma cF : ContDiff ℝ 1 F := by
  have hb : ContDiff ℝ 1 B :=
    cb.comp (((contDiff_fst : ContDiff ℝ 1 (fun p : P => p.1)).norm_sq ℝ).sub contDiff_const)
  have hc : ContDiff ℝ 1 C := (cb.comp ca).add
    (cb.comp ((contDiff_snd : ContDiff ℝ 1 (fun p : P => p.2)).pow 2))
  exact ((contDiff_const.sub (Complex.ofRealCLM.contDiff.comp hb)).mul contDiff_fst).prodMk
    (hc.neg.mul contDiff_snd)

lemma nr (t : ℝ) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

lemma n1 (t : ℝ) (p : P) : ‖(φ t p).1‖ = m 0 2 ‖p.1‖ t * ‖p.1‖ := by
  simp only [φ,norm_mul,nr,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mp _ _ _ _)]

lemma n2 (t : ℝ) (p : P) : ‖(φ t p).2‖ = m (A p) 0 ‖p.2‖ t * ‖p.2‖ := by
  change ‖m _ _ _ _ * p.2‖ = _
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (mp _ _ _ _)]

lemma invA (t : ℝ) (p : P) : b (A (φ t p)) = b (A p) := by
  unfold A
  rw [n1]
  by_cases h : (m 0 2 ‖p.1‖ t * ‖p.1‖)^2 ≤ (2:ℝ)^2
  · rw [stuck h t,one_mul]
  have h' : 2 < ‖p.1‖ := by
    by_contra! hn
    rw [fixed (norm_nonneg _) hn t, one_mul] at h
    nlinarith [norm_nonneg p.1]
  exact (zero_of_nonpos (by linarith)).trans (zero_of_nonpos (by nlinarith)).symm

lemma dm (a R x t : ℝ) :
    HasDerivAt (m a R x) (m a R x t * -(b a + b ((m a R x t * x)^2 - R^2))) t :=
  (du a R x t).neg.exp

lemma dr (t : ℝ) : HasDerivAt rot (rot t * Complex.I) t := by
  simpa [rot] using! (((hasDerivAt_id' t).ofReal_comp.mul_const Complex.I).cexp)

lemma dφ (p : P) (t : ℝ) : HasDerivAt (fun s => φ s p) (F (φ t p)) t := by
  have hw : HasDerivAt (m 0 2 ‖p.1‖) (m 0 2 ‖p.1‖ t * -B (φ t p)) t := by
    simpa only [B,n1,b,Real.smoothTransition.zero,zero_add] using dm 0 2 ‖p.1‖ t
  have hz : HasDerivAt (m (A p) 0 ‖p.2‖) (m (A p) 0 ‖p.2‖ t * -C (φ t p)) t := by
    have eq : (φ t p).2 ^ 2 = (m (A p) 0 ‖p.2‖ t * ‖p.2‖)^2 := by
      rw [← n2,Real.norm_eq_abs,sq_abs]
    unfold C
    rw [invA, eq]
    simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] using
      dm (A p) 0 ‖p.2‖ t
  convert! ((((dr t).mul hw.ofReal_comp).mul_const p.1).prodMk (hz.mul_const p.2)) using 1
  ext1
  · change (Complex.I - (B (φ t p) : ℂ)) * (rot t * ↑(m 0 2 ‖p.1‖ t) * p.1) = _
    simp only [Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  · change -C (φ t p) * (m (A p) 0 ‖p.2‖ t * p.2) = _
    ring

lemma phi0 (p : P) : φ 0 p = p := by simp [φ,rot,m0]

lemma addφ (s t : ℝ) (p : P) : φ (s+t) p = φ s (φ t p) := by
  have hd (r : ℝ) : HasDerivAt (fun v => φ (v+t) p) (F (φ (r+t) p)) r := by
    exact (dφ p (r+t)).comp_add_const r t
  exact congrFun (unique cF hd (dφ (φ t p)) (o := 0) (by simp [phi0])) s

def K : Set P := {p | ‖p.1‖ ≤ 2 ∧ p.2 = 0}

lemma inside {p : P} (hp : ‖p.1‖ ≤ 2) (t : ℝ) : (φ t p).1 = rot t * p.1 := by
  simp [φ, fixed (norm_nonneg _) hp]

lemma invK {p : P} (hp : p ∈ K) (t : ℝ) : φ t p ∈ K := by
  constructor
  · rw [inside hp.1,norm_mul,nr,one_mul]
    exact hp.1
  · simp [φ,hp.2]

lemma compactK : IsCompact K := by
  have e : K = (closedBall (0 : ℂ) 2) ×ˢ ({0} : Set ℝ) := by
    ext p
    simp [K,mem_closedBall]
  rw [e]
  exact (isCompact_closedBall _ _).prod isCompact_singleton

lemma nearDisk (w : ℂ) {ε : ℝ} (he : 0 < ε) (hw : ‖w‖ < 2 + ε) :
    ∃ v : ℂ, ‖v‖ ≤ 2 ∧ dist w v < ε := by
  by_cases h : ‖w‖ ≤ 2
  · exact ⟨w,h,by simpa using he⟩
  have h0 : 0 < ‖w‖ := by linarith
  have heq : 2 / ‖w‖ * ‖w‖ = 2 := div_mul_cancel₀ _ h0.ne'
  have hd : 0 ≤ 1 - 2 / ‖w‖ := sub_nonneg.mpr ((div_le_iff₀ h0).mpr (by linarith))
  refine ⟨(2 / ‖w‖) • w, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),heq]
  · rw [dist_eq_norm_sub]
    nth_rw 1 [← one_smul ℝ w]
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,sub_mul,heq]
    linarith

lemma attractor : IsGlobalAttractor φ K := by
  refine ⟨⟨(0,0),by norm_num [K]⟩,compactK,?_,?_⟩
  · intro t _
    exact Subset.antisymm (image_subset_iff.mpr fun _ h => invK h t)
      (fun p hp => ⟨φ (-t) p, invK hp _, by rw [← addφ,add_neg_cancel,phi0]⟩)
  intro D hD ε he
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball (0 : P)).mp hD
  have hb : 0 < b (ε^2) := pos_of_pos (by positivity)
  refine ⟨max 1 (r / (ε * b (ε^2))), fun t ht p hp => ?_⟩
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one (le_of_max_le_left ht)
  have hn : ‖p‖ < ε * (b (ε^2) * t) := by
    have hr' := mem_ball.mp (hr hp)
    rw [dist_zero_right] at hr'
    apply hr'.trans_le
    rw [← mul_assoc, mul_comm _ t]
    exact (div_le_iff₀ (by positivity)).mp (le_of_max_le_right ht)
  have hw : ‖(φ t p).1‖ < 2 + ε := by
    rw [n1]
    exact small (norm_nonneg _) (by norm_num) ht' he ((norm_fst_le p).trans_lt hn)
  have hz : ‖(φ t p).2‖ < ε := by
    rw [n2]
    simpa only [zero_add] using small (a := A p) (norm_nonneg p.2) (R := 0)
      le_rfl ht' he ((norm_snd_le p).trans_lt hn)
  obtain ⟨v,hv,hd⟩ := nearDisk _ he hw
  exact ⟨(v,0),⟨hv,rfl⟩, by rw [Prod.dist_eq]; exact max_lt hd (by simpa using hz)⟩

lemma dist_rot (t : ℝ) (x y : ℂ) : dist (rot t * x) (rot t * y) = dist x y := by
  rw [dist_eq_norm_sub,← mul_sub,norm_mul,nr,one_mul,dist_eq_norm_sub]

lemma shiftDist (p : P) {t : ℝ} (ht : 0 ≤ t) :
    dist (φ t p).1 (rot t * p.1) = ‖p.1‖ - ‖(φ t p).1‖ := by
  rw [n1]
  change dist (rot t * (m 0 2 ‖p.1‖ t : ℂ) * p.1) _ = _
  rw [mul_assoc,dist_rot,dist_comm,dist_eq_norm_sub,← one_sub_mul,norm_mul,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (ml _ _ _ ht)),sub_mul,one_mul]

lemma stable {p : P} (hp : p ∈ K) : Stable φ p := by
  intro ε he
  refine ⟨ε/2,by positivity,?_⟩
  rintro y ⟨s,hs⟩ t ht
  refine ⟨t+s,?_⟩
  rw [addφ]
  have hx := invK hp s
  generalize φ s p = x at hs hx ⊢
  rw [Prod.dist_eq,max_lt_iff] at hs ⊢
  constructor
  · have hdiff : ‖y.1‖ - ‖(φ t y).1‖ ≤ dist y.1 x.1 := by
      by_cases h : ‖(φ t y).1‖ ≤ 2
      · have hh : (m 0 2 ‖y.1‖ t * ‖y.1‖)^2 ≤ (2:ℝ)^2 := by
          rw [← n1]
          nlinarith [norm_nonneg (φ t y).1]
        rw [n1,stuck hh t,one_mul,sub_self]
        exact dist_nonneg
      · exact (sub_le_sub_left (hx.1.trans (le_of_not_ge h)) _).trans
          (by rw [dist_eq_norm_sub]; exact norm_sub_norm_le _ _)
    rw [inside hx.1]
    apply lt_of_le_of_lt (dist_triangle _ (rot t * y.1) _)
    rw [shiftDist y ht, dist_rot]
    linarith [hs.1]
  · rw [hx.2,dist_zero_right] at hs
    rw [(invK hx t).2,dist_zero_right,n2]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ml _ _ _ ht)).trans_lt (by linarith [hs.2])

lemma equilibrium {p : P} (hp : p ∈ K) (h : F p = 0) : p = 0 := by
  have hB : B p = 0 := zero_of_nonpos (by nlinarith [hp.1,norm_nonneg p.1])
  have hf := congrArg Prod.fst h
  simp [F,hB,Complex.I_ne_zero] at hf
  exact Prod.ext hf hp.2

/- 垂直乘子在圆盘上连续。只需要初值趋于圆盘时的夹逼估计。 -/
lemma squeezeU (p : P) {t : ℝ} (ht : 0 < t) :
    b (A p) * t ≤ u (A p) 0 ‖p.2‖ t ∧
    u (A p) 0 ‖p.2‖ t ≤ (b (A p) + b (‖p.2‖^2)) * t := by
  obtain ⟨s,hs,h⟩ := mean (a := A p) (R := 0) (x := ‖p.2‖) ht
  rw [h]
  constructor
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (nonneg _)) ht.le
  · apply mul_le_mul_of_nonneg_right _ ht.le
    apply add_le_add_right
    apply Real.smoothTransition.monotone
    have h1 := mul_le_of_le_one_left (norm_nonneg p.2) (ml (A p) 0 ‖p.2‖ hs.1.le)
    have h2 := mul_nonneg (mp (A p) 0 ‖p.2‖ s).le (norm_nonneg p.2)
    nlinarith

def scale (t : ℝ) (p : P) : ℝ := Real.exp (-(b (A p) * t))

lemma tendM {p : P} (hp : p.2 = 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun q : P => m (A q) 0 ‖q.2‖ t) (𝓝 p) (𝓝 (scale t p)) := by
  have h1 : Continuous (fun q : P => b (A q) * t) :=
    (cb.continuous.comp ca.continuous).mul continuous_const
  have h2 : Continuous (fun q : P => (b (A q) + b (‖q.2‖^2)) * t) :=
    ((cb.continuous.comp ca.continuous).add
      (cb.continuous.comp (continuous_snd.norm.pow 2))).mul continuous_const
  have h : Tendsto (fun q : P => u (A q) 0 ‖q.2‖ t) (𝓝 p) (𝓝 (b (A p) * t)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h1.tendsto p) ?_
      (fun q => (squeezeU q ht).1) (fun q => (squeezeU q ht).2)
    simpa [hp,b] using h2.tendsto p
  exact h.neg.rexp

def L (t l : ℝ) : P →L[ℝ] P :=
  ((ContinuousLinearMap.mul ℝ ℂ) (rot t)).prodMap ((ContinuousLinearMap.mul ℝ ℝ) l)

lemma L1 (t l : ℝ) (p : P) : (L t l p).1 = rot t * p.1 := rfl
lemma L2 (t l : ℝ) (p : P) : (L t l p).2 = l * p.2 := rfl

/-- 在边界也计算环境空间导数。径向位移由非负光滑函数控制，
该函数在闭圆盘上达到最小值零，故其一阶微分为零。 -/
lemma radial {p : P} (hp : ‖p.1‖ ≤ 2) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ q : P in 𝓝 p, dist (φ t q).1 (rot t * q.1) ≤ ε * ‖q - p‖ := by
  let g (q : P) := B q * t * (1 + ‖q.1‖^2)
  have g0 : g p = 0 := by
    have hb : B p = 0 := zero_of_nonpos (by nlinarith [norm_nonneg p.1])
    simp [g,hb]
  have gn (q : P) : 0 ≤ g q := by
    have : 0 ≤ B q := nonneg _
    unfold g
    positivity
  have hmin : IsLocalMin g p := Eventually.of_forall fun q => g0.le.trans (gn q)
  have hn := (contDiff_fst : ContDiff ℝ 1 (fun q : P => q.1)).norm_sq ℝ
  have hb : ContDiff ℝ 1 B := cb.comp (hn.sub contDiff_const)
  have hg : ContDiff ℝ 1 g := (hb.mul contDiff_const).mul (contDiff_const.add hn)
  have hd := (hg.differentiable one_ne_zero p).hasFDerivAt
  rw [hmin.fderiv_eq_zero,hasFDerivAt_iff_isLittleO] at hd
  filter_upwards [Asymptotics.isLittleO_iff.mp hd he] with q hq
  simp only [g0,sub_zero,zero_apply,Real.norm_eq_abs,abs_of_nonneg (gn q)] at hq
  apply le_trans _ hq
  rw [shiftDist q ht.le,n1,← one_sub_mul]
  have hu : u 0 2 ‖q.1‖ t ≤ B q * t := by
    obtain ⟨s,hs,h⟩ := mean (a := 0) (R := 2) (x := ‖q.1‖) ht
    rw [h,show b 0 = 0 from Real.smoothTransition.zero,zero_add]
    apply mul_le_mul_of_nonneg_right _ ht.le
    apply Real.smoothTransition.monotone
    have h1 := mul_le_of_le_one_left (norm_nonneg q.1) (ml 0 2 ‖q.1‖ hs.1.le)
    have h2 := mul_nonneg (mp 0 2 ‖q.1‖ s).le (norm_nonneg q.1)
    nlinarith
  have hle : 1 - m 0 2 ‖q.1‖ t ≤ B q * t := by
    unfold m
    linarith [Real.one_sub_le_exp_neg (u 0 2 ‖q.1‖ t)]
  exact mul_le_mul hle (by nlinarith [sq_nonneg (‖q.1‖ - 1)]) (norm_nonneg _)
    (mul_nonneg (nonneg _) ht.le)

lemma spatial {p : P} (hp : ‖p.1‖ ≤ 2) (hz : p.2 = 0) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (φ t) p = L t (scale t p) := by
  apply HasFDerivAt.fderiv
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε he
  have hc := (tendM hz ht).eventually (ball_mem_nhds _ he)
  filter_upwards [hc,radial hp ht he] with q hq hq'
  have hdist := mem_ball.mp hq
  rw [dist_eq_norm_sub] at hdist
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Prod.fst_sub,Prod.fst_sub,L1,Prod.fst_sub,inside hp,mul_sub,
        sub_sub_sub_cancel_right]
    rwa [← dist_eq_norm_sub]
  · rw [Prod.snd_sub,Prod.snd_sub,L2,Prod.snd_sub,hz,sub_zero]
    change ‖m (A q) 0 ‖q.2‖ t * q.2 - m (A p) 0 ‖p.2‖ t * p.2 -
      scale t p * q.2‖ ≤ _
    rw [hz,mul_zero,sub_zero,← sub_mul,norm_mul]
    exact mul_le_mul hdist.le (by simpa [hz] using norm_snd_le (q-p))
      (norm_nonneg _) he.le

/-- 三个实坐标给出计算奇异值的欧氏长度。 -/
def e : P ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1.re,p.1.im,p.2]
  invFun v := (⟨v 0,v 1⟩,v 2)
  left_inv p := by rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> simp
  map_smul' r p := by funext i; fin_cases i <;> simp

lemma sq (p : P) : sqLen e p = ‖p.1‖^2 + p.2^2 := by
  rw [sqLen,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply]
  change p.1.re^2 + p.1.im^2 + p.2^2 = _
  ring

lemma sqL (t l : ℝ) (p : P) : sqLen e (L t l p) = ‖p.1‖^2 + (l*p.2)^2 := by
  rw [sq,L1,L2,norm_mul,nr,one_mul]

/- 奇异值与 Kaplan–Yorke 维数。 -/
lemma spectral (t a : ℝ) (ha : 0 ≤ a) :
    Spectrum e (L t (Real.exp (-(a*t)))) t ![0,0,-a] := by
  refine ⟨?_,e,fun _ => rfl,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def] at * <;> linarith
  intro v
  rw [sqL,Fin.sum_univ_three]
  have h : Real.exp (2*t*(-a)) = Real.exp (-(a*t))^2 := by
    rw [show 2*t*(-a) = -(a*t) + -(a*t) by ring,Real.exp_add,pow_two]
  change ‖v.1‖^2 + _ = Real.exp (2*t*0) * v.1.re^2 + Real.exp (2*t*0) * v.1.im^2 +
    Real.exp (2*t*(-a)) * v.2^2
  rw [h,mul_zero,Real.exp_zero,one_mul,one_mul]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

lemma dim_le (D : P →L[ℝ] P) (t : ℝ) : finiteDim e D t ≤ 3 := by
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  rintro d (rfl | ⟨hd,_⟩)
  · norm_num
  · exact_mod_cast hd.2

lemma dim_ge {D : P →L[ℝ] P} {t d : ℝ} {lam : Fin 3 → ℝ} (h : Spectrum e D t lam)
    (hd : d ∈ Icc (0:ℝ) 3)
    (hs : 0 ≤ ∑ i, min 1 (max 0 (d - (i.val : ℝ))) * lam i) :
    d ≤ finiteDim e D t := by
  apply le_csSup
  · refine ⟨3,?_⟩
    rintro a (rfl | ⟨ha,_⟩)
    · norm_num
    · exact_mod_cast ha.2
  · exact Or.inr ⟨by simpa using hd,lam,h,hs⟩

lemma three (t : ℝ) : finiteDim e (L t 1) t = 3 := by
  have h := spectral t 0 le_rfl
  simp only [zero_mul,neg_zero,Real.exp_zero] at h
  refine le_antisymm (dim_le _ _) (dim_ge h (by norm_num [mem_Icc]) ?_)
  simp [Fin.sum_univ_three]

/-- 非扩张且竖直方向严格收缩，故任一组奇异值指数非正且至少一个为负。 -/
lemma contracted {t : ℝ} (ht : 0 < t) {lam : Fin 3 → ℝ}
    (h : Spectrum e (L t (Real.exp (-t))) t lam) :
    (∀ i, lam i ≤ 0) ∧ ∃ i, lam i < 0 := by
  obtain ⟨_,c,coords,dil⟩ := h
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos := Real.exp_pos (-t)
  have weak (v : P) : sqLen e (L t (Real.exp (-t)) v) ≤ sqLen e v := by
    rw [sqL,sq,mul_pow]
    exact add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)) _
  have lower (i : Fin 3) : lam i ≤ 0 := by
    let v := c.symm (Pi.single i (1 : ℝ))
    have h' := weak v
    rw [dil,coords,sqLen] at h'
    simp [v,Pi.single_apply,ite_pow] at h'
    by_contra! hi
    have hpos' : 0 < 2*t*lam i := by positivity
    exact hpos'.not_ge h'
  refine ⟨lower,?_⟩
  by_contra! hnon
  have hall (i : Fin 3) : lam i = 0 := le_antisymm (lower i) (hnon i)
  have h1 : sqLen e (L t (Real.exp (-t)) (0,1)) = sqLen e (0,1) := by
    rw [dil,coords,sqLen]
    simp [hall]
  rw [sqL,sq] at h1
  simp at h1
  rcases h1 with h1 | h1 <;> linarith

lemma two {t : ℝ} (ht : 0 < t) : finiteDim e (L t (Real.exp (-t))) t = 2 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
    rintro d (rfl | ⟨_,lam,hs,h⟩)
    · norm_num
    by_contra! hd
    obtain ⟨hneg,i,hi⟩ := contracted ht hs
    have w (j : Fin 3) : 0 < min 1 (max 0 (d - (j.val : ℝ))) := by
      have hj : (j.val : ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
      exact lt_min one_pos (lt_max_of_lt_right (by linarith))
    apply h.not_gt
    exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (w j).le (hneg j))
      ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg (w i) hi⟩
  · have h := spectral t 1 zero_le_one
    rw [one_mul] at h
    refine dim_ge h (by norm_num [mem_Icc]) ?_
    norm_num [Fin.sum_univ_three]

lemma local_eq (p : P) (r : ℝ)
    (h : ∀ t : ℝ, 0 < t → finiteDim e (fderiv ℝ (φ t) p) t = r) :
    localLyapunovDim e φ p = r := by
  have hh : (fun t : ℝ => finiteDim e (fderiv ℝ (φ t) p) t) =ᶠ[atTop] fun _ => r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using h t ht
  exact (tendsto_const_nhds.congr' hh.symm).limsup_eq

lemma center : localLyapunovDim e φ 0 = 2 := by
  apply local_eq
  intro t ht
  rw [spatial (by norm_num : ‖(0 : P).1‖ ≤ 2) rfl ht]
  simpa [scale,A,b] using two ht

lemma rim : localLyapunovDim e φ (1,0) = 3 := by
  apply local_eq
  intro t ht
  rw [spatial (by norm_num : ‖((1,0) : P).1‖ ≤ 2) rfl ht]
  simpa [scale,A,b] using three t

lemma maxDim : sSup (localLyapunovDim e φ '' K) = 3 := by
  have bd (p : P) (hp : p ∈ K) : localLyapunovDim e φ p ≤ 3 := by
    unfold localLyapunovDim
    refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (x := 2) ?_)
      (Eventually.of_forall fun t => dim_le _ t)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [spatial hp.1 hp.2 ht]
    refine dim_ge (spectral t (b (A p)) (nonneg _)) (by norm_num [mem_Icc]) ?_
    norm_num [Fin.sum_univ_three]
  have h3 : (3 : ℝ) ∈ localLyapunovDim e φ '' K :=
    ⟨(1,0),by norm_num [K],rim⟩
  have hb : (3 : ℝ) ∈ upperBounds (localLyapunovDim e φ '' K) := by
    rintro _ ⟨p,hp,rfl⟩
    exact bd p hp
  exact le_antisymm (csSup_le ⟨_,h3⟩ hb) (le_csSup ⟨3,hb⟩ h3)

end RotDisk

open RotDisk

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_eden_s_conjecture_c2.main) := by
  intro h
  obtain ⟨p,hp,hkind,hd⟩ :=
    h 3 P e F φ K cF phi0 addφ (fun t p => dφ p t) attractor
  rcases hkind with hs | hu
  · rw [equilibrium hp hs,RotDisk.center,maxDim] at hd
    norm_num at hd
  · exact hu.2.2 (stable hp)

end


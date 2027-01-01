import OMAStatements.S_mo_458430_c2

open OMA.S_mo_458430_c2 Filter Topology
noncomputable section
namespace ThetaIncidence
variable {g : ℕ}

lemma wave_add (r s u v : ℝ) : wave (r+u) (s+v) = wave r s * wave u v := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

lemma wave_norm (r s : ℝ) : ‖wave r s‖ = Real.exp (-Real.pi * s) := by
  rw [wave, Complex.norm_exp]
  simp [Complex.mul_re]

lemma wave_odd (r : ℝ) : wave r 0 = -1 ↔ ∃ k : ℤ, r = 1 + 2 * k := by
  rw [wave, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have he := congrArg Complex.im hk
    simp [Complex.mul_im, Complex.mul_re] at he
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

lemma opposite (r t s : ℝ) :
    wave r s = -wave t s ↔ ∃ k : ℤ, r - t = 1 + 2 * k := by
  rw [← wave_odd]
  have h : wave r s = wave (r-t) 0 * wave t s := by rw [← wave_add]; simp
  rw [h, ← neg_one_mul (wave t s), mul_left_inj' (show wave t s ≠ 0 from Complex.exp_ne_zero _)]

lemma quad_expand {M : Mat g} (h : M.IsSymm) (x u : Vec g) :
    quad M (x+u) = quad M x + 2 * form M x u + quad M u := by
  have hs : form M u x = form M x u := by
    unfold form
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [h.apply i j]
    ring
  have he : quad M (x+u) = quad M x + form M x u + form M u x + quad M u := by
    simp only [quad, form, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he, hs]
  ring

def term (X Y : Mat g) (b x : Vec g) := wave (quad X x + 2 * dot x b) (quad Y x)
def value (X Y : Mat g) (a b : Vec g) := ∑' n, term X Y b (liftVec n a)

lemma mem_iff (T : Siegel g) (e d u v : Vec g) :
    T ∈ locus e d u v ↔ value T.val.1 T.val.2 (e+u) (d+v) = 0 := by
  let X := T.val.1
  let Y := T.val.2
  let w := wave (quad X u + 2 * dot u (d+v)) (quad Y u)
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have eq : value X Y (e+u) (d+v) =
      (∑' n, let x := liftVec n e
             wave (quad X x + 2 * form X x u + 2 * dot x (d+v))
               (quad Y x + 2 * form Y x u)) * w := by
    rw [value, ← tsum_mul_right]
    apply tsum_congr
    intro n
    have hv : liftVec n (e+u) = liftVec n e + u := by ext i; simp [liftVec, add_assoc]
    have hd : dot (liftVec n e + u) (d+v) = dot (liftVec n e) (d+v) + dot u (d+v) := by
      simp [dot, add_mul, Finset.sum_add_distrib]
    dsimp only [term, w]
    rw [hv, hd, quad_expand (M := X) T.property.1, quad_expand (M := Y) T.property.2.1,
      ← wave_add]
    congr 1; ring
  rw [eq, mul_eq_zero, or_iff_left hw]
  rfl

lemma gauss_one (a c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * (c * ((n : ℝ) + a)^2))) := by
  have h := ((summable_jacobiTheta₂_term_iff ((↑(a*c) : ℂ) * Complex.I)
    ((c : ℂ) * Complex.I)).mpr (by simpa using hc)).norm
  apply (h.mul_right (Real.exp (-Real.pi * (c * a^2)))).congr
  intro n
  simp only [norm_jacobiTheta₂_term, Complex.mul_I_im, Complex.ofReal_re, ← Real.exp_add]
  congr 1
  ring

lemma gauss (a : Vec g) (c : ℝ) (hc : 0 < c) :
    Summable (fun n => Real.exp (-Real.pi * (c * sqLen (liftVec n a)))) := by
  induction g with
  | zero => exact Summable.of_finite
  | succ g ih =>
    apply (Fin.consEquiv (fun _ : Fin (g+1) => ℤ)).summable_iff.mp
    have h := summable_mul_of_summable_norm (gauss_one (a 0) c hc).norm
      (ih (fun i => a i.succ)).norm
    apply h.congr
    rintro ⟨n, m⟩
    simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, sqLen, liftVec,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Real.exp_add]
    congr 1
    ring

def size (M : Mat g) := ∑ i, ∑ j, |M i j|

lemma quad_bound (M : Mat g) (x : Vec g) : |quad M x| ≤ size M * sqLen x := by
  have hx (i : Fin g) : x i ^ 2 ≤ sqLen x :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [quad, form, size, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [mul_assoc, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by nlinarith [hx i, hx j, sq_nonneg (x i + x j)],
    by nlinarith [hx i, hx j, sq_nonneg (x i - x j)]⟩

lemma quad_add (A B : Mat g) (x : Vec g) : quad (A+B) x = quad A x + quad B x := by
  simp [quad, form, add_mul, Finset.sum_add_distrib]

lemma quad_smul (t : ℝ) (A : Mat g) (x : Vec g) : quad (t • A) x = t * quad A x := by
  simp [quad, form, Finset.mul_sum, mul_assoc]

lemma near_bound (Y : Mat g) {c : ℝ} (_hc : 0 < c) (hy : ∀ x, c * sqLen x ≤ quad Y x)
    (D : Mat g) (hd : size D < c/2) (x : Vec g) : c/2 * sqLen x ≤ quad (Y+D) x := by
  have hl : 0 ≤ sqLen x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [quad_add]
  nlinarith [hy x, (abs_le.mp (quad_bound D x)).1]

lemma value_cont (a b : Vec g) :
    Continuous (fun T : Siegel g => value T.val.1 T.val.2 a b) := by
  rw [continuous_iff_continuousAt]
  intro T
  obtain ⟨c, hc, hy⟩ := T.property.2.2
  have hD : Continuous (fun U : Siegel g => size (U.val.2 - T.val.2)) := by
    unfold size
    simp only [Matrix.sub_apply]
    fun_prop
  have hnear := hD.continuousAt (x := T) |>.eventually
    (gt_mem_nhds (show size (T.val.2 - T.val.2) < c/2 by simpa [size] using half_pos hc))
  apply tendsto_tsum_of_dominated_convergence (gauss a (c/2) (half_pos hc))
    (f := fun U : Siegel g => fun n => term U.val.1 U.val.2 b (liftVec n a))
  · intro n
    apply Continuous.continuousAt
    unfold term wave quad form
    fun_prop
  · filter_upwards [hnear] with U hu
    intro n
    rw [term, wave_norm, Real.exp_le_exp]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr Real.pi_pos.le)
    simpa using near_bound T.val.2 hc hy (U.val.2 - T.val.2) hu (liftVec n a)


/- 从一个开集解析延拓到固定虚部的整个切片。 -/
lemma line_diff (X Y D : Mat g) (b x : Vec g) :
    Differentiable ℂ (fun z : ℂ => term (X + z.re • D) (Y + z.im • D) b x) := by
  have h : (fun z : ℂ => term (X + z.re • D) (Y + z.im • D) b x) =
      fun z : ℂ => Complex.exp ((Real.pi : ℂ) * (Complex.I *
        ((quad X x : ℂ) + 2 * (dot x b : ℂ) + z * (quad D x : ℂ)) - (quad Y x : ℂ))) := by
    funext z
    rw [term, wave, quad_add, quad_add, quad_smul, quad_smul]
    push_cast
    conv_rhs => rw [← Complex.re_add_im z]
    congr 2
    linear_combination -(z.im : ℂ) * (quad D x : ℂ) * Complex.I_sq
  rw [h]
  fun_prop

set_option maxHeartbeats 600000 in
lemma horizontal (a b : Vec g) (T : Siegel g)
    (h : ∀ᶠ U : Siegel g in 𝓝 T, value U.val.1 U.val.2 a b = 0) :
    ∀ M : Mat g, M.IsSymm → value M T.val.2 a b = 0 := by
  intro M hM
  let X := T.val.1
  let Y := T.val.2
  let D := M - X
  have hD : D.IsSymm := hM.sub T.property.1
  obtain ⟨c, hc, hy⟩ := T.property.2.2
  have hs : 0 < size D + 1 := by unfold size; positivity
  let r := c/2 / (size D + 1)
  have hr : 0 < r := div_pos (half_pos hc) hs
  let S := {z : ℂ | z.im < r} ∩ {z : ℂ | -r < z.im}
  have ho : IsOpen S := (isOpen_lt Complex.continuous_im continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hp : IsPreconnected S := ((convex_halfSpace_lt Complex.imLm.isLinear r).inter
    (convex_halfSpace_gt Complex.imLm.isLinear (-r))).isPreconnected
  have h0 : (0 : ℂ) ∈ S := ⟨hr, neg_lt_zero.mpr hr⟩
  have h1 : (1 : ℂ) ∈ S := ⟨hr, neg_lt_zero.mpr hr⟩
  have bound (z : ℂ) (hz : z ∈ S) (x : Vec g) :
      c/2 * sqLen x ≤ quad (Y + z.im • D) x := by
    apply near_bound Y hc hy _ _ x
    have ha := (lt_div_iff₀ hs).mp (show |z.im| < r from abs_lt.mpr ⟨hz.2, hz.1⟩)
    have hb : size (z.im • D) = |z.im| * size D := by
      simp [size, abs_mul, Finset.mul_sum]
    rw [hb]
    nlinarith [abs_nonneg z.im]
  let F := fun z : ℂ => value (X + z.re • D) (Y + z.im • D) a b
  have hd : DifferentiableOn ℂ F S := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n z => term (X + z.re • D) (Y + z.im • D) b (liftVec n a))
      (gauss a (c/2) (half_pos hc)) (fun n => (line_diff X Y D b _).differentiableOn) ho ?_
    intro n z hz
    rw [term, wave_norm, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (bound z hz _) (neg_nonpos.mpr Real.pi_pos.le)
  have he : F =ᶠ[𝓝 0] fun _ => 0 := by
    have ht : Tendsto (fun z : ℂ => (X + z.re • D, Y + z.im • D)) (𝓝 0) (𝓝 T.val) := by
      have hcont : Continuous (fun z : ℂ => (X + z.re • D, Y + z.im • D)) := by fun_prop
      simpa [X, Y] using hcont.tendsto 0
    rw [show 𝓝 T = comap Subtype.val (𝓝 T.val) from nhds_subtype_eq_comap, eventually_comap] at h
    filter_upwards [ho.mem_nhds h0, ht.eventually h] with z hz hu
    exact hu ⟨(X + z.re • D, Y + z.im • D), T.property.1.add (hD.smul z.re), T.property.2.1.add (hD.smul z.im),
      c/2, half_pos hc, bound z hz⟩ rfl
  have hh := (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hp h0 he h1
  simpa [F, D, Y] using hh


/- theta 级数的频率由外积 xxᵀ 给出，恰好识别相差符号的向量。 -/
def probe (i j : Fin g) : Mat g := Matrix.of fun k l =>
  (if k = i then (if l = j then 1 else 0) else 0) +
  (if k = j then (if l = i then 1 else 0) else 0)

lemma probe_symm (i j : Fin g) : (probe i j).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, probe, Matrix.of_apply]
  split_ifs <;> grind

lemma probe_quad (i j : Fin g) (x : Vec g) : quad (probe i j) x = 2 * x i * x j := by
  simp [quad, form, probe, add_mul, ite_mul, Finset.sum_add_distrib]
  ring

lemma distinguish {x y : Vec g} (h : ¬ (x = y ∨ x = -y)) :
    ∃ H : Mat g, H.IsSymm ∧ quad H x - quad H y = 1 := by
  have hne : ∃ i j, x i * x j ≠ y i * y j := by
    by_contra! he
    apply h
    by_cases hy : ∃ i, y i ≠ 0
    · obtain ⟨i, hi⟩ := hy
      have hh : (x i - y i) * (x i + y i) = 0 := by nlinarith [he i i]
      rcases mul_eq_zero.mp hh with h1 | h1
      · left
        funext j
        apply mul_left_cancel₀ hi
        have h2 := he i j
        rw [sub_eq_zero.mp h1] at h2
        exact h2
      · right
        funext j
        apply mul_left_cancel₀ hi
        simp only [Pi.neg_apply]
        have h2 := he i j
        rw [eq_neg_of_add_eq_zero_left h1] at h2
        linarith
    · push Not at hy
      left
      funext j
      have hh := he j j
      rw [hy j] at hh ⊢
      nlinarith
  obtain ⟨i, j, hij⟩ := hne
  let H := probe i j
  have hd : quad H x - quad H y ≠ 0 := by
    rw [sub_ne_zero, probe_quad, probe_quad, mul_assoc, mul_assoc]
    exact fun hh => hij (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hh)
  refine ⟨(quad H x - quad H y)⁻¹ • H, (probe_symm i j).smul _, ?_⟩
  rw [quad_smul, quad_smul, ← mul_sub, inv_mul_cancel₀ hd]

lemma quad_neg (H : Mat g) (x : Vec g) : quad H (-x) = quad H x := by simp [quad, form]


/- 对原级数与带相位的平移级数取平均，保留指定频率并逐个消去其余频率。 -/
def mask (H : Mat g) (x y : Vec g) : ℂ :=
  (1 + wave (quad H x - quad H y) 0) / 2

lemma mask_le (H : Mat g) (x y : Vec g) : ‖mask H x y‖ ≤ 1 := by
  rw [mask, norm_div, show ‖(2 : ℂ)‖ = (2:ℝ) by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  rw [wave_norm]
  norm_num

lemma mask_eq (H : Mat g) {x y : Vec g} (h : x = y ∨ x = -y) :
    mask H x y = 1 := by
  have he : quad H x = quad H y := by rcases h with h | h <;> simp [h, quad_neg]
  simp [mask, he, wave]

lemma mask_step (H X Y : Mat g) (x y b : Vec g) :
    mask H x y * term X Y b x =
      (term X Y b x + wave (-quad H y) 0 * term (X+H) Y b x) / 2 := by
  unfold mask term
  rw [quad_add, add_div, add_mul, one_div, div_mul_eq_mul_div, ← wave_add, ← wave_add]
  simp only [zero_add]
  have h : quad H x - quad H y + (quad X x + 2 * dot x b) =
      -quad H y + (quad X x + quad H x + 2 * dot x b) := by ring
  rw [h]
  ring

lemma filtered_zero (a b y : Vec g) (Y : Mat g)
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ x, c * sqLen x ≤ quad Y x)
    (hz : ∀ X : Mat g, X.IsSymm → value X Y a b = 0)
    (H : (Fin g → ℤ) → Mat g) (hH : ∀ n, (H n).IsSymm) (s : Finset (Fin g → ℤ)) :
    ∀ X : Mat g, X.IsSymm →
      (∑' n, (∏ m ∈ s, mask (H m) (liftVec n a) y) * term X Y b (liftVec n a)) = 0 := by
  obtain ⟨c, hc, hy⟩ := hp
  have hs (t : Finset (Fin g → ℤ)) (X : Mat g) :
      Summable (fun n => (∏ m ∈ t, mask (H m) (liftVec n a) y) * term X Y b (liftVec n a)) := by
    apply (gauss a c hc).of_norm_bounded
    intro n
    rw [norm_mul, norm_prod, term, wave_norm]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => mask_le _ _ _))).trans ?_
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (hy _) (neg_nonpos.mpr Real.pi_pos.le)
  induction s using Finset.induction_on with
  | empty =>
    intro X hX
    simpa [value] using hz X hX
  | @insert m s hm ih =>
    intro X hX
    let f := fun (A : Mat g) n => (∏ j ∈ s, mask (H j) (liftVec n a) y) * term A Y b (liftVec n a)
    let w := wave (-quad (H m) y) 0
    calc
      _ = ∑' n, (f X n + w * f (X + H m) n) / 2 := by
        apply tsum_congr
        intro n
        rw [Finset.prod_insert hm, mul_comm (mask _ _ _), mul_assoc, mask_step]
        unfold f w
        ring
      _ = 0 := by
        have h0 : ∀ A : Mat g, A.IsSymm → (∑' n, f A n) = 0 := ih
        have h1 : ∀ A, Summable (f A) := hs s
        rw [tsum_div_const, (h1 X).tsum_add ((h1 _).mul_left w), tsum_mul_left,
          h0 X hX, h0 _ (hX.add (hH m))]
        simp


/- 对有限次平均取支配收敛极限，得到指定频率的系数和。 -/
open scoped Classical in
lemma isolate (a b y : Vec g) (Y : Mat g)
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ x, c * sqLen x ≤ quad Y x)
    (hz : ∀ X : Mat g, X.IsSymm → value X Y a b = 0) :
    (∑' n, if liftVec n a = y ∨ liftVec n a = -y then term 0 Y b (liftVec n a) else 0) = 0 := by
  have hex (m : Fin g → ℤ) : ∃ H : Mat g, H.IsSymm ∧
      (¬ (liftVec m a = y ∨ liftVec m a = -y) → mask H (liftVec m a) y = 0) := by
    by_cases he : liftVec m a = y ∨ liftVec m a = -y
    · exact ⟨0, by exact Matrix.isSymm_zero, fun h => (h he).elim⟩
    obtain ⟨H,hH,hh⟩ := distinguish he
    refine ⟨H,hH,fun _ => ?_⟩
    have ho : wave 1 0 = -1 := (wave_odd _).mpr ⟨0, by norm_num⟩
    simp [mask, hh, ho]
  choose H hH hk using hex
  let f := fun (s : Finset (Fin g → ℤ)) n =>
    (∏ m ∈ s, mask (H m) (liftVec n a) y) * term 0 Y b (liftVec n a)
  let l := fun n => if liftVec n a = y ∨ liftVec n a = -y then term 0 Y b (liftVec n a) else 0
  have hlim (n) : Tendsto (fun s => f s n) atTop (𝓝 (l n)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({n} : Finset (Fin g → ℤ))] with s hs
    by_cases he : liftVec n a = y ∨ liftVec n a = -y
    · simp [l, f, he, mask_eq _ he]
    · have hh : (∏ m ∈ s, mask (H m) (liftVec n a) y) = 0 :=
        Finset.prod_eq_zero (hs (Finset.mem_singleton_self _)) (hk n he)
      simp [l, f, he, hh]
  have h0 : Tendsto (fun s => ∑' n, f s n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun s => (filtered_zero a b y Y hp hz H hH s 0 Matrix.isSymm_zero).symm)
  obtain ⟨c,hc,hy⟩ := hp
  refine tendsto_nhds_unique (tendsto_tsum_of_dominated_convergence (f := f) (g := l)
    (gauss a c hc) hlim (Eventually.of_forall fun s n => ?_)) h0
  unfold f
  rw [norm_mul, norm_prod, term, wave_norm]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => mask_le _ _ _))).trans ?_
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (hy _) (neg_nonpos.mpr Real.pi_pos.le)


lemma lift_inj (a : Vec g) {n m : Fin g → ℤ} (h : liftVec n a = liftVec m a) : n = m := by
  funext i
  simpa [liftVec] using congrFun h i

lemma paired (a b : Vec g) (Y : Mat g)
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ x, c * sqLen x ≤ quad Y x)
    (hz : ∀ X : Mat g, X.IsSymm → value X Y a b = 0) (n : Fin g → ℤ) :
    (∃ m, liftVec m a = -liftVec n a) ∧
    ∃ k : ℤ, 4 * dot (liftVec n a) b = 1 + 2 * k := by
  classical
  have hi := isolate a b (liftVec n a) Y hp hz
  have hex : ∃ m, m ≠ n ∧ liftVec m a = -liftVec n a := by
    by_contra! he
    rw [tsum_eq_single n] at hi
    · simp only [true_or, if_true, term, wave] at hi
      exact Complex.exp_ne_zero _ hi
    · intro m hm
      exact if_neg (not_or.mpr ⟨fun h => hm (lift_inj a h), he m hm⟩)
  obtain ⟨m,hm,he⟩ := hex
  refine ⟨⟨m,he⟩, ?_⟩
  rw [tsum_eq_sum (s := {m,n})] at hi
  · rw [Finset.sum_pair hm, if_pos (Or.inr he), if_pos (Or.inl rfl), he] at hi
    have ht := eq_neg_of_add_eq_zero_right hi
    unfold term at ht
    rw [quad_neg, quad_neg] at ht
    have hd : dot (-liftVec n a) b = -dot (liftVec n a) b := by
      simp [dot, Finset.sum_neg_distrib]
    rw [opposite, hd] at ht
    obtain ⟨k,hk⟩ := ht
    exact ⟨k, by linarith⟩
  · intro j hj
    apply if_neg
    intro heq
    apply hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact heq.elim (fun h => Or.inr (lift_inj a h)) (fun h => Or.inl (lift_inj a (h.trans he.symm)))

lemma must_odd (a b : Vec g) (Y : Mat g)
    (hp : ∃ c : ℝ, 0 < c ∧ ∀ x, c * sqLen x ≤ quad Y x)
    (hz : ∀ X : Mat g, X.IsSymm → value X Y a b = 0) : oddHalf a b := by
  have h := paired a b Y hp hz
  have hzero : liftVec 0 a = a := by ext; simp [liftVec]
  obtain ⟨⟨m,hm⟩,k,hk⟩ := h 0
  rw [hzero] at hm hk
  refine ⟨fun i => ⟨-m i, ?_⟩, fun i => ?_, k, hk⟩
  · have hi := congrFun hm i
    simp only [liftVec, Pi.neg_apply] at hi
    push_cast
    linarith
  · let n : Fin g → ℤ := fun j => if j = i then 1 else 0
    obtain ⟨l,hl⟩ := (h n).2
    have hd : dot (liftVec n a) b = b i + dot a b := by
      simp [dot, liftVec, n, add_mul, ite_mul, Finset.sum_add_distrib]
    rw [hd] at hl
    exact ⟨l-k, by push_cast; linarith⟩


/- 奇半特征对应的求和项在格点反射下两两相消。 -/
lemma cancel_by (X Y : Mat g) (a b : Vec g) (f : (Fin g → ℤ) → (Fin g → ℤ))
    (hf : Function.Involutive f)
    (he : ∀ n, term X Y b (liftVec n a) = -term X Y b (liftVec (f n) a)) :
    value X Y a b = 0 := by
  let E : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨f, f, hf, hf⟩
  have h : value X Y a b = -value X Y a b := by
    unfold value
    conv_rhs => rw [← E.tsum_eq (fun n => term X Y b (liftVec n a)), ← tsum_neg]
    exact tsum_congr he
  linear_combination h / 2

lemma odd_zero (X Y : Mat g) (a b : Vec g) (h : oddHalf a b) : value X Y a b = 0 := by
  obtain ⟨ha,hb,k,hk⟩ := h
  choose p hp using ha
  choose q hq using hb
  let f := fun (n : Fin g → ℤ) (i : Fin g) => -n i - p i
  apply cancel_by X Y a b f
  · intro n
    funext i
    dsimp [f]
    ring
  intro n
  have he : liftVec (f n) a = -liftVec n a := by
    ext i
    simp [liftVec, f]
    linarith [hp i]
  have hd : dot (-liftVec n a) b = -dot (liftVec n a) b := by
    simp [dot, Finset.sum_neg_distrib]
  rw [he, term, term, quad_neg, quad_neg, opposite, hd]
  refine ⟨k + ∑ i, n i * q i, ?_⟩
  have hs : 4 * dot (liftVec n a) b = 4 * dot a b + 2 * ∑ i, (n i : ℝ) * q i := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib, liftVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hq i]
    ring
  push_cast
  linarith


def flip (i : Fin g) (x : Vec g) : Vec g := fun j => if j = i then -x j else x j

lemma flip_quad (i : Fin g) (x : Vec g) (M : Mat g) (hM : M.IsSymm)
    (hs : ∀ j, j ≠ i → M i j = 0) : quad M (flip i x) = quad M x := by
  unfold quad form
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k; simp [flip]
    · simp [hs k hk]
  · by_cases hk : k = i
    · subst k; rw [hM.apply i j, hs j hj]; simp
    · simp [flip, hj, hk]

lemma flip_dot (i : Fin g) (x b : Vec g) :
    dot x b - dot (flip i x) b = 2 * x i * b i := by
  rw [dot, dot, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [flip]; ring
  · intro j _ hj
    simp [flip, hj]
  · simp

lemma split_zero (T : Siegel g) (a b : Vec g) (i : Fin g) (hi : T ∈ splitAt i)
    (ha : ∃ k : ℤ, a i = k + 1 / 2) (hb : ∃ l : ℤ, b i = l + 1 / 2) :
    value T.val.1 T.val.2 a b = 0 := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  let f := fun (n : Fin g → ℤ) (j : Fin g) => if j = i then -n j - 2 * k - 1 else n j
  apply cancel_by _ _ _ _ f
  · intro n
    funext j
    by_cases h : j = i <;> simp [f, h]
    ring
  intro n
  have he : liftVec (f n) a = flip i (liftVec n a) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [liftVec, f, flip, hk]
      ring
    · simp [liftVec, f, flip, h]
  rw [he, term, term, flip_quad i _ _ T.property.1 (fun j h => (hi j h).1),
    flip_quad i _ _ T.property.2.1 (fun j h => (hi j h).2), opposite]
  refine ⟨2 * (n i + k) * l + (n i + k) + l, ?_⟩
  have hd := flip_dot i (liftVec n a) b
  rw [hl, show liftVec n a i = (n i : ℝ) + (k + 1/2) by simp [liftVec, hk]] at hd
  push_cast
  linear_combination 2 * hd

lemma product_point (i : Fin g) : (splitAt i).Nonempty := by
  have h : ∀ x : Vec g, 1 * sqLen x ≤ quad (1 : Mat g) x := by
    intro x
    simp [sqLen, quad, form, Matrix.one_apply, ite_mul, sq]
  refine ⟨⟨(0,1), Matrix.isSymm_zero, Matrix.isSymm_one, 1, one_pos, h⟩, ?_⟩
  intro j hj
  simp [Ne.symm hj]


lemma divisibility (N : ℕ) (hN : 0 < N) (p e k : ℤ)
    (h : 2 * ((e : ℝ) / 2 + (p : ℝ) / N) = k) : (N : ℤ) ∣ 2 * p := by
  refine ⟨k - e, ?_⟩
  have hn : (N : ℝ) ≠ 0 := by positivity
  field_simp at h
  have he : 2 * (p : ℝ) = (N : ℝ) * (k - e) := by linarith
  exact_mod_cast he

end ThetaIncidence
open ThetaIncidence

theorem OMA.solution : type_of% @OMA.S_mo_458430_c2.main := by
  intro g N hg hN p q e d u v a b Z
  have he : Z = {T : Siegel g | value T.val.1 T.val.2 (a+u) (b+v) = 0} :=
    Set.ext fun T => mem_iff T a b u v
  have hproper (hn : ¬ oddHalf (a+u) (b+v)) : interior Z = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro T hT
    rw [he, mem_interior_iff_mem_nhds] at hT
    exact hn (must_odd _ _ T.val.2 T.property.2.2 (horizontal _ _ T hT))
  refine ⟨?_, ⟨?_, ?_⟩, hproper, ?_, ?_⟩
  · rw [he]
    exact isClosed_eq (value_cont _ _) continuous_const
  · intro hz
    by_contra hn
    obtain ⟨T, _⟩ := product_point (g := g) ⟨0,hg⟩
    have hi : T ∈ interior Z := by simp [hz]
    rw [hproper hn] at hi
    exact hi
  · intro ho
    apply Set.eq_univ_of_forall
    intro T
    exact (mem_iff T a b u v).mpr (odd_zero _ _ _ _ ho)
  · rintro ⟨i, hi⟩
    apply hproper
    intro ho
    obtain ⟨k,hk⟩ := ho.1 i
    obtain ⟨l,hl⟩ := ho.2.1 i
    exact hi.elim (fun hn => hn (divisibility N hN (p i) (e i) k hk))
      (fun hn => hn (divisibility N hN (q i) (d i) l hl))
  · intro i ha hb
    have hs : splitAt i ⊆ Z := fun T hT =>
      (mem_iff T a b u v).mpr (split_zero T _ _ i hT ha hb)
    exact ⟨(product_point i).mono hs, hs⟩


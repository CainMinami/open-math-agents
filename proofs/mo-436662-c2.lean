import OMAStatements.S_mo_436662_c2

/-!
记 S 为对底数 z 的单位平移。差分算子 (S - S²)/2 的第 n 次迭代给出 D s n。
在 Re z ≥ 1 上，复幂的次指数增长与单位圆上的 Cauchy 估计给出几何衰减。
以 q = -2r²/(1+r) 为权求和得到 H，再令 P = H - r/(1+r) · S H。
由 (1 + r S) P = D s 0 可将原阻尼级数写成望远镜和。局部一致收敛同时保证
可取 r → 1⁻ 的极限，且极限关于 s 全纯。
-/

open Filter Topology Set Metric Asymptotics
open OMA.S_mo_436662_c2

noncomputable section
namespace Tetra

/- 带平移的差分使每次 Cauchy 估计都能使用半径为 1 的圆。 -/
def D (s : ℂ) : ℕ → ℂ → ℂ
  | 0, z => z ^ (z ^ s)
  | n+1, z => (D s n (z+1) - D s n (z+2)) / 2

lemma diff_z (s : ℂ) (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (D s n) z := by
  induction n generalizing z with
  | zero =>
    have h : z ∈ Complex.slitPlane := Or.inl hz
    exact (differentiableAt_id.cpow (differentiableAt_id.cpow_const h) h)
  | succ n ih =>
    change DifferentiableAt ℂ (fun w => (D s n (w+1) - D s n (w+2)) / 2) z
    exact (((ih (z+1) (by simp; linarith)).comp z (differentiableAt_id.add_const 1)).sub
      ((ih (z+2) (by simp; linarith)).comp z (differentiableAt_id.add_const 2))).div_const _

lemma diff_s (s : ℂ) (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun t => D t n z) s := by
  induction n generalizing z with
  | zero =>
    have h : z ≠ 0 := by rintro rfl; simp at hz
    exact (differentiableAt_id.const_cpow (Or.inl h)).const_cpow (Or.inl h)
  | succ n ih =>
    exact ((ih (z+1) (by simp; linarith)).sub (ih (z+2) (by simp; linarith))).div_const _

def Growth (s : ℂ) (e C : ℝ) : Prop :=
  ∀ z : ℂ, 1 ≤ z.re → ‖D s 0 z‖ ≤ Real.exp (C + e * ‖z‖)

lemma growth {a M e : ℝ} (ha : a < 1) (he : 0 < e) :
    ∃ C : ℝ, ∀ s : ℂ, s.re ≤ a → |s.im| ≤ M → Growth s e C := by
  let K := Real.exp (Real.pi * M)
  have hK : 0 < K := Real.exp_pos _
  let F := fun x : ℝ => (Real.log x + Real.pi) * (x ^ a * K)
  have ev : ∀ᶠ x : ℝ in atTop, F x ≤ e * x := by
    filter_upwards [eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop Real.pi,
      (isLittleO_log_rpow_atTop (sub_pos.mpr ha)).bound
        (show 0 < e / (2*K) by positivity)] with x hx hp hl
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hl
    have hl' := (le_abs_self (Real.log x)).trans hl
    calc
      F x ≤ (2 * (e / (2*K) * x ^ (1-a))) * (x ^ a * K) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      _ = e * (x ^ (1-a) * x ^ a) := by field_simp
      _ = e * x := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  obtain ⟨R, hR⟩ := eventually_atTop.1 ev
  have hc : ContinuousOn F (Icc 1 (max 1 R)) := by
    intro x hx
    have hx' : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    exact (((Real.continuousAt_log hx'.ne').add_const Real.pi).mul
      ((Real.continuousAt_rpow_const x a (Or.inl hx'.ne')).mul_const K)).continuousWithinAt
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (le_max_left 1 R)) hc
  refine ⟨max 0 (F y), fun s hs hi z hz => ?_⟩
  have hz1 := hz.trans (Complex.re_le_norm z)
  have hne : z ≠ 0 := by rintro rfl; simp at hz; linarith
  have hlog : ‖Complex.log z‖ ≤ Real.log ‖z‖ + Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hz1)]
    exact add_le_add le_rfl (Complex.abs_arg_le_pi _)
  have hpow : ‖z ^ s‖ ≤ ‖z‖ ^ a * K := by
    rw [Complex.norm_cpow_of_ne_zero hne, div_eq_mul_inv, ← Real.exp_neg]
    refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hz1 hs)
      (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_arg_le_pi _) hi (abs_nonneg _) Real.pi_pos.le
  rw [D, Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, Real.exp_le_exp]
  calc
    _ ≤ ‖Complex.log z * z ^ s‖ := Complex.re_le_norm _
    _ ≤ F ‖z‖ := by
      rw [norm_mul]
      exact mul_le_mul hlog hpow (norm_nonneg _) ((norm_nonneg _).trans hlog)
    _ ≤ _ := by
      rcases le_total R ‖z‖ with h|h
      · exact (hR _ h).trans (le_add_of_nonneg_left (le_max_left _ _))
      · exact ((hy (show ‖z‖ ∈ Icc 1 (max 1 R) from
          ⟨hz1, h.trans (le_max_right _ _)⟩)).trans (le_max_right _ _)).trans
          (le_add_of_nonneg_right (by positivity))

structure Rate (e : ℝ) : Prop where
  pos : 0 < e
  small : Real.exp (4 * e) < 3 / 2

lemma rate_for {r : ℝ} (hr : r < 1) : ∃ e : ℝ, Rate e ∧ r * Real.exp e < 1 := by
  have h : Continuous (fun e : ℝ => Real.exp (4 * e)) := by fun_prop
  have j : Continuous (fun e : ℝ => r * Real.exp e) := by fun_prop
  have ev : ∀ᶠ e : ℝ in 𝓝 0, Real.exp (4 * e) < 3/2 :=
    h.continuousAt.eventually (gt_mem_nhds (by norm_num))
  have ev' : ∀ᶠ e : ℝ in 𝓝 0, r * Real.exp e < 1 :=
    j.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  have pos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, he', he''⟩ := (pos.and ((ev.and ev').filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e, ⟨he, he'⟩, he''⟩

lemma re_dist (v w : ℂ) : w.re - v.re ≤ dist v w := by
  rw [dist_comm, dist_eq_norm, ← Complex.sub_re]
  exact Complex.re_le_norm _

variable {s : ℂ} {e C : ℝ}

lemma decay (he : Rate e) (hg : Growth s e C) (n : ℕ) (z : ℂ) (hz : 1 ≤ z.re) :
    ‖D s n z‖ ≤ Real.exp (C + e * ‖z‖) * (3/4 : ℝ)^n := by
  induction n generalizing z with
  | zero => simpa using hg z hz
  | succ n ih =>
    let B := Real.exp (C + e * (‖z‖ + 4)) * (3/4 : ℝ)^n
    have hw : ∀ w ∈ closedBall (z+2) 1, z.re + 1 ≤ w.re := by
      intro w hw
      have h := (re_dist w (z+2)).trans (mem_closedBall.mp hw)
      simp at h
      linarith
    have hd : ∀ w ∈ closedBall (z+2) 1, ‖deriv (D s n) w‖ ≤ B := by
      intro w h
      have hsub : closedBall w 1 ⊆ {v : ℂ | 1 ≤ v.re} := by
        intro v hv
        change 1 ≤ v.re
        linarith [(re_dist v w).trans (mem_closedBall.mp hv), hw w h]
      have hdiff : DifferentiableOn ℂ (D s n) {v : ℂ | 1 ≤ v.re} :=
        fun v hv => (diff_z s n v (lt_of_lt_of_le zero_lt_one hv)).differentiableWithinAt
      suffices ‖deriv (D s n) w‖ ≤ B / 1 by simpa
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
        (hdiff.diffContOnCl_ball hsub)
      intro v hv
      have hv' := sphere_subset_closedBall hv
      refine (ih v (hsub hv')).trans ?_
      have hh : ‖v‖ ≤ ‖z‖ + 4 := by
        have h1 := norm_le_norm_add_const_of_dist_le (mem_closedBall.mp hv')
        have h2 := norm_le_norm_add_const_of_dist_le (mem_closedBall.mp h)
        have h3 := norm_add_le z 2
        rw [Complex.norm_two] at h3
        linarith
      unfold B
      have hp := he.pos
      gcongr
    have hdist : ‖z+1 - (z+2)‖ = 1 := by rw [show z+1-(z+2) = -1 by ring]; simp
    have hmain := (convex_closedBall (z+2) (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun w h => diff_z s n w (by linarith [hw w h])) hd
      (mem_closedBall_self (by norm_num)) (show z+1 ∈ closedBall (z+2) 1 by
        rw [mem_closedBall, dist_eq_norm, hdist])
    rw [hdist, mul_one] at hmain
    rw [D, norm_div, Complex.norm_two]
    refine (div_le_div_of_nonneg_right hmain (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold B
    rw [show C + e * (‖z‖ + 4) = C + e * ‖z‖ + 4 * e by ring, Real.exp_add, pow_succ]
    calc
      _ ≤ Real.exp (C + e * ‖z‖) * (3/2) * (3/4 : ℝ)^n / 2 := by
        have := he.small.le
        gcongr
      _ = _ := by ring


def b (r : ℝ) : ℂ := (r : ℂ) / (1 + (r : ℂ))
def q (r : ℝ) : ℂ := -2 * (r : ℂ) * b r
def H (s : ℂ) (r : ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, q r ^ n * D s n z
def P (s : ℂ) (r : ℝ) (z : ℂ) : ℂ := H s r z - b r * H s r (z+1)

variable {r : ℝ} {z : ℂ}

lemma den (hr : 0 ≤ r) : 1 + (r : ℂ) ≠ 0 := by
  exact_mod_cast (show 1 + r ≠ 0 by positivity)

lemma norm_b (hr : r ∈ Icc (0:ℝ) 1) : ‖b r‖ ≤ 1/2 := by
  rw [b, norm_div, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (by linarith [hr.1])]
  rw [div_le_iff₀ (by linarith [hr.1] : 0 < 1 + r)]
  linarith [hr.2]

lemma norm_q (hr : r ∈ Icc (0:ℝ) 1) : ‖q r‖ ≤ 1 := by
  rw [q, norm_mul, norm_mul, norm_neg, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg hr.1]
  calc
    _ ≤ 2 * 1 * (1/2 : ℝ) := by gcongr; exact hr.2; exact norm_b hr
    _ = _ := by norm_num

lemma bound (he : Rate e) (hg : Growth s e C) (hr : r ∈ Icc (0:ℝ) 1)
    (hz : 1 ≤ z.re) (n : ℕ) :
    ‖q r ^ n * D s n z‖ ≤ Real.exp (C + e * ‖z‖) * (3/4 : ℝ)^n := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_q hr))).trans
    (decay he hg n z hz)

lemma major (A : ℝ) : HasSum (fun n : ℕ => Real.exp A * (3/4 : ℝ)^n) (Real.exp A * 4) := by
  convert! (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left
    (Real.exp A) using 1
  norm_num

lemma sumH (he : Rate e) (hg : Growth s e C) (hr : r ∈ Icc (0:ℝ) 1)
    (hz : 1 ≤ z.re) : Summable fun n : ℕ => q r ^ n * D s n z :=
  (major _).summable.of_norm_bounded (bound he hg hr hz)

lemma contH (he : Rate e) (hg : Growth s e C) (hz : 1 ≤ z.re) :
    ContinuousOn (fun r => H s r z) (Icc (0:ℝ) 1) := by
  unfold H
  refine continuousOn_tsum (fun n r hr => ?_) (major (C + e * ‖z‖)).summable
    (fun n r hr => bound he hg hr hz n)
  apply ContinuousAt.continuousWithinAt
  unfold q b
  fun_prop (disch := exact den hr.1)

lemma analyticH (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (hz : 1 ≤ z.re) :
    AnalyticOnNhd ℂ (fun s => H s r z) {s | s.re < 1} := by
  intro s hs
  obtain ⟨a, has, ha⟩ := exists_between (show s.re < 1 from hs)
  obtain ⟨e, he, _⟩ := rate_for (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C, hC⟩ := growth (M := |s.im| + 1) ha he.pos
  let U := {t : ℂ | t.re < a} ∩ {t : ℂ | |t.im| < |s.im| + 1}
  have ho : IsOpen U := (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hd : DifferentiableOn ℂ (fun t => H t r z) U := by
    unfold H
    refine Complex.differentiableOn_tsum_of_summable_norm
      (major (C + e * ‖z‖)).summable ?_ ho ?_
    · exact fun n t _ => ((diff_s t n z (lt_of_lt_of_le zero_lt_one hz)).const_mul
        (q r ^ n)).differentiableWithinAt
    · exact fun n t ht => bound he (hC t (le_of_lt ht.1) (le_of_lt ht.2)) hr hz n
  exact hd.analyticOnNhd ho s ⟨has, by show |s.im| < |s.im| + 1; linarith⟩


/- 恒等式 P(z) + r P(z+1) = z^(z^s) 将变换后的和与原级数联系起来。 -/
lemma recurrence (he : Rate e) (hg : Growth s e C) (hr : r ∈ Icc (0:ℝ) 1)
    (hz : 1 ≤ z.re) :
    P s r z + (r:ℂ) * P s r (z+1) = D s 0 z := by
  have h1 : 1 ≤ (z+1).re := by simp; linarith
  have h2 : 1 ≤ (z+2).re := by simp; linarith
  have h : H s r z = D s 0 z + q r / 2 * (H s r (z+1) - H s r (z+2)) := by
    unfold H
    rw [(sumH he hg hr hz).tsum_eq_zero_add, pow_zero, one_mul,
      ← (sumH he hg hr h1).tsum_sub (sumH he hg hr h2), ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [D, pow_succ]
    ring
  unfold P
  rw [show z + 1 + 1 = z + 2 by ring, h]
  unfold q b
  have hne := den hr.1
  field_simp
  ring


lemma sum_weighted (he : Rate e) (hg : Growth s e C) (hr : r ∈ Icc (0:ℝ) 1)
    (hre : r * Real.exp e < 1) (hz : 1 ≤ z.re) :
    Summable fun n : ℕ => (-(r:ℂ)) ^ n * H s r ((n:ℂ) + z) := by
  have hp := hr.1
  have hu := (summable_geometric_of_lt_one (by positivity) hre).mul_right
    (Real.exp (C + e * ‖z‖) * 4)
  refine hu.of_norm_bounded ?_
  intro n
  have hn : 1 ≤ ((n:ℂ) + z).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    exact hz.trans (le_add_of_nonneg_left (by positivity))
  have hn' : ‖(n:ℂ) + z‖ ≤ (n:ℝ) + ‖z‖ := by simpa using norm_add_le (n:ℂ) z
  have hp' := he.pos
  rw [norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hp]
  calc
    _ ≤ r ^ n * (Real.exp (C + e * ‖(n:ℂ) + z‖) * 4) :=
      mul_le_mul_of_nonneg_left (tsum_of_norm_bounded (major _) (bound he hg hr hn))
        (by positivity)
    _ ≤ r ^ n * (Real.exp (C + e * ((n:ℝ) + ‖z‖)) * 4) := by gcongr
    _ = _ := by
      rw [show C + e * ((n:ℝ) + ‖z‖) = n * e + (C + e * ‖z‖) by ring,
        Real.exp_add, Real.exp_nat_mul, mul_pow]
      ring

lemma abel (hs : s.re < 1) (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (abelTerm s r) ((r:ℂ) * P s r 1) := by
  obtain ⟨e, he, hre⟩ := rate_for hr'
  obtain ⟨C, hc⟩ := growth (M := |s.im|) hs he.pos
  have hg := hc s le_rfl le_rfl
  have hi : r ∈ Icc (0:ℝ) 1 := ⟨hr, hr'.le⟩
  let f := fun n : ℕ => (-(r:ℂ)) ^ n * P s r ((n:ℂ) + 1)
  have hf : Summable f := by
    have h1 := sum_weighted he hg hi hre (z := 1) (by simp)
    have h2 := sum_weighted he hg hi hre (z := 1+1) (by norm_num)
    refine (h1.sub (h2.mul_left (b r))).congr ?_
    intro n
    unfold f P
    rw [add_assoc]
    ring
  have hshift := (summable_nat_add_iff 1).mpr hf
  have ht := hf.hasSum.sub hshift.hasSum
  rw [hf.tsum_eq_zero_add, add_sub_cancel_right] at ht
  have hzero : f 0 = P s r 1 := by simp [f]
  rw [hzero] at ht
  refine (ht.mul_left (r:ℂ)).congr_fun ?_
  intro n
  have hn : 1 ≤ ((n:ℂ) + 1).re := by simp
  symm
  change (r:ℂ) * (f n - f (n+1)) = (r:ℂ) * (-(r:ℂ)) ^ n * D s 0 ((n:ℂ)+1)
  rw [← recurrence he hg hi hn]
  unfold f
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  ring


lemma limit (hs : s.re < 1) :
    Tendsto (fun r : ℝ => ∑' n, abelTerm s r n) (𝓝[<] 1) (𝓝 (P s 1 1)) := by
  obtain ⟨e, he, _⟩ := rate_for (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C, hc⟩ := growth (M := |s.im|) hs he.pos
  have hg := hc s le_rfl le_rfl
  have hb : ContinuousOn b (Icc (0:ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.div
      (continuousOn_const.add Complex.continuous_ofReal.continuousOn) (fun _ h => den h.1)
  have hp : ContinuousOn (fun r : ℝ => (r:ℂ) * P s r 1) (Icc (0:ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.mul
      ((contH he hg (z := 1) (by simp)).sub
        (hb.mul (contH he hg (z := 1+1) (by norm_num))))
  have ht := (hp 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT zero_lt_one))
  simp only [Complex.ofReal_one, one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  exact (abel hs hr.1 hr.2).tsum_eq.symm

lemma H_at_zero (z : ℂ) : H 0 1 z = z + 1/2 := by
  have h1 (v : ℂ) : D 0 1 v = -1/2 := by
    simp [D]
    ring
  have h2 (n : ℕ) (v : ℂ) : D 0 (n+2) v = 0 := by
    induction n generalizing v with
    | zero => rw [Nat.zero_add, D, h1, h1, sub_self, zero_div]
    | succ n ih =>
      rw [show n.succ+2 = (n+2)+1 by omega, D, ih, ih, sub_self, zero_div]
  let f := fun n : ℕ => q 1 ^ n * D 0 n z
  have ht : ∀ n : ℕ, f (n+2) = 0 := by intro n; simp [f, h2]
  have hf : Summable f := (summable_nat_add_iff 2).mp (by simp_rw [ht]; exact summable_zero)
  change ∑' n, f n = _
  rw [hf.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hf).tsum_eq_zero_add]
  simp only [show ∀ n : ℕ, f (n+1+1) = 0 from ht, tsum_zero, add_zero, zero_add]
  unfold f
  rw [h1]
  norm_num [D, q, b]

def T (s : ℂ) := P s 1 1

lemma T_zero : T 0 = 1/4 := by
  rw [T, P, H_at_zero, H_at_zero]
  norm_num [b]

lemma analyticT : AnalyticOnNhd ℂ T {s | s.re < 1} := by
  have hi : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  exact (analyticH 1 hi (z := 1) (by simp)).sub
    ((analyticOnNhd_const (v := b 1)).mul (analyticH 1 hi (z := 1+1) (by norm_num)))


/- 取接近 exp(2πk/|t|) 的整数，使复指数的相位回到余弦为正的区域。 -/
lemma phase (t A : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ A ≤ Real.log (n+1 : ℝ) ∧
      1/2 ≤ Real.cos (Real.log (n+1 : ℝ) * t) := by
  let B := max A (max (N:ℝ) |t|)
  have align : ∃ L : ℝ, ∃ k : ℕ, B ≤ L ∧ L * |t| = k * (2 * Real.pi) := by
    rcases eq_or_ne t 0 with h|h
    · exact ⟨B, 0, le_rfl, by simp [h]⟩
    have ht := abs_pos.mpr h
    obtain ⟨k, hk⟩ := exists_nat_gt (B * |t| / (2 * Real.pi))
    refine ⟨k * (2 * Real.pi) / |t|, k, ?_, div_mul_cancel₀ _ ht.ne'⟩
    rw [le_div_iff₀ ht]
    exact ((div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk).le
  obtain ⟨L, k, hB, hk⟩ := align
  let y := Real.exp L
  let n := ⌊y⌋₊
  let x := (n:ℝ) + 1
  have hy : 0 < y := Real.exp_pos _
  have hyL : L ≤ y := by linarith [Real.add_one_le_exp L, show y = Real.exp L from rfl]
  have hn : (n:ℝ) ≤ y := Nat.floor_le hy.le
  have hxy : y < x := Nat.lt_floor_add_one y
  have hx : 0 < x := hy.trans hxy
  have hN : (N:ℝ) ≤ y := le_trans (by unfold B; exact le_max_of_le_right (le_max_left _ _))
    (hB.trans hyL)
  have ht : |t| ≤ y := le_trans (by unfold B; exact le_max_of_le_right (le_max_right _ _))
    (hB.trans hyL)
  have hl : L ≤ Real.log x := by
    simpa only [y, Real.log_exp] using Real.log_le_log hy hxy.le
  have hd : Real.log x - L ≤ 1 / y := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne', show Real.log y = L from Real.log_exp L] at hh
    refine hh.trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hy, add_mul, div_mul_cancel₀ _ hy.ne']
    unfold x
    linarith
  refine ⟨n, (Nat.le_floor hN), (le_max_left _ _).trans (hB.trans hl), ?_⟩
  have hd' : (Real.log x - L) * |t| ≤ 1 := by
    refine (mul_le_mul hd ht (abs_nonneg _) (by positivity)).trans ?_
    rw [div_mul_cancel₀ _ hy.ne']
  have hd0 := mul_nonneg (sub_nonneg.mpr hl) (abs_nonneg t)
  have hcos : Real.cos (Real.log x * t) = Real.cos (Real.log x * |t|) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  change 1/2 ≤ Real.cos (Real.log x * t)
  rw [hcos, ← Real.cos_sub_nat_mul_two_pi _ k, ← hk, ← sub_mul]
  refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
  nlinarith

lemma term_large (hs : 1 ≤ s.re) (hr : 0 < r) (n : ℕ)
    (hl : -2 * Real.log r ≤ Real.log (n+1 : ℝ))
    (hc : 1/2 ≤ Real.cos (Real.log (n+1 : ℝ) * s.im)) :
    1 ≤ ‖abelTerm s r n‖ := by
  let x := (n:ℝ) + 1
  have hx : 1 ≤ x := le_add_of_nonneg_left (by positivity)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hp : x / 2 ≤ ((x:ℂ) ^ s).re := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne'),
      ← Complex.ofReal_log hx0.le, Complex.exp_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, add_zero,
      ← Real.rpow_def_of_pos hx0]
    have hh := Real.rpow_le_rpow_of_exponent_le hx hs
    rw [Real.rpow_one] at hh
    rw [div_eq_mul_one_div]
    exact mul_le_mul hh hc (by norm_num) (by positivity)
  have hlog : 0 ≤ x * Real.log r + Real.log x * ((x:ℂ) ^ s).re := by
    have h := mul_le_mul_of_nonneg_left hp (Real.log_nonneg hx)
    change -2 * Real.log r ≤ Real.log x at hl
    nlinarith [mul_le_mul_of_nonneg_left hl hx0.le]
  have heq : (n:ℂ) + 1 = (x:ℂ) := by simp [x]
  have hrpow : r * r ^ n = Real.exp (x * Real.log r) := by
    unfold x
    rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_log hr, mul_comm]
  rw [abelTerm, heq, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hrpow,
    Real.rpow_def_of_pos hx0, ← Real.exp_add]
  exact Real.one_le_exp_iff.mpr hlog

lemma divergent (hs : 1 ≤ s.re) (hr : 0 < r) : ¬ Tendsto (abelTerm s r) atTop (𝓝 0) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by simp)))
  obtain ⟨n, hn, hl, hc⟩ := phase s.im (-2 * Real.log r) N
  exact (not_lt_of_ge (term_large hs hr n hl hc)) (hN n hn)

end Tetra

open Tetra

theorem OMA.solution : type_of% @OMA.S_mo_436662_c2.main := by
  refine ⟨T, analyticT, T_zero, fun s hs =>
    ⟨fun r hr hr' => (abel hs hr hr').summable, limit hs, ?_⟩, fun _ hs _ hr => divergent hs hr⟩
  apply not_frequently.mp
  intro h
  have hall := analyticT.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_lt 1).isPreconnected hs h
  have h0 : T 0 = 0 := hall (show (0:ℂ).re < 1 by simp)
  rw [T_zero] at h0
  norm_num at h0

end


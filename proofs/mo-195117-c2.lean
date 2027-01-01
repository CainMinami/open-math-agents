import OMAStatements.S_mo_195117_c2
open MeasureTheory Set OMA.S_mo_195117_c2
noncomputable section
/-!
两个峰都依赖同一个二次型。宽峰的质量至多为 8d²，但在靠近长轴的 q 处，
长方体 R 上的积分给出含 log(1/(16d)) 的下界。取充分小的 d 即可放大这一项。
窄峰的质量归一化为 800d²，使靠近原点的 p 也达到阈值。
中点到宽峰和窄峰支撑的距离分别至少为 1/256 和 1/10，故势值低于阈值。
-/
namespace Rod

def B (k s : ℝ) := expNegInvGlue (1 - k*s)

lemma nonneg (k s : ℝ) : 0 ≤ B k s := by
  unfold B expNegInvGlue
  split <;> positivity

lemma strict {k s t : ℝ} (hk : 0 < k) (h : s < t) (hs : 0 < B k s) :
    B k t < B k s := by
  by_cases ht : 1 - k*t ≤ 0
  · simpa [B, expNegInvGlue.zero_of_nonpos ht] using hs
  have hh : 1 - k*t < 1 - k*s := by nlinarith
  simp only [B, expNegInvGlue, if_neg ht, if_neg (not_le.mpr ((not_le.mp ht).trans hh))]
  exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ (not_le.mp ht) hh))

lemma anti {k : ℝ} (hk : 0 < k) : Antitone (B k) := by
  intro s t h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  by_cases hs : 1 - k*s ≤ 0
  · have ht : 1 - k*t ≤ 0 := by nlinarith
    simp [B, expNegInvGlue.zero_of_nonpos hs, expNegInvGlue.zero_of_nonpos ht]
  exact (strict hk h (expNegInvGlue.pos_of_pos (not_le.mp hs))).le

def U (d k : ℝ) (x : E) := B k (Q d x)
def box (d : ℝ) := Icc (-1:ℝ) 1 ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)

lemma smooth (d k : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (U d k) := by
  unfold U B Q
  apply expNegInvGlue.contDiff.comp (f := fun x : E => 1 - k * Q d x)
  unfold Q
  fun_prop

lemma small {d k : ℝ} {x : E} (h : U d k x ≠ 0) : k * Q d x < 1 := by
  by_contra! he
  exact h (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr he))

set_option maxHeartbeats 800000 in
lemma bounds {d k : ℝ} (hd : 0 < d) (hk : 2 ≤ k) {x : E}
    (h : U d k x ≠ 0) : x ∈ box d := by
  have e := small h
  unfold Q at e
  have hq : x.1^2 + (x.2.1/d)^2 + (x.2.2/d)^2 < 1 := by
    by_contra! hp
    nlinarith
  have aux (z : ℝ) (hz : (z/d)^2 < 1) : z ∈ Icc (-d) d := by
    have h1 : -1 ≤ z/d := by nlinarith
    have h2 : z/d ≤ 1 := by nlinarith
    constructor
    · linarith [(le_div_iff₀ hd).mp h1]
    · linarith [(div_le_iff₀ hd).mp h2]
  have a := sq_nonneg x.1
  have b := sq_nonneg (x.2.1/d)
  have c := sq_nonneg (x.2.2/d)
  exact ⟨⟨by nlinarith, by nlinarith⟩, aux _ (by linarith), aux _ (by linarith)⟩

lemma compact {d k : ℝ} (hd : 0 < d) (hk : 2 ≤ k) : HasCompactSupport (U d k) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) (fun _ h => bounds hd hk h)

lemma integr {d k : ℝ} (hd : 0 < d) (hk : 2 ≤ k) :
    Integrable (U d k) := (smooth d k).continuous.integrable_of_hasCompactSupport (compact hd hk)

def K (d k : ℝ) (p y : E) := U d k y / Real.sqrt (D p y)

set_option maxHeartbeats 800000 in
lemma ki {d k : ℝ} (hd : 0 < d) (hk : 2 ≤ k) {p : E} (hp : d < p.2.1 ∨ 2 ≤ p.1) :
    Integrable (K d k p) := by
  have sub : Function.support (K d k p) ⊆ box d := by
    intro y h
    apply bounds hd hk
    intro e
    exact h (by simp [K,e])
  have hc : IsCompact (box d) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_support_subset_isCompact hc sub)
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : y ∈ box d
  · apply (smooth d k).continuous.continuousAt.div
    · unfold D
      fun_prop
    · apply (Real.sqrt_pos.2 _).ne'
      unfold D
      rcases hp with h | h
      · have he : 0 < p.2.1 - y.2.1 := by linarith [hy.2.1.2]
        positivity
      · have he : 0 < p.1 - y.1 := by linarith [hy.1.2]
        positivity
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hy] with z hz
    exact (not_ne_iff.mp fun h => hz (sub h)).symm

lemma vol (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Icc (-r) r ×ˢ Icc (-r) r) = 4*r^2 := by
  change ((volume.prod volume) (Icc (-r) r ×ˢ Icc (-r) r)).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real (Icc (-r) r) * volume.real (Icc (-r) r) = _
  rw [Real.volume_real_Icc, max_eq_left (by linarith)]
  ring

set_option maxHeartbeats 800000 in
lemma mass {d : ℝ} (hd : 0 < d) : (∫ x, U d 2 x) ≤ 8*d^2 := by
  have hc : IsCompact (box d) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := box d)
    (fun x hx => not_ne_iff.mp fun h => hx (bounds hd (le_refl 2) h))]
  calc
    _ ≤ ∫ _x in box d, (1:ℝ) := by
      apply setIntegral_mono_on (integr hd le_rfl).integrableOn
        (continuousOn_const.integrableOn_compact hc) hc.measurableSet
      intro x _
      unfold U B expNegInvGlue
      split
      · norm_num
      · apply Real.exp_le_one_iff.mpr
        exact neg_nonpos.mpr (inv_nonneg.mpr (by linarith))
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      change ((volume.prod volume) (Icc (-1:ℝ) 1 ×ˢ (Icc (-d) d ×ˢ Icc (-d) d))).toReal = _
      rw [Measure.prod_prod, ENNReal.toReal_mul]
      change volume.real (Icc (-1:ℝ) 1) * volume.real (Icc (-d) d ×ˢ Icc (-d) d) = _
      rw [vol d hd.le, Real.volume_real_Icc]
      norm_num
      ring

lemma bmin {s : ℝ} (hs : s ≤ 3/8) : 1/100 ≤ B 2 s := by
  apply le_trans _ (anti (by norm_num : (0:ℝ) < 2) hs)
  norm_num [B, expNegInvGlue, Real.exp_neg]
  have h : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le h 4
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  rw [← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)

def R (d : ℝ) := Icc (1/4 + 4*d) (1/2) ×ˢ (Icc (-d/4) (d/4) ×ˢ Icc (-d/4) (d/4))
def q (d : ℝ) : E := (1/4, 2*d, 0)
def F (x : ℝ) := (1/200 : ℝ) * (x - 1/4)⁻¹

set_option maxHeartbeats 800000 in
lemma rodPoint {d : ℝ} (hd : 0 < d) {y : E} (hy : y ∈ R d) :
    F y.1 * 1 ≤ K d 2 (q d) y := by
  rcases hy with ⟨⟨a,b⟩,⟨c,e⟩,⟨g,h⟩⟩
  have aux (z : ℝ) (l : -d/4 ≤ z) (r : z ≤ d/4) : (z/d)^2 ≤ 1/16 := by
    have ll : -(1/4) ≤ z/d := (le_div_iff₀ hd).mpr (by linarith)
    have rr : z/d ≤ 1/4 := (div_le_iff₀ hd).mpr (by linarith)
    nlinarith
  have hu : 1/100 ≤ U d 2 y := by
    apply bmin
    unfold Q
    nlinarith [aux _ c e, aux _ g h]
  have hp : 0 < y.1 - 1/4 := by linarith
  have hx : 0 < Real.sqrt (D (q d) y) := by
    apply Real.sqrt_pos.mpr
    simp only [D,q]
    nlinarith [sq_nonneg (2*d-y.2.1), sq_nonneg (0-y.2.2), sq_pos_of_pos hp]
  have ub : Real.sqrt (D (q d) y) ≤ 2*(y.1-1/4) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simp only [D,q]
    have h1 : (2*d-y.2.1)^2 ≤ (3*d)^2 := by nlinarith
    have h2 : (0-y.2.2)^2 ≤ d^2 := by nlinarith
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 4*d) (show 4*d ≤ y.1-1/4 by linarith) 2]
  unfold F K
  rw [mul_one, ← div_eq_mul_inv, div_le_div_iff₀ hp hx]
  nlinarith

set_option maxHeartbeats 800000 in
lemma rod {d : ℝ} (hd : 0 < d) (ht : d < 1/1024)
    (hl : Real.log ((1/4)/(4*d)) = 100000000) :
    20000*d^2 ≤ V (U d 2) (q d) := by
  have hc : IsCompact (R d) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hi := ki hd (le_refl 2) (p := q d) (Or.inl (by simp [q]; linarith))
  have hf : ContinuousOn (fun y : E => F y.1 * 1) (R d) := by
    unfold F
    refine (continuousOn_const.mul ((continuous_fst.continuousOn.sub continuousOn_const).inv₀ ?_)).mul continuousOn_const
    intro y hy
    change y.1 - 1/4 ≠ 0
    linarith [hy.1.1]
  have le : 1/4 + 4*d ≤ 1/2 := by linarith
  have i : (∫ x in Icc (1/4 + 4*d) (1/2), F x) = 500000 := by
    unfold F
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹),
      show 1/4 + 4*d - 1/4 = 4*d by ring, show (1/2:ℝ)-1/4 = 1/4 by norm_num,
      integral_inv, hl]
    · norm_num
    · rw [uIcc_of_le (by linarith)]
      exact fun h => by linarith [h.1]
  calc
    _ ≤ ∫ y in R d, F y.1 * (1:ℝ) := by
      change _ ≤ ∫ y in R d, F y.1 * (1:ℝ) ∂(volume.prod volume)
      unfold R
      rw [setIntegral_prod_mul (μ := volume) (ν := volume) F (fun _ : ℝ × ℝ => (1:ℝ)),
        i, setIntegral_const, smul_eq_mul, neg_div, vol _ (by positivity)]
      nlinarith [sq_nonneg d]
    _ ≤ ∫ y in R d, K d 2 (q d) y := setIntegral_mono_on (hf.integrableOn_compact hc)
      hi.integrableOn hc.measurableSet (fun _ hy => rodPoint hd hy)
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ =>
      div_nonneg (nonneg _ _) (Real.sqrt_nonneg _))

def p : E := (0,1/64,0)
def m (d : ℝ) : E := (1/8,1/128 + d,0)
def W (d A : ℝ) (x : E) := U d 2 x + A * U d 10000 x

lemma splitV {d : ℝ} (hd : 0 < d) (A : ℝ) {x : E} (hx : d < x.2.1 ∨ 2 ≤ x.1) :
    V (W d A) x = V (U d 2) x + A * V (U d 10000) x := by
  unfold V W
  simp only [add_div, mul_div_assoc]
  change (∫ y, K d 2 x y + A * K d 10000 x y) = (∫ y, K d 2 x y) + A * ∫ y, K d 10000 x y
  rw [integral_add (ki hd le_rfl hx) ((ki hd (by norm_num : (2:ℝ) ≤ 10000) hx).const_mul A),
    integral_const_mul]

lemma vn (d k : ℝ) (x : E) : 0 ≤ V (U d k) x :=
  integral_nonneg fun _ => div_nonneg (nonneg _ _) (Real.sqrt_nonneg _)

lemma core {d : ℝ} {y : E} (hy : U d 10000 y ≠ 0) : y.1^2 ≤ 1/10000 := by
  have h := small hy
  unfold Q at h
  linarith [sq_nonneg (y.2.1/d), sq_nonneg (y.2.2/d)]

set_option maxHeartbeats 800000 in
lemma near {d : ℝ} (hd : 0 < d) (ht : d < 1/1024) :
    32 * (∫ y, U d 10000 y) ≤ V (U d 10000) p := by
  have hk : (2:ℝ) ≤ 10000 := by norm_num
  rw [← integral_const_mul]
  apply integral_mono ((integr hd hk).const_mul _) (ki hd hk (p := p) (.inl (by change d < 1/64; linarith)))
  intro y
  change 32 * U d 10000 y ≤ U d 10000 y / Real.sqrt (D p y)
  by_cases hy : U d 10000 y = 0
  · simp [hy]
  have b := bounds hd hk hy
  have a : 0 < 1/64 - y.2.1 := by linarith [b.2.1.2]
  have pos : 0 < Real.sqrt (D p y) := by
    apply Real.sqrt_pos.mpr
    simp only [D,p]
    positivity
  have ub : Real.sqrt (D p y) ≤ 1/32 := by
    rw [Real.sqrt_le_iff]
    simp only [D,p]
    refine ⟨by norm_num, ?_⟩
    have t : (1/64 - y.2.1)^2 ≤ (1/50:ℝ)^2 := by nlinarith [b.2.1.1]
    have z : y.2.2^2 ≤ (1/1000:ℝ)^2 := by nlinarith [b.2.2.1,b.2.2.2]
    nlinarith [core hy]
  have hn : 0 ≤ U d 10000 y := nonneg _ _
  rw [le_div_iff₀ pos]
  nlinarith

lemma upper {d k C : ℝ} (hd : 0 < d) (hk : 2 ≤ k) {x : E} (hx : d < x.2.1 ∨ 2 ≤ x.1)
    (hc : 0 < C) (h : ∀ y, U d k y ≠ 0 → (1/C)^2 ≤ D x y) :
    V (U d k) x ≤ C * (∫ y, U d k y) := by
  rw [← integral_const_mul]
  apply integral_mono (ki hd hk hx) ((integr hd hk).const_mul _)
  intro y
  change U d k y / Real.sqrt (D x y) ≤ C * U d k y
  by_cases hy : U d k y = 0
  · simp [hy]
  have hs := (Real.le_sqrt (by positivity : 0 ≤ 1/C) (by unfold D; positivity : 0 ≤ D x y)).mpr (h y hy)
  have he := (div_le_iff₀ hc).mp hs
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hs)]
  have hn : 0 ≤ U d k y := nonneg _ _
  nlinarith [mul_le_mul_of_nonneg_left he hn]

set_option maxHeartbeats 800000 in
lemma far {d A : ℝ} (hd : 0 < d) (ht : d < 1/1024) (ha : 0 < A)
    (eq : A * (∫ y, U d 10000 y) = 800*d^2)
    {x : E} (hx : 1/8 ≤ x.1) (hy : 1/128 ≤ x.2.1 ∨ 2 ≤ x.1) :
    V (W d A) x < 20000*d^2 := by
  have ho : d < x.2.1 ∨ 2 ≤ x.1 := hy.imp_left (fun h => by linarith)
  have hu : V (U d 2) x ≤ 256 * (∫ y, U d 2 y) := by
    apply upper hd le_rfl ho (by norm_num)
    intro y h
    have b := bounds hd le_rfl h
    unfold D
    rcases hy with h' | h'
    · have z : 1/256 ≤ x.2.1 - y.2.1 := by linarith [b.2.1.2]
      nlinarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2.2-y.2.2)]
    · have z : 1/256 ≤ x.1 - y.1 := by linarith [b.1.2]
      nlinarith [sq_nonneg (x.2.1-y.2.1),sq_nonneg (x.2.2-y.2.2)]
  have hv : V (U d 10000) x ≤ 10 * (∫ y, U d 10000 y) := by
    apply upper hd (by norm_num) ho (by norm_num)
    intro y h
    have z : 1/10 ≤ x.1 - y.1 := by nlinarith [core h]
    unfold D
    nlinarith [sq_nonneg (x.2.1-y.2.1),sq_nonneg (x.2.2-y.2.2)]
  rw [splitV hd A ho]
  nlinarith [mass hd, mul_le_mul_of_nonneg_left hv ha.le, sq_pos_of_pos hd]

set_option maxHeartbeats 800000 in
lemma admiss {d A : ℝ} (hd : 0 < d) (ha : 0 < A) :
    Admissible d (fun s => B 2 s + A * B 10000 s) (W d A) := by
  have hk : (2:ℝ) ≤ 10000 := by norm_num
  have sub : Function.support (W d A) ⊆ {x | Q d x ≤ 1/2} := by
    intro x h
    change Q d x ≤ 1/2
    by_contra! he
    have h₁ : U d 2 x = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    have h₂ : U d 10000 x = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
    exact h (by simp [W,h₁,h₂])
  refine ⟨hd, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (by norm_num))
      (mul_nonneg ha.le (nonneg _ _))
  · exact fun _ => add_nonneg (nonneg _ _) (mul_nonneg ha.le (nonneg _ _))
  · intro s t h
    exact add_le_add (anti (by norm_num : (0:ℝ) < 2) h)
      (mul_le_mul_of_nonneg_left (anti (by norm_num : (0:ℝ) < 10000) h) ha.le)
  · intro s t h hs
    have hb : 0 < B 2 s := by
      apply expNegInvGlue.pos_of_pos
      by_contra! e
      have e' : 1 - 10000*s ≤ 0 := by linarith
      simp [B,expNegInvGlue.zero_of_nonpos e,expNegInvGlue.zero_of_nonpos e'] at hs
    exact add_lt_add_of_lt_of_le (strict (by norm_num) h hb)
      (mul_le_mul_of_nonneg_left (anti (by norm_num : (0:ℝ) < 10000) h.le) ha.le)
  · exact (smooth d 2).add (contDiff_const.mul (smooth d 10000))
  · apply HasCompactSupport.of_support_subset_isCompact (K := box d)
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    intro x h
    by_cases hx : U d 2 x = 0
    · apply bounds hd hk
      intro e
      exact h (by simp [W,hx,e])
    exact bounds hd le_rfl hx
  · have hc : Continuous (Q d) := by unfold Q; fun_prop
    exact (closure_minimal sub (isClosed_le hc continuous_const)).trans
      (fun _ h => lt_of_le_of_lt h (by norm_num : (1:ℝ)/2 < 1))

set_option maxHeartbeats 800000 in
lemma thin : ∃ d : ℝ, 0 < d ∧ d < 1/1024 ∧ Real.log ((1/4)/(4*d)) = 100000000 := by
  refine ⟨1 / (16 * Real.exp 100000000), by positivity, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp 100000000]
  · have he : (1/4)/(4*(1/(16*Real.exp 100000000))) = Real.exp 100000000 := by
      field_simp
      ring
    rw [he, Real.log_exp]

end Rod
open Rod

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_195117_c2.main := by
  obtain ⟨d,hd,ht,hl⟩ := thin
  have h0 : U d 10000 0 ≠ 0 := by
    apply ne_of_gt
    apply expNegInvGlue.pos_of_pos
    norm_num [Q]
  have hm : 0 < ∫ y, U d 10000 y :=
    (smooth d 10000).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (compact hd (by norm_num)) (fun _ => nonneg _ _) h0
  let A := 800*d^2 / (∫ y, U d 10000 y)
  have ha : 0 < A := by unfold A; positivity
  have eq : A * (∫ y, U d 10000 y) = 800*d^2 := div_mul_cancel₀ _ hm.ne'
  have hp : 20000*d^2 ≤ V (W d A) p := by
    rw [splitV hd A (Or.inl (by change d < 1/64; linarith))]
    nlinarith [vn d 2 p, mul_le_mul_of_nonneg_left (near hd ht) ha.le, sq_nonneg d]
  have hq : 20000*d^2 ≤ V (W d A) (q d) := by
    rw [splitV hd A (Or.inl (by change d < 2*d; linarith))]
    exact le_add_of_le_of_nonneg (rod hd ht hl) (mul_nonneg ha.le (vn _ _ _))
  have hmid : V (W d A) (m d) < 20000*d^2 :=
    far hd ht ha eq le_rfl (Or.inl (by change 1/128 ≤ 1/128 + d; linarith))
  refine ⟨d, _, W d A, admiss hd ha, ?_, 20000*d^2, by positivity, ?_⟩
  · let z : E := ((1/64)/d,0,0)
    have hz : 2 ≤ z.1 := (le_div_iff₀ hd).mpr (by linarith)
    refine ⟨p,z,?_,ne_of_gt ((far hd ht ha eq (by linarith : 1/8 ≤ z.1) (.inr hz)).trans_le hp)⟩
    simp [Q,p,z]
  · intro hc
    have h : 20000*d^2 ≤ V (W d A) ((1/2:ℝ) • p + (1/2:ℝ) • q d) :=
      hc hp hq (by norm_num) (by norm_num) (by norm_num)
    have e : (1/2:ℝ) • p + (1/2:ℝ) • q d = m d := by
      ext <;> simp [p,q,m] <;> ring
    rw [e] at h
    exact hmid.not_ge h

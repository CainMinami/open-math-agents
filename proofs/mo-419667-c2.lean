import OMAStatements.S_mo_419667_c2

/-!
从终值时刻向过去比较。令 D = 10²⁴，B = 10¹⁹，在椭圆 P < 1 中取
W = B ((t/D + P)⁻¹ - 2 (1-P)⁻²)。终值时 W 严格低于 -1，
在椭圆边界趋于负无穷，在中心随 t 趋于零而趋于正无穷。

估计中，B² ≥ y√y 使反应项控制 (W/B)²。接近空间边缘时，
负项的平方控制 (1-P)⁻⁴，内区则可用常数项 1 吸收余项。
因此 W 代入方程的左边严格为正。首次接触时，u 的时间右导数和
两个空间二阶导数都不小于 W 的相应导数，漂移项相等，与方程矛盾。
-/

open Set Filter Topology OMA.S_mo_419667_c2
noncomputable section

namespace Blowup

private lemma timeCmp {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x)
    (he : f x = g x) (h : ∀ᶠ s in 𝓝[>] x, g s ≤ f s) : b ≤ a := by
  apply sub_nonneg.mp
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.mp (hf.sub hg)).2)
  filter_upwards [h, self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, he, sub_self, sub_zero]
  exact div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (le_of_lt hxy))

private lemma spaceCmp {f g g' : ℝ → ℝ} {x b : ℝ}
    (hf : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ f s)
    (hf' : DifferentiableAt ℝ (deriv f) x)
    (hg : ∀ᶠ s in 𝓝 x, HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' b x)
    (he : f x = g x) (h : ∀ᶠ s in 𝓝 x, g s ≤ f s) :
    deriv f x = g' x ∧ b ≤ deriv (deriv f) x := by
  have hm : IsLocalMin (f - g) x := by
    change ∀ᶠ s in 𝓝 x, (f - g) x ≤ (f - g) s
    filter_upwards [h] with s hs
    simpa [he] using sub_nonneg.mpr hs
  have hd := hf.self_of_nhds.hasDerivAt.sub hg.self_of_nhds
  refine ⟨sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd), ?_⟩
  have e : deriv (f - g) =ᶠ[𝓝 x] deriv f - g' := by
    filter_upwards [hf, hg] with s hs ht
    exact (hs.hasDerivAt.sub ht).deriv
  have h₂ := ((hf'.hasDerivAt.sub hg').congr_of_eventuallyEq e).deriv
  by_contra! hn
  have hm' := isLocalMax_of_deriv_deriv_neg (show deriv (deriv (f - g)) x < 0 by
    rw [h₂]; exact sub_neg.mpr hn) hm.deriv_eq_zero hd.continuousAt
  have ec : f - g =ᶠ[𝓝 x] fun _ => (f - g) x := by
    filter_upwards [show ∀ᶠ s in 𝓝 x, (f - g) x ≤ (f - g) s from hm,
      show ∀ᶠ s in 𝓝 x, (f - g) s ≤ (f - g) x from hm'] with s hs ht
    exact le_antisymm ht hs
  rw [ec.deriv.deriv_eq] at h₂
  simp at h₂
  linarith

private abbrev D : ℝ := 10^24
private abbrev B : ℝ := 10^19

-- 椭圆的长轴沿 y 方向，使漂移对径向变量的正贡献足够小。
private def P (x y : ℝ) := (x - 2*D)^2 / D + (y - 2*D)^2 / D^2
private def X (x : ℝ) := 2*(x - 2*D) / D
private def Y (y : ℝ) := 2*(y - 2*D) / D^2

private def R (t p : ℝ) := (t / D + p)⁻¹
private def S (p : ℝ) := (1 - p)⁻¹
private def W (t p : ℝ) := B * (R t p - 2 * S p ^ 2)
private def L (t p : ℝ) := -B * (R t p ^ 2 + 4 * S p ^ 3)
private def H (t p : ℝ) := B * (2 * R t p ^ 3 - 12 * S p ^ 4)

private lemma invD {f : ℝ → ℝ} {x a : ℝ} (h : HasDerivAt f a x) (hn : f x ≠ 0) :
    HasDerivAt (fun s => (f s)⁻¹) (-a * ((f x)⁻¹)^2) x := by
  simpa only [div_eq_mul_inv, inv_pow] using! h.inv hn

private lemma radial {t p : ℝ} (hz : 0 < t / D + p) (hq : p < 1) :
    HasDerivAt (W t) (L t p) p ∧ HasDerivAt (L t) (H t p) p := by
  have dr : HasDerivAt (R t) (-(R t p)^2) p := by
    apply (invD ((hasDerivAt_id' p).const_add (t / D)) hz.ne').congr_deriv
    unfold R
    ring
  have ds : HasDerivAt S (S p ^ 2) p := by
    apply (invD ((hasDerivAt_id' p).const_sub 1) (sub_pos.mpr hq).ne').congr_deriv
    unfold S
    ring
  constructor
  · apply ((dr.fun_sub ((ds.pow 2).const_mul 2)).const_mul B).congr_deriv
    unfold L
    norm_num
    ring
  · apply (((dr.pow 2).fun_add ((ds.pow 3).const_mul 4)).const_mul (-B)).congr_deriv
    unfold H
    norm_num
    ring

private lemma wt {t p : ℝ} (hz : 0 < t / D + p) :
    HasDerivAt (fun s => W s p) (-B / D * R t p ^ 2) t := by
  have dr := invD (((hasDerivAt_id' t).div_const D).add_const p) hz.ne'
  apply ((dr.sub_const (2 * S p ^ 2)).const_mul B).congr_deriv
  unfold R
  ring

private lemma spaceBound {t x c : ℝ} {f p v : ℝ → ℝ}
    (ht : 0 < t) (hp : 0 ≤ p x) (hq : p x < 1)
    (dp : ∀ s, HasDerivAt p (v s) s) (dv : HasDerivAt v c x)
    (hf : ∀ᶠ s in 𝓝 x, DifferentiableAt ℝ f s)
    (hf' : DifferentiableAt ℝ (deriv f) x)
    (he : f x = W t (p x)) (h : ∀ᶠ s in 𝓝 x, W t (p s) ≤ f s) :
    deriv f x = L t (p x) * v x ∧
    H t (p x) * (v x)^2 + L t (p x) * c ≤ deriv (deriv f) x := by
  have hz : 0 < t / D + p x := by unfold D; positivity
  refine spaceCmp (g := fun s => W t (p s)) (g' := fun s => L t (p s) * v s)
    hf hf' ?_ ?_ he h
  · have hc := (dp x).continuousAt
    filter_upwards [hc.eventually (gt_mem_nhds hq),
      (hc.const_add (t / D)).eventually (lt_mem_nhds hz)] with s hs hz'
    exact (radial hz' hs).1.comp s (dp s)
  · apply (((radial hz hq).2.comp x (dp x)).fun_mul dv).congr_deriv
    simp only [Function.comp_apply]
    ring

private lemma px (x y : ℝ) : HasDerivAt (fun a => P a y) (X x) x := by
  apply (((((hasDerivAt_id' x).sub_const (2*D)).pow 2).div_const D).add_const
    ((y - 2*D)^2 / D^2)).congr_deriv
  unfold X
  norm_num

private lemma py (x y : ℝ) : HasDerivAt (P x) (Y y) y := by
  apply (((((hasDerivAt_id' y).sub_const (2*D)).pow 2).div_const (D^2)).const_add
    ((x - 2*D)^2 / D)).congr_deriv
  unfold Y
  norm_num

private lemma dx (x : ℝ) : HasDerivAt X (2 / D) x := by
  simpa only [mul_one] using! (((hasDerivAt_id' x).sub_const (2*D)).const_mul 2).div_const D

private lemma dy (y : ℝ) : HasDerivAt Y (2 / D^2) y := by
  simpa only [mul_one] using! (((hasDerivAt_id' y).sub_const (2*D)).const_mul 2).div_const (D^2)

private lemma ppos (x y : ℝ) : 0 ≤ P x y := by
  unfold P D
  positivity

private lemma geom {x y : ℝ} (hp : P x y < 1) :
    B * (2 / D + 2 / D^2 + (x-y)*Y y) ≤ 1 / 10000 ∧
    B * (X x ^ 2 + Y y ^ 2) ≤ 1 / 10000 ∧
    x ∈ Icc D (3*D) ∧ y ∈ Icc D (3*D) := by
  have hx := sq_nonneg (x-2*D)
  have hy := sq_nonneg (y-2*D)
  unfold P at hp
  have ex : (x-2*D)^2 < D := by
    norm_num [D] at hp hy ⊢
    linarith only [hp, hy]
  have ey : (y-2*D)^2 < D^2 := by
    norm_num [D] at hp hx ⊢
    linarith only [hp, hx]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · norm_num [D, B, Y] at ex hy ⊢
    linarith only [ex, hy, sq_nonneg (x-y)]
  · norm_num [D, B, X, Y] at ex ey ⊢
    linarith only [ex, ey]
  all_goals
    have h₁ := sq_nonneg (x-D)
    have h₂ := sq_nonneg (x-3*D)
    have h₃ := sq_nonneg (y-D)
    have h₄ := sq_nonneg (y-3*D)
    norm_num [D] at h₁ h₂ h₃ h₄ ex ey ⊢
    linarith only [ex, ey, h₁, h₂, h₃, h₄]

private lemma shape {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hq : p < 1) :
    0 < R t p ∧ 1 ≤ S p ∧ S p ^ 4 ≤ 16 + (R t p - 2 * S p ^ 2)^2 := by
  have hz : 0 < t / D + p := by unfold D; positivity
  have hq' := sub_pos.mpr hq
  have hr : 0 < R t p := inv_pos.mpr hz
  have hs : 1 ≤ S p := by
    unfold S
    rw [← one_div, le_div_iff₀ hq']
    linarith
  refine ⟨hr, hs, ?_⟩
  by_cases hc : p ≤ 1/2
  · have hu : S p ≤ 2 := by
      unfold S
      rw [← one_div, div_le_iff₀ hq']
      linarith
    have h4 := pow_le_pow_left₀ (show 0 ≤ S p by linarith) hu 4
    linarith only [h4, sq_nonneg (R t p - 2 * S p ^ 2)]
  · have hu : 2 ≤ S p := by
      unfold S
      rw [← one_div, le_div_iff₀ hq']
      linarith
    have hv : R t p ≤ 2 := by
      unfold R
      rw [← one_div, div_le_iff₀ hz]
      linarith [show 0 < t / D by unfold D; positivity]
    have he : S p ^ 2 ≤ 2 * S p ^ 2 - R t p := by nlinarith
    linarith only [pow_le_pow_left₀ (sq_nonneg (S p)) he 2]

private lemma reaction {y w : ℝ} (hy : 0 < y) (hy' : y ≤ 3*D) :
    w^2 ≤ (B*w)^2 / (y * Real.sqrt y) := by
  have hs : Real.sqrt y ≤ 2 * 10^12 := by
    norm_num [D] at hy' ⊢
    nlinarith [Real.sq_sqrt hy.le]
  have hb : y * Real.sqrt y ≤ B^2 := by
    have hh := mul_le_mul hy' hs (Real.sqrt_nonneg _) (by unfold D; positivity)
    norm_num [D, B] at hh ⊢
    linarith only [hh]
  rw [le_div_iff₀ (by positivity), mul_pow, mul_comm (B^2)]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

private lemma estimate {r s a b : ℝ} (hr : 0 < r) (hs : 1 ≤ s)
    (h4 : s^4 ≤ 16 + (r - 2*s^2)^2) (ha : a ≤ 1/10000)
    (hb : b ≤ 1/10000) (hb' : 0 ≤ b) :
    0 < -B / D * r^2 - a * (r^2 + 4*s^3) + b * (2*r^3 - 12*s^4) +
      (r - 2*s^2)^2 + 1 := by
  have hs' : 0 ≤ s := by linarith
  have h3 : s^3 ≤ s^4 := by
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hs (pow_nonneg hs' 3)
  have h2 : r^2 ≤ 2*(r - 2*s^2)^2 + 8*s^4 := by
    linarith only [sq_nonneg (r - 4*s^2)]
  have ha' := mul_le_mul_of_nonneg_right ha (show 0 ≤ r^2 + 4*s^3 by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hb (show 0 ≤ s^4 by positivity)
  have h₂ : 0 ≤ b * r^3 := by positivity
  norm_num [D, B]
  linarith only [ha', h₁, h₂, h2, h3, h4, sq_nonneg (r - 2*s^2)]

-- 在整个椭圆内部，比较函数代入原方程后得到严格正值。
private lemma strict {t x y : ℝ} (ht : 0 < t) (hq : P x y < 1) (hy : 0 < y) :
    let p := P x y
    0 < -B / D * R t p ^ 2 +
      (H t p * Y y ^ 2 + L t p * (2 / D^2)) +
      (H t p * X x ^ 2 + L t p * (2 / D)) +
      (x-y) * (L t p * Y y) + W t p ^ 2 / (y * Real.sqrt y) + 1 := by
  dsimp only
  obtain ⟨ha, hb, _, _, hy'⟩ := geom hq
  obtain ⟨hr, hs, h4⟩ := shape ht (ppos x y) hq
  have e := estimate hr hs h4 ha hb (by unfold B; positivity)
  have g := reaction (w := R t (P x y) - 2 * S (P x y) ^ 2) hy hy'
  unfold W L H
  linarith only [e, g]

-- 清掉分母后，接触条件在闭柱体上连续，包含两个奇异边界。
private def F (t p v : ℝ) :=
  (t / D + p) * ((1-p)^2 * v + 2*B) - B * (1-p)^2

private lemma factor {t p v : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hq : p < 1) :
    F t p v = (t / D + p) * (1-p)^2 * (v - W t p) := by
  have hz : 0 < t / D + p := by unfold D; positivity
  have hn := (sub_pos.mpr hq).ne'
  unfold F W R S
  generalize h : t / D + p = z at *
  generalize k : 1 - p = q at *
  field_simp
  ring

private lemma above {t p v : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (hq : p < 1)
    (h : 0 ≤ F t p v) : W t p ≤ v := by
  rw [factor ht hp hq] at h
  have h1 := sub_pos.mpr hq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by unfold D; positivity))

private lemma terminal {T p : ℝ} (hT : D ≤ T) (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 < F T p (-1) := by
  have h₁ : 1 ≤ T / D + p := by
    have : 1 ≤ T / D := (le_div_iff₀ (by unfold D; positivity)).mpr (by simpa using hT)
    linarith
  have h₂ : (1-p)^2 ≤ 1 := by nlinarith
  have h₃ : 0 ≤ (1-p)^2 * (-1) + 2*B := by norm_num [B]; linarith
  have h₄ := mul_le_mul_of_nonneg_right h₁ h₃
  unfold F
  norm_num [B] at h₄ ⊢
  linarith only [h₂, h₄]

private abbrev Box := Icc D (3*D) ×ˢ Icc D (3*D)
private abbrev U := ℝ → ℝ → ℝ → ℝ
private def gap (u : U) (z : ℝ × ℝ × ℝ) :=
  F z.1 (P z.2.1 z.2.2) (u z.1 z.2.1 z.2.2)

private lemma gapCont {T : ℝ} {Ω : Set (ℝ × ℝ)} {u : U}
    (hsub : Box ⊆ Ω) (hu : IsSolution T Ω u) :
    ContinuousOn (gap u) (Icc 0 T ×ˢ Box) := by
  have hv := hu.1.mono (Set.prod_mono (Subset.refl (Icc 0 T)) hsub)
  unfold gap F P
  fun_prop

private lemma contact {T : ℝ} {Ω : Set (ℝ × ℝ)} {u : U}
    (hT : D ≤ T) (hsub : Box ⊆ Ω) (hu : IsSolution T Ω u) :
    ∃ t x y : ℝ, t ∈ Ioo 0 T ∧ P x y < 1 ∧ u t x y = W t (P x y) ∧
      ∀ s ∈ Icc t T, ∀ a b : ℝ, P a b < 1 → W s (P a b) ≤ u s a b := by
  let K := Icc 0 T ×ˢ Box
  let A := {z : ℝ × ℝ × ℝ | z ∈ K ∧ P z.2.1 z.2.2 ≤ 1}
  let E := {z : ℝ × ℝ × ℝ | z ∈ A ∧ gap u z ≤ 0}
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have ha : IsCompact A := by
    apply hk.of_isClosed_subset _ (fun z hz => hz.1)
    exact hk.isClosed.isClosed_le (by unfold P; fun_prop) continuousOn_const
  have hc : ContinuousOn (gap u) K := gapCont hsub hu
  have he : IsCompact E := by
    apply ha.of_isClosed_subset _ (fun z hz => hz.1)
    exact ha.isClosed.isClosed_le (hc.mono fun z hz => hz.1) continuousOn_const
  have hT' : 0 < T := lt_of_lt_of_le (by unfold D; positivity) hT
  have hm : (2*D, 2*D) ∈ Box := by norm_num [Box, D]
  have h0 : P (2*D) (2*D) = 0 := by simp [P]
  have hmid : ContinuousWithinAt (fun s => gap u (s, 2*D, 2*D)) (Icc 0 T) 0 := by
    have h := hc.comp (f := fun s => (s, 2*D, 2*D))
      (show ContinuousOn (fun s : ℝ => (s, 2*D, 2*D)) (Icc 0 T) by fun_prop)
      (fun s hs => ⟨hs, hm⟩)
    exact h 0 (left_mem_Icc.mpr hT'.le)
  have hneg : gap u (0, 2*D, 2*D) < 0 := by
    simp only [gap, h0]
    norm_num [F, B]
  have hmright : Tendsto (fun s => gap u (s, 2*D, 2*D)) (𝓝[>] 0)
      (𝓝 (gap u (0, 2*D, 2*D))) :=
    hmid.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hT'))
  obtain ⟨s, hs, hsT, hsneg⟩ := (show ∀ᶠ s in 𝓝[>] (0:ℝ),
      0 < s ∧ s < T ∧ gap u (s, 2*D, 2*D) < 0 from by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hT'),
      hmright.eventually (gt_mem_nhds hneg)] with s hs ht hn
    exact ⟨hs, ht, hn⟩).exists
  have hse : (s, 2*D, 2*D) ∈ E :=
    ⟨⟨⟨⟨hs.le, hsT.le⟩, hm⟩, by simp [h0]⟩, hsneg.le⟩
  obtain ⟨⟨t,x,y⟩, ⟨⟨⟨ht, hxy⟩, hp⟩, hv⟩, hmax⟩ :=
    he.exists_isMaxOn ⟨_, hse⟩ (continuous_fst.continuousOn)
  change P x y ≤ 1 at hp
  change F t (P x y) (u t x y) ≤ 0 at hv
  change t ∈ Icc 0 T at ht
  have ht0 : 0 < t := hs.trans_le (hmax hse)
  have htT : t < T := by
    refine lt_of_le_of_ne ht.2 ?_
    intro eq
    rw [eq, hu.2.1 x y (hsub hxy)] at hv
    exact (terminal hT (ppos x y) hp).not_ge hv
  have hq : P x y < 1 := by
    refine lt_of_le_of_ne hp ?_
    intro eq
    rw [eq] at hv
    simp only [F, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add,
      mul_zero, sub_zero] at hv
    exact (show 0 < (t / D + 1) * (2*B) by unfold D B; positivity).not_ge hv
  have hall : ∀ r ∈ Icc t T, ∀ a b : ℝ, P a b < 1 → W r (P a b) ≤ u r a b := by
    intro r hr a b hp'
    have hab : (a,b) ∈ Box := (geom hp').2.2
    have hr0 := ht0.trans_le hr.1
    apply above hr0 (ppos a b) hp'
    have hpos : ∀ w ∈ Ioc t T, 0 ≤ gap u (w,a,b) := by
      intro w hw
      by_contra! hn
      exact hw.1.not_ge (hmax (show (w,a,b) ∈ E from
        ⟨⟨⟨⟨ht0.le.trans hw.1.le, hw.2⟩, hab⟩, hp'.le⟩, hn.le⟩))
    rcases hr.1.eq_or_lt with eq | hlt
    · subst r
      have hc' : ContinuousOn (fun w => gap u (w,a,b)) (Icc 0 T) :=
        hc.comp (f := fun w => (w,a,b)) (by fun_prop) (fun w hw => ⟨hw, hab⟩)
      have hn : ContinuousAt (fun w => gap u (w,a,b)) t :=
        hc'.continuousAt (Icc_mem_nhds ht0 htT)
      apply ge_of_tendsto (hn.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t)))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT)]
        with w hw hw'
      exact hpos w ⟨hw, le_of_lt hw'⟩
    · exact hpos r ⟨hlt, hr.2⟩
  refine ⟨t, x, y, ⟨ht0, htT⟩, hq, le_antisymm ?_ (hall t ⟨le_rfl, htT.le⟩ x y hq), hall⟩
  rw [factor ht0 (ppos x y) hq] at hv
  have h₁ := sub_pos.mpr hq
  have h₂ := ppos x y
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hv (by unfold D; positivity))

private lemma impossible {T : ℝ} {Ω : Set (ℝ × ℝ)} {u : U}
    (hT : D ≤ T) (hy : ∀ z ∈ Ω, 0 < z.2)
    (hsub : Box ⊆ Ω) (hu : IsSolution T Ω u) : False := by
  obtain ⟨t,x,y,ht,hq,he,hall⟩ := contact hT hsub hu
  have hxy : (x,y) ∈ Ω := hsub (geom hq).2.2
  obtain ⟨dt, _, _, dxx, dyy, eq⟩ := hu.2.2 t x y ht hxy
  have hz : 0 < t / D + P x y := by
    have ht0 := ht.1
    have hp0 := ppos x y
    unfold D
    positivity
  have et := timeCmp dt.hasDerivAt (wt hz) he (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
      with s hs hs'
    exact hall s ⟨le_of_lt hs, le_of_lt hs'⟩ x y hq)
  have hx : ∀ᶠ a in 𝓝 x, P a y < 1 :=
    (px x y).continuousAt.eventually (gt_mem_nhds hq)
  have hy' : ∀ᶠ b in 𝓝 y, P x b < 1 :=
    (py x y).continuousAt.eventually (gt_mem_nhds hq)
  have ec := hall t ⟨le_rfl, ht.2.le⟩
  obtain ⟨_, ex⟩ := spaceBound (p := fun a => P a y) (v := X) (x := x) ht.1 (ppos x y) hq (fun a => px a y) (dx x)
    (f := fun a => u t a y) (by
      filter_upwards [hx] with a ha
      exact (hu.2.2 t a y ht (hsub (geom ha).2.2)).2.1)
    dxx he (hx.mono fun a ha => ec a y ha)
  obtain ⟨ey', ey⟩ := spaceBound ht.1 (ppos x y) hq (py x) (dy y)
    (f := u t x) (by
      filter_upwards [hy'] with b hb
      exact (hu.2.2 t x b ht (hsub (geom hb).2.2)).2.2.1)
    dyy he (hy'.mono fun b hb => ec x b hb)
  rw [ey', he] at eq
  have es := strict ht.1 hq (hy _ hxy)
  linarith only [es, eq, et, ex, ey]

end Blowup

theorem OMA.solution : type_of% @OMA.S_mo_419667_c2.main := by
  rintro T Ω hT _ hy hsub ⟨u, hu⟩
  exact Blowup.impossible hT hy hsub hu

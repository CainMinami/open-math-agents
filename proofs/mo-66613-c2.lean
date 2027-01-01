import OMAStatements.S_mo_66613_c2

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_66613_c2
namespace Graph

variable (g : Graph)

def P (x u : ℝ) := g.F u - (u - x)^2 / 2
def W (x : ℝ) := g.P x (g.r x)
def V (x : ℝ) := g.F (g.l x) + (x - g.l x)^2 / 2

lemma nn {x : ℝ} (hx : x ∈ (Icc (0 : ℝ) 1)) : 0 ≤ g.f x := by
  rcases hx with ⟨hx, hx'⟩
  rcases hx.eq_or_lt with h|h
  · rw [← h, g.zero]
  rcases hx'.eq_or_lt with h'|h'
  · rw [h', g.one]
  exact (g.pos _ ⟨h,h'⟩).le

lemma dP (x t : ℝ) : HasDerivAt (g.P x) (g.f t - (t - x)) t := by
  convert (g.prim t).sub ((((hasDerivAt_id' t).sub_const x).pow 2).div_const 2) using 1
  all_goals first | rfl | norm_num

lemma monoP {x a b : ℝ} (h : ∀ u ∈ Ioo a b, u - g.f u ≤ x) :
    MonotoneOn (g.P x) (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t _ => (g.dP x t).continuousAt.continuousWithinAt)
    (fun t _ => (g.dP x t).differentiableAt.differentiableWithinAt)
  rw [interior_Icc]
  intro t ht
  rw [(g.dP x t).deriv]
  linarith [h t ht]

-- 右侧射线越过切点时，左侧首次交点从右连续，因而右侧原函数值不能跳跃。
lemma rightLimit (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {z t : ℝ} (hz : z ∈ (Icc (0 : ℝ) 1))
    (hz1 : z < 1) (ht : t ∈ (Icc (0 : ℝ) 1)) (h : ∀ u ∈ Icc 0 t, u - g.f u ≤ z) :
    g.P z t ≤ g.W z := by
  obtain ⟨v, -, hv, hvz⟩ := exists_seq_strictAnti_tendsto z
  let u := fun n => min (v n) 1
  have hu : ∀ n, z < u n := fun n => lt_min (hv n) hz1
  have ui : ∀ n, u n ∈ (Icc (0 : ℝ) 1) := fun n => ⟨hz.1.trans (hu n).le, min_le_right _ _⟩
  have uz : Tendsto u atTop (𝓝 z) := by
    simpa only [min_eq_left hz1.le] using hvz.min (tendsto_const_nhds (x := (1 : ℝ)))
  obtain ⟨a, -, φ, hφ, ha⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => g.l (u n)) (s := (Icc (0 : ℝ) 1))
    (fun n => ⟨(g.left _ (ui n)).1, (g.left _ (ui n)).2.trans (ui n).2⟩)
  have huφ := uz.comp hφ.tendsto_atTop
  change Tendsto (fun n => g.l (u (φ n))) atTop (𝓝 a) at ha
  have az : a ≤ z := le_of_tendsto_of_tendsto ha huφ
    (Eventually.of_forall fun n => (g.left _ (ui (φ n))).2)
  have fa : g.f a = z - a := tendsto_nhds_unique (g.cont.continuousAt.tendsto.comp ha)
    ((huφ.sub ha).congr (fun n => (g.hitL _ (ui (φ n))).symm))
  have al : a = g.l z := by
    apply le_antisymm
    · by_contra! hn
      linarith [g.firstL z hz a ⟨hn,az⟩]
    · apply ge_of_tendsto ha
      filter_upwards with n
      by_contra! hn
      have hu' := hu (φ n)
      linarith [g.firstL _ (ui (φ n)) (g.l z)
        ⟨hn, (g.left z hz).2.trans hu'.le⟩, g.hitL z hz]
  subst a
  have hF : Continuous g.F := continuous_iff_continuousAt.mpr fun x => (g.prim x).continuousAt
  have ar := (hc z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨huφ, Eventually.of_forall fun n => ui (φ n)⟩)
  have vl : Tendsto (fun n => g.V (u (φ n))) atTop (𝓝 (g.V z)) :=
    (hF.continuousAt.tendsto.comp ha).add (((huφ.sub ha).pow 2).div_const 2)
  have pl : Tendsto (fun n => g.P (u (φ n)) t) atTop (𝓝 (g.P z t)) :=
    tendsto_const_nhds.sub (((tendsto_const_nhds.sub huφ).pow 2).div_const 2)
  rw [show g.W z = g.area z + g.V z from (sub_add_cancel _ _).symm]
  apply le_of_tendsto_of_tendsto pl (ar.add vl)
  filter_upwards with n
  let y := u (φ n)
  have hy : y ∈ (Icc (0 : ℝ) 1) := ui _
  have tr : t ≤ g.r y := by
    by_contra! hn
    have h1 := h (g.r y) ⟨hy.1.trans (g.right _ hy).1, hn.le⟩
    linarith [g.hitR _ hy, show z < y from hu _]
  have m : MonotoneOn (g.P y) (Icc t (g.r y)) := by
    apply g.monoP
    intro w hw
    rcases le_total w y with hw'|hw'
    · linarith [g.nn (x := w) ⟨ht.1.trans hw.1.le, hw'.trans hy.2⟩]
    · linarith [g.firstR _ hy w ⟨hw',hw.2⟩]
  change g.P y t ≤ g.W y - g.V y + g.V y
  rw [sub_add_cancel]
  exact m (left_mem_Icc.mpr tr) (right_mem_Icc.mpr tr) tr

-- 若 u - f(u) 曾下降，取此前的最大值 z。越过 z 时多出来的
-- 面积必须为零，于是从首次交点到 u 的整段都在射线上。
lemma contact (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ (Icc (0 : ℝ) 1)) :
    t - g.f t ∈ (Icc (0 : ℝ) 1) ∧ g.W (t - g.f t) = g.P (t - g.f t) t ∧
    ∀ u ∈ Icc 0 t, u - g.f u ≤ t - g.f t := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1)
    (continuous_id.sub g.cont).continuousOn
  let z := m - g.f m
  have bound : ∀ u ∈ Icc 0 t, u - g.f u ≤ z := fun _ hu => hmax hu
  have hz0 : 0 ≤ z := by simpa [g.zero] using bound 0 (left_mem_Icc.mpr ht.1)
  have zm : z ≤ m := sub_le_self _ (g.nn ⟨hm.1,hm.2.trans ht.2⟩)
  have hz : z ∈ (Icc (0 : ℝ) 1) := ⟨hz0,zm.trans (hm.2.trans ht.2)⟩
  have rm : g.r z ≤ m := by
    by_contra! hn
    have hh := g.firstR z hz m ⟨zm,hn⟩
    dsimp [z] at hh
    linarith
  have rt := rm.trans hm.2
  have eq : t - g.f t = z ∧ g.W z = g.P z t := by
    rcases rt.eq_or_lt with he|he
    · rw [← he, g.hitR z hz, sub_sub_cancel]
      exact ⟨rfl,rfl⟩
    have rz := g.right _ hz
    have up := g.rightLimit hc hz (by linarith [rz.1,ht.2]) ht bound
    have mo : MonotoneOn (g.P z) (Icc (g.r z) t) :=
      g.monoP fun u hu => bound u ⟨hz0.trans (rz.1.trans hu.1.le), hu.2.le⟩
    have flat : ∀ u ∈ Icc (g.r z) t, g.P z u = g.P z t := by
      intro u hu
      exact le_antisymm (mo hu (right_mem_Icc.mpr rt) hu.2)
        (up.trans (mo (left_mem_Icc.mpr rt) hu hu.1))
    have hd : HasDerivWithinAt (g.P z) 0 (Icc (g.r z) t) t :=
      (hasDerivAt_const t (g.P z t)).hasDerivWithinAt.congr flat rfl
    have ud := uniqueDiffOn_Icc he t (right_mem_Icc.mpr rt)
    have de := ((g.dP z t).hasDerivWithinAt.derivWithin ud).symm.trans (hd.derivWithin ud)
    exact ⟨by linarith, flat _ (left_mem_Icc.mpr rt)⟩
  rw [eq.1]
  exact ⟨hz, eq.2, bound⟩

lemma upper (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {x t : ℝ} (hx : x ∈ (Icc (0 : ℝ) 1)) (ht : t ∈ (Icc (0 : ℝ) 1)) :
    g.P x t ≤ g.W x := by
  have hr := g.right x hx
  rcases le_total t (g.r x) with h|h
  · have mo : MonotoneOn (g.P x) (Icc t (g.r x)) := by
      apply g.monoP
      intro u hu
      rcases le_total u x with he|he
      · linarith [g.nn (x := u) ⟨ht.1.trans hu.1.le, he.trans hx.2⟩]
      · linarith [g.firstR _ hx u ⟨he,hu.2⟩]
    exact mo (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have mo : AntitoneOn (g.P x) (Icc (g.r x) t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun u _ => (g.dP x u).continuousAt.continuousWithinAt)
        (fun u _ => (g.dP x u).differentiableAt.differentiableWithinAt)
      rw [interior_Icc]
      intro u hu
      rw [(g.dP x u).deriv]
      have h0 := hx.1.trans hr.1
      have h1 := (g.contact hc (t := u) ⟨h0.trans hu.1.le, hu.2.le.trans ht.2⟩).2.2
        (g.r x) ⟨h0,hu.1.le⟩
      linarith [g.hitR x hx]
    exact mo (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma diffW (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {x y : ℝ} (hx : x ∈ (Icc (0 : ℝ) 1)) (hy : y ∈ (Icc (0 : ℝ) 1)) :
    g.W x - g.W y ≤ |x-y| := by
  have hr := g.right x hx
  have h := g.upper hc hy (t := g.r x) ⟨hx.1.trans hr.1,hr.2⟩
  have b : (x-y) * (g.r x - (x+y)/2) ≤ |x-y| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hr.1,hr.2]
  change g.P x (g.r x) - g.W y ≤ _
  unfold P at h ⊢
  linarith

lemma contW (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) : ContinuousOn g.W (Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε,hε,fun y hy h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  apply lt_of_le_of_lt _ h
  rw [abs_le]
  exact ⟨by linarith [g.diffW hc hx hy, abs_sub_comm x y], g.diffW hc hy hx⟩

lemma reflect_mem {x : ℝ} (hx : x ∈ (Icc (0 : ℝ) 1)) : 1 - x ∈ (Icc (0 : ℝ) 1) :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

def rev : Graph where
  f x := g.f (1-x)
  F x := -g.F (1-x)
  l x := 1 - g.r (1-x)
  r x := 1 - g.l (1-x)
  cont := g.cont.comp (continuous_const.sub continuous_id)
  prim t := by
    simpa [Function.comp_def] using!
      ((g.prim (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)).neg
  zero := by simp [g.one]
  one := by simp [g.zero]
  pos x hx := g.pos _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  left x hx := by
    obtain ⟨h,k⟩ := g.right _ (reflect_mem hx)
    constructor <;> linarith
  right x hx := by
    obtain ⟨h,k⟩ := g.left _ (reflect_mem hx)
    constructor <;> linarith
  hitL x hx := by
    rw [sub_sub_cancel, g.hitR _ (reflect_mem hx)]
    ring
  hitR x hx := by
    rw [sub_sub_cancel, g.hitL _ (reflect_mem hx)]
    ring
  firstL x hx u hu := by
    have h := g.firstR _ (reflect_mem hx) (1-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
    linarith
  firstR x hx u hu := by
    have h := g.firstL _ (reflect_mem hx) (1-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
    linarith

lemma revW (x : ℝ) : g.rev.W (1-x) = -g.V x := by
  simp only [W, P, rev, V, sub_sub_cancel]
  ring

lemma revCont (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) : ContinuousOn g.rev.area (Icc (0 : ℝ) 1) := by
  apply (hc.comp (continuous_const.sub continuous_id).continuousOn
    (show MapsTo (fun x : ℝ => 1-x) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) from fun _ hx => reflect_mem hx)).congr
  intro x _
  change g.rev.area x = g.area (1-x)
  simp only [area, rev, sub_sub_cancel]
  ring

lemma lower (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {y t : ℝ} (hy : y ∈ (Icc (0 : ℝ) 1)) (ht : t ∈ (Icc (0 : ℝ) 1)) :
    g.V y ≤ g.F t + (y-t)^2/2 := by
  have h := g.rev.upper (g.revCont hc) (reflect_mem hy) (reflect_mem ht)
  rw [g.revW] at h
  simp only [P,rev,sub_sub_cancel] at h
  linarith

lemma contactL (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ (Icc (0 : ℝ) 1)) :
    t + g.f t ∈ (Icc (0 : ℝ) 1) ∧ g.V (t + g.f t) = g.F t + (g.f t)^2/2 := by
  obtain ⟨h1,h2,-⟩ := g.rev.contact (g.revCont hc) (reflect_mem ht)
  have idt : 1-t-g.rev.f (1-t) = 1-(t+g.f t) := by
    simp only [rev,sub_sub_cancel]
    ring
  rw [idt] at h1 h2
  rw [g.revW] at h2
  simp only [P,rev,sub_sub_cancel] at h2
  exact ⟨by simpa only [sub_sub_cancel] using reflect_mem h1, by linarith⟩

-- 任意两点满足面积不等式。在同一图像点向两边作 45 度射线时取等号。
lemma step (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {x y : ℝ} (hx : x ∈ (Icc (0 : ℝ) 1)) (hy : y ∈ (Icc (0 : ℝ) 1)) :
    g.W y - g.W x ≤ g.area y + (y-x)^2/4 := by
  have ht : (x+y)/2 ∈ (Icc (0 : ℝ) 1) := ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  have h := g.upper hc hx ht
  unfold P at h
  change g.W y - g.W x ≤ g.W y - g.V y + _
  linarith [g.lower hc hy ht]

def Edge (x y : ℝ) : Prop :=
  x ∈ (Icc (0 : ℝ) 1) ∧ y ∈ (Icc (0 : ℝ) 1) ∧ g.W y - g.W x = g.area y + (y-x)^2/4

lemma edge (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ (Icc (0 : ℝ) 1)) :
    g.Edge (t-g.f t) (t+g.f t) := by
  obtain ⟨h1,h2,-⟩ := g.contact hc ht
  obtain ⟨h3,h4⟩ := g.contactL hc ht
  refine ⟨h1,h3,?_⟩
  change g.W _ - g.W _ = g.W _ - g.V _ + _
  rw [h2,h4]
  unfold P
  ring

lemma prev (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ x, x < y ∧ g.Edge x y := by
  have i : y ∈ (Icc (0 : ℝ) 1) := Ioo_subset_Icc_self hy
  obtain ⟨a,b⟩ := g.left _ i
  have h := g.edge hc (t := g.l y) ⟨a,b.trans i.2⟩
  rw [g.hitL _ i, add_sub_cancel] at h
  have l : g.l y < y := b.lt_of_ne fun e => by
    have z := g.hitL _ i
    rw [e] at z
    linarith [g.pos _ hy]
  exact ⟨_, by linarith, h⟩

lemma nextEdge (hc : ContinuousOn g.area (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ y, x < y ∧ g.Edge x y := by
  have i : x ∈ (Icc (0 : ℝ) 1) := Ioo_subset_Icc_self hx
  obtain ⟨a,b⟩ := g.right _ i
  have h := g.edge hc (t := g.r x) ⟨i.1.trans a,b⟩
  rw [g.hitR _ i, sub_sub_cancel] at h
  have l : x < g.r x := a.lt_of_ne fun e => by
    have z := g.hitR _ i
    rw [← e] at z
    linarith [g.pos _ hx]
  exact ⟨_, by linarith, h⟩

end Graph

-- 在等号点上，两个势函数之差的变化量有面积差作为下界。
lemma forward (g h : Graph) (ch : ContinuousOn h.area (Icc (0 : ℝ) 1)) {x y : ℝ} (e : g.Edge x y) :
    (g.W x - h.W x) + (g.area y - h.area y) ≤ g.W y - h.W y := by
  linarith [e.2.2,h.step ch e.1 e.2.1]

-- 每个内点都有严格靠左和靠右的等号点。利用闭水平集的最左或最右点，
-- 可将比较一直传递到端点，无需假设迭代速度的下界。
lemma toLeft (g : Graph) (cg : ContinuousOn g.area (Icc (0 : ℝ) 1)) (D : ℝ → ℝ) (cd : ContinuousOn D (Icc (0 : ℝ) 1))
    {b : ℝ} (hb : b ∈ (Icc (0 : ℝ) 1)) (hb1 : b < 1)
    (move : ∀ x y, g.Edge x y → y ≤ b → D x ≤ D y) : D 0 ≤ D b := by
  have cp : IsCompact {x | x ∈ (Icc (0 : ℝ) 1) ∧ D x ≤ D b} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le cd continuousOn_const)
      fun _ hx => hx.1
  obtain ⟨y,⟨hy,hd⟩,hmin⟩ := cp.exists_isLeast ⟨b,hb,le_rfl⟩
  have yb : y ≤ b := hmin (show b ∈ {x | x ∈ (Icc (0 : ℝ) 1) ∧ D x ≤ D b} from ⟨hb,le_rfl⟩)
  rcases hy.1.eq_or_lt with e|e
  · rwa [e]
  obtain ⟨x,hx,he⟩ := g.prev cg (y := y) ⟨e,yb.trans_lt hb1⟩
  exact (hx.not_ge (hmin (show x ∈ {x | x ∈ (Icc (0 : ℝ) 1) ∧ D x ≤ D b} from
    ⟨he.1, (move x y he yb).trans hd⟩))).elim

lemma toRight (g : Graph) (cg : ContinuousOn g.area (Icc (0 : ℝ) 1)) (D : ℝ → ℝ) (cd : ContinuousOn D (Icc (0 : ℝ) 1))
    {a : ℝ} (ha : a ∈ (Icc (0 : ℝ) 1)) (ha0 : 0 < a)
    (move : ∀ x y, g.Edge x y → x < y → a ≤ x → D x ≤ D y) : D a ≤ D 1 := by
  have cp : IsCompact {x | x ∈ (Icc (0 : ℝ) 1) ∧ D a ≤ D x} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le continuousOn_const cd)
      fun _ hx => hx.1
  obtain ⟨x,⟨hx,hd⟩,hmax⟩ := cp.exists_isGreatest ⟨a,ha,le_rfl⟩
  have ax : a ≤ x := hmax (show a ∈ {x | x ∈ (Icc (0 : ℝ) 1) ∧ D a ≤ D x} from ⟨ha,le_rfl⟩)
  rcases hx.2.eq_or_lt with e|e
  · rwa [← e]
  obtain ⟨y,hy,he⟩ := g.nextEdge cg (x := x) ⟨ha0.trans_le ax,e⟩
  exact (hy.not_ge (hmax (show y ∈ {x | x ∈ (Icc (0 : ℝ) 1) ∧ D a ≤ D x} from
    ⟨he.2.1,hd.trans (move x y he hy ax)⟩))).elim

lemma obstruction (g h : Graph) (cg : ContinuousOn g.area (Icc (0 : ℝ) 1)) (ch : ContinuousOn h.area (Icc (0 : ℝ) 1))
    {a b c : ℝ} (e : g.Edge a b) (ac : a < c) (cb : c < b)
    (le : ∀ x ∈ (Icc (0 : ℝ) 1), g.area x ≤ h.area x) (lt : g.area c < h.area c)
    (same : ∀ x ∈ (Icc (0 : ℝ) 1), x ≤ a ∨ b ≤ x → g.area x = h.area x) : False := by
  have ci : c ∈ (Ioo (0 : ℝ) 1) := ⟨e.1.1.trans_lt ac,cb.trans_le e.2.1.2⟩
  let D := fun x => h.W x - g.W x
  have cd : ContinuousOn D (Icc (0 : ℝ) 1) := (h.contW ch).sub (g.contW cg)
  have up : ∀ x y, h.Edge x y → D x ≤ D y := by
    intro x y he
    dsimp [D]
    linarith [forward h g cg he,le _ he.2.1]
  obtain ⟨x,hx,he⟩ := h.prev ch ci
  have d0 := toLeft h ch D cd he.1 (hx.trans ci.2) fun i j ij _ => up i j ij
  have d1 := toRight h ch D cd he.2.1 ci.1 fun i j ij _ _ => up i j ij
  have strict : D 0 < D 1 := by
    apply lt_of_le_of_lt d0
    apply lt_of_lt_of_le _ d1
    dsimp [D]
    linarith [forward h g cg he]
  let E := fun x => g.W x - h.W x
  have ce : ContinuousOn E (Icc (0 : ℝ) 1) := (g.contW cg).sub (h.contW ch)
  have down : ∀ i j, g.Edge i j → j ≤ a ∨ b ≤ j → E i ≤ E j := by
    intro i j ij hj
    dsimp [E]
    linarith [forward g h ch ij,same j ij.2.1 hj]
  have ea := toLeft g cg E ce e.1 (ac.trans ci.2) fun i j ij hj => down i j ij (.inl hj)
  have eb := toRight g cg E ce e.2.1 (ci.1.trans cb)
    fun i j ij hij hi => down i j ij (.inr (hi.trans hij.le))
  have rev := ea.trans ((down a b e (.inr le_rfl)).trans eb)
  dsimp [D,E] at strict rev
  linarith

lemma finite_le_infty (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

lemma small (k : ℕ) {δ : ℝ} (hd : 0 < δ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ d : ℝ, 0 < d ∧ ∀ j ≤ k, ∀ x ∈ (Icc (0 : ℝ) 1), |iteratedDeriv j (fun y => d * f y) x| < δ := by
  have bound (j : ℕ) : ∃ M : ℝ, ∀ x ∈ (Icc (0 : ℝ) 1), |iteratedDeriv j f x| ≤ M := by
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image
      ((hf.continuous_iteratedDeriv j (finite_le_infty j)).abs.continuousOn
        (s := (Icc (0 : ℝ) 1)))
    exact ⟨M, fun x hx => hM (mem_image_of_mem _ hx)⟩
  choose M hM using bound
  obtain ⟨i, -, hi⟩ := (Finset.range k.succ).exists_max_image M ⟨0,by simp⟩
  let d := δ / (|M i| + 1)
  have dp : 0 < d := by unfold d; positivity
  refine ⟨d,dp,fun j hj x hx => ?_⟩
  rw [iteratedDeriv_const_mul d (hf.of_le (finite_le_infty j)).contDiffAt, abs_mul,
    abs_of_pos dp]
  have h := (hM j x hx).trans (hi j (Finset.mem_range_succ_iff.mpr hj))
  have eq : d * (|M i| + 1) = δ := div_mul_cancel₀ _ (by positivity)
  exact (mul_lt_mul_of_pos_left (show |iteratedDeriv j f x| < |M i| + 1 by
    linarith [le_abs_self (M i)]) dp).trans_eq eq

lemma bump {c r δ : ℝ} (hr : 0 < r) (hd : 0 < δ) (k : ℕ) :
    ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧
      (∀ x, 0 ≤ B x) ∧ (∀ x, |x-c| < r → 0 < B x) ∧
      (∀ x, r ≤ |x-c| → B x = 0) ∧
      (∀ j ≤ k, ∀ x ∈ (Icc (0 : ℝ) 1), |iteratedDeriv j B x| < δ) := by
  let b : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have bc : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  obtain ⟨d,dp,db⟩ := small k hd bc
  refine ⟨fun x => d * b x, contDiff_const.mul bc, fun x => mul_nonneg dp.le b.nonneg,
    fun x hx => mul_pos dp (b.pos_of_mem_ball ?_), fun x hx => ?_, db⟩
  · rw [Metric.mem_ball,Real.dist_eq]
    exact hx
  · change d * b x = 0
    rw [b.zero_of_le_dist (x := x) (by rw [Real.dist_eq]; exact hx),mul_zero]

end OMA.S_mo_66613_c2

open OMA.S_mo_66613_c2

theorem OMA.solution : type_of% @OMA.S_mo_66613_c2.main := by
  intro k ε he
  let c : ℝ := 1/2
  have ci : c ∈ Ioo (0 : ℝ) 1 := by unfold c; constructor <;> norm_num
  have cj : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ci
  obtain ⟨H,hc,-,hp,hz,hs⟩ := bump (c := c) (r := c) ci.1 (half_pos he) k
  have zero : ∀ x ∉ Ioo (0 : ℝ) 1, H x = 0 := by
    intro x hx
    apply hz
    by_contra! h
    rw [abs_lt] at h
    unfold c at h
    exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
  have pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < H x := by
    intro x hx
    apply hp
    rw [abs_lt]
    unfold c
    constructor <;> linarith [hx.1,hx.2]
  by_cases h : ∃ g : Graph, EqOn g.area H (Icc (0 : ℝ) 1)
  · obtain ⟨g,hg⟩ := h
    have cg := hc.continuous.continuousOn.congr hg
    have e := g.edge cg cj
    have fp := g.pos c ci
    obtain ⟨B,bc,bn,bp,bz,bs⟩ := bump (c := c) fp (half_pos he) k
    have outside : ∀ x, x ≤ c-g.f c ∨ c+g.f c ≤ x → B x = 0 := by
      intro x hx
      apply bz
      rcases hx with h|h
      · linarith [neg_le_abs (x-c)]
      · linarith [le_abs_self (x-c)]
    refine ⟨H+B, hc.add bc, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hb : B x = 0 := by
        apply outside
        by_contra! h
        exact hx ⟨e.1.1.trans_lt h.1,h.2.trans_le e.2.1.2⟩
      rw [Pi.add_apply,zero x hx,hb,add_zero]
    · intro x hx
      exact add_pos_of_pos_of_nonneg (pos x hx) (bn x)
    · intro j hj x hx
      rw [iteratedDeriv_add (hc.of_le (finite_le_infty j)).contDiffAt
        (bc.of_le (finite_le_infty j)).contDiffAt]
      apply lt_of_le_of_lt (abs_add_le _ _)
      linarith [hs j hj x hx,bs j hj x hx]
    · rintro ⟨q,hq⟩
      have cq := (hc.add bc).continuous.continuousOn.congr hq
      apply obstruction g q cg cq e (c := c) (by linarith) (by linarith)
      · intro x hx
        rw [hg hx,hq hx,Pi.add_apply]
        exact le_add_of_nonneg_right (bn x)
      · rw [hg cj,hq cj,Pi.add_apply]
        exact lt_add_of_pos_right _ (bp c (by simpa using fp))
      · intro x hx hh
        rw [hg hx,hq hx,Pi.add_apply,outside x hh,add_zero]
  · exact ⟨H,hc,zero,pos,fun j hj x hx => (hs j hj x hx).trans (half_lt_self he),h⟩

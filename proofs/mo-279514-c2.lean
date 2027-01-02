import OMAStatements.S_mo_279514_c2

/-!
# 参数 4 给出的不可缩曲面

在整个曲面上定义到 ℝ³ ∖ {0} 的连续映射 `detect`，由此得到一族复直线。
若曲面可缩，则沿任意来自紧空间的连续映射拉回后，这族直线都有连续无零截面。
在显式环面 `embed` 上，两个半圆柱分别可用第一、第二坐标描述截面。
两条公共边界圆上的坐标变换分别是常值 1 和单位圆的包含映射。
截面的存在将给出这两条环路在去心复平面中的同伦，与平方覆盖的提升性质矛盾。
-/

open OMA.S_mo_279514_c2
open scoped ComplexConjugate Topology unitInterval

noncomputable section
namespace DeformedSurface

/- 用 (r,p) ∈ ℝ × ℂ 表示三维向量。非零向量给出一个秩一矩阵，
其两列分别为 (A, conj p) 和 (p, B)。-/

abbrev V := ℝ × ℂ

def rad (v : V) := Real.sqrt (v.1 ^ 2 + ‖v.2‖ ^ 2)
def A (v : V) : ℂ := ↑(rad v + v.1)
def B (v : V) : ℂ := ↑(rad v - v.1)

lemma rad_pos {v : V} (h : v ≠ 0) : 0 < rad v := by
  apply Real.sqrt_pos_of_pos
  by_cases ht : v.1 = 0
  · have hp : v.2 ≠ 0 := fun hp => h (Prod.ext ht hp)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)

lemma AB (v : V) : A v * B v = v.2 * conj v.2 := by
  have hd : rad v ^ 2 = v.1 ^ 2 + ‖v.2‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [A, B, ← Complex.ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  congr 1
  nlinarith

lemma A_ne {v : V} (h : v ≠ 0) (hr : 0 ≤ v.1) : A v ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (rad_pos h) hr).ne'

lemma B_ne {v : V} (h : v ≠ 0) (hr : v.1 ≤ 0) : B v ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hr.trans_lt (rad_pos h))).ne'

def InLine (v : V) (x y : ℂ) : Prop :=
  B v * x = v.2 * y ∧ A v * y = conj v.2 * x ∧ (x ≠ 0 ∨ y ≠ 0)

lemma InLine.left {v : V} {x y : ℂ} (h : InLine v x y) (hv : v ≠ 0)
    (hr : 0 ≤ v.1) : x ≠ 0 := by
  intro hx
  have hy := h.2.2.resolve_left (not_not.mpr hx)
  exact mul_ne_zero (A_ne hv hr) hy (by rw [h.2.1, hx, mul_zero])

lemma InLine.right {v : V} {x y : ℂ} (h : InLine v x y) (hv : v ≠ 0)
    (hr : v.1 ≤ 0) : y ≠ 0 := by
  intro hy
  have hx := h.2.2.resolve_right (not_not.mpr hy)
  exact mul_ne_zero (B_ne hv hr) hx (by rw [h.1, hy, mul_zero])

lemma InLine.equator {v : V} {x y : ℂ} (h : InLine v x y) (hr : v.1 = 0) :
    (‖v.2‖ : ℂ) * x = v.2 * y := by
  simpa [B, rad, hr, Real.sqrt_sq (norm_nonneg v.2)] using h.1

def overlap (v w : V) : ℂ :=
  A v * A w + B v * B w + v.2 * conj w.2 + w.2 * conj v.2

lemma overlap_comm (v w : V) : overlap v w = overlap w v := by
  unfold overlap
  ring

lemma overlap_self {v : V} (h : v ≠ 0) : overlap v v ≠ 0 := by
  have he : overlap v v = ((2 : ℂ) * ↑(rad v)) ^ 2 := by
    calc
      _ = (A v + B v) ^ 2 := by unfold overlap; rw [← AB]; ring
      _ = _ := by unfold A B; push_cast; ring
  rw [he]
  exact pow_ne_zero _ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (rad_pos h).ne'))

lemma transport {v w : V} {x y : ℂ} (h : InLine v x y) (ho : overlap v w ≠ 0) :
    InLine w (A w * x + w.2 * y) (conj w.2 * x + B w * y) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination x * AB w
  · linear_combination y * AB w
  · by_contra! hz
    rcases h.2.2 with hx | hy
    · apply mul_ne_zero ho hx
      unfold overlap
      linear_combination A v * hz.1 + v.2 * hz.2 + B w * h.1 - w.2 * h.2.1
    · apply mul_ne_zero ho hy
      unfold overlap
      linear_combination conj v.2 * hz.1 + B v * hz.2 - conj w.2 * h.1 + A w * h.2.1

section Sections

variable {K : Type} [TopologicalSpace K]

def HasSection (f : K → V) : Prop :=
  ∃ x y : K → ℂ, Continuous x ∧ Continuous y ∧ ∀ s, InLine (f s) (x s) (y s)

lemma const_section {v : V} (hv : v ≠ 0) : HasSection (fun _ : K => v) := by
  rcases le_total 0 v.1 with hr | hr
  · refine ⟨fun _ => A v, fun _ => conj v.2, continuous_const, continuous_const,
      fun _ => ⟨?_, mul_comm _ _, Or.inl (A_ne hv hr)⟩⟩
    rw [mul_comm, AB]
  · exact ⟨fun _ => v.2, fun _ => B v, continuous_const, continuous_const,
      fun _ => ⟨mul_comm _ _, (AB v).trans (mul_comm _ _), Or.inr (B_ne hv hr)⟩⟩

lemma HasSection.move {f g : K → V} (h : HasSection f) (hg : Continuous g)
    (ho : ∀ s, overlap (f s) (g s) ≠ 0) : HasSection g := by
  obtain ⟨x, y, hx, hy, hl⟩ := h
  refine ⟨fun s => A (g s) * x s + (g s).2 * y s,
    fun s => conj (g s).2 * x s + B (g s) * y s, ?_, ?_,
    fun s => transport (hl s) (ho s)⟩
  · unfold A rad
    fun_prop
  · unfold B rad
    fun_prop

/- 紧性保证对邻近的两个时刻，所有点上的直线都可以用矩阵相互投影。
因此存在连续无零截面这一性质关于时间局部常值。-/
lemma section_invariant [CompactSpace K] (f : I × K → V) (hf : Continuous f)
    (hn : ∀ z, f z ≠ 0) :
    IsLocallyConstant (fun t : I => HasSection (fun s => f (t, s))) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro t
  have H : ∀ᶠ u in 𝓝 t, ∀ s ∈ (Set.univ : Set K), overlap (f (t,s)) (f (u,s)) ≠ 0 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro s _
    have hc : Continuous (fun z : I × K => overlap (f (t,z.2)) (f z)) := by
      unfold overlap A B rad
      fun_prop
    exact hc.continuousAt.eventually_ne (overlap_self (hn (t,s)))
  filter_upwards [H] with u hu
  apply propext
  constructor
  · intro h
    exact h.move (by fun_prop) (fun s => by rw [overlap_comm]; exact hu s trivial)
  · intro h
    exact h.move (by fun_prop) (fun s => hu s trivial)

lemma section_of_contractible [CompactSpace K] {X : Type} [TopologicalSpace X]
    (hc : ContractibleSpace X) (g : X → V) (hg : Continuous g) (hn : ∀ z, g z ≠ 0)
    (e : K → X) (he : Continuous e) : HasSection (fun s => g (e s)) := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic X
  have h := section_invariant (fun z : I × K => g (H (z.1, e z.2)))
    (by fun_prop) (fun _ => hn _)
  have heq := h.apply_eq_of_preconnectedSpace 0 1
  simp only [H.apply_zero, H.apply_one, ContinuousMap.id_apply, ContinuousMap.const_apply] at heq
  exact heq.mpr (const_section (hn c))

end Sections

/- 圆周的包含映射在去心复平面中不可缩。若存在同伦，
沿平方覆盖提升它就会得到圆周上连续的平方根。-/
lemma winding (f : I × Circle → ℂ) (hf : Continuous f) (hn : ∀ z, f z ≠ 0)
    (h0 : ∀ s, f (0,s) = 1) (h1 : ∀ s, f (1,s) = s) : False := by
  let U := {z : ℂ // z ≠ 0}
  let F : C(I × Circle, U) := ⟨fun z => ⟨f z, hn z⟩, hf.subtype_mk _⟩
  let b : U := ⟨1, one_ne_zero⟩
  let c := ContinuousMap.const Circle b
  let sq : U → U := fun z => ⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩
  have cov : IsCoveringMap sq := isCoveringMap_npow 2 (by norm_num : (2 : ℂ) ≠ 0)
  have hc : ∀ s, F (0,s) = sq (c s) := by
    intro s
    apply Subtype.ext
    change f (0,s) = 1 ^ 2
    rw [h0, one_pow]
  let L := cov.liftHomotopy F c hc
  let g : Circle → U := fun s => L (1,s)
  have hg : Continuous g := by unfold g; fun_prop
  have hg2 (s : Circle) : (g s).1 ^ 2 = (s : ℂ) := by
    have h : sq (g s) = F (1,s) := congrFun (cov.liftHomotopy_lifts F c hc) (1,s)
    exact (congrArg Subtype.val h).trans (h1 s)
  let k : Circle → U := fun s => ⟨(s : ℂ) * (g 1).1, mul_ne_zero s.coe_ne_zero (g 1).2⟩
  have hk : Continuous k := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.mul continuous_const
  have he : (fun s : Circle => g (s ^ 2)) = k := by
    refine cov.eq_of_comp_eq (by fun_prop) hk ?_ 1 ?_
    · funext s
      apply Subtype.ext
      change (g (s ^ 2)).1 ^ 2 = ((s : ℂ) * (g 1).1) ^ 2
      rw [hg2, Circle.coe_pow, mul_pow, hg2, Circle.coe_one, mul_one]
    · apply Subtype.ext
      simp [k]
  have hm := congrArg Subtype.val (congrFun he (-1))
  simp [k] at hm
  exact (g 1).2 (by linear_combination hm / 2)

abbrev Torus := Circle × Circle

def arc (t : I) : Circle := Circle.exp (Real.pi * t.val)

lemma arc_zero : arc 0 = 1 := by simp [arc]

lemma arc_one : arc 1 = -1 := by
  apply Circle.ext
  simp [arc, Complex.exp_pi_mul_I]

lemma arc_im (t : I) : 0 ≤ (arc t : ℂ).im := by
  rw [arc, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le t.2.2)

lemma InLine.ratio {v : V} {x y z : ℂ} (h : InLine v x y) (hn : v ≠ 0)
    (hr : v.1 = 0) (hp : v.2 = (‖v.2‖ : ℂ) * z) : x / y = z := by
  have hv : v.2 ≠ 0 := fun he => hn (Prod.ext hr he)
  apply (div_eq_iff (h.right hn hr.le)).2
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
  rw [h.equator hr, ← mul_assoc]
  exact congrArg (· * y) hp

/- 沿第一个圆周的上半圆使用截面的第一坐标，下半圆使用第二坐标。
若截面存在，两者之商会给出去心复平面内从常值到单位圆的同伦。-/
lemma torus_obstruction (f : Torus → V) (hn : ∀ z, f z ≠ 0)
    (hr : ∀ u s : Circle, (f (u,s)).1 = 2 * (u : ℂ).im)
    (hpos : ∀ s, (f (1,s)).2 = (‖(f (1,s)).2‖ : ℂ))
    (hneg : ∀ s, (f (-1,s)).2 = (‖(f (-1,s)).2‖ : ℂ) * (s : ℂ)) :
    ¬ HasSection f := by
  rintro ⟨x, y, hx, hy, hl⟩
  let a : I × Circle → Torus := fun z => (arc z.1,z.2)
  let b : I × Circle → Torus := fun z => ((arc z.1)⁻¹,z.2)
  have ha : Continuous a := by unfold a arc; fun_prop
  have hb : Continuous b := by unfold b arc; fun_prop
  have hX (z) : x (a z) ≠ 0 := by
    apply (hl _).left (hn _)
    dsimp [a]
    rw [hr]
    exact mul_nonneg (by norm_num) (arc_im _)
  have hY (z) : y (b z) ≠ 0 := by
    apply (hl _).right (hn _)
    dsimp [b]
    rw [hr, Circle.coe_inv_eq_conj, Complex.conj_im]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (arc_im _))
  refine winding (fun z => x (a z) / y (b z)) ((hx.comp ha).div (hy.comp hb) hY)
    (fun z => div_ne_zero (hX z) (hY z)) ?_ ?_
  · intro s
    simp only [a, b, arc_zero, inv_one]
    exact (hl _).ratio (hn _) (by simp [hr]) (by rw [mul_one]; exact hpos s)
  · intro s
    simp only [a, b, arc_one, inv_neg, inv_one]
    exact (hl _).ratio (hn _) (by simp [hr]) (hneg s)

/- a = 4。配方后有 z = w² - (t³ + 4t² - 4t)，其中 t = yz+1，
w = xz+1+2yz。z = 0 时 t = 1。-/
abbrev X := ↥(surface 4)

def T (p : X) : ℂ := p.val.2.1 * p.val.2.2 + 1
def W (p : X) : ℂ := p.val.1 * p.val.2.2 + 1 + 2 * p.val.2.1 * p.val.2.2
def poly (t w : ℂ) : ℂ := w ^ 2 - (t ^ 3 + 4 * t ^ 2 - 4 * t)

lemma equation (p : X) : poly (T p) (W p) = p.val.2.2 := by
  have h : F 4 p.val.1 p.val.2.1 p.val.2.2 = 0 := p.property
  unfold F at h
  unfold poly T W
  linear_combination p.val.2.2 * h

/- 对 t 为实数且 t ≤ 0 的部分，下面的复坐标为零当且仅当 w 为实数
且点在三次曲线上。对正实数 t，实部严格为正，故也避开了例外直线。-/
def phase (t w : ℂ) : ℂ :=
  ⟨w.re ^ 2 - (min t.re 0 ^ 3 + 4 * min t.re 0 ^ 2 - 4 * t.re),
    max 0 (1 - t.re) / 3 * max 1 (w.re + 4) * w.im⟩

def detect (p : X) : V := ((T p).im, phase (T p) (W p))

lemma detect_cont : Continuous detect := by
  unfold detect phase T W
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

lemma phase_zero {t w : ℂ} (ht : t.im = 0) (hp : phase t w = 0) :
    t.re ≤ 0 ∧ poly t w = 0 := by
  have he := congrArg Complex.re hp
  have hi := congrArg Complex.im hp
  simp only [phase, Complex.zero_re, Complex.zero_im] at he hi
  have ht' : t.re ≤ 0 := by
    by_contra! h
    rw [min_eq_right h.le] at he
    nlinarith [sq_nonneg w.re]
  have hw : w.im = 0 := by
    have ha : 0 < max 0 (1 - t.re) / 3 := by
      have : 0 < 1 - t.re := by linarith
      positivity
    have hb : 0 < max 1 (w.re + 4) := by positivity
    exact (mul_eq_zero.mp hi).resolve_left (mul_pos ha hb).ne'
  rw [min_eq_left ht'] at he
  refine ⟨ht', ?_⟩
  have htR : t = (t.re : ℂ) := by apply Complex.ext <;> simp [ht]
  have hwR : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw]
  unfold poly
  rw [htR, hwR]
  exact_mod_cast he

lemma detect_ne (p : X) : detect p ≠ 0 := by
  intro h
  obtain ⟨ht, he⟩ := phase_zero (t := T p) (w := W p) (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [equation] at he
  norm_num [T, he] at ht

/- 在 z ≠ 0 的开集上由 (t,w) 反求 (x,y,z)。-/
def point (t w z : ℂ) : ℂ × ℂ × ℂ :=
  ((w - 1 - 2 * (t - 1)) / z, (t - 1) / z, z)

lemma point_mem (t w z : ℂ) (hz : z ≠ 0) (he : poly t w = z) :
    point t w z ∈ surface 4 := by
  change F 4 ((w - 1 - 2 * (t - 1)) / z) ((t - 1) / z) z = 0
  unfold F
  field_simp
  unfold poly at he
  linear_combination he

/- 令 t = 2u，w = -2u(2 + i Im u + s)，其中 u,s 都在单位圆上。
除以 t² 后，z 是 s(4 + 2i Im u + s) 与 (Im u)² 的差。
两项的模分别至少是 3、至多是 1。-/
def tCoord (u : Circle) : ℂ := 2 * (u : ℂ)
def wCoord (u s : Circle) : ℂ :=
  -tCoord u * (2 + (u : ℂ).im * Complex.I + (s : ℂ))
def zCoord (u s : Circle) : ℂ := poly (tCoord u) (wCoord u s)

lemma unit_rel (u : Circle) :
    (u : ℂ) ^ 2 - 1 = 2 * ((u : ℂ).im : ℂ) * Complex.I * (u : ℂ) := by
  have h := Complex.sub_conj (u : ℂ)
  push_cast at h
  rw [← h, sub_mul, mul_comm (conj _), Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, sq]

lemma z_formula (u s : Circle) :
    zCoord u s = (tCoord u) ^ 2 *
      ((s : ℂ) * (4 + 2 * ((u : ℂ).im : ℂ) * Complex.I + (s : ℂ)) - ((u : ℂ).im : ℂ) ^ 2) := by
  unfold zCoord poly wCoord tCoord
  linear_combination -8 * (u : ℂ) * unit_rel u +
    4 * (u : ℂ) ^ 2 * ((u : ℂ).im : ℂ) ^ 2 * Complex.I_sq

lemma re_lower (u : Circle) : -1 ≤ (u : ℂ).re := by
  have h := Complex.abs_re_le_norm (u : ℂ)
  rw [Circle.norm_coe] at h
  exact (abs_le.mp h).1

lemma z_ne (u s : Circle) : zCoord u s ≠ 0 := by
  rw [z_formula]
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) u.coe_ne_zero)) (sub_ne_zero.mpr ?_)
  intro he
  let c : ℂ := 4 + 2 * ((u : ℂ).im : ℂ) * Complex.I + (s : ℂ)
  have h3 : 3 ≤ ‖c‖ := by
    apply le_trans _ (Complex.re_le_norm c)
    dsimp [c]
    norm_num
    linarith [re_lower s]
  have h1 := Complex.abs_im_le_norm (u : ℂ)
  rw [Circle.norm_coe] at h1
  have hn : ‖(s : ℂ) * c‖ = ‖((u : ℂ).im : ℂ) ^ 2‖ := congrArg norm he
  rw [norm_mul, Circle.norm_coe, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hn
  nlinarith [abs_nonneg (u : ℂ).im]

def embed (q : Torus) : X :=
  ⟨point (tCoord q.1) (wCoord q.1 q.2) (zCoord q.1 q.2),
    point_mem _ _ _ (z_ne q.1 q.2) rfl⟩

lemma embed_cont : Continuous embed := by
  have ht : Continuous (fun q : Torus => tCoord q.1) :=
    continuous_const.mul (continuous_subtype_val.comp continuous_fst)
  have hs : Continuous (fun q : Torus => (q.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hu : Continuous (fun q : Torus => (q.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun q : Torus => wCoord q.1 q.2) := by
    unfold wCoord
    fun_prop
  have hz : Continuous (fun q : Torus => zCoord q.1 q.2) := by
    unfold zCoord poly
    fun_prop
  apply Continuous.subtype_mk
  unfold point
  exact Continuous.prodMk (Continuous.div (by fun_prop) hz (fun q => z_ne q.1 q.2))
    (Continuous.prodMk (Continuous.div (by fun_prop) hz (fun q => z_ne q.1 q.2)) hz)

lemma embed_T (u s : Circle) : T (embed (u,s)) = tCoord u := by
  simp [T, embed, point, div_mul_cancel₀ _ (z_ne u s)]

lemma embed_W (u s : Circle) : W (embed (u,s)) = wCoord u s := by
  simp only [W, embed, point]
  rw [div_mul_cancel₀ _ (z_ne u s), mul_assoc 2, div_mul_cancel₀ _ (z_ne u s)]
  ring

lemma phase_pos (w : ℂ) : phase 2 w = (‖phase 2 w‖ : ℂ) := by
  have h : phase 2 w = ((w.re ^ 2 + 8 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      norm_num [phase, sub_neg_eq_add]
    · rw [Complex.ofReal_im]
      norm_num [phase]
  rw [h, Complex.norm_of_nonneg (by positivity)]

lemma phase_neg (s : Circle) :
    phase (-2) (4 + 2 * (s : ℂ)) = (‖phase (-2) (4 + 2 * (s : ℂ))‖ : ℂ) * (s : ℂ) := by
  let w := 4 + 2 * (s : ℂ)
  have hw : 1 ≤ w.re + 4 := by
    dsimp [w]
    norm_num
    linarith [re_lower s]
  have he : phase (-2) w = ((w.re + 4 : ℝ) : ℂ) * (w - 4) := by
    apply Complex.ext <;> norm_num [phase, max_eq_right hw]
    ring
  have hp : phase (-2) w = (((w.re + 4) * 2 : ℝ) : ℂ) * (s : ℂ) := by
    rw [he, show w - 4 = 2 * (s : ℂ) by unfold w; ring]
    push_cast
    ring
  change phase (-2) w = (‖phase (-2) w‖ : ℂ) * (s : ℂ)
  rw [hp, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (by linarith)]

theorem not_contractible : ¬ ContractibleSpace X := by
  intro hc
  have h := section_of_contractible hc detect detect_cont detect_ne embed embed_cont
  refine torus_obstruction (fun q => detect (embed q)) (fun q => detect_ne _) ?_ ?_ ?_ h
  · intro u s
    simp [detect, embed_T, tCoord]
  · intro s
    simp only [detect, embed_T, embed_W, tCoord, Circle.coe_one, mul_one]
    exact phase_pos _
  · intro s
    have ht : tCoord (-1) = -2 := by simp [tCoord]
    have hw : wCoord (-1) s = 4 + 2 * (s : ℂ) := by
      simp [wCoord, ht]
      ring
    simp only [detect, embed_T, embed_W, ht, hw]
    exact phase_neg s

end DeformedSurface
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279514_c2.main) := by
  intro h
  exact DeformedSurface.not_contractible (h 4 (by norm_num))

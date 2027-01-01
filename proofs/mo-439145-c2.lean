import OMAStatements.S_mo_439145_c2

open Filter MeasureTheory Topology Bornology Pell
open OMA.S_mo_439145_c2
namespace GeneralPell

variable {d : ℤ} {e : Solution₁ d}

def q (d : ℤ) (p : ℤ × ℤ) := p.1 ^ 2 - d * p.2 ^ 2

def red (e : Solution₁ d) (p : ℤ × ℤ) := 0 ≤ p.2 ∧ e.x * p.2 < e.y * p.1

lemma act_one (p : ℤ × ℤ) : act (1 : Solution₁ d) p = p := by
  simp [act]

lemma act_mul (u v : Solution₁ d) (p : ℤ × ℤ) :
    act (u * v) p = act u (act v p) := by
  ext <;> simp [act, Solution₁.x_mul, Solution₁.y_mul] <;> ring

lemma act_q (u : Solution₁ d) (p : ℤ × ℤ) : q d (act u p) = q d p := by
  simp only [act, q]
  linear_combination (p.1 ^ 2 - d * p.2 ^ 2) * u.prop

lemma orbit_act (u : Solution₁ d) (p : ℤ × ℤ) : orbit d (act u p) = orbit d p := by
  ext r
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v * u, act_mul v u p⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v * u⁻¹, by simp only [← act_mul, inv_mul_cancel_right]⟩

lemma pos_act {p : ℤ × ℤ} (hd : 0 < d) (hp : 0 < p.1) (hq : 0 < q d p)
    (u : Solution₁ d) (hu : 0 < u.x) : 0 < (act u p).1 := by
  have h : (d * u.y * p.2)^2 < (u.x * p.1)^2 := by
    have hh := mul_pos (sq_pos_of_pos hu) hq
    have h' := mul_nonneg hd.le (sq_nonneg p.2)
    unfold q at hh
    linarith only [hh, h', congrArg (fun z => z * (d * p.2^2)) u.prop]
  rw [sq_lt_sq, abs_of_pos (mul_pos hu hp), abs_lt] at h
  unfold act
  dsimp only
  linarith only [h.1]

lemma red_pos (he : IsFundamental e) {p : ℤ × ℤ} (hr : red e p) : 0 < p.1 :=
  pos_of_mul_pos_right ((mul_nonneg he.x_pos.le hr.1).trans_lt hr.2) he.2.1.le

lemma forward {p : ℤ × ℤ} (he : IsFundamental e) (hp : 0 < p.1) (hq : 0 < q d p)
    (hy : p.2 ≤ 0) : p.2 < (act e p).2 := by
  have hv := mul_pos he.2.1 (pos_act he.d_pos hp hq e he.x_pos)
  have h : e.y * (act e p).1 = e.x * (act e p).2 - p.2 := by
    simp only [act]
    linear_combination -p.2 * e.prop
  rw [h] at hv
  apply lt_of_mul_lt_mul_left _ he.x_pos.le
  linarith only [hv, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he.1.le) hy]

/-- 先使横坐标为正。若纵坐标全为负，乘基本单位会增大最大的纵坐标。
再取最小的非负纵坐标，乘逆单位就会越过横轴。 -/
lemma reduce (he : IsFundamental e) (p : ℤ × ℤ) (hq : 0 < q d p) :
    ∃ r, red e r ∧ q d r = q d p ∧ orbit d r = orbit d p := by
  let P : ℤ → Prop := fun y => ∃ x : ℤ, 0 < x ∧ q d (x,y) = q d p ∧
    orbit d (x,y) = orbit d p
  have hne : ∃ y, P y := by
    have hn : p.1 ≠ 0 := by
      unfold q at hq
      intro hz
      rw [hz] at hq
      nlinarith [mul_nonneg he.d_pos.le (sq_nonneg p.2)]
    rcases hn.lt_or_gt with h | h
    · let r := act (-1 : Solution₁ d) p
      exact ⟨r.2, r.1, by simpa [r, act, Solution₁.x_neg, Solution₁.y_neg] using h,
        act_q _ _, orbit_act _ _⟩
    · exact ⟨p.2, p.1, h, rfl, rfl⟩
  have step (u : Solution₁ d) (hu : 0 < u.x) (r : ℤ × ℤ)
      (hx : 0 < r.1) (hn : q d r = q d p) (ho : orbit d r = orbit d p) :
      P (act u r).2 :=
    ⟨(act u r).1, pos_act he.d_pos hx (hn.symm ▸ hq) u hu,
      (act_q u r).trans hn, (orbit_act u r).trans ho⟩
  have hne' : ∃ y, 0 ≤ y ∧ P y := by
    by_contra! h
    have neg : ∀ y, P y → y < 0 := fun y hy => lt_of_not_ge (fun hh => h y hh hy)
    obtain ⟨y, ⟨x,hx,hn,ho⟩, hmax⟩ := Int.exists_greatest_of_bdd
      (P := P) ⟨0, fun z hz => (neg z hz).le⟩ hne
    exact (forward (p := (x,y)) he hx (hn.symm ▸ hq) (neg y ⟨x,hx,hn,ho⟩).le).not_ge
      (hmax _ (step e he.x_pos (x,y) hx hn ho))
  obtain ⟨y, ⟨hy,x,hx,hn,ho⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun z => 0 ≤ z ∧ P z) ⟨0, fun _ hz => hz.1⟩ hne'
  refine ⟨(x,y), ⟨hy, ?_⟩, hn, ho⟩
  let s := act e⁻¹ (x,y)
  have hs := step e⁻¹ (by simpa [Solution₁.x_inv] using he.x_pos) (x,y) hx hn ho
  have hneg : s.2 < 0 := by
    by_contra! h
    have hl : y ≤ s.2 := hmin _ ⟨h, hs⟩
    have hpos : 0 < s.1 := pos_act he.d_pos hx (hn.symm ▸ hq) _
      (by simpa [Solution₁.x_inv] using he.x_pos)
    have hid : e.y * s.1 + e.x * s.2 = y := by
      change (act e (act e⁻¹ (x,y))).2 = y
      rw [← act_mul, mul_inv_cancel, act_one]
    linarith only [hid, hl, mul_pos he.2.1 hpos, mul_le_mul_of_nonneg_right he.1.le h]
  simp only [s, act, Solution₁.x_inv, Solution₁.y_inv] at hneg
  dsimp
  linarith

/-- 正单位若纵坐标为正，其斜率至少是基本解的斜率。 -/
lemma unit_nonpos (he : IsFundamental e) {p : ℤ × ℤ} (hp : red e p)
    {u : Solution₁ d} (hu : 0 < u.x) (hr : red e (act u p)) : u.y ≤ 0 := by
  by_contra! hy
  have hx : 1 < u.x := by
    have hh := mul_pos he.d_pos (sq_pos_of_pos hy)
    nlinarith [u.prop]
  have h₁ := he.mul_inv_y_nonneg hx hy
  have h₂ := he.mul_inv_x_pos hx hy
  have h₃ : 0 ≤ (act (u * e⁻¹) p).2 :=
    add_nonneg (mul_nonneg h₁ (red_pos he hp).le) (mul_nonneg h₂.le hp.1)
  rw [mul_comm, act_mul] at h₃
  have hh := hr.2
  change 0 ≤ e⁻¹.y * (act u p).1 + e⁻¹.x * (act u p).2 at h₃
  rw [Solution₁.x_inv, Solution₁.y_inv] at h₃
  linarith only [h₃, hh]

lemma unique (he : IsFundamental e) {p r : ℤ × ℤ}
    (hp : red e p) (hq : 0 < q d p) (hr : red e r)
    (h : orbit d p = orbit d r) : p = r := by
  have hm : r ∈ orbit d p := by rw [h]; exact ⟨1, act_one _⟩
  obtain ⟨u, rfl⟩ := hm
  have hu : 0 < u.x := by
    rcases (u.x_ne_zero he.d_pos.le).lt_or_gt with hn | hn
    · have hneg := pos_act he.d_pos (red_pos he hp) hq (-u)
        (by rw [Solution₁.x_neg]; exact neg_pos.mpr hn)
      have hpos := red_pos he hr
      simp only [act, Solution₁.x_neg, Solution₁.y_neg] at hneg hpos
      linarith
    · exact hn
  have h₁ := unit_nonpos he hp hu hr
  have h₂ := unit_nonpos he hr (u := u⁻¹) (by rwa [Solution₁.x_inv])
    (by rwa [← act_mul, inv_mul_cancel, act_one])
  rw [Solution₁.y_inv] at h₂
  rcases Solution₁.eq_one_or_neg_one_iff_y_eq_zero.mpr (show u.y = 0 by omega) with h | h
  · simp only [h, act_one]
  · rw [h, Solution₁.x_neg, Solution₁.x_one] at hu
    omega

abbrev V := Fin 2 → ℝ
abbrev grid := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))

def region (e : Solution₁ d) (c : ℝ) : Set V := {z ∈ sector e | form d z ≤ c}

lemma grid_vol : ZLattice.covolume grid = 1 := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain grid volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin 2)) volume),
    ZSpan.volume_real_fundamentalDomain]
  simp [Matrix.det_fin_two, Pi.basisFun_apply]

lemma bounds (he : IsFundamental e) {z : V} (hz : z ∈ sector e) :
    z 1 ^ 2 < (e.y : ℝ)^2 * form d z := by
  have ha : (0:ℝ) < e.x := by exact_mod_cast he.x_pos
  have hb : (e.x : ℝ)^2 - (d : ℝ) * (e.y : ℝ)^2 = 1 := by exact_mod_cast e.prop
  have h := pow_lt_pow_left₀ hz.2 (mul_nonneg ha.le hz.1) (by decide : 2 ≠ 0)
  unfold form
  linarith only [h, congrArg (fun t => t * z 1 ^ 2) hb]

lemma bounded (he : IsFundamental e) (c : ℝ) : IsBounded (region e c) := by
  have hd : (0:ℝ) < d := by exact_mod_cast he.d_pos
  let A := (e.y : ℝ)^2 * c
  let B := c + (d : ℝ) * A
  refine isBounded_iff_forall_norm_le.mpr ⟨|A| + |B| + 1, ?_⟩
  rintro z ⟨hz,hc⟩
  have hy : z 1 ^ 2 ≤ A :=
    (bounds he hz).le.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  have hx : z 0 ^ 2 ≤ B := by
    unfold form at hc
    unfold B
    linarith only [hc, mul_le_mul_of_nonneg_left hy hd.le]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |z 0| ≤ _
    nlinarith [sq_abs (z 0), sq_nonneg (|z 0| - 1), le_abs_self B, abs_nonneg A]
  · change |z 1| ≤ _
    nlinarith [sq_abs (z 1), sq_nonneg (|z 1| - 1), le_abs_self A, abs_nonneg B]

/-- 每条竖线与两条边及双曲线一共至多有四个交点。 -/
lemma boundary (he : IsFundamental e) : volume (frontier (region e 1)) = 0 := by
  have ha : (0:ℝ) < e.x := by exact_mod_cast he.x_pos
  have hd : (0:ℝ) < d := by exact_mod_cast he.d_pos
  have hm : MeasurableSet (frontier (region e 1)) := isClosed_frontier.measurableSet
  have hpres := (volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow
  rw [← hpres.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod]
  apply Measure.measure_prod_null_of_ae_null (hpres.measurable hm)
  filter_upwards with x
  let t := Real.sqrt ((x^2 - 1) / (d:ℝ))
  let s : Set ℝ := {0, (e.y : ℝ) * x / (e.x : ℝ), t, -t}
  have hs : s.Finite := by simp [s]
  refine measure_mono_null ?_ (hs.measure_zero volume)
  intro y hy
  let z : V := ![x,y]
  change z ∈ frontier
    (({w : V | 0 ≤ w 1} ∩ {w : V | (e.x : ℝ) * w 1 < (e.y : ℝ) * w 0}) ∩
      {w | form d w ≤ 1}) at hy
  simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases frontier_inter_subset _ _ hy with ⟨h,_⟩ | ⟨_,h⟩
  · rcases frontier_inter_subset _ _ h with ⟨h,_⟩ | ⟨_,h⟩
    · have h0 := frontier_le_subset_eq (f := fun _ : V => (0:ℝ)) (g := fun w => w 1)
        continuous_const (by fun_prop) h
      exact Or.inl (Eq.symm (show (0:ℝ) = y from h0))
    · have h1 := frontier_lt_subset_eq (f := fun w : V => (e.x : ℝ) * w 1)
        (g := fun w => (e.y : ℝ) * w 0) (by fun_prop) (by fun_prop) h
      change (e.x : ℝ) * y = (e.y : ℝ) * x at h1
      exact Or.inr (Or.inl ((eq_div_iff ha.ne').mpr (by rw [mul_comm, h1])))
  · have hq := frontier_le_subset_eq (f := form d) (g := fun _ => (1:ℝ))
      (by unfold form; fun_prop) continuous_const h
    change x^2 - (d:ℝ) * y^2 = 1 at hq
    have ht : (x^2 - 1) / (d:ℝ) = y^2 := (div_eq_iff hd.ne').mpr (by linarith)
    right
    right
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    unfold t
    rw [ht, Real.sq_sqrt (sq_nonneg y)]

lemma area_pos (he : IsFundamental e) : 0 < area e := by
  have ha : (0:ℝ) < e.x := by exact_mod_cast he.x_pos
  have hb : (0:ℝ) < e.y := by exact_mod_cast he.2.1
  have hd : (0:ℝ) < d := by exact_mod_cast he.d_pos
  let U : Set V := {z | 0 < z 1 ∧ (e.x:ℝ) * z 1 < (e.y:ℝ) * z 0 ∧ form d z < 1}
  have hU : IsOpen U := by
    change IsOpen ({z : V | 0 < z 1} ∩
      ({z : V | (e.x:ℝ) * z 1 < (e.y:ℝ) * z 0} ∩ {z : V | form d z < 1}))
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (continuous_apply _)
    apply IsOpen.inter
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by unfold form; fun_prop) continuous_const
  have hne : U.Nonempty := by
    let y := (e.y:ℝ) / (4 * (e.x:ℝ))
    refine ⟨![(1/2:ℝ), y], ?_⟩
    change 0 < y ∧ (e.x:ℝ) * y < (e.y:ℝ) * (1/2) ∧ (1/2:ℝ)^2 - (d:ℝ)*y^2 < 1
    refine ⟨by unfold y; positivity, ?_, by nlinarith [mul_nonneg hd.le (sq_nonneg y)]⟩
    unfold y
    field_simp
    linarith
  have hsub : U ⊆ region e 1 := fun _ h => ⟨⟨h.1.le, h.2.1⟩, h.2.2.le⟩
  exact ENNReal.toReal_pos ((hU.measure_pos volume hne).trans_le (measure_mono hsub)).ne'
    (bounded he 1).measure_lt_top.ne

lemma asymptotic (he : IsFundamental e) :
    Tendsto (fun m : ℕ => (Nat.card (region e m ∩ grid : Set V) : ℝ) / m)
      atTop (𝓝 (area e)) := by
  have cone : ∀ ⦃z⦄ ⦃r : ℝ⦄, z ∈ sector e → 0 < r → r • z ∈ sector e := by
    intro z r hz hr
    refine ⟨mul_nonneg hr.le hz.1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left hz.2 hr]
  have hom : ∀ z ⦃r : ℝ⦄, 0 ≤ r → form d (r • z) =
      r ^ Fintype.card (Fin 2) * form d z := by
    intro z r _
    simp [form]
    ring
  have hm : MeasurableSet (region e 1) := by
    change MeasurableSet (({z : V | 0 ≤ z 1} ∩
      {z : V | (e.x:ℝ) * z 1 < (e.y:ℝ) * z 0}) ∩ {z : V | form d z ≤ 1})
    apply MeasurableSet.inter
    · apply MeasurableSet.inter
      · exact measurableSet_le measurable_const (measurable_pi_apply _)
      · exact measurableSet_lt (by fun_prop) (by fun_prop)
    · exact measurableSet_le (by unfold form; fun_prop) measurable_const
  have h := ZLattice.covolume.tendsto_card_le_div grid cone hom (bounded he 1) hm (boundary he)
  rw [grid_vol, div_one] at h
  exact h.comp tendsto_natCast_atTop_atTop

def pt (p : ℤ × ℤ) : V := ![(p.1 : ℝ), (p.2 : ℝ)]

lemma pt_mem (p : ℤ × ℤ) : pt p ∈ grid := by
  apply ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ _).mpr
  intro i
  rw [Pi.basisFun_repr]
  fin_cases i
  · exact ⟨p.1, rfl⟩
  · exact ⟨p.2, rfl⟩

lemma grid_pt {z : V} (hz : z ∈ grid) : ∃ p, pt p = z := by
  have hz' := ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ z).mp hz
  obtain ⟨x,hx⟩ := hz' 0
  obtain ⟨y,hy⟩ := hz' 1
  refine ⟨(x,y), ?_⟩
  funext i
  fin_cases i
  · exact hx
  · exact hy

lemma pt_inj : Function.Injective pt := by
  intro p r h
  have hx : (p.1 : ℝ) = r.1 := congrFun h 0
  have hy : (p.2 : ℝ) = r.2 := congrFun h 1
  exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)

lemma pt_red (p : ℤ × ℤ) : pt p ∈ sector e ↔ red e p := by
  change (0 ≤ (p.2:ℝ) ∧ (e.x:ℝ) * p.2 < (e.y:ℝ) * p.1) ↔ _
  unfold red
  norm_cast

lemma pt_form (p : ℤ × ℤ) : form d (pt p) = (q d p : ℝ) := by
  simp [form, q, pt]

lemma red_q (he : IsFundamental e) {p : ℤ × ℤ} (hp : red e p) : 0 < q d p := by
  have h := bounds he ((pt_red p).mpr hp)
  rw [pt_form] at h
  exact_mod_cast pos_of_mul_pos_right ((sq_nonneg _).trans_lt h) (sq_nonneg _)

abbrev Rep (e : Solution₁ d) (n : ℕ) := {p : ℤ × ℤ // red e p ∧ q d p = (n:ℤ)}

abbrev Points (e : Solution₁ d) (M : ℕ) := ↥(region e M ∩ grid : Set V)

lemma finite_points (he : IsFundamental e) (M : ℕ) : Finite (Points e M) := by
  apply Set.finite_coe_iff.mpr
  change (region e M ∩ grid.toAddSubgroup : Set V).Finite
  have : DiscreteTopology grid.toAddSubgroup := (inferInstance : DiscreteTopology grid)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    (bounded he M) inferInstance

def toPoint {n M : ℕ} (h : n ≤ M) (p : Rep e n) : Points e M :=
  ⟨pt p.val, ⟨(pt_red _).mpr p.property.1, by
    rw [pt_form, p.property.2]
    exact_mod_cast h⟩, pt_mem _⟩

lemma finite_rep (he : IsFundamental e) (n : ℕ) : Finite (Rep e n) := by
  have := finite_points he n
  exact Finite.of_injective (toPoint (e := e) (le_refl n))
    fun _ _ h => Subtype.ext (pt_inj (congrArg Subtype.val h))

noncomputable def classEquiv (he : IsFundamental e) (n : ℕ) (hn : 0 < n) :
    Rep e n ≃ ↥(classes d n) := by
  refine Equiv.ofBijective (fun p => ⟨orbit d p.val, p.val, p.property.2, rfl⟩) ⟨?_, ?_⟩
  · intro p r h
    exact Subtype.ext (unique he p.property.1 (red_q he p.property.1) r.property.1
      (congrArg Subtype.val h))
  · rintro ⟨_,p,hp,rfl⟩
    change q d p = (n:ℤ) at hp
    obtain ⟨r,hr,hq,ho⟩ := reduce he p (by rw [hp]; exact_mod_cast hn)
    exact ⟨⟨r,hr,hq.trans hp⟩, Subtype.ext ho⟩

abbrev Total (e : Solution₁ d) (M : ℕ) :=
  Σ n : ↥(Finset.Icc 1 M), Rep e n.val

/-- 在扇形中，格点的范数恰好恢复它所属的求和项。 -/
noncomputable def countEquiv (he : IsFundamental e) (M : ℕ) : Total e M ≃ Points e M := by
  refine Equiv.ofBijective
    (fun a => toPoint (Finset.mem_Icc.mp a.1.property).2 a.2) ⟨?_, ?_⟩
  · rintro ⟨n,p⟩ ⟨m,r⟩ h
    have hpr : p.val = r.val := pt_inj (congrArg Subtype.val h)
    have hnm : n = m := by
      apply Subtype.ext
      have hq := p.property.2
      rw [hpr, r.property.2] at hq
      exact_mod_cast hq.symm
    subst m
    have hpr' : p = r := Subtype.ext hpr
    subst r
    rfl
  · rintro ⟨z,⟨hz,hb⟩,hg⟩
    obtain ⟨p,rfl⟩ := grid_pt hg
    have hp := (pt_red _).mp hz
    have hq := red_q he hp
    rw [pt_form] at hb
    have hle : q d p ≤ (M:ℤ) := by exact_mod_cast hb
    have hmem : (q d p).toNat ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr (by omega)
    exact ⟨⟨⟨_,hmem⟩, ⟨p,hp,(Int.toNat_of_nonneg hq.le).symm⟩⟩, rfl⟩

lemma count (he : IsFundamental e) (M : ℕ) : F d M = Nat.card (Points e M) := by
  have : ∀ n : ↥(Finset.Icc 1 M), Finite (Rep e n.val) := fun n => finite_rep he n.val
  rw [← Nat.card_congr (countEquiv he M)]
  unfold Total F
  rw [Nat.card_sigma, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro n _
  exact (Nat.card_congr (classEquiv he n.val (Finset.mem_Icc.mp n.property).1)).symm

end GeneralPell

open GeneralPell

theorem OMA.solution : type_of% @OMA.S_mo_439145_c2.main := by
  intro d hd hns
  obtain ⟨e,he⟩ := IsFundamental.exists_of_not_isSquare hd hns
  refine ⟨?_, e, he, area_pos he, ?_⟩
  · intro n hn
    have := finite_rep he n
    exact Set.finite_coe_iff.mp (Finite.of_surjective _ (classEquiv he n hn).surjective)
  · simp_rw [count he]
    exact asymptotic he


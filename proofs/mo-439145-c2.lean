import OMAStatements.S_mo_439145_c2

section
open Filter MeasureTheory Topology Bornology Pell
open OMA.S_mo_439145_c2
namespace GeneralPell

variable {d : ℤ} {e : Solution₁ d}

def q (d : ℤ) (p : ℤ × ℤ) := p.1 ^ 2 - d * p.2 ^ 2

def red (e : Solution₁ d) (p : ℤ × ℤ) := 0 ≤ p.2 ∧ e.x * p.2 < e.y * p.1

lemma act_mul (u v : Solution₁ d) (p : ℤ × ℤ) :
    act (u * v) p = act u (act v p) := by
  ext <;> simp [act, Solution₁.x_mul, Solution₁.y_mul] <;> ring

lemma act_q (u : Solution₁ d) (p : ℤ × ℤ) : q d (act u p) = q d p := by
  simp only [act, q]
  linear_combination (p.1 ^ 2 - d * p.2 ^ 2) * u.prop

lemma orbit_act (u : Solution₁ d) (p : ℤ × ℤ) : orbit d (act u p) = orbit d p := by
  simp only [orbit, ← act_mul]
  exact (mul_right_surjective u).range_comp (act · p)

lemma pos_act {p : ℤ × ℤ} (hd : 0 < d) (hp : 0 < p.1) (hq : 0 < q d p)
    (u : Solution₁ d) (hu : 0 < u.x) : 0 < (act u p).1 := by
  have h : (d * u.y * p.2)^2 < (u.x * p.1)^2 := by
    unfold q at hq
    linarith [mul_pos (sq_pos_of_pos hu) hq, mul_nonneg hd.le (sq_nonneg p.2),
      congrArg (· * (d * p.2^2)) u.prop]
  exact neg_lt_iff_pos_add'.1 (abs_lt_of_sq_lt_sq' h (mul_pos hu hp).le).1

lemma red_pos (he : IsFundamental e) {p : ℤ × ℤ} (hr : red e p) : 0 < p.1 :=
  pos_of_mul_pos_right ((mul_nonneg he.x_pos.le hr.1).trans_lt hr.2) he.2.1.le

/-- 取轨道中横坐标最小的正点；它本身或乘基本单位后即为约化点。 -/
lemma reduce (he : IsFundamental e) (p : ℤ × ℤ) (hq : 0 < q d p) :
    ∃ r, red e r ∧ q d r = q d p ∧ orbit d r = orbit d p := by
  have hd := he.d_pos
  have hne : {r | orbit d r = orbit d p ∧ q d r = q d p ∧ 0 < r.1}.Nonempty := by
    have hn : p.1 ≠ 0 := fun hz => by
      unfold q at hq
      rw [hz] at hq
      nlinarith [mul_nonneg hd.le (sq_nonneg p.2)]
    rcases hn.lt_or_gt with h | h
    · exact ⟨act (-1) p, orbit_act _ _, act_q _ _, by simpa [act]⟩
    · exact ⟨p, rfl, rfl, h⟩
  obtain ⟨r, ⟨ho, hn, hx⟩, hmin⟩ := (measure fun r : ℤ × ℤ => r.1.toNat).wf.has_min _ hne
  have key (v : Solution₁ d) (hv : 0 < v.x) : r.1 ≤ (act v r).1 := by
    have h := pos_act hd hx (hn.symm ▸ hq) v hv
    have : ¬ (act v r).1.toNat < r.1.toNat :=
      hmin _ ⟨(orbit_act v r).trans ho, (act_q v r).trans hn, h⟩
    omega
  have aux (s : ℤ) (h : r.1 ≤ e.x * r.1 - d * e.y * s) : e.x * s < e.y * r.1 := by
    nlinarith [mul_pos hd he.2.1, mul_le_mul_of_nonneg_left h he.x_pos.le,
      mul_pos (sub_pos.2 he.1) hx, congrArg (· * r.1) e.prop]
  have h₁ : r.1 ≤ e.x * r.1 + d * e.y * r.2 := key e he.x_pos
  have h₂ : r.1 ≤ e.x * r.1 + d * -e.y * r.2 := key e⁻¹ he.x_pos
  rcases le_or_gt 0 r.2 with hy | hy
  · exact ⟨r, ⟨hy, aux _ (by linarith)⟩, hn, ho⟩
  · refine ⟨act e r, ⟨?_, ?_⟩, (act_q _ _).trans hn, (orbit_act _ _).trans ho⟩
    · change 0 ≤ e.y * r.1 + e.x * r.2
      linarith [aux (-r.2) (by linarith)]
    · change e.x * (e.y * r.1 + e.x * r.2) < e.y * (e.x * r.1 + d * e.y * r.2)
      linear_combination hy + r.2 * e.prop

/-- 正单位若纵坐标为正，其斜率至少是基本解的斜率。 -/
lemma unit_nonpos (he : IsFundamental e) {p : ℤ × ℤ} (hp : red e p)
    {u : Solution₁ d} (hu : 0 < u.x) (hr : red e (act u p)) : u.y ≤ 0 := by
  by_contra! hy
  have hx : 1 < u.x := by
    nlinarith [u.prop, mul_pos he.d_pos (sq_pos_of_pos hy)]
  have h : 0 ≤ (act (u * e⁻¹) p).2 :=
    add_nonneg (mul_nonneg (he.mul_inv_y_nonneg hx hy) (red_pos he hp).le)
      (mul_nonneg (he.mul_inv_x_pos hx hy).le hp.1)
  rw [mul_comm, act_mul] at h
  change 0 ≤ -e.y * (act u p).1 + e.x * (act u p).2 at h
  linarith [hr.2]

abbrev V := Fin 2 → ℝ
abbrev grid := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))

def region (e : Solution₁ d) (c : ℝ) : Set V := {z ∈ sector e | form d z ≤ c}

lemma grid_vol : ZLattice.covolume grid = 1 := by
  rw [ZLattice.covolume_eq_det grid ((Pi.basisFun ℝ (Fin 2)).restrictScalars ℤ)]
  simp [Matrix.det_fin_two]

lemma bounds (he : IsFundamental e) {z : V} (hz : z ∈ sector e) :
    z 1 ^ 2 < (e.y : ℝ)^2 * form d z := by
  have hb : (e.x : ℝ)^2 - d * e.y^2 = 1 := by exact_mod_cast e.prop
  have h := pow_lt_pow_left₀ hz.2 (mul_nonneg (Int.cast_nonneg he.x_pos.le) hz.1) two_ne_zero
  unfold form
  linear_combination h - z 1 ^ 2 * hb

lemma bounded (he : IsFundamental e) (c : ℝ) : IsBounded (region e c) := by
  refine isBounded_iff_forall_norm_le.2 ⟨√(c + (d+1) * (e.y^2 * c)), fun z ⟨hz, hc⟩ => ?_⟩
  have hy : z 1 ^ 2 ≤ e.y^2 * c := (bounds he hz).le.trans (by gcongr)
  have := mul_le_mul_of_nonneg_left hy (Int.cast_nonneg he.d_pos.le : (0:ℝ) ≤ d)
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    apply Real.abs_le_sqrt <;> unfold form at hc <;> linarith [sq_nonneg (z 0), sq_nonneg (z 1)]

/-- 边界含于两条直线和双曲线，内部含有它们围成的开区域。 -/
lemma geom (he : IsFundamental e) : volume (frontier (region e 1)) = 0 ∧ 0 < area e := by
  have ha : (0:ℝ) < e.x := Int.cast_pos.2 he.x_pos
  have hd : (0:ℝ) < d := Int.cast_pos.2 he.d_pos
  have hb : (0:ℝ) < e.y := Int.cast_pos.2 he.2.1
  let g (z : V) := min (z 1) (min (e.y * z 0 - e.x * z 1) (1 - form d z))
  have hg : Continuous g := by unfold g form; fun_prop
  have hU : IsOpen {z | 0 < g z} := isOpen_lt continuous_const hg
  have hsub : {z | 0 < g z} ⊆ region e 1 := fun z h => by
    simp only [g, Set.mem_ofPred_eq, lt_min_iff, sub_pos] at h
    exact ⟨⟨h.1.le, h.2.1⟩, h.2.2.le⟩
  constructor
  · have h0 : frontier (region e 1) ⊆ {z | g z = 0} := fun z hz =>
      le_antisymm (not_lt.1 fun h => hz.2 (interior_maximal hsub hU h))
        (closure_minimal (t := {z | 0 ≤ g z}) (fun w hw => le_min hw.1.1
          (le_min (sub_nonneg.2 hw.1.2.le) (sub_nonneg.2 hw.2)))
          (isClosed_le continuous_const hg) hz.1)
    refine measure_mono_null h0 ?_
    have hm : MeasurableSet {z | g z = 0} := (isClosed_eq hg continuous_const).measurableSet
    have hpres := (volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow
    rw [← hpres.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null (hpres.measurable hm)
    filter_upwards with x
    let t := √((x^2 - 1) / (d:ℝ))
    refine measure_mono_null (fun y (hy : g ![x,y] = 0) => ?_)
      ((Set.toFinite {0, (e.y : ℝ) * x / e.x, t, -t}).measure_zero volume)
    rcases min_eq_iff.1 hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    rcases min_eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
    · replace h : e.y * x - e.x * y = 0 := h
      exact .inr (.inl ((eq_div_iff ha.ne').2 (by linarith)))
    · replace h : 1 - (x^2 - d * y^2) = 0 := h
      have ht : (x^2 - 1) / (d:ℝ) = y^2 := (div_eq_iff hd.ne').2 (by linarith)
      exact .inr (.inr (sq_eq_sq_iff_eq_or_eq_neg.1 (by simp [t, ht, sq_nonneg])))
  · refine ENNReal.toReal_pos ((hU.measure_pos volume ⟨![1/2, e.y/(4*e.x)], ?_⟩).trans_le
      (measure_mono hsub)).ne' (bounded he 1).measure_lt_top.ne
    change 0 < min (e.y/(4*e.x) : ℝ) (min (e.y * (1/2) - e.x * (e.y/(4*e.x)))
      (1 - ((1/2)^2 - d * (e.y/(4*e.x))^2)))
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · field_simp
      linarith
    · nlinarith [mul_nonneg hd.le (sq_nonneg (e.y/(4*e.x) : ℝ))]

lemma asymptotic (he : IsFundamental e) :
    Tendsto (fun m : ℕ => (Nat.card (region e m ∩ grid : Set V) : ℝ) / m)
      atTop (𝓝 (area e)) := by
  have h := ZLattice.covolume.tendsto_card_le_div grid (X := sector e) (F := form d)
    (fun z r hz hr => ⟨mul_nonneg hr.le hz.1,
      by simpa [mul_left_comm] using mul_lt_mul_of_pos_left hz.2 hr⟩)
    (fun z r _ => by simp [form]; ring) (bounded he 1)
    (by unfold sector form; measurability) (geom he).1
  rw [grid_vol, div_one] at h
  exact h.comp tendsto_natCast_atTop_atTop

def pt (p : ℤ × ℤ) : V := ![(p.1 : ℝ), (p.2 : ℝ)]

lemma grid_eq : (grid : Set V) = Set.range pt := by
  ext z
  rw [SetLike.mem_coe, (Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ]
  simp [Fin.forall_fin_two, funext_iff, pt]

lemma pt_inj : Function.Injective pt := fun p r h => by
  simpa [pt, Prod.ext_iff] using h

lemma pt_red (p : ℤ × ℤ) : pt p ∈ sector e ↔ red e p := by
  simp [sector, pt, red, ← Int.cast_mul]

lemma pt_form (p : ℤ × ℤ) : form d (pt p) = (q d p : ℝ) := by
  simp [form, q, pt]

lemma red_q (he : IsFundamental e) {p : ℤ × ℤ} (hp : red e p) : 0 < q d p := by
  have h := bounds he ((pt_red p).mpr hp)
  rw [pt_form] at h
  exact_mod_cast pos_of_mul_pos_right ((sq_nonneg _).trans_lt h) (sq_nonneg _)

lemma unique (he : IsFundamental e) {p r : ℤ × ℤ} (hp : red e p) (hr : red e r)
    (h : orbit d p = orbit d r) : p = r := by
  have one : act (1 : Solution₁ d) p = p := by simp [act]
  obtain ⟨u, rfl⟩ : r ∈ orbit d p := h ▸ ⟨1, by simp [act]⟩
  have hu : 0 < u.x := by
    by_contra! hn
    have h1 : 0 < -u.x * p.1 + d * -u.y * p.2 := pos_act he.d_pos (red_pos he hp)
      (red_q he hp) (-u) (neg_pos.2 (hn.lt_of_ne (u.x_ne_zero he.d_pos.le)))
    have h2 : 0 < u.x * p.1 + d * u.y * p.2 := red_pos he hr
    linarith
  have h₁ := unit_nonpos he hp hu hr
  have h₂ : -u.y ≤ 0 := unit_nonpos he hr (u := u⁻¹) hu (by rwa [← act_mul, inv_mul_cancel, one])
  rcases Solution₁.eq_one_or_neg_one_iff_y_eq_zero.2 (show u.y = 0 by omega) with rfl | rfl
  · exact one.symm
  · simp at hu

lemma fin (he : IsFundamental e) (M : ℕ) : (pt ⁻¹' region e M).Finite := by
  have := (ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin 2)) (bounded he M)).preimage pt_inj.injOn
  rwa [grid_eq, Set.preimage_inter_range] at this

lemma mem_pre {p : ℤ × ℤ} {M : ℕ} : p ∈ pt ⁻¹' region e M ↔ red e p ∧ q d p ≤ M :=
  and_congr (pt_red p) (by rw [pt_form]; norm_cast)

lemma classes_eq (he : IsFundamental e) {n : ℕ} (hn : 0 < n) :
    classes d n = orbit d '' {p | red e p ∧ q d p = n} := by
  refine Set.Subset.antisymm ?_ (Set.image_mono fun _ h => h.2)
  rintro _ ⟨p, hp : q d p = n, rfl⟩
  obtain ⟨r, hr, h, ho⟩ := reduce he p (by omega)
  exact ⟨r, ⟨hr, h.trans hp⟩, ho⟩

lemma count (he : IsFundamental e) (M : ℕ) : F d M = Nat.card (region e M ∩ grid : Set V) := by
  rw [Nat.card_coe_set_eq, grid_eq, ← Set.image_preimage_eq_inter_range,
    Set.ncard_image_of_injective _ pt_inj, Set.ncard_eq_toFinset_card _ (fin he M),
    Finset.card_eq_sum_card_fiberwise (f := fun p => (q d p).toNat) (t := Finset.Icc 1 M)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    rw [Nat.card_coe_set_eq, classes_eq he hn.1,
      Set.InjOn.ncard_image fun p hp r hr => unique he hp.1 hr.1, ← Set.ncard_coe_finset]
    congr 1
    ext p
    have := red_q he (p := p)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset, mem_pre]
    grind
  · intro p hp
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_pre] at hp
    have := red_q he hp.1
    simp only [Finset.coe_Icc, Set.mem_Icc]
    omega

end GeneralPell

open GeneralPell

theorem OMA.solution : type_of% @OMA.S_mo_439145_c2.main := by
  intro d hd hns
  obtain ⟨e,he⟩ := IsFundamental.exists_of_not_isSquare hd hns
  refine ⟨fun n hn => ?_, e, he, (geom he).2, ?_⟩
  · rw [classes_eq he hn]
    exact ((fin he n).subset fun p hp => mem_pre.2 ⟨hp.1, hp.2.le⟩).image _
  · simp_rw [count he]
    exact asymptotic he

end

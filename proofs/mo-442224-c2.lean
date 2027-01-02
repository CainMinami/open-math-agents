import OMAStatements.S_mo_442224_c2

open Set MeasureTheory OMA.S_mo_442224_c2

namespace PolyaYoung

private noncomputable def radius (x y : ℝ) := Real.sqrt (x^2 + y^2)

private lemma radius_pos {x : ℝ} (hx : 0 < x) (y : ℝ) : 0 < radius x y := by
  unfold radius
  positivity

/- 取 u = r w，Young 上界与端点导数乘 u 的差可直接分解。
   因而还能反推出这个权重容许的全部非负速度。 -/
private lemma rule : YoungRule radius (fun x y => y / x) := by
  intro x y hx hy
  have hr := radius_pos hx y
  refine ⟨hr, div_nonneg hy hx.le, (div_mul_cancel₀ y hx.ne').le, ?_⟩
  intro v w hv hw
  have gap :
      radius x y * w * rate x y v w -
        ((radius x y * w)^2 + y^2 * (v^2 + w^2)) = y * v * (x*w - y*v) := by
    unfold rate
    change radius x y * w * (w * radius x y + y * ((x*v + y*w) / radius x y)) -
      _ = _
    field_simp
    ring
  conv_rhs => rw [← sub_nonneg, gap]
  rw [div_mul_eq_mul_div, div_le_iff₀ hx, mul_comm w x]
  constructor
  · exact fun h => mul_nonneg (mul_nonneg hy hv) (sub_nonneg.mpr h)
  · intro h
    rcases (mul_nonneg hy hv).eq_or_lt with hzero | hpos
    · exact hzero.symm.le.trans (mul_nonneg hx.le hw)
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hpos)

private lemma young {x y v w : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hs : y / x * v ≤ w) :
    let u := radius x y * w
    let g := y * Real.sqrt (v^2 + w^2)
    0 ≤ u ∧ 2 * u * g ≤ u^2 + g^2 ∧ u^2 + g^2 ≤ u * rate x y v w ∧
      2 * g ≤ rate x y v w := by
  let u := radius x y * w
  let g := y * Real.sqrt (v^2 + w^2)
  have hw := (mul_nonneg (div_nonneg hy hx.le) hv).trans hs
  have hu : 0 ≤ u := mul_nonneg (radius_pos hx y).le hw
  have h₁ : 2 * u * g ≤ u^2 + g^2 := by nlinarith only [sq_nonneg (u - g)]
  have h₂ : u^2 + g^2 ≤ u * rate x y v w := by
    unfold g
    rw [mul_pow y, Real.sq_sqrt (by positivity : 0 ≤ v^2 + w^2)]
    exact ((rule x y hx hy).2.2.2 v w hv hw).mp hs
  refine ⟨hu, h₁, h₂, ?_⟩
  change 2 * g ≤ rate x y v w
  rcases hu.eq_or_lt with hz | hp
  · rw [← hz, zero_pow (by decide : 2 ≠ 0), zero_add, zero_mul] at h₂
    have hg : g = 0 := by nlinarith only [h₂]
    rw [hg, mul_zero]
    unfold rate
    positivity
  · apply le_of_mul_le_mul_left _ hp
    calc
      u * (2 * g) = 2 * u * g := by ring
      _ ≤ _ := h₁.trans h₂

private lemma derivative {x y : ℝ → ℝ} {t v w : ℝ}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y w t) (hp : 0 < x t) :
    HasDerivAt (fun s => y s * Real.sqrt ((x s)^2 + (y s)^2))
      (rate (x t) (y t) v w) t := by
  have hn : (x t)^2 + (y t)^2 ≠ 0 := by positivity
  have hr := ((hx.pow 2).add (hy.pow 2)).sqrt hn
  convert hy.mul hr using 1 <;> try rfl
  simp only [rate, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat]
  have hrpos := radius_pos hp (y t)
  unfold radius at hrpos
  field_simp
  ring

private lemma intDeriv {a : ℝ} {x v : ℝ → ℝ} (ha : 0 < a)
    (hc : ContinuousOn x (Icc 0 a)) (hd : ∀ t ∈ Ioo 0 a, HasDerivAt x (v t) t)
    (hn : ∀ t ∈ Ioo 0 a, 0 ≤ v t) : IntervalIntegrable v volume 0 a :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2
    (intervalIntegral.integrableOn_deriv_of_nonneg hc hd hn)

private lemma curve {a : ℝ} {x y v w : ℝ → ℝ} (ha : 0 < a) (hy0 : y 0 = 0)
    (hcx : ContinuousOn x (Icc 0 a)) (hcy : ContinuousOn y (Icc 0 a))
    (h : ∀ t ∈ Ioo 0 a, HasDerivAt x (v t) t ∧ HasDerivAt y (w t) t ∧
      0 < x t ∧ 0 ≤ y t ∧ 0 ≤ v t ∧ y t / x t * v t ≤ w t) :
    Direct radius a x y v w ∧
      2 * (∫ t in (0:ℝ)..a, y t * Real.sqrt ((v t)^2 + (w t)^2)) ≤
        y a * Real.sqrt ((x a)^2 + (y a)^2) := by
  let g := fun t => y t * Real.sqrt ((v t)^2 + (w t)^2)
  let d := fun t => rate (x t) (y t) (v t) (w t)
  let F := fun s => y s * Real.sqrt ((x s)^2 + (y s)^2)
  have hc : ContinuousOn F (Icc 0 a) :=
    hcy.mul (((hcx.pow 2).add (hcy.pow 2)).sqrt)
  have hd : ∀ t ∈ Ioo 0 a, HasDerivAt F (d t) t := by
    intro t ht
    obtain ⟨hx, hy, hp, _⟩ := h t ht
    exact derivative hx hy hp
  have hYoung := fun t (ht : t ∈ Ioo 0 a) =>
    young (h t ht).2.2.1 (h t ht).2.2.2.1 (h t ht).2.2.2.2.1 (h t ht).2.2.2.2.2
  have hle : ∀ t ∈ Ioo 0 a, 2 * g t ≤ d t := fun t ht => (hYoung t ht).2.2.2
  have hgn : ∀ t ∈ Ioo 0 a, 0 ≤ g t := fun t ht =>
    mul_nonneg (h t ht).2.2.2.1 (Real.sqrt_nonneg _)
  have hdi := intDeriv ha hc hd (fun t ht =>
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hgn t ht)).trans (hle t ht))
  -- 导数非负给出可积性，无需对端点处的速度作有界性假设。
  have hvi := intDeriv ha hcx (fun t ht => (h t ht).1) (fun t ht => (h t ht).2.2.2.2.1)
  have hwi := intDeriv ha hcy (fun t ht => (h t ht).2.1) (by
    intro t ht
    obtain ⟨_, _, hx, hy, hv, hs⟩ := h t ht
    exact (mul_nonneg (div_nonneg hy hx.le) hv).trans hs)
  have hgi : IntervalIntegrable g volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
    have hm : AEStronglyMeasurable g (volume.restrict (Ioo 0 a)) := by
      have mv := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp hvi
      have mw := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp hwi
      have my := (hcy.mono Ioo_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo
      exact my.mul (((mv.aestronglyMeasurable.pow 2).add
        (mw.aestronglyMeasurable.pow 2)).aemeasurable.sqrt.aestronglyMeasurable)
    have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mp hdi
    apply Integrable.mono' hi hm
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn t ht)]
    linarith only [hgn t ht, hle t ht]
  have hFTC : (∫ t in (0:ℝ)..a, d t) = y a * Real.sqrt ((x a)^2 + (y a)^2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hc hd hdi]
    simp [F, hy0]
  refine ⟨⟨fun t ht => ⟨hd t ht, hYoung t ht⟩, hgi, hdi, hFTC⟩, ?_⟩
  have hcomp := intervalIntegral.integral_mono_on_of_le_Ioo ha.le (hgi.const_mul 2) hdi hle
  rw [intervalIntegral.integral_const_mul, hFTC] at hcomp
  exact hcomp

end PolyaYoung

open PolyaYoung

theorem OMA.solution : type_of% @OMA.S_mo_442224_c2.main := by
  refine ⟨radius, fun x y => y / x, rule, ?_, ?_⟩
  · intro a b f p q ha _hb h0 hend hc hn _hnl hd
    have hconv : ConvexOn ℝ (Icc 0 a) f := by
      apply convexOn_of_hasDerivWithinAt2_nonneg (f' := p) (f'' := q) (convex_Icc 0 a) hc
      · rw [interior_Icc]
        exact fun t ht => (hd t ht).1.hasDerivWithinAt
      · rw [interior_Icc]
        exact fun t ht => (hd t ht).2.1.hasDerivWithinAt
      · rw [interior_Icc]
        exact fun t ht => (hd t ht).2.2
    have hs : ∀ t ∈ Ioo 0 a, f t / t ≤ p t := by
      intro t ht
      have h := hconv.slope_le_of_hasDerivAt (left_mem_Icc.mpr ha.le)
        (Ioo_subset_Icc_self ht) ht.1 (hd t ht).1
      simpa only [slope_def_field, h0, sub_zero] using h
    have hgraph := curve (x := id) (y := f) (v := fun _ => 1) (w := p)
      ha h0 continuousOn_id hc (by
        intro t ht
        exact ⟨hasDerivAt_id t, (hd t ht).1, ht.1, hn t (Ioo_subset_Icc_self ht),
          zero_le_one, by simpa using hs t ht⟩)
    refine ⟨hs, hgraph.1, ?_⟩
    simpa only [id_eq, one_pow, hend] using hgraph.2
  · intro a x y v w ha _hx0 hy0 hcx hcy h
    exact curve ha hy0 hcx hcy h

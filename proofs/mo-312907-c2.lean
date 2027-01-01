import OMAStatements.S_mo_312907_c2
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal
namespace OMA.S_mo_312907_c2

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {D : Set ℝ} {φ : ℝ → ℝ} {d e : Ω → ℝ}

private structure Good (μ : Measure Ω) (Z : Ω → ℝ) (D : Set ℝ) (φ : ℝ → ℝ)
    (d : Ω → ℝ) : Prop where
  meas : Measurable d
  dom : ∀ x, d x ∈ D
  int : Integrable d μ
  pay : Integrable (fun x => (d x - 1) * Z x) μ
  cost : Integrable (fun x => φ (d x)) μ

private def gain (Z : Ω → ℝ) (φ : ℝ → ℝ) (c : ℝ) (d : Ω → ℝ) (x : Ω) :=
  (d x - 1) * (Z x - c) - φ (d x)

private noncomputable def val (μ : Measure Ω) (Z : Ω → ℝ) (φ : ℝ → ℝ) (d : Ω → ℝ) :=
  ∫ x, ((d x - 1) * Z x - φ (d x)) ∂μ

private lemma constGood (hz : Integrable Z μ) {t : ℝ} (ht : t ∈ D) :
    Good μ Z D φ (fun _ => t) :=
  ⟨measurable_const, fun _ => ht, integrable_const _, hz.const_mul _, integrable_const _⟩

private lemma Good.shift (h : Good μ Z D φ d) (c : ℝ) :
    Integrable (gain Z φ c d) μ ∧
    (∫ x, gain Z φ c d x ∂μ) = val μ Z φ d - ((∫ x, d x ∂μ) - 1) * c := by
  have eq : gain Z φ c d = fun x => ((d x - 1) * Z x - φ (d x)) - (d x - 1) * c := by
    funext x
    unfold gain
    ring
  rw [eq]
  have h₁ := h.pay.sub h.cost
  have h₂ := h.int.sub (integrable_const (1 : ℝ))
  refine ⟨h₁.sub (h₂.mul_const c), ?_⟩
  erw [integral_sub h₁ (h₂.mul_const c), integral_mul_const, integral_sub h.int (integrable_const _)]
  simp [val]

omit [IsProbabilityMeasure μ] in
private lemma mix (hm : Measurable φ) (hc : ConvexOn ℝ D φ) (hn : ∀ t ∈ D, 0 ≤ φ t)
    (h : Good μ Z D φ d) (k : Good μ Z D φ e)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ f, Good μ Z D φ f ∧ (∫ x, f x ∂μ) = a * (∫ x, d x ∂μ) + b * (∫ x, e x ∂μ) ∧
      a * val μ Z φ d + b * val μ Z φ e ≤ val μ Z φ f := by
  let f := fun x => a * d x + b * e x
  have hf : Measurable f := (measurable_const.mul h.meas).add (measurable_const.mul k.meas)
  have hd : ∀ x, f x ∈ D := fun x => hc.1 (h.dom x) (k.dom x) ha hb hab
  have hj : ∀ x, φ (f x) ≤ a * φ (d x) + b * φ (e x) :=
    fun x => hc.2 (h.dom x) (k.dom x) ha hb hab
  have hi : Integrable (fun x => φ (f x)) μ := by
    refine ((h.cost.const_mul a).add (k.cost.const_mul b)).mono'
      (hm.comp hf).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn _ (hd x))]
    exact hj x
  have eq (x : Ω) : (f x - 1) * Z x = a * ((d x - 1) * Z x) + b * ((e x - 1) * Z x) := by
    dsimp [f]
    linear_combination Z x * hab
  have hp : Integrable (fun x => (f x - 1) * Z x) μ := by
    simp_rw [eq]
    exact (h.pay.const_mul a).add (k.pay.const_mul b)
  refine ⟨f, ⟨hf, hd, (h.int.const_mul a).add (k.int.const_mul b), hp, hi⟩, ?_, ?_⟩
  · dsimp [f]
    rw [integral_add (h.int.const_mul a) (k.int.const_mul b), integral_const_mul, integral_const_mul]
  · unfold val
    erw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((h.pay.sub h.cost).const_mul a) ((k.pay.sub k.cost).const_mul b)]
    refine integral_mono (( (h.pay.sub h.cost).const_mul a).add
      ((k.pay.sub k.cost).const_mul b)) (hp.sub hi) (fun x => ?_)
    dsimp
    rw [eq]
    linarith [hj x]

private lemma support (hm : Measurable φ) (hc : ConvexOn ℝ D φ) (hn : ∀ t ∈ D, 0 ≤ φ t)
    (hz : Integrable Z μ) (hd : 1 ∈ interior D) {B : ℝ}
    (H : ∀ f, Good μ Z D φ f → (∫ x, f x ∂μ) = 1 → val μ Z φ f ≤ B) :
    ∃ c : ℝ, ∀ f, Good μ Z D φ f → (∫ x, gain Z φ c f x ∂μ) ≤ B := by
  let m := fun f : Ω → ℝ => (∫ x, f x ∂μ) - 1
  let r := fun f => (val μ Z φ f - B) / m f
  let S := {s : ℝ | ∃ f, Good μ Z D φ f ∧ 0 < m f ∧ r f = s}
  have upper (g) (kg : Good μ Z D φ g) (ng : m g < 0) : r g ∈ upperBounds S := by
    rintro _ ⟨f, kf, pf, rfl⟩
    have pos : 0 < m f - m g := by linarith
    obtain ⟨u, ku, hu, hv⟩ := mix hm hc hn kf kg
      (div_nonneg (neg_nonneg.mpr ng.le) pos.le) (div_nonneg pf.le pos.le)
      (by rw [← add_div, div_eq_iff pos.ne']; ring)
    have norm : (∫ x, u x ∂μ) = 1 := by
      rw [hu]
      field_simp
      dsimp [m]
      ring
    have h := hv.trans (H u ku norm)
    dsimp [r]
    rw [div_le_iff₀ pf, div_mul_eq_mul_div, le_div_iff_of_neg ng]
    field_simp at h
    linarith
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp hd)
  obtain ⟨p, lp, po⟩ := exists_between hl
  obtain ⟨q, oq, qu⟩ := exists_between hu
  have bdd : BddAbove S := ⟨_, upper _ (constGood hz (sub ⟨lp, po.trans hu⟩))
    (by simp [m, po])⟩
  have ne : S.Nonempty := ⟨_, _, constGood hz (sub ⟨hl.trans oq, qu⟩), by simp [m, oq], rfl⟩
  refine ⟨sSup S, fun f kf => ?_⟩
  rw [(kf.shift _).2]
  change val μ Z φ f - m f * sSup S ≤ B
  rcases lt_trichotomy (m f) 0 with h | h | h
  · have w := csSup_le ne (upper f kf h)
    dsimp [r] at w
    linarith [(le_div_iff_of_neg h).mp w]
  · rw [h, zero_mul, sub_zero]
    exact H f kf (sub_eq_zero.mp h)
  · have w := le_csSup bdd (show r f ∈ S from ⟨f, kf, h, rfl⟩)
    linarith [(div_le_iff₀ h).mp w]

omit [IsProbabilityMeasure μ] in
private lemma selectMax (hz : Measurable Z) (hm : Measurable φ) (c : ℝ)
    (h : Good μ Z D φ d) (k : Good μ Z D φ e) :
    ∃ f, Good μ Z D φ f ∧ ∀ x, gain Z φ c f x = max (gain Z φ c d x) (gain Z φ c e x) := by
  classical
  let s := {x | gain Z φ c e x ≤ gain Z φ c d x}
  have mg (f) (hf : Good μ Z D φ f) : Measurable (gain Z φ c f) :=
    ((hf.meas.sub measurable_const).mul (hz.sub measurable_const)).sub (hm.comp hf.meas)
  have hs : MeasurableSet s := measurableSet_le (mg _ k) (mg _ h)
  let f := s.piecewise d e
  have cut (F : Ω → ℝ → ℝ) (u : Integrable (fun x => F x (d x)) μ)
      (v : Integrable (fun x => F x (e x)) μ) : Integrable (fun x => F x (f x)) μ := by
    have eq : (fun x => F x (f x)) = s.piecewise (fun x => F x (d x)) (fun x => F x (e x)) := by
      funext x
      by_cases hx : x ∈ s <;> simp [f, hx]
    rw [eq]
    exact Integrable.piecewise hs u.integrableOn v.integrableOn
  refine ⟨f, ⟨Measurable.piecewise hs h.meas k.meas, ?_, cut (fun _ t => t) h.int k.int,
    cut (fun x t => (t - 1) * Z x) h.pay k.pay, cut (fun _ t => φ t) h.cost k.cost⟩, ?_⟩
  · intro x
    by_cases hx : x ∈ s
    · simpa [f, hx] using h.dom x
    · simpa [f, hx] using k.dom x
  · intro x
    by_cases hx : x ∈ s
    · rw [max_eq_left (show gain Z φ c e x ≤ gain Z φ c d x from hx)]
      simp [gain, f, hx]
    · rw [max_eq_right (le_of_not_ge (show ¬ gain Z φ c e x ≤ gain Z φ c d x from hx))]
      simp [gain, f, hx]

private lemma envelope (mz : Measurable Z) (hz : Integrable Z μ)
    (hm : Measurable φ) (hd : 1 ∈ D) (h1 : φ 1 = 0) (c B : ℝ)
    (H : ∀ f, Good μ Z D φ f → (∫ x, gain Z φ c f x ∂μ) ≤ B) :
    (∫⁻ x, ⨆ t : D, ENNReal.ofReal ((t.val - 1) * (Z x - c) - φ t.val) ∂μ) ≤
      ENNReal.ofReal B := by
  classical
  let G := {p : ℝ × ℝ // p.1 ∈ D ∧ φ p.1 = p.2}
  let : Nonempty G := ⟨⟨(1, φ 1), hd, rfl⟩⟩
  let q := denseSeq G
  let A := {f : Ω → ℝ // Good μ Z D φ f}
  have step (n : ℕ) (f : A) : ∃ g : A, ∀ x, gain Z φ c g.val x =
      max (gain Z φ c f.val x) (((q n).val.1 - 1) * (Z x - c) - (q n).val.2) := by
    obtain ⟨g, hg, he⟩ := selectMax mz hm c f.property (constGood hz (q n).property.1)
    refine ⟨⟨g, hg⟩, fun x => ?_⟩
    simpa only [gain, (q n).property.2] using he x
  let F : ℕ → A := Nat.rec ⟨_, constGood (φ := φ) hz hd⟩ (fun n f => (step n f).choose)
  let v := fun n => gain Z φ c (F n).val
  have recu (n : ℕ) (x : Ω) : v (n+1) x =
      max (v n x) (((q n).val.1 - 1) * (Z x - c) - (q n).val.2) :=
    (step n (F n)).choose_spec x
  have mono : Monotone v := monotone_nat_of_le_succ fun n x => by
    rw [recu]
    exact le_max_left _ _
  have nn (n : ℕ) (x : Ω) : 0 ≤ v n x := by
    have z : v 0 x = 0 := by simp [v, F, gain, h1]
    exact z ▸ mono (Nat.zero_le n) x
  let w := fun n x => ENNReal.ofReal (v n x)
  have mw (n) : Measurable (w n) := by
    have m := (F n).property.meas
    exact ENNReal.continuous_ofReal.measurable.comp
      (((m.sub measurable_const).mul (mz.sub measurable_const)).sub (hm.comp m))
  have wm : Monotone w := fun _ _ h x => ENNReal.ofReal_le_ofReal (mono h x)
  refine le_trans (b := ∫⁻ x, ⨆ n, w n x ∂μ) (lintegral_mono ?_) ?_
  · intro x
    refine iSup_le fun t => ?_
    let L := fun p : G => ENNReal.ofReal ((p.val.1 - 1) * (Z x - c) - p.val.2)
    have cl : Continuous L := by
      apply ENNReal.continuous_ofReal.comp
      fun_prop
    refine (denseRange_denseSeq G).induction_on
      (p := fun p => L p ≤ ⨆ n, w n x) ⟨(t.val, φ t.val), t.property, rfl⟩
      (isClosed_le cl continuous_const) (fun n => ?_)
    refine le_iSup_of_le (n+1) ?_
    apply ENNReal.ofReal_le_ofReal
    rw [recu]
    exact le_max_right _ _
  · rw [lintegral_iSup mw wm]
    refine iSup_le fun n => ?_
    have hi : Integrable (v n) μ := ((F n).property.shift c).1
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (nn n))]
    exact ENNReal.ofReal_le_ofReal (H _ (F n).property)

private lemma representation (mz : Measurable Z) (hz : Integrable Z μ)
    (hd : 1 ∈ interior D) (hm : Measurable φ) (hc : ConvexOn ℝ D φ)
    (hn : ∀ t ∈ D, 0 ≤ φ t) (h1 : φ 1 = 0) : duality μ Z D φ := by
  intro B
  constructor
  · intro H
    have bound (f) (hf : Good μ Z D φ f) (h : (∫ x, f x ∂μ) = 1) : val μ Z φ f ≤ B :=
      H f hf.meas hf.dom hf.int hf.pay hf.cost h
    have one := interior_subset hd
    obtain ⟨c, h⟩ := support hm hc hn hz hd bound
    refine ⟨?_, c, envelope mz hz hm one h1 c B h⟩
    simpa [val, h1] using bound _ (constGood hz one) (by simp)
  · rintro ⟨hb, c, h⟩ f mf df hf hp hi hmass
    have k : Good μ Z D φ f := ⟨mf, df, hf, hp, hi⟩
    obtain ⟨i, eq⟩ := k.shift c
    rw [hmass, sub_self, zero_mul, sub_zero] at eq
    change val μ Z φ f ≤ B
    rw [← eq]
    refine (integral_mono i i.pos_part (fun x => le_max_left _ _)).trans ?_
    apply (ENNReal.ofReal_le_ofReal_iff hb).mp
    rw [ofReal_integral_eq_lintegral_ofReal i.pos_part
      (Eventually.of_forall fun x => le_max_right _ _)]
    refine (lintegral_mono (fun x => ?_)).trans h
    refine le_iSup_of_le (⟨f x, df x⟩ : D) ?_
    simp [gain, ENNReal.ofReal_max]

end OMA.S_mo_312907_c2

open OMA.S_mo_312907_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_312907_c2.main := by
  intro Ω _ μ _ Z mz hz
  constructor
  · apply representation mz hz
    · simp
    · fun_prop
    · refine ⟨convex_Ici _, ?_⟩
      intro x _ y _ a b ha hb hab
      simp only [smul_eq_mul]
      have eq : a * x + b * y - 1 = a * (x - 1) + b * (y - 1) := by linarith
      rw [eq]
      have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
      linear_combination h + (a * (x - 1)^2 + b * (y - 1)^2) * hab
    · exact fun _ _ => sq_nonneg _
    · norm_num
  · intro D φ _ hd hm hc hn h1 _
    exact representation mz hz hd hm hc hn h1

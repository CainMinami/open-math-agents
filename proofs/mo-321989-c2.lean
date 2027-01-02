import OMAStatements.S_mo_321989_c2
import Mathlib

namespace PdeProof
open OMA.S_mo_321989_c2 Set Filter Topology

variable {T : ℝ} {f g : ℝ → ℝ → ℝ}

lemma cont_x (hf : Solves T f) {t : ℝ} (ht : t ∈ Icc 0 T) : ContinuousOn (f t) (Icc (-1) 1) :=
  hf.1.comp (f := fun x : ℝ => (t, x)) (by fun_prop) (fun _ hx => ⟨ht, hx⟩)

lemma cont_t (hf : Solves T f) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ContinuousOn (fun t => f t x) (Icc 0 T) :=
  hf.1.comp (f := fun t : ℝ => (t, x)) (by fun_prop) (fun _ ht => ⟨ht, hx⟩)

/-- At an interior maximum in `x` of a difference the second derivatives are ordered. -/
lemma second_le {u v : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hu : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ u y) (hv : ∀ y ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ v y)
    (hu2 : DifferentiableAt ℝ (deriv u) x) (hv2 : DifferentiableAt ℝ (deriv v) x)
    (hm : ∀ y ∈ Ioo (-1 : ℝ) 1, u y - v y ≤ u x - v x) :
    deriv (deriv u) x ≤ deriv (deriv v) x := by
  have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
  have hmax : IsLocalMax (fun y => u y - v y) x := by
    filter_upwards [hnhds] with y hy using hm y hy
  have h1 : deriv (fun y => u y - v y) =ᶠ[𝓝 x] fun y => deriv u y - deriv v y := by
    filter_upwards [hnhds] with y hy using deriv_fun_sub (hu y hy) (hv y hy)
  have h2 : deriv (deriv (fun y => u y - v y)) x = deriv (deriv u) x - deriv (deriv v) x := by
    rw [h1.deriv_eq, deriv_fun_sub hu2 hv2]
  by_contra hlt
  push Not at hlt
  have hmin : IsLocalMin (fun y => u y - v y) x :=
    isLocalMin_of_deriv_deriv_pos (by rw [h2]; linarith) hmax.deriv_eq_zero
      ((hu x hx).sub (hv x hx)).continuousAt
  have hc : (fun y => u y - v y) =ᶠ[𝓝 x] fun _ => u x - v x := by
    filter_upwards [hmax, hmin] with y h3 h4 using le_antisymm h3 h4
  have h5 : deriv (fun y => u y - v y) =ᶠ[𝓝 x] fun _ => 0 := by
    have := hc.deriv
    simpa using this
  have h6 : deriv (deriv (fun y => u y - v y)) x = 0 := by rw [h5.deriv_eq]; simp
  rw [h2] at h6
  linarith

/-- At a maximum from the right in `t` the derivative is nonpositive. -/
lemma right_deriv_le {u : ℝ → ℝ} {t b : ℝ} (htb : t < b) (hu : DifferentiableAt ℝ u t)
    (hm : ∀ s ∈ Ioo t b, u s ≤ u t) : deriv u t ≤ 0 := by
  have h := hu.hasDerivAt.hasDerivWithinAt (s := Ioi t)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT htb] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hm s hs]) (by linarith [hs.1])

lemma compare_pos (hf : Solves T f) (hg : Solves T g)
    (hneg : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (-1 : ℝ) 1, deriv (deriv (f t)) x < 0 ∧ deriv (deriv (g t)) x < 0)
    (hT : ∀ x ∈ Icc (-1 : ℝ) 1, f T x ≤ g T x)
    (hs : ∀ t ∈ Icc 0 T, f t 1 ≤ g t 1 ∧ f t (-1) ≤ g t (-1)) :
    ∀ t ∈ Ioc 0 T, ∀ x ∈ Icc (-1 : ℝ) 1, f t x ≤ g t x := by
  intro τ hτ ξ hξ
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hε, hε2⟩ : ∃ ε > 0, ε * (T - τ) < f τ ξ - g τ ξ := by
    refine ⟨(f τ ξ - g τ ξ) / (2 * (T - τ + 1)), ?_, ?_⟩
    · have := hτ.2
      exact div_pos (by linarith) (by linarith)
    · have h1 := hτ.2
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
  have hsub : Icc τ T ×ˢ Icc (-1 : ℝ) 1 ⊆ Icc 0 T ×ˢ Icc (-1) 1 :=
    prod_mono (Icc_subset_Icc_left hτ.1.le) le_rfl
  have hc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2 - g p.1 p.2 - ε * (T - p.1)) (Icc τ T ×ˢ Icc (-1) 1) :=
    ((hf.1.mono hsub).sub (hg.1.mono hsub)).sub (by fun_prop)
  obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(τ, ξ), ⟨left_mem_Icc.2 hτ.2, hξ⟩⟩ hc
  have hM : ∀ s ∈ Icc τ T, ∀ y ∈ Icc (-1 : ℝ) 1,
      f s y - g s y - ε * (T - s) ≤ f t x - g t x - ε * (T - t) := fun s hs y hy =>
    hmax (show (s, y) ∈ _ from ⟨hs, hy⟩)
  simp only at ht hx
  have hpos : 0 < f t x - g t x - ε * (T - t) := by
    have := hM τ (left_mem_Icc.2 hτ.2) ξ hξ
    linarith
  have ht0 : 0 < t := hτ.1.trans_le ht.1
  have hεt : 0 ≤ ε * (T - t) := mul_nonneg hε.le (by linarith [ht.2])
  have htT : t < T := by
    rcases ht.2.lt_or_eq with h | h
    · exact h
    · have := hT x hx
      rw [h] at hpos hεt
      linarith
  have hxl : -1 < x := by
    rcases hx.1.lt_or_eq with h | h
    · exact h
    · have := (hs t ⟨ht0.le, ht.2⟩).2
      rw [← h] at hpos
      linarith
  have hxr : x < 1 := by
    rcases hx.2.lt_or_eq with h | h
    · exact h
    · have := (hs t ⟨ht0.le, ht.2⟩).1
      rw [h] at hpos
      linarith
  have htI : t ∈ Ioo 0 T := ⟨ht0, htT⟩
  have hxI : x ∈ Ioo (-1 : ℝ) 1 := ⟨hxl, hxr⟩
  obtain ⟨f1, -, f3, f4⟩ := hf.2 t htI x hxI
  obtain ⟨g1, -, g3, g4⟩ := hg.2 t htI x hxI
  have hxx : deriv (deriv (f t)) x ≤ deriv (deriv (g t)) x :=
    second_le hxI (fun y hy => (hf.2 t htI y hy).2.1) (fun y hy => (hg.2 t htI y hy).2.1) f3 g3
      (fun y hy => by have := hM t ht y (Ioo_subset_Icc_self hy); linarith)
  have hder : HasDerivAt (fun s => f s x - g s x - ε * (T - s))
      (deriv (fun s => f s x) t - deriv (fun s => g s x) t - ε * (0 - 1)) t :=
    (f1.hasDerivAt.sub g1.hasDerivAt).sub (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul ε)
  have htt := right_deriv_le htT hder.differentiableAt
    (fun s hs => hM s ⟨ht.1.trans hs.1.le, hs.2.le⟩ x hx)
  rw [hder.deriv] at htt
  obtain ⟨n1, n2⟩ := hneg t htI x hxI
  set a := deriv (fun s => f s x) t
  set b := deriv (fun s => g s x) t
  set p := deriv (deriv (f t)) x
  set q := deriv (deriv (g t)) x
  have hb : b < 0 := by
    by_contra hb
    push Not at hb
    nlinarith [mul_nonneg hb (neg_nonneg.2 n2.le)]
  have hab : a < b := by linarith
  nlinarith [mul_pos (sub_pos.2 hab) (neg_pos.2 n1), mul_nonneg (neg_nonneg.2 hb.le) (sub_nonneg.2 hxx)]

lemma compare (hT0 : 0 < T) (hf : Solves T f) (hg : Solves T g)
    (hneg : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo (-1 : ℝ) 1, deriv (deriv (f t)) x < 0 ∧ deriv (deriv (g t)) x < 0)
    (hT : ∀ x ∈ Icc (-1 : ℝ) 1, f T x ≤ g T x)
    (hs : ∀ t ∈ Icc 0 T, f t 1 ≤ g t 1 ∧ f t (-1) ≤ g t (-1)) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-1 : ℝ) 1, f t x ≤ g t x := by
  intro t ht x hx
  have hcl : t ∈ closure (Ioc 0 T) := by rw [closure_Ioc hT0.ne]; exact ht
  exact ContinuousWithinAt.closure_le (f := fun s => f s x) (g := fun s => g s x) hcl
    ((cont_t hf hx t ht).mono Ioc_subset_Icc_self) ((cont_t hg hx t ht).mono Ioc_subset_Icc_self)
    (fun s hs' => compare_pos hf hg hneg hT hs s hs' x hx)

/-- The data of the question force both `f_t` and `f_xx` to be negative. -/
lemma signs (hf : Solves T f) (hd : HasData T f) {t x : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    deriv (fun s => f s x) t < 0 ∧ deriv (deriv (f t)) x < 0 := by
  have hpde := (hf.2 t ht x hx).2.2.2
  by_cases hneg : deriv (deriv (f t)) x < 0
  · refine ⟨?_, hneg⟩
    by_contra h
    push Not at h
    nlinarith [mul_nonneg h (neg_nonneg.2 hneg.le)]
  exfalso
  have hne : ∀ s ∈ Ioo 0 T, ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv (fun r => f r y) s ≠ 0 ∧ deriv (deriv (f s)) y ≠ 0 := by
    intro s hs y hy
    have := (hf.2 s hs y hy).2.2.2
    constructor <;> intro h <;> rw [h] at this <;> norm_num at this
  have hxx : ∀ y ∈ Ioo (-1 : ℝ) 1, 0 < deriv (deriv (f t)) y := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo (-1 : ℝ) 1)
      (fun y hy => (hf.2 t ht y hy).2.2.1.hasDerivAt.hasDerivWithinAt) (fun y hy => (hne t ht y hy).2) with h | h
    · exact absurd (h x hx) hneg
    · exact h
  have hft : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ s ∈ Ioo 0 T, 0 < deriv (fun r => f r y) s := by
    intro y hy
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo 0 T)
      (fun s hs => (hf.2 s hs y hy).1.hasDerivAt.hasDerivWithinAt) (fun s hs => (hne s hs y hy).1) with h | h
    · exfalso
      have h1 := h t ht
      have h2 := hxx y hy
      have h3 := (hf.2 t ht y hy).2.2.2
      nlinarith [mul_pos (neg_pos.2 h1) h2]
    · exact h
  have hlt : ∀ y ∈ Ioo (-1 : ℝ) 1, f t y ≤ 0 := by
    intro y hy
    have hyI := Ioo_subset_Icc_self hy
    have hmono : StrictMonoOn (fun s => f s y) (Icc 0 T) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 T) (cont_t hf hyI) (by rw [interior_Icc]; exact hft y hy)
    have := hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.2 (ht.1.trans ht.2).le) ht.2
    simp only [hd.1 y hyI] at this
    exact this.le
  have h1 : (1 : ℝ) ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]; norm_num
  have h2 := ContinuousWithinAt.closure_le h1
    ((cont_x hf (Ioo_subset_Icc_self ht) 1 (by norm_num)).mono Ioo_subset_Icc_self)
    (continuousWithinAt_const (b := (0 : ℝ))) hlt
  rw [(hd.2 t (Ioo_subset_Icc_self ht)).1] at h2
  linarith [ht.2]

lemma strict_conc (hf : Solves T f) (hd : HasData T f) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    StrictConcaveOn ℝ (Icc (-1) 1) (f t) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (cont_x hf (Ioo_subset_Icc_self ht)) ?_
  intro x hx
  rw [interior_Icc] at hx
  exact (signs hf hd ht hx).2

lemma lower (hf : Solves T f) (hd : HasData T f) {t x : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    T - t < f t x := by
  have h := (strict_conc hf hd ht).2 (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    (by norm_num) (show 0 < (1 - x) / 2 by linarith [hx.2]) (show 0 < (1 + x) / 2 by linarith [hx.1]) (by ring)
  obtain ⟨h1, h2⟩ := hd.2 t (Ioo_subset_Icc_self ht)
  simp only [smul_eq_mul, h1, h2] at h
  have e1 : (1 - x) / 2 * -1 + (1 + x) / 2 * 1 = x := by ring
  rw [e1] at h
  linarith

/-- The explicit solutions `a(T-t) + (1-x²)/(8a)`. -/
lemma explicit_solves {a : ℝ} (ha : 0 < a) :
    Solves T (fun t x => a * (T - t) + (1 - x ^ 2) / (8 * a)) ∧
      ∀ t x : ℝ, deriv (deriv (fun y : ℝ => a * (T - t) + (1 - y ^ 2) / (8 * a))) x = -(1 / (4 * a)) := by
  have hx1 : ∀ t x : ℝ, HasDerivAt (fun y : ℝ => a * (T - t) + (1 - y ^ 2) / (8 * a)) (-(1 / (4 * a)) * x) x := by
    intro t x
    have := (((hasDerivAt_pow 2 x).const_sub 1).div_const (8 * a)).const_add (a * (T - t))
    refine this.congr_deriv ?_
    field_simp
    push_cast
    ring
  have hx2 : ∀ t : ℝ, deriv (fun y : ℝ => a * (T - t) + (1 - y ^ 2) / (8 * a)) = fun x => -(1 / (4 * a)) * x :=
    fun t => funext fun x => (hx1 t x).deriv
  have hx3 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(1 / (4 * a)) * x) (-(1 / (4 * a))) x := by
    intro x; simpa using (hasDerivAt_id x).const_mul (-(1 / (4 * a)))
  have ht1 : ∀ t x : ℝ, HasDerivAt (fun s : ℝ => a * (T - s) + (1 - x ^ 2) / (8 * a)) (-a) t := by
    intro t x
    have := (((hasDerivAt_id t).const_sub T).const_mul a).add_const ((1 - x ^ 2) / (8 * a))
    exact this.congr_deriv (by ring)
  have hxx : ∀ t x : ℝ, deriv (deriv (fun y : ℝ => a * (T - t) + (1 - y ^ 2) / (8 * a))) x = -(1 / (4 * a)) := by
    intro t x; rw [hx2, (hx3 x).deriv]
  refine ⟨⟨by fun_prop, fun t _ x _ => ⟨(ht1 t x).differentiableAt, (hx1 t x).differentiableAt, ?_, ?_⟩⟩, hxx⟩
  · rw [hx2]; exact (hx3 x).differentiableAt
  · rw [hxx, (ht1 t x).deriv]
    field_simp

lemma upper (hT0 : 0 < T) (hf : Solves T f) (hd : HasData T f) {a : ℝ} (ha : 1 ≤ a) {t x : ℝ}
    (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo (-1 : ℝ) 1) : f t x ≤ a * (T - t) + (1 - x ^ 2) / (8 * a) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨h1, h2⟩ := explicit_solves (T := T) ha0
  refine compare hT0 hf h1 (fun s hs y hy => ⟨(signs hf hd hs hy).2, ?_⟩) ?_ ?_ t (Ioo_subset_Icc_self ht) x
    (Ioo_subset_Icc_self hx)
  · rw [h2]; have : 0 < 1 / (4 * a) := by positivity
    linarith
  · intro y hy
    rw [hd.1 y hy]
    have : 0 ≤ (1 - y ^ 2) / (8 * a) := div_nonneg (by nlinarith [hy.1, hy.2]) (by positivity)
    simpa using this
  · intro s hs
    obtain ⟨h3, h4⟩ := hd.2 s hs
    rw [h3, h4]
    have : 0 ≤ (a - 1) * (T - s) := mul_nonneg (by linarith) (by linarith [hs.2])
    constructor <;> norm_num <;> linarith

lemma unique (hT0 : 0 < T) (hf : Solves T f) (hd : HasData T f) (hg : Solves T g) (hdg : HasData T g) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-1 : ℝ) 1, g t x = f t x := by
  intro t ht x hx
  apply le_antisymm
  · refine compare hT0 hg hf (fun s hs y hy => ⟨(signs hg hdg hs hy).2, (signs hf hd hs hy).2⟩) ?_ ?_ t ht x hx
    · intro y hy; rw [hd.1 y hy, hdg.1 y hy]
    · intro s hs
      rw [(hd.2 s hs).1, (hd.2 s hs).2, (hdg.2 s hs).1, (hdg.2 s hs).2]; exact ⟨le_rfl, le_rfl⟩
  · refine compare hT0 hf hg (fun s hs y hy => ⟨(signs hf hd hs hy).2, (signs hg hdg hs hy).2⟩) ?_ ?_ t ht x hx
    · intro y hy; rw [hd.1 y hy, hdg.1 y hy]
    · intro s hs
      rw [(hd.2 s hs).1, (hd.2 s hs).2, (hdg.2 s hs).1, (hdg.2 s hs).2]; exact ⟨le_rfl, le_rfl⟩

lemma reflect (hf : Solves T f) (hd : HasData T f) :
    Solves T (fun t x => f t (-x)) ∧ HasData T (fun t x => f t (-x)) := by
  have hm : ∀ {x : ℝ}, x ∈ Ioo (-1 : ℝ) 1 → -x ∈ Ioo (-1 : ℝ) 1 := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
  have hm' : ∀ {x : ℝ}, x ∈ Icc (-1 : ℝ) 1 → -x ∈ Icc (-1 : ℝ) 1 := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
  have d1 : ∀ t : ℝ, deriv (fun x => f t (-x)) = fun x => -deriv (f t) (-x) := fun t => funext fun x => deriv_comp_neg (f t) x
  refine ⟨⟨?_, fun t ht x hx => ?_⟩, fun x hx => hd.1 _ (hm' hx), fun t ht => ?_⟩
  · exact hf.1.comp (f := fun p : ℝ × ℝ => (p.1, -p.2)) (by fun_prop) (fun p hp => ⟨hp.1, hm' hp.2⟩)
  · obtain ⟨h1, h2, h3, h4⟩ := hf.2 t ht (-x) (hm hx)
    refine ⟨h1, ?_, ?_, ?_⟩
    · exact h2.comp x differentiableAt_id.neg
    · rw [d1]; exact (h3.comp x differentiableAt_id.neg).neg
    · have : deriv (deriv (fun x => f t (-x))) x = deriv (deriv (f t)) (-x) := by
        rw [d1, deriv.fun_neg, deriv_comp_neg (deriv (f t)) x, neg_neg]
      rw [this]; exact h4
  · obtain ⟨h1, h2⟩ := hd.2 t ht
    exact ⟨h2, by simpa using h1⟩

lemma even (hT0 : 0 < T) (hf : Solves T f) (hd : HasData T f) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-1 : ℝ) 1, f t (-x) = f t x :=
  unique hT0 hf hd (reflect hf hd).1 (reflect hf hd).2

lemma argmax (hT0 : 0 < T) (hf : Solves T f) (hd : HasData T f) {t x : ℝ} (ht : t ∈ Ioo 0 T)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (h0 : x ≠ 0) : f t x < f t 0 := by
  have h := (strict_conc hf hd ht).2 (Ioo_subset_Icc_self hx)
    (show -x ∈ Icc (-1 : ℝ) 1 from ⟨by linarith [hx.2], by linarith [hx.1]⟩) (fun h => h0 (by linarith))
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, even hT0 hf hd t (Ioo_subset_Icc_self ht) x (Ioo_subset_Icc_self hx)] at h
  have e1 : 1 / 2 * x + 1 / 2 * -x = 0 := by ring
  rw [e1] at h
  linarith

lemma blowup (hf : Solves T f) (hd : HasData T f) (L : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    ∃ t ∈ Ioo t₀ T, ∃ x ∈ Ioo (-1 : ℝ) 1, deriv (fun s => f s x) t < L := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK, hKL⟩ : ∃ K > 0, -K ≤ L := ⟨|L| + 1, by positivity, by linarith [neg_abs_le L]⟩
  have hbd : ∀ t ∈ Ioo t₀ T, 1 / (8 * K) ≤ f t 0 := by
    intro t ht
    have htI : t ∈ Ioo 0 T := ⟨ht₀.1.trans ht.1, ht.2⟩
    have hq1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 / (8 * K)) (1 / (4 * K) * x) x := by
      intro x
      have := (hasDerivAt_pow 2 x).div_const (8 * K)
      refine this.congr_deriv ?_
      field_simp
      push_cast
      ring
    have hq2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 / (4 * K) * x) (1 / (4 * K)) x := by
      intro x; simpa using (hasDerivAt_id x).const_mul (1 / (4 * K))
    have hd1 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y => f t y + y ^ 2 / (8 * K)) (deriv (f t) x + 1 / (4 * K) * x) x :=
      fun x hx => (hf.2 t htI x hx).2.1.hasDerivAt.add (hq1 x)
    have hd2 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (deriv (fun y => f t y + y ^ 2 / (8 * K)))
        (deriv (deriv (f t)) x + 1 / (4 * K)) x := by
      intro x hx
      refine HasDerivAt.congr_of_eventuallyEq ((hf.2 t htI x hx).2.2.1.hasDerivAt.add (hq2 x)) ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hd1 y hy).deriv
    have hconc : ConcaveOn ℝ (Icc (-1) 1) (fun y => f t y + y ^ 2 / (8 * K)) := by
      refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
        ((cont_x hf (Ioo_subset_Icc_self htI)).add (by fun_prop)) ?_ ?_ ?_
      · rw [interior_Icc]; exact fun x hx => (hd1 x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; exact fun x hx => (hd2 x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        change deriv (deriv (fun y => f t y + y ^ 2 / (8 * K))) x ≤ 0
        rw [(hd2 x hx).deriv]
        have h1 := hcon t ht x hx
        have h2 := signs hf hd htI hx
        have h3 := (hf.2 t htI x hx).2.2.2
        have h4 : 1 / (4 * K) ≤ -deriv (deriv (f t)) x := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_nonneg (by linarith : 0 ≤ deriv (fun s => f s x) t + K) (neg_nonneg.2 h2.2.le)]
        linarith
    have h := hconc.2 (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    obtain ⟨h1, h2⟩ := hd.2 t (Ioo_subset_Icc_self htI)
    norm_num [h1, h2] at h
    have h5 : 1 / (8 * K) = K⁻¹ * (1 / 8) := by field_simp
    rw [h5]
    linarith [ht.2]
  have hTT : T ∈ closure (Ioo t₀ T) := by rw [closure_Ioo ht₀.2.ne]; exact right_mem_Icc.2 ht₀.2.le
  have h0T : (0 : ℝ) ≤ T := (ht₀.1.trans ht₀.2).le
  have h := ContinuousWithinAt.closure_le hTT (continuousWithinAt_const (b := 1 / (8 * K)))
    ((cont_t hf (x := 0) (by norm_num) T (right_mem_Icc.2 h0T)).mono
      (fun s hs => ⟨(ht₀.1.trans hs.1).le, hs.2.le⟩)) hbd
  rw [hd.1 0 (by norm_num)] at h
  have : 0 < 1 / (8 * K) := by positivity
  linarith

end PdeProof

theorem OMA.solution : type_of% @OMA.S_mo_321989_c2.main := by
  intro T hT
  refine ⟨fun f g hf hg h1 h2 h3 => PdeProof.compare hT hf hg h1 h2 h3, fun f hf hd => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro t ht x hx
    obtain ⟨h1, h2⟩ := PdeProof.signs hf hd ht hx
    exact ⟨h1, h2, PdeProof.lower hf hd ht hx, fun a ha => PdeProof.upper hT hf hd ha ht hx,
      PdeProof.argmax hT hf hd ht hx⟩
  · exact fun L t₀ ht₀ => PdeProof.blowup hf hd L ht₀
  · exact PdeProof.even hT hf hd
  · exact fun g hg hdg => PdeProof.unique hT hf hd hg hdg

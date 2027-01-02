import OMAStatements.S_arxiv_2206_03323_c2
import Mathlib

/-!
Proof of arxiv-2206.03323-c2. Conjecture 1 of M. Farrokhi D. G., https://arxiv.org/abs/2206.03323, is false.
Source of the argument: this contribution's own counterexample, with m = 3 and n = 4.

The four surfaces are the unit level sets of g i = M + p i, where M = 3(|x| + |y| + |z|) and p = |z|, |x| + |y|, -2y, -2z.
A region with surfaces I inside and the others outside is {max over I of g < 1 < min over the others of g}. Scaling along
rays from the origin makes it homeomorphic to the open cone {max over I of p < min over the others of p}, which in
each of the 14 mixed cases lies between graphs of continuous functions over a planar cell, hence is a copy of R^3. The
region inside all is a copy of R^3, the region outside all is the exterior of a sphere. The intersections are graphs over a
plane or a line, normalised to g = 1. The region outside the first and inside the second surface misses the plane z = 0 and
has points on both sides of it, so it is not connected.
-/

open OMA.S_arxiv_2206_03323_c2

namespace Farr

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A continuous positively homogeneous function, positive away from the origin. -/
structure Gau (g : E3 → ℝ) : Prop where
  cont : Continuous g
  hom : ∀ (t : ℝ) (x : E3), 0 ≤ t → g (t • x) = t * g x
  pos : ∀ x, x ≠ 0 → 0 < g x

lemma Gau.zero {g : E3 → ℝ} (h : Gau g) : g 0 = 0 := by
  have := h.hom 0 0 le_rfl
  simpa using this

lemma Gau.nonneg {g : E3 → ℝ} (h : Gau g) (x : E3) : 0 ≤ g x := by
  by_cases hx : x = 0
  · rw [hx, h.zero]
  · exact (h.pos x hx).le

lemma Gau.ne_zero {g : E3 → ℝ} (h : Gau g) {x : E3} (hx : 0 < g x) : x ≠ 0 := by
  rintro rfl
  rw [h.zero] at hx
  exact lt_irrefl _ hx

lemma radial {a a' : E3 → ℝ} (ha : Gau a) (ha' : Gau a') :
    Nonempty ({x : E3 | 1 < a x} ≃ₜ {x : E3 | 1 < a' x}) := by
  have key : ∀ {a a' : E3 → ℝ} (ha : Gau a) (ha' : Gau a') (x : E3), 1 < a x →
      a' ((a x / a' x) • x) = a x := by
    intro a a' ha ha' x hx
    have h1 := ha'.pos x (ha.ne_zero (by linarith))
    rw [ha'.hom _ _ (by positivity)]
    field_simp
  have key2 : ∀ {a a' : E3 → ℝ} (ha : Gau a) (ha' : Gau a') (x : E3), 1 < a x →
      (a' ((a x / a' x) • x) / a ((a x / a' x) • x)) • ((a x / a' x) • x) = x := by
    intro a a' ha ha' x hx
    have h1 := ha'.pos x (ha.ne_zero (by linarith))
    have h2 : 0 < a x := by linarith
    rw [key ha ha' x hx, ha.hom _ _ (by positivity), smul_smul]
    have : a x / (a x / a' x * a x) * (a x / a' x) = 1 := by field_simp
    rw [this, one_smul]
  refine ⟨⟨⟨fun x => ⟨(a x / a' x) • (x : E3), ?_⟩, fun x => ⟨(a' x / a x) • (x : E3), ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · have hx : 1 < a x := x.2
    show 1 < a' _
    rw [key ha ha' x hx]; exact hx
  · have hx : 1 < a' x := x.2
    show 1 < a _
    rw [key ha' ha x hx]; exact hx
  · intro x
    exact Subtype.ext (key2 ha ha' x x.2)
  · intro x
    exact Subtype.ext (key2 ha' ha x x.2)
  · refine Continuous.subtype_mk (((ha.cont.comp continuous_subtype_val).div
      (ha'.cont.comp continuous_subtype_val) ?_).smul continuous_subtype_val) _
    intro x
    have hx : 1 < a x := x.2
    exact (ha'.pos x (ha.ne_zero (by linarith))).ne'
  · refine Continuous.subtype_mk (((ha'.cont.comp continuous_subtype_val).div
      (ha.cont.comp continuous_subtype_val) ?_).smul continuous_subtype_val) _
    intro x
    have hx : 1 < a' x := x.2
    exact (ha.pos x (ha'.ne_zero (by linarith))).ne'

lemma ballHomeo {b : E3 → ℝ} (hb : Gau b) : Nonempty ({x : E3 | b x < 1} ≃ₜ E3) := by
  refine ⟨⟨⟨fun x => (1 / (1 - b x)) • (x : E3), fun y => ⟨(1 / (1 + b y)) • y, ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · have := hb.nonneg y
    show b _ < 1
    rw [hb.hom _ _ (by positivity), one_div, inv_mul_lt_iff₀ (by linarith)]
    linarith
  · intro x
    have hx : b x < 1 := x.2
    have h1 : 0 < 1 - b x := by linarith
    apply Subtype.ext
    show (1 / (1 + b ((1 / (1 - b x)) • (x : E3)))) • ((1 / (1 - b x)) • (x : E3)) = x
    rw [hb.hom _ _ (by positivity), smul_smul]
    have h2 : 1 + 1 / (1 - b x) * b x = 1 / (1 - b x) := by field_simp; ring
    rw [h2]
    have h3 : 1 / (1 / (1 - b x)) * (1 / (1 - b x)) = 1 := by field_simp
    rw [h3, one_smul]
  · intro y
    have h0 := hb.nonneg y
    have h1 : 0 < 1 + b y := by linarith
    show (1 / (1 - b ((1 / (1 + b y)) • y))) • ((1 / (1 + b y)) • y) = y
    rw [hb.hom _ _ (by positivity), smul_smul]
    have h2 : 1 - 1 / (1 + b y) * b y = 1 / (1 + b y) := by field_simp; ring
    rw [h2]
    have h3 : 1 / (1 / (1 + b y)) * (1 / (1 + b y)) = 1 := by field_simp
    rw [h3, one_smul]
  · refine ((continuous_const.div (continuous_const.sub (hb.cont.comp continuous_subtype_val)) ?_).smul
      continuous_subtype_val)
    intro x
    have hx : b x < 1 := x.2
    show 1 - b x ≠ 0
    linarith
  · refine Continuous.subtype_mk ((continuous_const.div (continuous_const.add hb.cont) ?_).smul continuous_id) _
    intro y
    have h0 := hb.nonneg y
    show 1 + b y ≠ 0
    linarith

lemma shellHomeo {a b : E3 → ℝ} (ha : Gau a) (hb : Gau b) :
    Nonempty ({x : E3 | b x < 1 ∧ 1 < a x} ≃ₜ {x : E3 | b x < a x}) := by
  refine ⟨⟨⟨fun x => ⟨((a x - 1) / (a x * (1 - b x))) • (x : E3), ?_⟩,
    fun y => ⟨((a y + 1) / (a y * (1 + b y))) • (y : E3), ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := x.2
    have h3 : 0 < a x - 1 := by linarith
    have h4 : 0 < 1 - b x := by linarith
    have h5 : 0 < a x := by linarith
    have h6 : 0 < (a x - 1) / (a x * (1 - b x)) := by positivity
    show b _ < a _
    rw [hb.hom _ _ h6.le, ha.hom _ _ h6.le]
    exact mul_lt_mul_of_pos_left (by linarith) h6
  · have h1 : b y < a y := y.2
    have h0 := hb.nonneg y
    have h5 : 0 < a y := by linarith
    have h6 : 0 < (a y + 1) / (a y * (1 + b y)) := by positivity
    constructor
    · show b _ < 1
      rw [hb.hom _ _ h6.le, div_mul_eq_mul_div, div_lt_one (by positivity)]
      nlinarith
    · show 1 < a _
      rw [ha.hom _ _ h6.le, div_mul_eq_mul_div, one_lt_div (by positivity)]
      nlinarith
  · intro x
    obtain ⟨h1, h2⟩ := x.2
    have h0 := hb.nonneg x
    have h3 : 0 < a x - 1 := by linarith
    have h4 : 0 < 1 - b x := by linarith
    have h5 : 0 < a x := by linarith
    have h6 : 0 < (a x - 1) / (a x * (1 - b x)) := by positivity
    have h7 : 0 < a x - b x := by linarith
    apply Subtype.ext
    simp only
    rw [hb.hom _ _ h6.le, ha.hom _ _ h6.le, smul_smul]
    have e1 : (a x - 1) / (a x * (1 - b x)) * a x + 1 = (a x - b x) / (1 - b x) := by
      field_simp; ring
    have e2 : 1 + (a x - 1) / (a x * (1 - b x)) * b x = (a x - b x) / (a x * (1 - b x)) := by
      field_simp; ring
    have e3 : ((a x - 1) / (a x * (1 - b x)) * a x + 1) /
        ((a x - 1) / (a x * (1 - b x)) * a x * (1 + (a x - 1) / (a x * (1 - b x)) * b x)) *
        ((a x - 1) / (a x * (1 - b x))) = 1 := by
      rw [e1, e2]; field_simp
    rw [e3, one_smul]
  · intro y
    have h1 : b y < a y := y.2
    have h0 := hb.nonneg y
    have h5 : 0 < a y := by linarith
    have h6 : 0 < (a y + 1) / (a y * (1 + b y)) := by positivity
    have h7 : 0 < a y - b y := by linarith
    have h8 : 0 < 1 + b y := by linarith
    apply Subtype.ext
    simp only
    rw [hb.hom _ _ h6.le, ha.hom _ _ h6.le, smul_smul]
    have e1 : (a y + 1) / (a y * (1 + b y)) * a y - 1 = (a y - b y) / (1 + b y) := by
      field_simp; ring
    have e2 : 1 - (a y + 1) / (a y * (1 + b y)) * b y = (a y - b y) / (a y * (1 + b y)) := by
      field_simp; ring
    have e3 : ((a y + 1) / (a y * (1 + b y)) * a y - 1) /
        ((a y + 1) / (a y * (1 + b y)) * a y * (1 - (a y + 1) / (a y * (1 + b y)) * b y)) *
        ((a y + 1) / (a y * (1 + b y))) = 1 := by
      rw [e1, e2]; field_simp
    rw [e3, one_smul]
  · have ca := ha.cont.comp (continuous_subtype_val (p := fun x : E3 => b x < 1 ∧ 1 < a x))
    have cb := hb.cont.comp (continuous_subtype_val (p := fun x : E3 => b x < 1 ∧ 1 < a x))
    refine Continuous.subtype_mk (((ca.sub continuous_const).div (ca.mul (continuous_const.sub cb)) ?_).smul
      continuous_subtype_val) _
    intro x
    obtain ⟨h1, h2⟩ := x.2
    have h4 : 0 < 1 - b x := by linarith
    have h5 : 0 < a x := by linarith
    exact (mul_pos h5 h4).ne'
  · have ca := ha.cont.comp (continuous_subtype_val (p := fun x : E3 => b x < a x))
    have cb := hb.cont.comp (continuous_subtype_val (p := fun x : E3 => b x < a x))
    refine Continuous.subtype_mk (((ca.add continuous_const).div (ca.mul (continuous_const.add cb)) ?_).smul
      continuous_subtype_val) _
    intro y
    have h1 : b y < a y := y.2
    have h0 := hb.nonneg y
    have h5 : 0 < a y := by linarith
    have h8 : 0 < 1 + b y := by linarith
    exact (mul_pos h5 h8).ne'

lemma connected_of_homeo {A : Set E3} (h : Nonempty (A ≃ₜ E3)) : IsConnected A := by
  obtain ⟨e⟩ := h
  rw [isConnected_iff_connectedSpace]
  exact e.symm.surjective.connectedSpace e.symm.continuous

lemma outer_connected {g : E3 → ℝ} (h : Gau g) : IsConnected {x : E3 | 1 < g x} := by
  have hr : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]
    simp
  have h1 := isConnected_compl_singleton_of_one_lt_rank hr (0 : E3)
  have h2 : {x : E3 | 1 < g x} = (fun x : E3 => ((1 + g x) / g x) • x) '' {0}ᶜ := by
    ext y
    constructor
    · intro hy
      have hy : 1 < g y := hy
      have h3 : 0 < g y - 1 := by linarith
      have h4 : 0 < g y := by linarith
      have h5 : 0 < (g y - 1) / g y := by positivity
      refine ⟨((g y - 1) / g y) • y, ?_, ?_⟩
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, smul_eq_zero, not_or]
        exact ⟨h5.ne', h.ne_zero h4⟩
      · simp only
        rw [h.hom _ _ h5.le, smul_smul]
        have : (1 + (g y - 1) / g y * g y) / ((g y - 1) / g y * g y) * ((g y - 1) / g y) = 1 := by
          field_simp; ring
        rw [this, one_smul]
    · rintro ⟨x, hx, rfl⟩
      have h3 := h.pos x hx
      show 1 < g _
      rw [h.hom _ _ (by positivity), div_mul_cancel₀ _ h3.ne']
      linarith
  rw [h2]
  refine h1.image _ ?_
  refine ContinuousOn.smul (ContinuousOn.div (continuous_const.add h.cont).continuousOn h.cont.continuousOn ?_)
    continuousOn_id
  intro x hx
  exact (h.pos x hx).ne'

lemma Gau.bdd {g : E3 → ℝ} (h : Gau g) : Bornology.IsBounded {x : E3 | g x < 1} := by
  have hne : (Metric.sphere (0 : E3) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E3) 1).exists_isMinOn hne h.cont.continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hc : 0 < g u := h.pos u (by rintro rfl; simp at hu1)
  refine (Metric.isBounded_iff_subset_closedBall (0 : E3)).mpr ⟨1 / g u, ?_⟩
  intro x hx
  have hx : g x < 1 := hx
  rw [mem_closedBall_zero_iff]
  by_cases h0 : x = 0
  · rw [h0, norm_zero]; positivity
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
  have h1 : g u ≤ g ((1 / ‖x‖) • x) := hmin (by simp [norm_smul, hn.ne'])
  rw [h.hom _ _ (by positivity), one_div, le_inv_mul_iff₀ hn] at h1
  rw [le_div_iff₀ hc]
  linarith

lemma Gau.unbdd {g : E3 → ℝ} (h : Gau g) : ¬ Bornology.IsBounded {x : E3 | 1 < g x} := by
  intro hb
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E3)).mp hb
  obtain ⟨u, hu⟩ : (Metric.sphere (0 : E3) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hc : 0 < g u := h.pos u (by rintro rfl; simp at hu1)
  have ht : 0 < |R| + 1 + 2 / g u := by positivity
  have h1 := hR (show (|R| + 1 + 2 / g u) • u ∈ {x : E3 | 1 < g x} by
    show 1 < g _
    rw [h.hom _ _ ht.le, add_mul, div_mul_cancel₀ _ hc.ne']
    have : 0 ≤ (|R| + 1) * g u := by positivity
    linarith)
  rw [mem_closedBall_zero_iff, norm_smul, hu1, Real.norm_of_nonneg ht.le] at h1
  have := le_abs_self R
  have h2 : 0 < 2 / g u := by positivity
  linarith

lemma comp_inner {g : E3 → ℝ} (h : Gau g) {x : E3} (hx : g x < 1) :
    connectedComponentIn {x : E3 | g x = 1}ᶜ x = {x : E3 | g x < 1} := by
  have hm : x ∈ {x : E3 | g x = 1}ᶜ := by
    show ¬ g x = 1
    exact hx.ne
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hy'
    have hy' : ¬ g y < 1 := hy'
    have h1 := isPreconnected_connectedComponentIn.intermediate_value (mem_connectedComponentIn hm) hy
      h.cont.continuousOn
    obtain ⟨z, hz, hz1⟩ := h1 (show (1 : ℝ) ∈ Set.Icc (g x) (g y) from ⟨hx.le, by linarith⟩)
    exact connectedComponentIn_subset _ _ hz hz1
  · refine (connected_of_homeo (ballHomeo h)).isPreconnected.subset_connectedComponentIn hx ?_
    intro y hy
    have hy : g y < 1 := hy
    show ¬ g y = 1
    exact hy.ne

lemma comp_outer {g : E3 → ℝ} (h : Gau g) {x : E3} (hx : 1 < g x) :
    connectedComponentIn {x : E3 | g x = 1}ᶜ x = {x : E3 | 1 < g x} := by
  have hm : x ∈ {x : E3 | g x = 1}ᶜ := by
    show ¬ g x = 1
    exact hx.ne'
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hy'
    have hy' : ¬ 1 < g y := hy'
    have h1 := isPreconnected_connectedComponentIn.intermediate_value hy (mem_connectedComponentIn hm)
      h.cont.continuousOn
    obtain ⟨z, hz, hz1⟩ := h1 (show (1 : ℝ) ∈ Set.Icc (g y) (g x) from ⟨by linarith, hx.le⟩)
    exact connectedComponentIn_subset _ _ hz hz1
  · refine (outer_connected h).isPreconnected.subset_connectedComponentIn hx ?_
    intro y hy
    have hy : 1 < g y := hy
    show ¬ g y = 1
    exact hy.ne'

lemma inside_eq {g : E3 → ℝ} (h : Gau g) : inside {x : E3 | g x = 1} = {x : E3 | g x < 1} := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    have h3 : ¬ g x < 1 := h3
    have h1 : ¬ g x = 1 := h1
    have h4 : 1 < g x := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h1)
    rw [comp_outer h h4] at h2
    exact h.unbdd h2
  · intro hx
    have hx : g x < 1 := hx
    refine ⟨hx.ne, ?_⟩
    rw [comp_inner h hx]
    exact h.bdd

lemma outside_eq {g : E3 → ℝ} (h : Gau g) : outside {x : E3 | g x = 1} = {x : E3 | 1 < g x} := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    have h3 : ¬ 1 < g x := h3
    have h1 : ¬ g x = 1 := h1
    have h4 : g x < 1 := lt_of_le_of_ne (not_lt.mp h3) h1
    rw [comp_inner h h4] at h2
    exact h2 h.bdd
  · intro hx
    have hx : 1 < g x := hx
    refine ⟨hx.ne', ?_⟩
    rw [comp_outer h hx]
    exact h.unbdd

/-! ### Cells -/

lemma epi {X : Type} [TopologicalSpace X] (B : Set X) (l : X → ℝ) (hl : Continuous l) :
    Nonempty ({p : X × ℝ | p.1 ∈ B ∧ l p.1 < p.2} ≃ₜ B × ℝ) := by
  refine ⟨⟨⟨fun p => (⟨p.1.1, p.2.1⟩, Real.log (p.1.2 - l p.1.1)),
    fun q => ⟨(q.1, l q.1 + Real.exp q.2), q.1.2, by simpa using Real.exp_pos q.2⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨⟨x, t⟩, hx, ht⟩
    have ht : 0 < t - l x := sub_pos.mpr ht
    apply Subtype.ext
    simp [Real.exp_log ht]
  · rintro ⟨⟨x, hx⟩, t⟩
    simp
  · refine Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _) ?_
    refine Continuous.log ((continuous_snd.comp continuous_subtype_val).sub
      (hl.comp (continuous_fst.comp continuous_subtype_val))) ?_
    rintro ⟨⟨x, t⟩, hx, ht⟩
    exact (sub_pos.mpr ht).ne'
  · refine Continuous.subtype_mk ?_ _
    exact Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
      ((hl.comp (continuous_subtype_val.comp continuous_fst)).add (Real.continuous_exp.comp continuous_snd))

lemma band {X : Type} [TopologicalSpace X] (B : Set X) (l u : X → ℝ) (hl : Continuous l)
    (hu : Continuous u) (hlu : ∀ x ∈ B, l x < u x) :
    Nonempty ({p : X × ℝ | p.1 ∈ B ∧ l p.1 < p.2 ∧ p.2 < u p.1} ≃ₜ B × ℝ) := by
  refine ⟨⟨⟨fun p => (⟨p.1.1, p.2.1⟩, Real.log ((p.1.2 - l p.1.1) / (u p.1.1 - p.1.2))),
    fun q => ⟨(q.1, (l q.1 + u q.1 * Real.exp q.2) / (1 + Real.exp q.2)), q.1.2, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · have h1 := hlu _ q.1.2
    have h2 := Real.exp_pos q.2
    show l q.1 < (l q.1 + u q.1 * Real.exp q.2) / (1 + Real.exp q.2)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · have h1 := hlu _ q.1.2
    have h2 := Real.exp_pos q.2
    show (l q.1 + u q.1 * Real.exp q.2) / (1 + Real.exp q.2) < u q.1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rintro ⟨⟨x, t⟩, hx, ht, ht'⟩
    have h1 : 0 < t - l x := sub_pos.mpr ht
    have h2 : 0 < u x - t := sub_pos.mpr ht'
    have h3 : 0 < u x - l x := by linarith
    apply Subtype.ext
    simp only [Real.exp_log (div_pos h1 h2)]
    refine Prod.ext rfl ?_
    show (l x + u x * ((t - l x) / (u x - t))) / (1 + (t - l x) / (u x - t)) = t
    have e : 1 + (t - l x) / (u x - t) = (u x - l x) / (u x - t) := by field_simp; ring
    rw [e]
    field_simp
    ring
  · rintro ⟨⟨x, hx⟩, t⟩
    have h1 := hlu _ hx
    have h2 := Real.exp_pos t
    have h3 : 0 < u x - l x := by linarith
    refine Prod.ext rfl ?_
    show Real.log (((l x + u x * Real.exp t) / (1 + Real.exp t) - l x) /
      (u x - (l x + u x * Real.exp t) / (1 + Real.exp t))) = t
    have e1 : (l x + u x * Real.exp t) / (1 + Real.exp t) - l x = (u x - l x) * Real.exp t / (1 + Real.exp t) := by
      field_simp; ring
    have e2 : u x - (l x + u x * Real.exp t) / (1 + Real.exp t) = (u x - l x) / (1 + Real.exp t) := by
      field_simp; ring
    have e3 : (u x - l x) * Real.exp t / (1 + Real.exp t) / ((u x - l x) / (1 + Real.exp t)) = Real.exp t := by
      field_simp
    rw [e1, e2, e3, Real.log_exp]
  · have c1 : Continuous fun p : {p : X × ℝ | p.1 ∈ B ∧ l p.1 < p.2 ∧ p.2 < u p.1} => p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have c2 : Continuous fun p : {p : X × ℝ | p.1 ∈ B ∧ l p.1 < p.2 ∧ p.2 < u p.1} => p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk c1 _) ?_
    refine Continuous.log ((c2.sub (hl.comp c1)).div ((hu.comp c1).sub c2) ?_) ?_
    · rintro ⟨⟨x, t⟩, hx, ht, ht'⟩
      exact (sub_pos.mpr ht').ne'
    · rintro ⟨⟨x, t⟩, hx, ht, ht'⟩
      exact (div_pos (sub_pos.mpr ht) (sub_pos.mpr ht')).ne'
  · have c1 : Continuous fun q : B × ℝ => (q.1 : X) := continuous_subtype_val.comp continuous_fst
    have c2 : Continuous fun q : B × ℝ => Real.exp q.2 := Real.continuous_exp.comp continuous_snd
    refine Continuous.subtype_mk (Continuous.prodMk c1 ?_) _
    refine ((hl.comp c1).add ((hu.comp c1).mul c2)).div (continuous_const.add c2) ?_
    intro q
    have := Real.exp_pos q.2
    show 1 + Real.exp q.2 ≠ 0
    positivity

/-- Homeomorphic to the plane. -/
def Pl (B : Set (ℝ × ℝ)) : Prop := Nonempty (B ≃ₜ ℝ × ℝ)

lemma pl_univ : Pl Set.univ := ⟨Homeomorph.Set.univ _⟩

lemma pl_of (l : ℝ → ℝ) (hl : Continuous l) (e : ℝ × ℝ ≃ₜ ℝ × ℝ) (B : Set (ℝ × ℝ))
    (h : ∀ q, q ∈ B ↔ l (e q).1 < (e q).2) : Pl B := by
  obtain ⟨f⟩ := epi (Set.univ : Set ℝ) l hl
  have g : B ≃ₜ {p : ℝ × ℝ | p.1 ∈ Set.univ ∧ l p.1 < p.2} := e.subtype (fun q => by
    rw [show (q ∈ B ↔ _) from h q]
    simp)
  exact ⟨g.trans (f.trans ((Homeomorph.Set.univ ℝ).prodCongr (Homeomorph.refl ℝ)))⟩

/-- Reflection in the second coordinate. -/
def eN : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)

lemma pl_neg : Pl {q | q.2 < 0} :=
  pl_of (fun _ => 0) continuous_const eN _ (fun q => by simp [eN])
lemma pl_pos : Pl {q | 0 < q.2} :=
  pl_of (fun _ => 0) continuous_const (Homeomorph.refl _) _ (fun q => by simp)
lemma pl_sec : Pl {q | |q.1| < -q.2} :=
  pl_of (fun x => |x|) continuous_abs eN _ (fun q => by simp [eN])
lemma pl_big : Pl {q | -|q.1| < q.2} :=
  pl_of (fun x => -|x|) continuous_abs.neg (Homeomorph.refl _) _ (fun q => by simp)

/-- Coordinates `((x, y), z)`. -/
def eZ : E3 ≃ₜ (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 1), x 2)
  invFun p := !₂[p.1.1, p.1.2, p.2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Coordinates `((x, z), y)`. -/
def eY : E3 ≃ₜ (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 2), x 1)
  invFun p := !₂[p.1.1, p.2, p.1.2]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Reflection in the last coordinate. -/
def eM : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)

lemma viaEpi (A : Set E3) (e : E3 ≃ₜ (ℝ × ℝ) × ℝ) {B : Set (ℝ × ℝ)} (hB : Pl B) (l : ℝ × ℝ → ℝ)
    (hl : Continuous l) (h : ∀ x, x ∈ A ↔ (e x).1 ∈ B ∧ l (e x).1 < (e x).2) : Nonempty (A ≃ₜ E3) := by
  obtain ⟨f⟩ := epi B l hl
  obtain ⟨k⟩ := hB
  have g : A ≃ₜ {p : (ℝ × ℝ) × ℝ | p.1 ∈ B ∧ l p.1 < p.2} := e.subtype h
  exact ⟨g.trans (f.trans ((k.prodCongr (Homeomorph.refl ℝ)).trans eZ.symm))⟩

lemma viaBand (A : Set E3) (e : E3 ≃ₜ (ℝ × ℝ) × ℝ) {B : Set (ℝ × ℝ)} (hB : Pl B) (l u : ℝ × ℝ → ℝ)
    (hl : Continuous l) (hu : Continuous u) (hlu : ∀ x ∈ B, l x < u x)
    (h : ∀ x, x ∈ A ↔ (e x).1 ∈ B ∧ l (e x).1 < (e x).2 ∧ (e x).2 < u (e x).1) : Nonempty (A ≃ₜ E3) := by
  obtain ⟨f⟩ := band B l u hl hu hlu
  obtain ⟨k⟩ := hB
  have g : A ≃ₜ {p : (ℝ × ℝ) × ℝ | p.1 ∈ B ∧ l p.1 < p.2 ∧ p.2 < u p.1} := e.subtype h
  exact ⟨g.trans (f.trans ((k.prodCongr (Homeomorph.refl ℝ)).trans eZ.symm))⟩

/-- The four perturbations. -/
def p : Fin 4 → E3 → ℝ :=
  ![fun x => |x 2|, fun x => |x 0| + |x 1|, fun x => -2 * x 1, fun x => -2 * x 2]

/-- The four gauges. -/
def g (i : Fin 4) (x : E3) : ℝ := 3 * (|x 0| + |x 1| + |x 2|) + p i x

lemma gau (i : Fin 4) : Gau (g i) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold g p
    fin_cases i <;> simp <;> fun_prop
  · intro t x ht
    fin_cases i <;> simp [g, p, abs_mul, abs_of_nonneg ht] <;> ring
  · intro x hx
    have h1 : 0 < |x 0| + |x 1| + |x 2| := by
      by_contra h
      have h0 := abs_nonneg (x 0)
      have h1 := abs_nonneg (x 1)
      have h2 := abs_nonneg (x 2)
      apply hx
      ext i
      fin_cases i
      · exact abs_eq_zero.mp (show |x 0| = 0 by linarith)
      · exact abs_eq_zero.mp (show |x 1| = 0 by linarith)
      · exact abs_eq_zero.mp (show |x 2| = 0 by linarith)
    have h0 := abs_nonneg (x 0)
    have h4 := abs_nonneg (x 1)
    have h2 := abs_nonneg (x 2)
    have h5 := le_abs_self (x 1)
    have h6 := le_abs_self (x 2)
    fin_cases i <;> simp [g, p] <;> linarith

/-- The cone of directions of a region. -/
def cone (s : Fin 4 → Bool) : Set E3 := {x | ∀ i j, s i = true → s j = false → p i x < p j x}

lemma cone_iff (s : Fin 4 → Bool) (x : E3) : x ∈ cone s ↔
    (s 0 = true → s 1 = false → |x 2| < |x 0| + |x 1|) ∧
    (s 0 = true → s 2 = false → |x 2| < -2 * x 1) ∧
    (s 0 = true → s 3 = false → |x 2| < -2 * x 2) ∧
    (s 1 = true → s 0 = false → |x 0| + |x 1| < |x 2|) ∧
    (s 1 = true → s 2 = false → |x 0| + |x 1| < -2 * x 1) ∧
    (s 1 = true → s 3 = false → |x 0| + |x 1| < -2 * x 2) ∧
    (s 2 = true → s 0 = false → -2 * x 1 < |x 2|) ∧
    (s 2 = true → s 1 = false → -2 * x 1 < |x 0| + |x 1|) ∧
    (s 2 = true → s 3 = false → -2 * x 1 < -2 * x 2) ∧
    (s 3 = true → s 0 = false → -2 * x 2 < |x 2|) ∧
    (s 3 = true → s 1 = false → -2 * x 2 < |x 0| + |x 1|) ∧
    (s 3 = true → s 2 = false → -2 * x 2 < -2 * x 1) := by
  constructor
  · intro H
    exact ⟨H 0 1, H 0 2, H 0 3, H 1 0, H 1 2, H 1 3, H 2 0, H 2 1, H 2 3, H 3 0, H 3 1, H 3 2⟩
  · rintro ⟨H01, H02, H03, H10, H12, H13, H20, H21, H23, H30, H31, H32⟩ i j hi hj
    fin_cases i <;> fin_cases j
    all_goals first
      | (exfalso; exact Bool.false_ne_true (hj.symm.trans hi))
      | exact H01 hi hj
      | exact H02 hi hj
      | exact H03 hi hj
      | exact H10 hi hj
      | exact H12 hi hj
      | exact H13 hi hj
      | exact H20 hi hj
      | exact H21 hi hj
      | exact H23 hi hj
      | exact H30 hi hj
      | exact H31 hi hj
      | exact H32 hi hj

lemma cone_0001 (s : Fin 4 → Bool) (h0 : s 0 = false) (h1 : s 1 = false) (h2 : s 2 = false) (h3 : s 3 = true) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaEpi _ eZ pl_univ (fun q => max 0 q.2) (by fun_prop) ?_
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_0010 (s : Fin 4 → Bool) (h0 : s 0 = false) (h1 : s 1 = false) (h2 : s 2 = true) (h3 : s 3 = false) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaEpi _ eY pl_univ (fun q => max q.2 (max (-|q.2| / 2) (-|q.1|))) (by fun_prop) ?_
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_0011 (s : Fin 4 → Bool) (h0 : s 0 = false) (h1 : s 1 = false) (h2 : s 2 = true) (h3 : s 3 = true) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaEpi _ eY pl_pos (fun q => max (-q.2 / 2) (-|q.1|)) (by fun_prop) ?_
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_0100 (s : Fin 4 → Bool) (h0 : s 0 = false) (h1 : s 1 = true) (h2 : s 2 = false) (h3 : s 3 = false) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaEpi _ (eZ.trans eM) pl_sec (fun q => (|q.1| + |q.2|)) (by fun_prop) ?_
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_0101 (s : Fin 4 → Bool) (h0 : s 0 = false) (h1 : s 1 = true) (h2 : s 2 = false) (h3 : s 3 = true) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaEpi _ eZ pl_sec (fun q => (|q.1| + |q.2|)) (by fun_prop) ?_
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_0110 (s : Fin 4 → Bool) (h0 : s 0 = false) (h1 : s 1 = true) (h2 : s 2 = true) (h3 : s 3 = false) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaEpi _ (eZ.trans eM) pl_univ (fun q => max (|q.1| + |q.2|) (-2 * q.2)) (by fun_prop) ?_
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_0111 (s : Fin 4 → Bool) (h0 : s 0 = false) (h1 : s 1 = true) (h2 : s 2 = true) (h3 : s 3 = true) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaEpi _ eZ pl_univ (fun q => max (|q.1| + |q.2|) (-2 * q.2)) (by fun_prop) ?_
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_1000 (s : Fin 4 → Bool) (h0 : s 0 = true) (h1 : s 1 = false) (h2 : s 2 = false) (h3 : s 3 = false) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaBand _ (eZ.trans eM) pl_neg (fun q => 0) (fun q => min (|q.1| + |q.2|) (-2 * q.2)) (by fun_prop) (by fun_prop) ?_ ?_
  · rintro ⟨x, y⟩ hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [lt_min_iff, max_lt_iff]
    rcases abs_cases x with h | h <;> rcases abs_cases y with h' | h' <;>
      (repeat' apply And.intro) <;> linarith
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_1001 (s : Fin 4 → Bool) (h0 : s 0 = true) (h1 : s 1 = false) (h2 : s 2 = false) (h3 : s 3 = true) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaBand _ eZ pl_neg (fun q => max (-(|q.1| + |q.2|) / 2) q.2) (fun q => min (|q.1| + |q.2|) (-2 * q.2)) (by fun_prop) (by fun_prop) ?_ ?_
  · rintro ⟨x, y⟩ hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [lt_min_iff, max_lt_iff]
    rcases abs_cases x with h | h <;> rcases abs_cases y with h' | h' <;>
      (repeat' apply And.intro) <;> linarith
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_1010 (s : Fin 4 → Bool) (h0 : s 0 = true) (h1 : s 1 = false) (h2 : s 2 = true) (h3 : s 3 = false) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaBand _ (eZ.trans eM) pl_big (fun q => max 0 (-q.2)) (fun q => (|q.1| + |q.2|)) (by fun_prop) (by fun_prop) ?_ ?_
  · rintro ⟨x, y⟩ hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [lt_min_iff, max_lt_iff]
    rcases abs_cases x with h | h <;> rcases abs_cases y with h' | h' <;>
      (repeat' apply And.intro) <;> linarith
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_1011 (s : Fin 4 → Bool) (h0 : s 0 = true) (h1 : s 1 = false) (h2 : s 2 = true) (h3 : s 3 = true) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaBand _ eZ pl_big (fun q => -(|q.1| + |q.2|) / 2) (fun q => (|q.1| + |q.2|)) (by fun_prop) (by fun_prop) ?_ ?_
  · rintro ⟨x, y⟩ hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [lt_min_iff, max_lt_iff]
    rcases abs_cases x with h | h <;> rcases abs_cases y with h' | h' <;>
      (repeat' apply And.intro) <;> linarith
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_1100 (s : Fin 4 → Bool) (h0 : s 0 = true) (h1 : s 1 = true) (h2 : s 2 = false) (h3 : s 3 = false) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaBand _ (eZ.trans eM) pl_sec (fun q => (|q.1| + |q.2|) / 2) (fun q => -2 * q.2) (by fun_prop) (by fun_prop) ?_ ?_
  · rintro ⟨x, y⟩ hq
    simp only [Set.mem_setOf_eq] at hq
    simp only [lt_min_iff, max_lt_iff]
    rcases abs_cases x with h | h <;> rcases abs_cases y with h' | h' <;>
      (repeat' apply And.intro) <;> linarith
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_1101 (s : Fin 4 → Bool) (h0 : s 0 = true) (h1 : s 1 = true) (h2 : s 2 = false) (h3 : s 3 = true) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaEpi _ (eY.trans eM) pl_univ (fun q => max (max (|q.2| / 2) |q.1|) (-q.2)) (by fun_prop) ?_
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_1110 (s : Fin 4 → Bool) (h0 : s 0 = true) (h1 : s 1 = true) (h2 : s 2 = true) (h3 : s 3 = false) :
    Nonempty (cone s ≃ₜ E3) := by
  refine viaEpi _ (eZ.trans eM) pl_univ (fun q => max ((|q.1| + |q.2|) / 2) (-q.2)) (by fun_prop) ?_
  intro x
  rw [cone_iff]
  simp [h0, h1, h2, h3, eZ, eY, eM]
  rcases abs_cases (x 0) with h | h <;> rcases abs_cases (x 1) with h' | h' <;>
    rcases abs_cases (x 2) with h'' | h'' <;>
    simp only [h.1, h'.1, h''.1, max_lt_iff, lt_min_iff] <;> constructor <;>
    (try simp only [and_imp]) <;> intros <;> (repeat' apply And.intro) <;> linarith

lemma cone_homeo (s : Fin 4 → Bool) (h1 : ∃ i, s i = true) (h2 : ∃ i, s i = false) :
    Nonempty (cone s ≃ₜ E3) := by
  rcases h0 : s 0 with _ | _ <;> rcases h1' : s 1 with _ | _ <;> rcases h2' : s 2 with _ | _ <;>
    rcases h3 : s 3 with _ | _
  · exfalso
    obtain ⟨i, hi⟩ := h1
    fin_cases i <;> simp_all
  · exact cone_0001 s h0 h1' h2' h3
  · exact cone_0010 s h0 h1' h2' h3
  · exact cone_0011 s h0 h1' h2' h3
  · exact cone_0100 s h0 h1' h2' h3
  · exact cone_0101 s h0 h1' h2' h3
  · exact cone_0110 s h0 h1' h2' h3
  · exact cone_0111 s h0 h1' h2' h3
  · exact cone_1000 s h0 h1' h2' h3
  · exact cone_1001 s h0 h1' h2' h3
  · exact cone_1010 s h0 h1' h2' h3
  · exact cone_1011 s h0 h1' h2' h3
  · exact cone_1100 s h0 h1' h2' h3
  · exact cone_1101 s h0 h1' h2' h3
  · exact cone_1110 s h0 h1' h2' h3
  · exfalso
    obtain ⟨i, hi⟩ := h2
    fin_cases i <;> simp_all

/-! ### Regions -/

lemma gau_sup (F : Finset (Fin 4)) (hF : F.Nonempty) : Gau (fun x => F.sup' hF (fun i => g i x)) := by
  refine ⟨Continuous.finset_sup'_apply hF (fun i _ => (gau i).cont), ?_, ?_⟩
  · intro t x ht
    rw [Finset.apply_sup'_eq_sup'_comp hF (fun y => t * y) (fun a b => mul_max_of_nonneg _ _ ht)]
    exact Finset.sup'_congr hF rfl (fun i _ => (gau i).hom t x ht)
  · intro x hx
    obtain ⟨i, hi⟩ := hF
    exact lt_of_lt_of_le ((gau i).pos x hx) (Finset.le_sup' (fun i => g i x) hi)

lemma gau_inf (F : Finset (Fin 4)) (hF : F.Nonempty) : Gau (fun x => F.inf' hF (fun i => g i x)) := by
  refine ⟨Continuous.finset_inf'_apply hF (fun i _ => (gau i).cont), ?_, ?_⟩
  · intro t x ht
    rw [Finset.apply_inf'_eq_inf'_comp hF (fun y => t * y) (fun a b => mul_min_of_nonneg _ _ ht)]
    exact Finset.inf'_congr hF rfl (fun i _ => (gau i).hom t x ht)
  · intro x hx
    rw [Finset.lt_inf'_iff]
    exact fun i _ => (gau i).pos x hx

/-- The four surfaces. -/
def S (i : Fin 4) : Set (E 3) := {x | g i x = 1}

lemma mem_region {ι : Type} (f : ι → Fin 4) (s : ι → Bool) (x : E3) :
    x ∈ region (fun i => S (f i)) s ↔ ∀ i, (s i = true → g (f i) x < 1) ∧ (s i = false → 1 < g (f i) x) := by
  have h1 : ∀ i, inside (S i) = {x : E3 | g i x < 1} := fun i => inside_eq (gau i)
  have h2 : ∀ i, outside (S i) = {x : E3 | 1 < g i x} := fun i => outside_eq (gau i)
  unfold region
  rw [Set.mem_setOf_eq]
  refine forall_congr' fun i => ?_
  rw [h1, h2]
  cases s i <;> simp

lemma region_homeo (s : Fin 4 → Bool) :
    Nonempty (region S s ≃ₜ {x : E3 | g 0 x < 1}) ∨ Nonempty (region S s ≃ₜ {x : E3 | 1 < g 0 x}) := by
  have hm := mem_region (fun i => i) s
  obtain ⟨e0⟩ := ballHomeo (gau 0)
  by_cases h1 : ∃ i, s i = true
  · left
    have hF : (Finset.univ.filter (fun i => s i = true)).Nonempty := by
      obtain ⟨i, hi⟩ := h1
      exact ⟨i, by simpa using hi⟩
    by_cases h2 : ∃ i, s i = false
    · have hG : (Finset.univ.filter (fun i => s i = false)).Nonempty := by
        obtain ⟨i, hi⟩ := h2
        exact ⟨i, by simpa using hi⟩
      obtain ⟨e1⟩ := shellHomeo (gau_inf _ hG) (gau_sup _ hF)
      obtain ⟨e2⟩ := cone_homeo s h1 h2
      have r1 : region S s = {x : E3 | (Finset.univ.filter (fun i => s i = true)).sup' hF (fun i => g i x) < 1 ∧
          1 < (Finset.univ.filter (fun i => s i = false)).inf' hG (fun i => g i x)} := by
        ext x
        rw [Set.mem_setOf_eq, Finset.sup'_lt_iff, Finset.lt_inf'_iff]
        refine (hm x).trans ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact forall_and
      have r2 : {x : E3 | (Finset.univ.filter (fun i => s i = true)).sup' hF (fun i => g i x) <
          (Finset.univ.filter (fun i => s i = false)).inf' hG (fun i => g i x)} = cone s := by
        ext x
        rw [Set.mem_setOf_eq, Finset.sup'_lt_iff]
        simp only [Finset.lt_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and, cone, Set.mem_setOf_eq, g,
          add_lt_add_iff_left]
        exact ⟨fun H i j hi hj => H i hi j hj, fun H i hi j hj => H i j hi hj⟩
      exact ⟨(Homeomorph.setCongr r1).trans (e1.trans ((Homeomorph.setCongr r2).trans (e2.trans e0.symm)))⟩
    · obtain ⟨e1⟩ := ballHomeo (gau_sup _ hF)
      have r1 : region S s = {x : E3 | (Finset.univ.filter (fun i => s i = true)).sup' hF (fun i => g i x) < 1} := by
        ext x
        rw [Set.mem_setOf_eq, Finset.sup'_lt_iff]
        refine (hm x).trans ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        push Not at h2
        exact ⟨fun H i hi => (H i).1 hi, fun H i => ⟨H i, fun h => absurd h (h2 i)⟩⟩
      exact ⟨(Homeomorph.setCongr r1).trans (e1.trans e0.symm)⟩
  · right
    have hU : (Finset.univ : Finset (Fin 4)).Nonempty := Finset.univ_nonempty
    obtain ⟨e1⟩ := radial (gau_inf _ hU) (gau 0)
    have r1 : region S s = {x : E3 | 1 < (Finset.univ : Finset (Fin 4)).inf' hU (fun i => g i x)} := by
      ext x
      rw [Set.mem_setOf_eq, Finset.lt_inf'_iff]
      refine (hm x).trans ?_
      push Not at h1
      exact ⟨fun H i _ => (H i).2 (by simpa using h1 i), fun H i => ⟨fun h => absurd h (h1 i), fun _ => H i (Finset.mem_univ i)⟩⟩
    exact ⟨(Homeomorph.setCongr r1).trans e1⟩

lemma region_connected (s : Fin 4 → Bool) : IsConnected (region S s) := by
  have key : ∀ {A B : Set E3}, Nonempty (A ≃ₜ B) → IsConnected B → IsConnected A := by
    rintro A B ⟨e⟩ hB
    rw [isConnected_iff_connectedSpace] at hB ⊢
    exact e.symm.surjective.connectedSpace e.symm.continuous
  rcases region_homeo s with h | h
  · exact key h (connected_of_homeo (ballHomeo (gau 0)))
  · exact key h (outer_connected (gau 0))

/-! ### Surfaces and their intersections -/

lemma curve {k : ℕ} {g : E3 → ℝ} (hg : Gau g) (γ : E k → E3) (π : E3 → E k) (cγ : Continuous γ)
    (cπ : Continuous π) (hγ : ∀ (t : ℝ) w, 0 ≤ t → γ (t • w) = t • γ w)
    (hπ : ∀ (t : ℝ) x, 0 ≤ t → π (t • x) = t • π x) (h : ∀ w, π (γ w) = w) (A : Set E3)
    (hA : ∀ x, x ∈ A ↔ g x = 1 ∧ γ (π x) = x) : Nonempty (A ≃ₜ Metric.sphere (0 : E k) 1) := by
  have γ0 : γ 0 = 0 := by simpa using hγ 0 0 le_rfl
  have π0 : π 0 = 0 := by simpa using hπ 0 0 le_rfl
  have n1 : ∀ x ∈ A, 0 < ‖π x‖ := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hA x).mp hx
    rw [norm_pos_iff]
    intro h0
    rw [h0, γ0] at h2
    rw [← h2, hg.zero] at h1
    exact zero_ne_one h1
  have n2 : ∀ w ∈ Metric.sphere (0 : E k) 1, 0 < g (γ w) := by
    intro w hw
    apply hg.pos
    intro h0
    have h3 := h w
    rw [h0, π0] at h3
    rw [← h3] at hw
    simp at hw
  refine ⟨⟨⟨fun x => ⟨(1 / ‖π x‖) • π x, ?_⟩, fun w => ⟨(1 / g (γ w)) • γ w, ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · have := n1 x x.2
    simp [norm_smul, this.ne']
  · have h1 := n2 w w.2
    rw [hA, hg.hom _ _ (by positivity), hπ _ _ (by positivity), h, hγ _ _ (by positivity)]
    exact ⟨by field_simp, rfl⟩
  · intro x
    have h1 := n1 x x.2
    obtain ⟨h2, h3⟩ := (hA x).mp x.2
    apply Subtype.ext
    simp only
    rw [hγ _ _ (by positivity), h3, hg.hom _ _ (by positivity), h2, smul_smul]
    have : 1 / (1 / ‖π x‖ * 1) * (1 / ‖π x‖) = 1 := by field_simp
    rw [this, one_smul]
  · intro w
    have h1 := n2 w w.2
    have h2 : ‖(w : E k)‖ = 1 := by simpa using w.2
    apply Subtype.ext
    simp only
    rw [hπ _ _ (by positivity), h, norm_smul, h2, Real.norm_of_nonneg (by positivity), smul_smul]
    have : 1 / (1 / g (γ w) * 1) * (1 / g (γ w)) = 1 := by field_simp
    rw [this, one_smul]
  · have c := cπ.comp (continuous_subtype_val (p := fun x => x ∈ A))
    exact Continuous.subtype_mk ((continuous_const.div c.norm (fun x => (n1 x x.2).ne')).smul c) _
  · have c := cγ.comp (continuous_subtype_val (p := fun x => x ∈ Metric.sphere (0 : E k) 1))
    exact Continuous.subtype_mk ((continuous_const.div (hg.cont.comp c) (fun x => (n2 x x.2).ne')).smul c) _

lemma surf (i : Fin 4) : IsSurface 3 (S i) :=
  curve (gau i) id id continuous_id continuous_id (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) _
    (fun x => by simp [S])

lemma graphY (i : Fin 4) (f : ℝ → ℝ → ℝ) (hf : Continuous fun q : ℝ × ℝ => f q.1 q.2)
    (hh : ∀ t a b, 0 ≤ t → f (t * a) (t * b) = t * f a b) :
    IsSurface (m := 3) 2 {x | g i x = 1 ∧ x 1 = f (x 0) (x 2)} := by
  refine curve (gau i) (fun w => !₂[w 0, f (w 0) (w 1), w 1]) (fun x => !₂[x 0, x 2]) ?_ (by fun_prop) ?_ ?_ ?_ _ ?_
  · have : Continuous fun w : E 2 => f (w 0) (w 1) :=
      hf.comp (f := fun w : E 2 => (w 0, w 1)) (by fun_prop)
    fun_prop
  · intro t w ht
    ext j; fin_cases j <;> simp [hh _ _ _ ht]
  · intro t w ht
    ext j; fin_cases j <;> simp
  · intro w
    ext j; fin_cases j <;> simp
  · intro x
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      ext j; fin_cases j <;> simp [h]
    · intro h
      have := congrArg (fun y : E3 => y 1) h
      simpa using this.symm

lemma graphZ (i : Fin 4) (f : ℝ → ℝ → ℝ) (hf : Continuous fun q : ℝ × ℝ => f q.1 q.2)
    (hh : ∀ t a b, 0 ≤ t → f (t * a) (t * b) = t * f a b) :
    IsSurface (m := 3) 2 {x | g i x = 1 ∧ x 2 = f (x 0) (x 1)} := by
  refine curve (gau i) (fun w => !₂[w 0, w 1, f (w 0) (w 1)]) (fun x => !₂[x 0, x 1]) ?_ (by fun_prop) ?_ ?_ ?_ _ ?_
  · have : Continuous fun w : E 2 => f (w 0) (w 1) :=
      hf.comp (f := fun w : E 2 => (w 0, w 1)) (by fun_prop)
    fun_prop
  · intro t w ht
    ext j; fin_cases j <;> simp [hh _ _ _ ht]
  · intro t w ht
    ext j; fin_cases j <;> simp
  · intro w
    ext j; fin_cases j <;> simp
  · intro x
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      ext j; fin_cases j <;> simp [h]
    · intro h
      have := congrArg (fun y : E3 => y 2) h
      simpa using this.symm

lemma line (i : Fin 4) (c d : ℝ) :
    IsSurface (m := 3) 1 {x | g i x = 1 ∧ x 1 = c * |x 0| ∧ x 2 = d * |x 0|} := by
  refine curve (gau i) (fun w => !₂[w 0, c * |w 0|, d * |w 0|]) (fun x => !₂[x 0]) (by fun_prop) (by fun_prop)
    ?_ ?_ ?_ _ ?_
  · intro t w ht
    ext j; fin_cases j <;> simp [abs_mul, abs_of_nonneg ht] <;> ring
  · intro t w ht
    ext j; fin_cases j; simp
  · intro w
    ext j; fin_cases j; simp
  · intro x
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨h, h'⟩
      ext j; fin_cases j <;> simp [h, h']
    · intro h
      have h1 := congrArg (fun y : E3 => y 1) h
      have h2 := congrArg (fun y : E3 => y 2) h
      exact ⟨by simpa using h1.symm, by simpa using h2.symm⟩

lemma fu_one {k : ℕ} {A : Set E3} (h : IsSurface k A) : IsFiniteUnionOfSurfaces k A :=
  ⟨{A}, by simpa using h, by simp⟩

lemma fu_two {k : ℕ} {A B : Set E3} (h : IsSurface k A) (h' : IsSurface k B) :
    IsFiniteUnionOfSurfaces k (A ∪ B) := by
  classical
  exact ⟨{A, B}, by simp [h, h'], by simp⟩

lemma fu_zero {k : ℕ} : IsFiniteUnionOfSurfaces (m := 3) k ∅ := ⟨∅, by simp, by simp⟩

lemma g0 (x : E3) : g 0 x = 3 * (|x 0| + |x 1| + |x 2|) + |x 2| := rfl
lemma g1 (x : E3) : g 1 x = 3 * (|x 0| + |x 1| + |x 2|) + (|x 0| + |x 1|) := rfl
lemma g2 (x : E3) : g 2 x = 3 * (|x 0| + |x 1| + |x 2|) + -2 * x 1 := rfl
lemma g3 (x : E3) : g 3 x = 3 * (|x 0| + |x 1| + |x 2|) + -2 * x 2 := rfl

lemma i01 : IsFiniteUnionOfSurfaces 2 (S 0 ∩ S 1) := by
  have := fu_two (graphZ 0 (fun a b => |a| + |b|) (by fun_prop) (fun t a b ht => by
    simp [abs_mul, abs_of_nonneg ht]; ring)) (graphZ 0 (fun a b => -(|a| + |b|)) (by fun_prop) (fun t a b ht => by
    simp [abs_mul, abs_of_nonneg ht]; ring))
  convert this using 1
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, g0, g1]
  have h0 := abs_nonneg (x 0)
  have h1 := abs_nonneg (x 1)
  constructor
  · rintro ⟨h, h'⟩
    rcases abs_cases (x 2) with h2 | h2
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨h, by linarith⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · rw [abs_of_nonneg (show 0 ≤ x 2 by linarith)] at h ⊢
      exact ⟨h, by linarith⟩
    · rw [abs_of_nonpos (show x 2 ≤ 0 by linarith)] at h ⊢
      exact ⟨h, by linarith⟩

lemma i02 : IsFiniteUnionOfSurfaces 2 (S 0 ∩ S 2) := by
  have := fu_one (graphY 0 (fun _ b => -|b| / 2) (by fun_prop) (fun t a b ht => by
    simp only [abs_mul, abs_of_nonneg ht]; ring))
  convert this using 1
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, g0, g2]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩

lemma i03 : IsFiniteUnionOfSurfaces 2 (S 0 ∩ S 3) := by
  have := fu_one (graphZ 0 (fun _ _ => 0) (by fun_prop) (fun t a b ht => by simp))
  convert this using 1
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, g0, g3]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rcases abs_cases (x 2) with h2 | h2 <;> linarith
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rw [h', abs_zero] at h ⊢
    linarith

lemma i12 : IsFiniteUnionOfSurfaces 2 (S 1 ∩ S 2) := by
  have := fu_one (graphY 1 (fun a _ => -|a|) (by fun_prop) (fun t a b ht => by
    simp only [abs_mul, abs_of_nonneg ht]; ring))
  convert this using 1
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, g1, g2]
  have h0 := abs_nonneg (x 0)
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rcases abs_cases (x 1) with h2 | h2 <;> linarith
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rcases abs_cases (x 1) with h2 | h2 <;> linarith

lemma i13 : IsFiniteUnionOfSurfaces 2 (S 1 ∩ S 3) := by
  have := fu_one (graphZ 1 (fun a b => -(|a| + |b|) / 2) (by fun_prop) (fun t a b ht => by
    simp only [abs_mul, abs_of_nonneg ht]; ring))
  convert this using 1
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, g1, g3]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩

lemma i23 : IsFiniteUnionOfSurfaces 2 (S 2 ∩ S 3) := by
  have := fu_one (graphY 2 (fun _ b => b) (by fun_prop) (fun t a b ht => rfl))
  convert this using 1
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, g2, g3]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩

lemma i012 : IsFiniteUnionOfSurfaces 1 (S 0 ∩ (S 1 ∩ S 2)) := by
  have := fu_two (line 0 (-1) 2) (line 0 (-1) (-2))
  convert this using 1
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, g0, g1, g2]
  have h0 := abs_nonneg (x 0)
  constructor
  · rintro ⟨h, h', h''⟩
    rcases abs_cases (x 1) with h1 | h1 <;> rcases abs_cases (x 2) with h2 | h2
    · exact Or.inl ⟨h, by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩
    · exact Or.inl ⟨h, by linarith, by linarith⟩
    · exact Or.inr ⟨h, by linarith, by linarith⟩
  · rintro (⟨h, h', h''⟩ | ⟨h, h', h''⟩)
    · rw [abs_of_nonneg (show 0 ≤ x 2 by linarith), abs_of_nonpos (show x 1 ≤ 0 by linarith)] at h ⊢
      exact ⟨h, by linarith, by linarith⟩
    · rw [abs_of_nonpos (show x 2 ≤ 0 by linarith), abs_of_nonpos (show x 1 ≤ 0 by linarith)] at h ⊢
      exact ⟨h, by linarith, by linarith⟩

lemma e013 : S 0 ∩ (S 1 ∩ S 3) = ∅ := by
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, g0, g1, g3, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, h', h''⟩
  have h0 := abs_nonneg (x 0)
  have h1 := abs_nonneg (x 1)
  rcases abs_cases (x 2) with h2 | h2 <;> linarith

lemma i023 : IsFiniteUnionOfSurfaces 1 (S 0 ∩ (S 2 ∩ S 3)) := by
  have := fu_one (line 0 0 0)
  convert this using 1
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, g0, g2, g3]
  constructor
  · rintro ⟨h, h', h''⟩
    rcases abs_cases (x 2) with h2 | h2 <;> exact ⟨h, by linarith, by linarith⟩
  · rintro ⟨h, h', h''⟩
    rw [zero_mul] at h' h''
    rw [h', h'', abs_zero] at h ⊢
    exact ⟨h, by linarith, by linarith⟩

lemma i123 : IsFiniteUnionOfSurfaces 1 (S 1 ∩ (S 2 ∩ S 3)) := by
  have := fu_one (line 1 (-1) (-1))
  convert this using 1
  ext x
  simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, g1, g2, g3]
  have h0 := abs_nonneg (x 0)
  constructor
  · rintro ⟨h, h', h''⟩
    rcases abs_cases (x 1) with h2 | h2 <;> exact ⟨h, by linarith, by linarith⟩
  · rintro ⟨h, h', h''⟩
    rcases abs_cases (x 1) with h2 | h2 <;> exact ⟨h, by linarith, by linarith⟩

lemma isVenn : IsVennDiagram S := by
  refine ⟨surf, fun s => ⟨region_connected s, S 0, surf 0, ?_⟩, ?_⟩
  · rw [show inside (S 0) = _ from inside_eq (gau 0), show outside (S 0) = _ from outside_eq (gau 0)]
    exact region_homeo s
  · intro i j hij
    show IsFiniteUnionOfSurfaces 2 (S i ∩ S j)
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact i01
      | exact i02
      | exact i03
      | exact i12
      | exact i13
      | exact i23
      | (rw [Set.inter_comm]; exact i01)
      | (rw [Set.inter_comm]; exact i02)
      | (rw [Set.inter_comm]; exact i03)
      | (rw [Set.inter_comm]; exact i12)
      | (rw [Set.inter_comm]; exact i13)
      | (rw [Set.inter_comm]; exact i23)

lemma finsets : ∀ W : Finset (Fin 4), W = ∅ ∨ W = {0} ∨ W = {1} ∨ W = {2} ∨ W = {3} ∨ W = {0, 1} ∨ W = {0, 2} ∨
    W = {0, 3} ∨ W = {1, 2} ∨ W = {1, 3} ∨ W = {2, 3} ∨ W = {0, 1, 2} ∨ W = {0, 1, 3} ∨ W = {0, 2, 3} ∨
    W = {1, 2, 3} ∨ W = {0, 1, 2, 3} := by decide

lemma isSimple : IsSimpleVennDiagram S := by
  refine ⟨isVenn, fun W hW => ?_⟩
  rcases finsets W with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hW.ne_empty
  · rw [show (⋂ i ∈ ({0} : Finset (Fin 4)), S i) = S 0 by simp]; exact fu_one (surf 0)
  · rw [show (⋂ i ∈ ({1} : Finset (Fin 4)), S i) = S 1 by simp]; exact fu_one (surf 1)
  · rw [show (⋂ i ∈ ({2} : Finset (Fin 4)), S i) = S 2 by simp]; exact fu_one (surf 2)
  · rw [show (⋂ i ∈ ({3} : Finset (Fin 4)), S i) = S 3 by simp]; exact fu_one (surf 3)
  · rw [show (⋂ i ∈ ({0, 1} : Finset (Fin 4)), S i) = S 0 ∩ S 1 by simp]; exact i01
  · rw [show (⋂ i ∈ ({0, 2} : Finset (Fin 4)), S i) = S 0 ∩ S 2 by simp]; exact i02
  · rw [show (⋂ i ∈ ({0, 3} : Finset (Fin 4)), S i) = S 0 ∩ S 3 by simp]; exact i03
  · rw [show (⋂ i ∈ ({1, 2} : Finset (Fin 4)), S i) = S 1 ∩ S 2 by simp]; exact i12
  · rw [show (⋂ i ∈ ({1, 3} : Finset (Fin 4)), S i) = S 1 ∩ S 3 by simp]; exact i13
  · rw [show (⋂ i ∈ ({2, 3} : Finset (Fin 4)), S i) = S 2 ∩ S 3 by simp]; exact i23
  · rw [show (⋂ i ∈ ({0, 1, 2} : Finset (Fin 4)), S i) = S 0 ∩ (S 1 ∩ S 2) by simp]; exact i012
  · rw [show (⋂ i ∈ ({0, 1, 3} : Finset (Fin 4)), S i) = S 0 ∩ (S 1 ∩ S 3) by simp, e013]; exact fu_zero
  · rw [show (⋂ i ∈ ({0, 2, 3} : Finset (Fin 4)), S i) = S 0 ∩ (S 2 ∩ S 3) by simp]; exact i023
  · rw [show (⋂ i ∈ ({1, 2, 3} : Finset (Fin 4)), S i) = S 1 ∩ (S 2 ∩ S 3) by simp]; exact i123
  · have : (⋂ i ∈ ({0, 1, 2, 3} : Finset (Fin 4)), S i) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h : ∀ i, x ∈ S i := by
        intro i
        refine Set.mem_iInter₂.mp hx i ?_
        fin_cases i <;> simp
      have : x ∈ S 0 ∩ (S 1 ∩ S 3) := ⟨h 0, h 1, h 3⟩
      rw [e013] at this
      exact this
    rw [this]; exact fu_zero

lemma notReducible : ¬ IsFullyReducible S := by
  intro H
  have h := ((H {0, 1} ⟨0, by simp⟩).2.1 (fun i => decide ((i : Fin 4) = 1))).1
  have hm : ∀ x : E3, x ∈ region (fun i : ({0, 1} : Finset (Fin 4)) => S i)
      (fun i => decide ((i : Fin 4) = 1)) ↔ 1 < g 0 x ∧ g 1 x < 1 := by
    intro x
    rw [mem_region]
    constructor
    · intro h
      exact ⟨(h ⟨0, by simp⟩).2 (by simp), (h ⟨1, by simp⟩).1 (by simp)⟩
    · rintro ⟨h1, h2⟩ ⟨i, hi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simpa using h1
      · simpa using h2
  have a1 : !₂[(0 : ℝ), 0, -3/10] ∈ region (fun i : ({0, 1} : Finset (Fin 4)) => S i)
      (fun i => decide ((i : Fin 4) = 1)) := by
    rw [hm, g0, g1]; simp [abs_div, abs_neg]; norm_num
  have a2 : !₂[(0 : ℝ), 0, 3/10] ∈ region (fun i : ({0, 1} : Finset (Fin 4)) => S i)
      (fun i => decide ((i : Fin 4) = 1)) := by
    rw [hm, g0, g1]; simp [abs_div]; norm_num
  have hc : Continuous fun x : E3 => x 2 := by fun_prop
  obtain ⟨z, hz, hz0⟩ := h.isPreconnected.intermediate_value a1 a2 hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ by constructor <;> simp <;> norm_num)
  have hz0 : z 2 = 0 := hz0
  obtain ⟨h1, h2⟩ := (hm z).mp hz
  rw [g0, hz0, abs_zero] at h1
  rw [g1, hz0, abs_zero] at h2
  have := abs_nonneg (z 0)
  have := abs_nonneg (z 1)
  linarith

end Farr

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_03323_c2.main := by
  intro H
  exact Farr.notReducible (H 3 4 (by norm_num) (by norm_num) (by norm_num) Farr.S Farr.isSimple)

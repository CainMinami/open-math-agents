import OMAReductions.R_mo_481060_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-481060.R2.H1.R1.H1:
-- Proves normalization HasSum (localProb (rad r)) 1 inside main from H1 and H2
-- using the exact single-chord (p, theta) pushforward density, a uniform 6-sector
-- exponential tail bound (prob_not_contained_in_ball_le), and Markov's inequality
-- on chords hitting a ball (chordLaw_hits_ball_le).
-- Also proves and exports chordLaw_hits_two_balls_le and configLaw_rot_eq for reuse.
-- H1 (joint measurability of the k-gon indicator) is proved in companion step proof R1.H1.
-- Only H2 (pointwise local limit and pairwise asymptotic independence) remains open,
-- eliminating measurability and normalization from the target.

noncomputable section
open scoped Classical BigOperators ENNReal Topology
open OMA.S_mo_481060 MeasureTheory Set Filter

namespace OMA.R_mo_481060_R2_H1_R1_H1_R1

/-- Joint measurability of the point-in-k-gon event. -/
def H1 : Prop :=
  ∀ n j : ℕ, MeasurableSet {p : (Fin n → Angle × Angle) × ℂ |
    ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F}

/-- Pointwise local limit and pairwise asymptotic independence. -/
def H2 : Prop :=
  let lp (f : ℝ → ℝ) (j : ℕ) : ℝ :=
    ((j.factorial : ℝ≥0∞)⁻¹ * ∫⁻ x : Fin j → ℝ × ℝ in univ.pi (fun _ => Ioi (0 : ℝ) ×ˢ Ioo 0 (2 * Real.pi)),
      let C : Set ℂ := ⋂ m, {z : ℂ | z.re * Real.cos (x m).2 + z.im * Real.sin (x m).2 ≤ (x m).1}
      if Bornology.IsBounded C ∧ ∀ m, ∃ s : ℚ, ∀ k ≠ m,
          ((x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2) * Real.cos (x k).2 +
          ((x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2) * Real.sin (x k).2 < (x k).1 then
        (∏ m, ENNReal.ofReal (f (x m).2)) * ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f θ * sSup ((fun z : ℂ => z.re * Real.cos θ + z.im * Real.sin θ) '' C))) else 0).toReal
  let r (a ψ : ℝ) : ℝ := 1 / (Real.pi ^ 2 * Real.sqrt (1 - a ^ 2 * Real.cos ψ ^ 2))
  (∀ j x, x ∈ Metric.ball (0 : ℂ) 1 →
    Tendsto (fun n => (configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}).toReal) atTop (𝓝 (lp (r ‖x‖) j))) ∧
  (∀ j ∈ ({3, 4, 5} : Finset ℕ), ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ℂ) 1, x ≠ y →
    Tendsto (fun n => (configLaw n {c | (∃ F : Face c, x ∈ F.val ∧ IsKGon c j F) ∧
      (∃ G : Face c, y ∈ G.val ∧ IsKGon c j G)}).toReal) atTop (𝓝 (lp (r ‖x‖) j * lp (r ‖y‖) j)))

section Helpers

private def det2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma norm_pt (a : Angle) : ‖pt a‖ = 1 := by
  unfold pt
  exact Circle.norm_coe _

private lemma norm_sq_pt (a : Angle) : (pt a).re ^ 2 + (pt a).im ^ 2 = 1 := by
  have h := norm_pt a
  have h2 : ‖pt a‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  linarith

private lemma det2_self (u : ℂ) : det2 u u = 0 := by
  unfold det2; ring

private lemma det2_smul_right (u v : ℂ) (t : ℝ) : det2 u (t • v) = t * det2 u v := by
  unfold det2
  simp [Complex.real_smul]
  ring

private lemma det2_add_right (u v w : ℂ) : det2 u (v + w) = det2 u v + det2 u w := by
  unfold det2; simp; ring

private lemma det2_eq_zero_iff {u v : ℂ} (hu : u ≠ 0) :
    det2 u v = 0 ↔ ∃ t : ℝ, v = t • u := by
  constructor
  · intro h
    have hns : u.re ^ 2 + u.im ^ 2 ≠ 0 := by
      intro h0
      apply hu
      apply Complex.ext
      · simp only [Complex.zero_re]; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
      · simp only [Complex.zero_im]; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
    refine ⟨(u.re * v.re + u.im * v.im) / (u.re ^ 2 + u.im ^ 2), ?_⟩
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      unfold det2 at h
      field_simp [hns]
      linear_combination -u.im * h
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      unfold det2 at h
      field_simp [hns]
      linear_combination u.re * h
  · rintro ⟨t, rfl⟩
    rw [det2_smul_right, det2_self, mul_zero]

private lemma norm_sq_affine_on_circle {a b : ℂ} (ha : a.re ^ 2 + a.im ^ 2 = 1)
    (hb : b.re ^ 2 + b.im ^ 2 = 1) (t : ℝ) :
    ‖(1 - t) • a + t • b‖ ^ 2 = 1 - t * (1 - t) * ‖b - a‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  linear_combination (1 - t) * ha + t * hb

private lemma mem_chord_iff_det2 {a b : Angle} (hab : pt a ≠ pt b) {w : ℂ} (hw : w ∈ disk) :
    w ∈ chord a b ↔ det2 (pt b - pt a) (w - pt a) = 0 := by
  have hba : pt b - pt a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hba_pos : 0 < ‖pt b - pt a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hba)
  constructor
  · intro hmem
    rw [chord, segment_eq_image] at hmem
    rcases hmem with ⟨t, _, rfl⟩
    have hsub : ((1 - t) • pt a + t • pt b) - pt a = t • (pt b - pt a) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hsub, det2_smul_right, det2_self, mul_zero]
  · intro hdet
    obtain ⟨t, ht⟩ := (det2_eq_zero_iff hba).mp hdet
    have hw_eq : w = (1 - t) • pt a + t • pt b := by
      have := eq_add_of_sub_eq ht
      rw [smul_sub] at this
      rw [sub_smul, one_smul]
      abel_nf at this ⊢
      exact this
    have hw_norm : ‖w‖ ≤ 1 := by simpa [disk, Metric.mem_closedBall, dist_zero_right] using hw
    have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rw [hw_eq, norm_sq_affine_on_circle (norm_sq_pt a) (norm_sq_pt b)] at hsq
    have ht01 : 0 ≤ t * (1 - t) := by nlinarith
    have ht0 : 0 ≤ t := by nlinarith
    have ht1 : t ≤ 1 := by nlinarith
    rw [chord, segment_eq_image]
    exact ⟨t, ⟨ht0, ht1⟩, hw_eq.symm⟩

private lemma chord_eq_singleton_of_eq {a b : Angle} (hab : pt a = pt b) :
    chord a b = {pt a} := by
  rw [chord, hab, segment_same]

private def chordDet {n : ℕ} (c : Fin n → Angle × Angle) (i : Fin n) (w : ℂ) : ℝ :=
  det2 (pt (c i).2 - pt (c i).1) (w - pt (c i).1)

private lemma chordDet_continuous {n : ℕ} (c : Fin n → Angle × Angle) (i : Fin n) :
    Continuous (chordDet c i) := by
  unfold chordDet det2
  fun_prop

private lemma chordDet_joint_continuous {n : ℕ} (i : Fin n) :
    Continuous (fun p : (Fin n → Angle × Angle) × ℂ => chordDet p.1 i p.2) := by
  unfold chordDet det2 pt
  have h1 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ =>
      (AddCircle.toCircle (p.1 i).1 : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_fst.comp ((continuous_apply i).comp continuous_fst)))
  have h2 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ =>
      (AddCircle.toCircle (p.1 i).2 : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      (continuous_snd.comp ((continuous_apply i).comp continuous_fst)))
  have h3 : Continuous (fun p : (Fin n → Angle × Angle) × ℂ => p.2) := continuous_snd
  fun_prop

private lemma chordDet_affine {n : ℕ} (c : Fin n → Angle × Angle) (i : Fin n)
    (a b : ℝ) (hab : a + b = 1) (u v : ℂ) :
    chordDet c i (a • u + b • v) = a * chordDet c i u + b * chordDet c i v := by
  unfold chordDet det2
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have h1 : a * u.re + b * v.re - (pt (c i).1).re =
      a * (u.re - (pt (c i).1).re) + b * (v.re - (pt (c i).1).re) := by
    linear_combination (pt (c i).1).re * hab
  have h2 : a * u.im + b * v.im - (pt (c i).1).im =
      a * (u.im - (pt (c i).1).im) + b * (v.im - (pt (c i).1).im) := by
    linear_combination (pt (c i).1).im * hab
  rw [h1, h2]
  ring

private def polyOpen {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) : Set ℂ :=
  {w : ℂ | ∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → 0 < chordDet c i z * chordDet c i w}

private def polyClosed {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) : Set ℂ :=
  {w : ℂ | ∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → 0 ≤ chordDet c i z * chordDet c i w}

private lemma isOpen_polyOpen {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    IsOpen (polyOpen c z) := by
  have heq : polyOpen c z = ⋂ i : Fin n,
      {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 < chordDet c i z * chordDet c i w} := by
    ext w; simp [polyOpen]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  by_cases h : pt (c i).1 ≠ pt (c i).2
  · have heq2 : {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 < chordDet c i z * chordDet c i w} =
        {w : ℂ | 0 < chordDet c i z * chordDet c i w} := by ext w; simp [h]
    rw [heq2]
    exact isOpen_lt continuous_const (continuous_const.mul (chordDet_continuous c i))
  · have heq2 : {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 < chordDet c i z * chordDet c i w} = Set.univ := by
      ext w; simp [h]
    rw [heq2]
    exact isOpen_univ

private lemma isClosed_polyClosed {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    IsClosed (polyClosed c z) := by
  have heq : polyClosed c z = ⋂ i : Fin n,
      {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 ≤ chordDet c i z * chordDet c i w} := by
    ext w; simp [polyClosed]
  rw [heq]
  refine isClosed_iInter fun i => ?_
  by_cases h : pt (c i).1 ≠ pt (c i).2
  · have heq2 : {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 ≤ chordDet c i z * chordDet c i w} =
        {w : ℂ | 0 ≤ chordDet c i z * chordDet c i w} := by ext w; simp [h]
    rw [heq2]
    exact isClosed_le continuous_const (continuous_const.mul (chordDet_continuous c i))
  · have heq2 : {w : ℂ | pt (c i).1 ≠ pt (c i).2 → 0 ≤ chordDet c i z * chordDet c i w} = Set.univ := by
      ext w; simp [h]
    rw [heq2]
    exact isClosed_univ

private lemma convex_polyOpen {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    Convex ℝ (polyOpen c z) := by
  intro u hu v hv a b ha hb hab i hne
  rw [chordDet_affine c i a b hab u v, mul_add, ← mul_assoc, ← mul_assoc]
  have hu' := hu i hne
  have hv' := hv i hne
  have h1 : 0 ≤ a * (chordDet c i z * chordDet c i u) := mul_nonneg ha hu'.le
  have h2 : 0 ≤ b * (chordDet c i z * chordDet c i v) := mul_nonneg hb hv'.le
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have : 0 < a * (chordDet c i z * chordDet c i u) := mul_pos ha' hu'
    linarith

private lemma convex_polyClosed {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    Convex ℝ (polyClosed c z) := by
  intro u hu v hv a b ha hb hab i hne
  rw [chordDet_affine c i a b hab u v]
  have hr : chordDet c i z * (a * chordDet c i u + b * chordDet c i v) =
      a * (chordDet c i z * chordDet c i u) + b * (chordDet c i z * chordDet c i v) := by ring
  rw [hr]
  exact add_nonneg (mul_nonneg ha (hu i hne)) (mul_nonneg hb (hv i hne))

private lemma closure_polyOpen_eq {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    (hz : z ∈ polyOpen c z) :
    closure (polyOpen c z) = polyClosed c z := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun w hw i hne => (hw i hne).le) (isClosed_polyClosed c z)
  · intro w hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * (‖z - w‖ + 1)))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - t) • w + t • z, ?_, ?_⟩
    · intro i hne
      rw [chordDet_affine c i (1 - t) t (by ring) w z, mul_add, ← mul_assoc, ← mul_assoc]
      have h1 : 0 ≤ (1 - t) * (chordDet c i z * chordDet c i w) :=
        mul_nonneg (by linarith) (hw i hne)
      have h2 : 0 < t * (chordDet c i z * chordDet c i z) := mul_pos ht0 (hz i hne)
      linarith
    · rw [Complex.dist_eq]
      have hsub : w - ((1 - t) • w + t • z) = -(t • (z - w)) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
      have ht_le : t ≤ ε / (2 * (‖z - w‖ + 1)) := min_le_right _ _
      have hpos : 0 < ‖z - w‖ + 1 := by positivity
      calc
        t * ‖z - w‖ ≤ (ε / (2 * (‖z - w‖ + 1))) * ‖z - w‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < (ε / (2 * (‖z - w‖ + 1))) * (2 * (‖z - w‖ + 1)) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          linarith [norm_nonneg (z - w)]
        _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma mem_polyOpen_self_iff {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    z ∈ polyOpen c z ↔ ∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → chordDet c i z ≠ 0 := by
  constructor
  · intro h i hne h0
    have := h i hne
    rw [h0, mul_zero] at this
    exact lt_irrefl 0 this
  · intro h i hne
    exact mul_self_pos.mpr (h i hne)

private lemma ball_inter_polyOpen_subset_region {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    Metric.ball (0 : ℂ) 1 ∩ polyOpen c z ⊆ region c := by
  rintro w ⟨hw_ball, hw_poly⟩
  refine ⟨Metric.ball_subset_closedBall hw_ball, ?_⟩
  simp only [chordUnion, mem_iUnion, not_exists]
  intro i hmem
  by_cases hne : pt (c i).1 = pt (c i).2
  · rw [chord_eq_singleton_of_eq hne, mem_singleton_iff] at hmem
    have h1 : ‖w‖ = 1 := by rw [hmem]; exact norm_pt _
    have h2 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    linarith
  · have hdet : chordDet c i w = 0 :=
      (mem_chord_iff_det2 hne (Metric.ball_subset_closedBall hw_ball)).mp hmem
    have hpos := hw_poly i hne
    rw [hdet, mul_zero] at hpos
    exact lt_irrefl 0 hpos

private lemma connectedComponentIn_subset_polyOpen {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    (hz_reg : z ∈ region c) (hz_self : z ∈ polyOpen c z) :
    connectedComponentIn (region c) z ⊆ polyOpen c z := by
  intro w hw i hne
  have hcont : ContinuousOn (fun y : ℂ => chordDet c i z * chordDet c i y)
      (connectedComponentIn (region c) z) :=
    (continuous_const.mul (chordDet_continuous c i)).continuousOn
  have hconn : IsPreconnected ((fun y : ℂ => chordDet c i z * chordDet c i y) ''
      connectedComponentIn (region c) z) :=
    isPreconnected_connectedComponentIn.image _ hcont
  have hz_mem : chordDet c i z * chordDet c i z ∈
      (fun y : ℂ => chordDet c i z * chordDet c i y) '' connectedComponentIn (region c) z :=
    ⟨z, mem_connectedComponentIn hz_reg, rfl⟩
  have hw_mem : chordDet c i z * chordDet c i w ∈
      (fun y : ℂ => chordDet c i z * chordDet c i y) '' connectedComponentIn (region c) z :=
    ⟨w, hw, rfl⟩
  have hne0 : (0 : ℝ) ∉ (fun y : ℂ => chordDet c i z * chordDet c i y) ''
      connectedComponentIn (region c) z := by
    rintro ⟨y, hy, hy0⟩
    have hy_reg : y ∈ region c := connectedComponentIn_subset _ _ hy
    have hz_ne : chordDet c i z ≠ 0 := (mem_polyOpen_self_iff c z).mp hz_self i hne
    have hy_det : chordDet c i y = 0 := (mul_eq_zero.mp hy0).resolve_left hz_ne
    have hy_chord : y ∈ chordOf c i := (mem_chord_iff_det2 hne hy_reg.1).mpr hy_det
    exact hy_reg.2 (mem_iUnion.mpr ⟨i, hy_chord⟩)
  by_contra hle
  push Not at hle
  have h0_in : (0 : ℝ) ∈ Set.Icc (chordDet c i z * chordDet c i w)
      (chordDet c i z * chordDet c i z) := ⟨hle, (hz_self i hne).le⟩
  exact hne0 (hconn.Icc_subset hw_mem hz_mem h0_in)

private lemma exists_inner_face_iff {n : ℕ} (c : Fin n → Angle × Angle) (z : ℂ) :
    (∃ F : Face c, z ∈ F.val ∧ IsInner F) ↔
      z ∈ Metric.ball (0 : ℂ) 1 ∧
      (∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → chordDet c i z ≠ 0) ∧
      polyClosed c z ⊆ Metric.ball (0 : ℂ) 1 := by
  constructor
  · rintro ⟨F, hzF, hInner⟩
    obtain ⟨x, hx, heq⟩ := F.property
    have hF_eq : F.val = connectedComponentIn (region c) z := by
      rw [heq] at hzF ⊢
      exact connectedComponentIn_eq hzF
    have hz_reg : z ∈ region c := by
      rw [hF_eq] at hzF
      exact connectedComponentIn_subset _ _ hzF
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      have h1 : ‖z‖ ≤ 1 := by simpa [disk, Metric.mem_closedBall, dist_zero_right] using hz_reg.1
      have h2 : z ∉ Metric.sphere (0 : ℂ) 1 := Set.disjoint_left.mp hInner (subset_closure hzF)
      have h3 : ‖z‖ ≠ 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h2
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_ne h1 h3
    have hz_det : ∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → chordDet c i z ≠ 0 := by
      intro i hne h0
      have : z ∈ chordOf c i := (mem_chord_iff_det2 hne hz_reg.1).mpr h0
      exact hz_reg.2 (mem_iUnion.mpr ⟨i, this⟩)
    have hz_self : z ∈ polyOpen c z := (mem_polyOpen_self_iff c z).mpr hz_det
    have hsub_F : Metric.ball (0 : ℂ) 1 ∩ polyOpen c z ⊆ F.val := by
      rw [hF_eq]
      have hconv : Convex ℝ (Metric.ball (0 : ℂ) 1 ∩ polyOpen c z) :=
        (convex_ball (0 : ℂ) 1).inter (convex_polyOpen c z)
      exact hconv.isPreconnected.subset_connectedComponentIn ⟨hz_ball, hz_self⟩
        (ball_inter_polyOpen_subset_region c z)
    refine ⟨hz_ball, hz_det, ?_⟩
    intro w hw
    by_contra hnot
    have hw_ge : 1 ≤ ‖w‖ := by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using hnot
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    let f : ℝ → ℝ := fun t => ‖(1 - t) • z + t • w‖
    have hf_cont : Continuous f := by
      unfold f; fun_prop
    have hS_nonempty : ({t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t}).Nonempty :=
      ⟨1, ⟨by norm_num, le_rfl⟩, by simp [f, hw_ge]⟩
    have hS_bdd : BddBelow {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t} :=
      ⟨0, fun t ht => ht.1.1⟩
    let t0 : ℝ := sInf {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t}
    have ht0_mem : t0 ∈ {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t} := by
      have hclosed : IsClosed {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f t} :=
        isClosed_Icc.inter (isClosed_le continuous_const hf_cont)
      exact hclosed.csInf_mem hS_nonempty hS_bdd
    have ht0_pos : 0 < t0 := by
      rcases ht0_mem.1.1.eq_or_lt with h0 | hpos
      · exfalso
        have : 1 ≤ f 0 := h0 ▸ ht0_mem.2
        simp [f] at this
        linarith
      · exact hpos
    have hlt_before : ∀ t ∈ Set.Ico (0 : ℝ) t0, f t < 1 := by
      intro t ht
      by_contra hge
      push Not at hge
      have hmem : t ∈ {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ f s} :=
        ⟨⟨ht.1, ht.2.le.trans ht0_mem.1.2⟩, hge⟩
      have := csInf_le hS_bdd hmem
      linarith [ht.2]
    have ht0_eq : f t0 = 1 := by
      apply le_antisymm _ ht0_mem.2
      have htend : Tendsto (fun k : ℕ => f (t0 * (1 - 1 / ((k : ℝ) + 2)))) atTop (𝓝 (f t0)) := by
        refine (hf_cont.tendsto t0).comp ?_
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h0.congr fun k => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
        simpa using (tendsto_const_nhds (x := t0)).mul h2
      refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hk1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have ht_in : t0 * (1 - 1 / ((k : ℝ) + 2)) ∈ Set.Ico (0 : ℝ) t0 :=
        ⟨by nlinarith, by nlinarith⟩
      exact (hlt_before _ ht_in).le
    let v : ℂ := (1 - t0) • z + t0 • w
    have hv_sphere : v ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right, v, f] using ht0_eq
    have hv_clos : v ∈ closure F.val := by
      have hseq : ∀ k : ℕ, ((1 - t0 * (1 - 1 / ((k : ℝ) + 2))) • z +
          (t0 * (1 - 1 / ((k : ℝ) + 2))) • w) ∈ F.val := by
        intro k
        set tk := t0 * (1 - 1 / ((k : ℝ) + 2))
        have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
        have hk1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        have htk_in : tk ∈ Set.Ico (0 : ℝ) t0 := ⟨by nlinarith, by nlinarith⟩
        have htk_lt1 : tk < 1 := lt_of_lt_of_le htk_in.2 ht0_mem.1.2
        apply hsub_F
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_ball, dist_zero_right, f] using hlt_before tk htk_in
        · intro i hne
          rw [chordDet_affine c i (1 - tk) tk (by ring) z w, mul_add, ← mul_assoc, ← mul_assoc]
          have h1 : 0 < (1 - tk) * (chordDet c i z * chordDet c i z) :=
            mul_pos (by linarith) (hz_self i hne)
          have h2 : 0 ≤ tk * (chordDet c i z * chordDet c i w) :=
            mul_nonneg htk_in.1 (hw i hne)
          linarith
      have htend : Tendsto (fun k : ℕ => (1 - t0 * (1 - 1 / ((k : ℝ) + 2))) • z +
          (t0 * (1 - 1 / ((k : ℝ) + 2))) • w) atTop (𝓝 v) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h0.congr fun k => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have htk : Tendsto (fun k : ℕ => t0 * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 t0) := by
          simpa using (tendsto_const_nhds (x := t0)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        have hcont_seg : Continuous (fun t : ℝ => (1 - t) • z + t • w) := by fun_prop
        exact (hcont_seg.tendsto t0).comp htk
      exact mem_closure_of_tendsto htend (Eventually.of_forall hseq)
    exact Set.disjoint_left.mp hInner hv_clos hv_sphere
  · rintro ⟨hz_ball, hz_det, hpoly_sub⟩
    have hz_self : z ∈ polyOpen c z := (mem_polyOpen_self_iff c z).mpr hz_det
    have hopen_sub : polyOpen c z ⊆ Metric.ball (0 : ℂ) 1 :=
      (subset_closure.trans (by rw [closure_polyOpen_eq hz_self])).trans hpoly_sub
    have hopen_reg : polyOpen c z ⊆ region c := by
      intro w hw
      exact ball_inter_polyOpen_subset_region c z ⟨hopen_sub hw, hw⟩
    have hz_reg : z ∈ region c := hopen_reg hz_self
    have hcomp_eq : connectedComponentIn (region c) z = polyOpen c z := by
      apply Set.Subset.antisymm
      · exact connectedComponentIn_subset_polyOpen hz_reg hz_self
      · exact (convex_polyOpen c z).isPreconnected.subset_connectedComponentIn hz_self hopen_reg
    refine ⟨⟨connectedComponentIn (region c) z, ⟨z, hz_reg, rfl⟩⟩,
      mem_connectedComponentIn hz_reg, ?_⟩
    show Disjoint (closure (connectedComponentIn (region c) z)) (Metric.sphere (0 : ℂ) 1)
    rw [hcomp_eq, closure_polyOpen_eq hz_self]
    rw [Set.disjoint_left]
    intro w hw hws
    have h1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hpoly_sub hw
    have h2 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hws
    linarith

private lemma face_eq_polyOpen_of_inner {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    {F : Face c} (hzF : z ∈ F.val) (hInner : IsInner F) :
    F.val = polyOpen c z ∧ closure F.val = polyClosed c z := by
  have ⟨hz_ball, hz_det, hpoly_sub⟩ := (exists_inner_face_iff c z).mp ⟨F, hzF, hInner⟩
  have hz_self : z ∈ polyOpen c z := (mem_polyOpen_self_iff c z).mpr hz_det
  have hopen_sub : polyOpen c z ⊆ Metric.ball (0 : ℂ) 1 :=
    (subset_closure.trans (by rw [closure_polyOpen_eq hz_self])).trans hpoly_sub
  have hopen_reg : polyOpen c z ⊆ region c := fun w hw =>
    ball_inter_polyOpen_subset_region c z ⟨hopen_sub hw, hw⟩
  obtain ⟨x, _, heq⟩ := F.property
  have hF_eq : F.val = connectedComponentIn (region c) z := by
    rw [heq] at hzF ⊢
    exact connectedComponentIn_eq hzF
  have hz_reg : z ∈ region c := hopen_reg hz_self
  have hcomp_eq : connectedComponentIn (region c) z = polyOpen c z := by
    apply Set.Subset.antisymm
    · exact connectedComponentIn_subset_polyOpen hz_reg hz_self
    · exact (convex_polyOpen c z).isPreconnected.subset_connectedComponentIn hz_self hopen_reg
  refine ⟨hF_eq.trans hcomp_eq, ?_⟩
  rw [hF_eq, hcomp_eq, closure_polyOpen_eq hz_self]

private lemma supportsEdge_iff_rat {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    {F : Face c} (hzF : z ∈ F.val) (hInner : IsInner F) (i : Fin n) :
    supportsEdge c i F.val ↔
      pt (c i).1 ≠ pt (c i).2 ∧
      ∃ s1 s2 : ℚ, s1 < s2 ∧
        ((1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2) ∈ polyClosed c z ∧
        ((1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2) ∈ polyClosed c z := by
  have hclos : closure F.val = polyClosed c z := (face_eq_polyOpen_of_inner hzF hInner).2
  have hsub_ball : polyClosed c z ⊆ Metric.ball (0 : ℂ) 1 :=
    ((exists_inner_face_iff c z).mp ⟨F, hzF, hInner⟩).2.2
  rw [supportsEdge, hclos]
  constructor
  · rintro ⟨x, y, hxy, hseg⟩
    have hx_mem : x ∈ chordOf c i ∩ polyClosed c z := hseg (left_mem_segment ℝ x y)
    have hy_mem : y ∈ chordOf c i ∩ polyClosed c z := hseg (right_mem_segment ℝ x y)
    have hne : pt (c i).1 ≠ pt (c i).2 := by
      intro heq
      have h1 : x ∈ chordOf c i := hx_mem.1
      rw [chordOf, chord_eq_singleton_of_eq heq, mem_singleton_iff] at h1
      have hnorm1 : ‖x‖ = 1 := by rw [h1]; exact norm_pt _
      have hnorm2 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hsub_ball hx_mem.2
      linarith
    refine ⟨hne, ?_⟩
    have hx1 : x ∈ chordOf c i := hx_mem.1
    have hy1 : y ∈ chordOf c i := hy_mem.1
    rw [chordOf, chord, segment_eq_image] at hx1 hy1
    rcases hx1 with ⟨t1, _, ht1⟩
    rcases hy1 with ⟨t2, _, ht2⟩
    have ht_ne : t1 ≠ t2 := by
      intro h; apply hxy; rw [← ht1, ← ht2, h]
    have hbtwn : ∀ a b : ℝ, a < b →
        ((1 - a) • pt (c i).1 + a • pt (c i).2) ∈ polyClosed c z →
        ((1 - b) • pt (c i).1 + b • pt (c i).2) ∈ polyClosed c z →
        ∃ s1 s2 : ℚ, s1 < s2 ∧
          ((1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2) ∈ polyClosed c z ∧
          ((1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2) ∈ polyClosed c z := by
      intro a b hab ha hb
      obtain ⟨s1, hs1a, hs1b⟩ := exists_rat_btwn hab
      obtain ⟨s2, hs2a, hs2b⟩ := exists_rat_btwn hs1b
      refine ⟨s1, s2, Rat.cast_lt.mp hs2a, ?_, ?_⟩
      · have hlam : (s1 - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have heq_pt : (1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2 =
            (1 - (s1 - a) / (b - a)) • ((1 - a) • pt (c i).1 + a • pt (c i).2) +
            ((s1 - a) / (b - a)) • ((1 - b) • pt (c i).1 + b • pt (c i).2) := by
          have hba : b - a ≠ 0 := by linarith
          apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero] <;> field_simp [hba] <;> ring
        rw [heq_pt]
        exact convex_polyClosed c z ha hb (by linarith [hlam.2]) hlam.1 (by ring)
      · have hlam : (s2 - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have heq_pt : (1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2 =
            (1 - (s2 - a) / (b - a)) • ((1 - a) • pt (c i).1 + a • pt (c i).2) +
            ((s2 - a) / (b - a)) • ((1 - b) • pt (c i).1 + b • pt (c i).2) := by
          have hba : b - a ≠ 0 := by linarith
          apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, add_zero] <;> field_simp [hba] <;> ring
        rw [heq_pt]
        exact convex_polyClosed c z ha hb (by linarith [hlam.2]) hlam.1 (by ring)
    rw [← ht1] at hx_mem
    rw [← ht2] at hy_mem
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · exact hbtwn t1 t2 hlt hx_mem.2 hy_mem.2
    · exact hbtwn t2 t1 hgt hy_mem.2 hx_mem.2
  · rintro ⟨hne, s1, s2, hs12, h1, h2⟩
    set x : ℂ := (1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2
    set y : ℂ := (1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2
    have hxy : x ≠ y := by
      intro heq
      have hdiff : ((s2 : ℝ) - (s1 : ℝ)) • (pt (c i).2 - pt (c i).1) = 0 := by
        have hsub : y - x = ((s2 : ℝ) - (s1 : ℝ)) • (pt (c i).2 - pt (c i).1) := by
          apply Complex.ext <;> simp only [x, y, Complex.sub_re, Complex.sub_im, Complex.add_re,
            Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
        rw [← hsub, heq, sub_self]
      rcases smul_eq_zero.mp hdiff with h0 | h0
      · have : (s1 : ℝ) < (s2 : ℝ) := Rat.cast_lt.mpr hs12
        linarith
      · exact hne (sub_eq_zero.mp h0).symm
    have hx_chord : x ∈ chordOf c i := by
      rw [chordOf, mem_chord_iff_det2 hne (Metric.ball_subset_closedBall (hsub_ball h1))]
      have hsub : x - pt (c i).1 = (s1 : ℝ) • (pt (c i).2 - pt (c i).1) := by
        apply Complex.ext <;> simp only [x, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
      rw [hsub, det2_smul_right, det2_self, mul_zero]
    have hy_chord : y ∈ chordOf c i := by
      rw [chordOf, mem_chord_iff_det2 hne (Metric.ball_subset_closedBall (hsub_ball h2))]
      have hsub : y - pt (c i).1 = (s2 : ℝ) • (pt (c i).2 - pt (c i).1) := by
        apply Complex.ext <;> simp only [y, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
      rw [hsub, det2_smul_right, det2_self, mul_zero]
    refine ⟨x, y, hxy, ?_⟩
    exact ((convex_segment (pt (c i).1) (pt (c i).2)).inter (convex_polyClosed c z)).segment_subset
      ⟨hx_chord, h1⟩ ⟨hy_chord, h2⟩

private lemma polyClosed_subset_ball_iff_rat {n : ℕ} {c : Fin n → Angle × Angle} {z : ℂ}
    (hz_self : z ∈ polyOpen c z) :
    polyClosed c z ⊆ Metric.ball (0 : ℂ) 1 ↔
      ∃ m : ℕ, ∀ q : ℚ × ℚ, (⟨q.1, q.2⟩ : ℂ) ∈ polyOpen c z →
        ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ 1 - 1 / ((m : ℝ) + 1) := by
  constructor
  · intro hsub
    have hbdd : Bornology.IsBounded (polyClosed c z) :=
      Metric.isBounded_ball.subset hsub
    have hcomp : IsCompact (polyClosed c z) :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_polyClosed c z) hbdd
    have hne : (polyClosed c z).Nonempty :=
      ⟨z, fun i hne => (hz_self i hne).le⟩
    obtain ⟨w0, hw0_mem, hw0_max⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
    have hw0_lt : ‖w0‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hsub hw0_mem
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 - ‖w0‖ by linarith)
    refine ⟨m, fun q hq => ?_⟩
    have hq_clos : (⟨q.1, q.2⟩ : ℂ) ∈ polyClosed c z := fun i hne => (hq i hne).le
    have hle : ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ ‖w0‖ := hw0_max hq_clos
    linarith
  · rintro ⟨m, hm⟩
    have hsub_open : polyOpen c z ⊆ Metric.closedBall (0 : ℂ) (1 - 1 / ((m : ℝ) + 1)) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      let V : Set ℂ := polyOpen c z ∩ {y : ℂ | 1 - 1 / ((m : ℝ) + 1) < ‖y‖}
      have hV_open : IsOpen V := (isOpen_polyOpen c z).inter (isOpen_lt continuous_const continuous_norm)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open w ⟨hw, hgt⟩
      obtain ⟨q1, hq1⟩ := exists_rat_btwn (show w.re - r / 2 < w.re + r / 2 by linarith)
      obtain ⟨q2, hq2⟩ := exists_rat_btwn (show w.im - r / 2 < w.im + r / 2 by linarith)
      have hq_in : (⟨q1, q2⟩ : ℂ) ∈ Metric.ball w r := by
        rw [Metric.mem_ball, Complex.dist_eq]
        have hre : |((q1 : ℝ) - w.re)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have him : |((q2 : ℝ) - w.im)| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hsq : ‖(⟨q1, q2⟩ : ℂ) - w‖ ^ 2 < r ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im]
          have h1 : ((q1 : ℝ) - w.re) ^ 2 < (r / 2) ^ 2 := by nlinarith [sq_abs ((q1 : ℝ) - w.re)]
          have h2 : ((q2 : ℝ) - w.im) ^ 2 < (r / 2) ^ 2 := by nlinarith [sq_abs ((q2 : ℝ) - w.im)]
          nlinarith
        nlinarith [norm_nonneg ((⟨q1, q2⟩ : ℂ) - w)]
      have hqV := hball hq_in
      have hq_le := hm (q1, q2) hqV.1
      have hq_gt : 1 - 1 / ((m : ℝ) + 1) < ‖(⟨q1, q2⟩ : ℂ)‖ := hqV.2
      linarith
    have hsub_clos : polyClosed c z ⊆ Metric.closedBall (0 : ℂ) (1 - 1 / ((m : ℝ) + 1)) := by
      rw [← closure_polyOpen_eq hz_self]
      exact closure_minimal hsub_open Metric.isClosed_closedBall
    intro w hw
    have hle : ‖w‖ ≤ 1 - 1 / ((m : ℝ) + 1) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub_clos hw
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖w‖ < 1)



private def proj (θ : ℝ) (z : ℂ) : ℝ := z.re * Real.cos θ + z.im * Real.sin θ

private def U_x (x : ℂ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 < q.1 ∧ q.2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∧ |proj q.2 x + q.1| < 1}

private def chordDensity (x : ℂ) (q : ℝ × ℝ) : ℝ :=
  1 / (Real.pi ^ 2 * Real.sqrt (1 - (proj q.2 x + q.1) ^ 2))

private def psiPlus (x : ℂ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.2 - Real.arccos (proj q.2 x + q.1)) / (2 * Real.pi),
   (q.2 + Real.arccos (proj q.2 x + q.1)) / (2 * Real.pi))

private def psiMinus (x : ℂ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.2 + Real.arccos (proj q.2 x + q.1)) / (2 * Real.pi),
   (q.2 - Real.arccos (proj q.2 x + q.1)) / (2 * Real.pi))

private def quot2 (ab : ℝ × ℝ) : Angle × Angle :=
  ((ab.1 : Angle), (ab.2 : Angle))

private def phiPlus (x : ℂ) (q : ℝ × ℝ) : Angle × Angle := quot2 (psiPlus x q)
private def phiMinus (x : ℂ) (q : ℝ × ℝ) : Angle × Angle := quot2 (psiMinus x q)

private lemma proj_add (θ : ℝ) (z w : ℂ) : proj θ (z + w) = proj θ z + proj θ w := by
  unfold proj; simp; ring

private lemma proj_sub (θ : ℝ) (z w : ℂ) : proj θ (z - w) = proj θ z - proj θ w := by
  unfold proj; simp; ring

private lemma proj_smul (θ c : ℝ) (z : ℂ) : proj θ ((c : ℂ) * z) = c * proj θ z := by
  unfold proj; simp; ring

private lemma proj_real_smul (θ c : ℝ) (z : ℂ) : proj θ (c • z) = c * proj θ z := by
  rw [Complex.real_smul]; exact proj_smul θ c z

private lemma proj_le_norm (θ : ℝ) (z : ℂ) : proj θ z ≤ ‖z‖ := by
  have h1 : (proj θ z) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold proj
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (z.re * Real.sin θ - z.im * Real.cos θ)]
  nlinarith [norm_nonneg z]

private lemma abs_proj_le_norm (θ : ℝ) (z : ℂ) : |proj θ z| ≤ ‖z‖ := by
  rw [abs_le]
  refine ⟨?_, proj_le_norm θ z⟩
  have h := proj_le_norm θ (-z)
  rw [norm_neg] at h
  unfold proj at h ⊢
  simp only [Complex.neg_re, Complex.neg_im] at h
  linarith

private lemma pt_coe_eq (t : ℝ) :
    pt (t : Angle) = ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩ := by
  unfold pt
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring

private lemma pt_phiPlus_re_im {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) :
    let φ := Real.arccos (proj q.2 x + q.1)
    pt (phiPlus x q).1 = ⟨Real.cos (q.2 - φ), Real.sin (q.2 - φ)⟩ ∧
    pt (phiPlus x q).2 = ⟨Real.cos (q.2 + φ), Real.sin (q.2 + φ)⟩ := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  simp only [phiPlus, quot2, psiPlus, pt_coe_eq]
  constructor <;> (congr 1 <;> field_simp [hpi])

private lemma pt_phiMinus_eq_swap (x : ℂ) (q : ℝ × ℝ) :
    phiMinus x q = Prod.swap (phiPlus x q) := rfl

private lemma arccos_mem_Ioo {u : ℝ} (hu : |u| < 1) :
    Real.arccos u ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hu' := abs_lt.mp hu
  constructor
  · rw [Real.arccos_pos]; exact hu'.2
  · rw [Real.arccos_lt_pi]; exact hu'.1

private lemma sin_arccos_pos {u : ℝ} (hu : |u| < 1) :
    0 < Real.sin (Real.arccos u) := by
  rw [Real.sin_arccos]
  have hu' := abs_lt.mp hu
  exact Real.sqrt_pos.mpr (by nlinarith)

private lemma det2_phiPlus {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) (w : ℂ) :
    det2 (pt (phiPlus x q).2 - pt (phiPlus x q).1) (w - pt (phiPlus x q).1) =
      -2 * Real.sin (Real.arccos (proj q.2 x + q.1)) * (proj q.2 (w - x) - q.1) := by
  set φ := Real.arccos (proj q.2 x + q.1) with hφ_def
  have hpts := pt_phiPlus_re_im hq
  dsimp only at hpts
  rw [← hφ_def] at hpts
  have hcos_φ : Real.cos φ = proj q.2 x + q.1 := by
    have hu := abs_lt.mp hq.2.2
    exact Real.cos_arccos hu.1.le hu.2.le
  rw [hpts.1, hpts.2]
  unfold det2 proj at hcos_φ ⊢
  simp only [Complex.sub_re, Complex.sub_im, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  have hcs : Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq q.2
  linear_combination 2 * Real.sin φ * hcos_φ +
    2 * Real.sin φ * Real.cos φ * hcs

private lemma det2_phiMinus {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) (w : ℂ) :
    det2 (pt (phiMinus x q).2 - pt (phiMinus x q).1) (w - pt (phiMinus x q).1) =
      2 * Real.sin (Real.arccos (proj q.2 x + q.1)) * (proj q.2 (w - x) - q.1) := by
  have hswap : (phiMinus x q).1 = (phiPlus x q).2 ∧ (phiMinus x q).2 = (phiPlus x q).1 := ⟨rfl, rfl⟩
  rw [hswap.1, hswap.2]
  have h1 : det2 (pt (phiPlus x q).1 - pt (phiPlus x q).2) (w - pt (phiPlus x q).2) =
      -det2 (pt (phiPlus x q).2 - pt (phiPlus x q).1) (w - pt (phiPlus x q).1) := by
    unfold det2
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [h1, det2_phiPlus hq w]
  ring

private lemma pt_phiPlus_ne {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) :
    pt (phiPlus x q).1 ≠ pt (phiPlus x q).2 := by
  intro heq
  have h := det2_phiPlus hq x
  rw [heq, sub_self] at h
  unfold det2 at h
  simp only [Complex.zero_re, Complex.zero_im, zero_mul, sub_self] at h
  have hsin := sin_arccos_pos hq.2.2
  have hp := hq.1
  simp only [sub_self, proj, Complex.zero_re, Complex.zero_im, zero_mul, add_zero] at h
  have hpos : 0 < Real.sin (Real.arccos (proj q.2 x + q.1)) * q.1 := mul_pos hsin hp
  unfold proj at hpos
  linarith

private lemma pt_phiMinus_ne {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) :
    pt (phiMinus x q).1 ≠ pt (phiMinus x q).2 :=
  (pt_phiPlus_ne hq).symm

private lemma chord_phiPlus_side_iff {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) (w : ℂ) :
    (0 < det2 (pt (phiPlus x q).2 - pt (phiPlus x q).1) (x - pt (phiPlus x q).1) *
         det2 (pt (phiPlus x q).2 - pt (phiPlus x q).1) (w - pt (phiPlus x q).1) ↔
      proj q.2 (w - x) < q.1) ∧
    (0 ≤ det2 (pt (phiPlus x q).2 - pt (phiPlus x q).1) (x - pt (phiPlus x q).1) *
         det2 (pt (phiPlus x q).2 - pt (phiPlus x q).1) (w - pt (phiPlus x q).1) ↔
      proj q.2 (w - x) ≤ q.1) := by
  rw [det2_phiPlus hq x, det2_phiPlus hq w]
  have hproj0 : proj q.2 (x - x) = 0 := by simp [proj]
  rw [hproj0]
  have hsin := sin_arccos_pos hq.2.2
  have hp := hq.1
  have hfac : 0 < 4 * Real.sin (Real.arccos (proj q.2 x + q.1)) ^ 2 * q.1 := by positivity
  have hmul : (-2 * Real.sin (Real.arccos (proj q.2 x + q.1)) * (0 - q.1)) *
      (-2 * Real.sin (Real.arccos (proj q.2 x + q.1)) * (proj q.2 (w - x) - q.1)) =
      (4 * Real.sin (Real.arccos (proj q.2 x + q.1)) ^ 2 * q.1) * (q.1 - proj q.2 (w - x)) := by
    ring
  rw [hmul]
  constructor
  · constructor
    · intro h; nlinarith
    · intro h; exact mul_pos hfac (by linarith)
  · constructor
    · intro h; nlinarith
    · intro h; exact mul_nonneg hfac.le (by linarith)

private lemma chord_phiMinus_side_iff {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) (w : ℂ) :
    (0 < det2 (pt (phiMinus x q).2 - pt (phiMinus x q).1) (x - pt (phiMinus x q).1) *
         det2 (pt (phiMinus x q).2 - pt (phiMinus x q).1) (w - pt (phiMinus x q).1) ↔
      proj q.2 (w - x) < q.1) ∧
    (0 ≤ det2 (pt (phiMinus x q).2 - pt (phiMinus x q).1) (x - pt (phiMinus x q).1) *
         det2 (pt (phiMinus x q).2 - pt (phiMinus x q).1) (w - pt (phiMinus x q).1) ↔
      proj q.2 (w - x) ≤ q.1) := by
  rw [det2_phiMinus hq x, det2_phiMinus hq w]
  have hproj0 : proj q.2 (x - x) = 0 := by simp [proj]
  rw [hproj0]
  have hsin := sin_arccos_pos hq.2.2
  have hp := hq.1
  have hfac : 0 < 4 * Real.sin (Real.arccos (proj q.2 x + q.1)) ^ 2 * q.1 := by positivity
  have hmul : (2 * Real.sin (Real.arccos (proj q.2 x + q.1)) * (0 - q.1)) *
      (2 * Real.sin (Real.arccos (proj q.2 x + q.1)) * (proj q.2 (w - x) - q.1)) =
      (4 * Real.sin (Real.arccos (proj q.2 x + q.1)) ^ 2 * q.1) * (q.1 - proj q.2 (w - x)) := by
    ring
  rw [hmul]
  constructor
  · constructor
    · intro h; nlinarith
    · intro h; exact mul_pos hfac (by linarith)
  · constructor
    · intro h; nlinarith
    · intro h; exact mul_nonneg hfac.le (by linarith)

private lemma angle_eq_of_cos_sin_eq {θ1 θ2 : ℝ}
    (h1 : θ1 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (h2 : θ2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (hcos : Real.cos θ1 = Real.cos θ2) (hsin : Real.sin θ1 = Real.sin θ2) :
    θ1 = θ2 := by
  have hexp : Complex.exp ((θ1 : ℂ) * Complex.I) = Complex.exp ((θ2 : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : θ1 = θ2 + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp at this
    linear_combination this
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, h1.2, h2.1]
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, h1.1, h2.2]
  have hk0 : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast hk_lt
    have h2' : -1 < k := by exact_mod_cast hk_gt
    omega
  simp [hk0] at him
  exact him

private lemma injOn_phiPlus (x : ℂ) : InjOn (phiPlus x) (U_x x) := by
  intro q1 hq1 q2 hq2 heq
  have h1 : pt (phiPlus x q1).1 = pt (phiPlus x q2).1 := congrArg (fun ab => pt ab.1) heq
  have h2 : pt (phiPlus x q1).2 = pt (phiPlus x q2).2 := congrArg (fun ab => pt ab.2) heq
  have hp1 := pt_phiPlus_re_im hq1
  have hp2 := pt_phiPlus_re_im hq2
  rw [hp1.1, hp2.1] at h1
  rw [hp1.2, hp2.2] at h2
  set φ1 := Real.arccos (proj q1.2 x + q1.1)
  set φ2 := Real.arccos (proj q2.2 x + q2.1)
  have hre_diff : Real.cos (q1.2 + φ1) - Real.cos (q1.2 - φ1) =
      Real.cos (q2.2 + φ2) - Real.cos (q2.2 - φ2) := by
    have := congrArg Complex.re h2
    have := congrArg Complex.re h1
    linarith
  have him_diff : Real.sin (q1.2 + φ1) - Real.sin (q1.2 - φ1) =
      Real.sin (q2.2 + φ2) - Real.sin (q2.2 - φ2) := by
    have := congrArg Complex.im h2
    have := congrArg Complex.im h1
    linarith
  have hre_s : Real.sin q1.2 * Real.sin φ1 = Real.sin q2.2 * Real.sin φ2 := by
    rw [Real.cos_add, Real.cos_sub, Real.cos_add, Real.cos_sub] at hre_diff
    linarith
  have him_s : Real.cos q1.2 * Real.sin φ1 = Real.cos q2.2 * Real.sin φ2 := by
    rw [Real.sin_add, Real.sin_sub, Real.sin_add, Real.sin_sub] at him_diff
    linarith
  have hsin1 := sin_arccos_pos hq1.2.2
  have hsin2 := sin_arccos_pos hq2.2.2
  have hsin_sq : Real.sin φ1 ^ 2 = Real.sin φ2 ^ 2 := by
    have hsq1 : (Real.sin q1.2 * Real.sin φ1) ^ 2 + (Real.cos q1.2 * Real.sin φ1) ^ 2 = Real.sin φ1 ^ 2 := by
      linear_combination Real.sin φ1 ^ 2 * Real.cos_sq_add_sin_sq q1.2
    have hsq2 : (Real.sin q2.2 * Real.sin φ2) ^ 2 + (Real.cos q2.2 * Real.sin φ2) ^ 2 = Real.sin φ2 ^ 2 := by
      linear_combination Real.sin φ2 ^ 2 * Real.cos_sq_add_sin_sq q2.2
    rw [hre_s, him_s] at hsq1
    linarith
  have hsin_eq : Real.sin φ1 = Real.sin φ2 := by nlinarith
  have hcos_th : Real.cos q1.2 = Real.cos q2.2 := by
    rw [hsin_eq] at him_s
    exact mul_right_cancel₀ hsin2.ne' him_s
  have hsin_th : Real.sin q1.2 = Real.sin q2.2 := by
    rw [hsin_eq] at hre_s
    exact mul_right_cancel₀ hsin2.ne' hre_s
  have hth_eq : q1.2 = q2.2 := angle_eq_of_cos_sin_eq hq1.2.1 hq2.2.1 hcos_th hsin_th
  have hproj1 : proj q1.2 ⟨Real.cos (q1.2 - φ1), Real.sin (q1.2 - φ1)⟩ = proj q1.2 x + q1.1 := by
    unfold proj
    rw [Real.cos_sub, Real.sin_sub]
    have hcs : Real.cos q1.2 ^ 2 + Real.sin q1.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq q1.2
    have hca : Real.cos φ1 = proj q1.2 x + q1.1 := by
      have hu := abs_lt.mp hq1.2.2; exact Real.cos_arccos hu.1.le hu.2.le
    unfold proj at hca
    linear_combination Real.cos φ1 * hcs + hca
  have hproj2 : proj q2.2 ⟨Real.cos (q2.2 - φ2), Real.sin (q2.2 - φ2)⟩ = proj q2.2 x + q2.1 := by
    unfold proj
    rw [Real.cos_sub, Real.sin_sub]
    have hcs : Real.cos q2.2 ^ 2 + Real.sin q2.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq q2.2
    have hca : Real.cos φ2 = proj q2.2 x + q2.1 := by
      have hu := abs_lt.mp hq2.2.2; exact Real.cos_arccos hu.1.le hu.2.le
    unfold proj at hca
    linear_combination Real.cos φ2 * hcs + hca
  have hp_eq : q1.1 = q2.1 := by
    have h1' : proj q1.2 ⟨Real.cos (q1.2 - φ1), Real.sin (q1.2 - φ1)⟩ =
        proj q2.2 ⟨Real.cos (q2.2 - φ2), Real.sin (q2.2 - φ2)⟩ := by
      rw [h1, hth_eq]
    rw [hproj1, hproj2, hth_eq] at h1'
    linarith
  exact Prod.ext hp_eq hth_eq

private lemma injOn_phiMinus (x : ℂ) : InjOn (phiMinus x) (U_x x) := by
  intro q1 hq1 q2 hq2 heq
  apply injOn_phiPlus x hq1 hq2
  exact Prod.swap_injective heq

private lemma disjoint_phiPlus_phiMinus (x : ℂ) :
    Disjoint (phiPlus x '' U_x x) (phiMinus x '' U_x x) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q1, hq1, rfl⟩ ⟨q2, hq2, heq⟩
  have h1 : pt (phiPlus x q1).1 = pt (phiPlus x q2).2 := congrArg (fun ab => pt ab.1) heq.symm
  have h2 : pt (phiPlus x q1).2 = pt (phiPlus x q2).1 := congrArg (fun ab => pt ab.2) heq.symm
  have hp1 := pt_phiPlus_re_im hq1
  have hp2 := pt_phiPlus_re_im hq2
  rw [hp1.1, hp2.2] at h1
  rw [hp1.2, hp2.1] at h2
  set φ1 := Real.arccos (proj q1.2 x + q1.1)
  set φ2 := Real.arccos (proj q2.2 x + q2.1)
  have hre_diff : Real.cos (q1.2 + φ1) - Real.cos (q1.2 - φ1) =
      -(Real.cos (q2.2 + φ2) - Real.cos (q2.2 - φ2)) := by
    have := congrArg Complex.re h2
    have := congrArg Complex.re h1
    linarith
  have him_diff : Real.sin (q1.2 + φ1) - Real.sin (q1.2 - φ1) =
      -(Real.sin (q2.2 + φ2) - Real.sin (q2.2 - φ2)) := by
    have := congrArg Complex.im h2
    have := congrArg Complex.im h1
    linarith
  have hre_s : Real.sin q1.2 * Real.sin φ1 = -(Real.sin q2.2 * Real.sin φ2) := by
    rw [Real.cos_add, Real.cos_sub, Real.cos_add, Real.cos_sub] at hre_diff
    linarith
  have him_s : Real.cos q1.2 * Real.sin φ1 = -(Real.cos q2.2 * Real.sin φ2) := by
    rw [Real.sin_add, Real.sin_sub, Real.sin_add, Real.sin_sub] at him_diff
    linarith
  have hsin1 := sin_arccos_pos hq1.2.2
  have hsin2 := sin_arccos_pos hq2.2.2
  have hsin_sq : Real.sin φ1 ^ 2 = Real.sin φ2 ^ 2 := by
    have hsq1 : (Real.sin q1.2 * Real.sin φ1) ^ 2 + (Real.cos q1.2 * Real.sin φ1) ^ 2 = Real.sin φ1 ^ 2 := by
      linear_combination Real.sin φ1 ^ 2 * Real.cos_sq_add_sin_sq q1.2
    have hsq2 : (Real.sin q2.2 * Real.sin φ2) ^ 2 + (Real.cos q2.2 * Real.sin φ2) ^ 2 = Real.sin φ2 ^ 2 := by
      linear_combination Real.sin φ2 ^ 2 * Real.cos_sq_add_sin_sq q2.2
    rw [hre_s, him_s] at hsq1
    linarith
  have hsin_eq : Real.sin φ1 = Real.sin φ2 := by nlinarith
  have hcos_th : Real.cos q1.2 = -Real.cos q2.2 := by
    rw [hsin_eq] at him_s
    have : (Real.cos q1.2 + Real.cos q2.2) * Real.sin φ2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hsin2.ne'
    linarith
  have hsin_th : Real.sin q1.2 = -Real.sin q2.2 := by
    rw [hsin_eq] at hre_s
    have : (Real.sin q1.2 + Real.sin q2.2) * Real.sin φ2 = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hsin2.ne'
    linarith
  have hproj1 : proj q1.2 (⟨Real.cos (q1.2 - φ1), Real.sin (q1.2 - φ1)⟩ - x) = q1.1 := by
    rw [proj_sub]
    unfold proj
    rw [Real.cos_sub, Real.sin_sub]
    have hcs : Real.cos q1.2 ^ 2 + Real.sin q1.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq q1.2
    have hca : Real.cos φ1 = proj q1.2 x + q1.1 := by
      have hu := abs_lt.mp hq1.2.2; exact Real.cos_arccos hu.1.le hu.2.le
    unfold proj at hca
    linear_combination Real.cos φ1 * hcs + hca
  have hproj2 : proj q2.2 (⟨Real.cos (q2.2 + φ2), Real.sin (q2.2 + φ2)⟩ - x) = q2.1 := by
    rw [proj_sub]
    unfold proj
    rw [Real.cos_add, Real.sin_add]
    have hcs : Real.cos q2.2 ^ 2 + Real.sin q2.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq q2.2
    have hca : Real.cos φ2 = proj q2.2 x + q2.1 := by
      have hu := abs_lt.mp hq2.2.2; exact Real.cos_arccos hu.1.le hu.2.le
    unfold proj at hca
    linear_combination Real.cos φ2 * hcs + hca
  have hneg : proj q1.2 (⟨Real.cos (q1.2 - φ1), Real.sin (q1.2 - φ1)⟩ - x) =
      -proj q2.2 (⟨Real.cos (q2.2 + φ2), Real.sin (q2.2 + φ2)⟩ - x) := by
    rw [h1]
    unfold proj
    rw [hcos_th, hsin_th]
    ring
  rw [hproj1, hproj2] at hneg
  linarith [hq1.1, hq2.1]

private lemma isOpen_U_x (x : ℂ) : IsOpen (U_x x) := by
  have heq : U_x x = {q : ℝ × ℝ | 0 < q.1} ∩ ({q : ℝ × ℝ | 0 < q.2} ∩
      ({q : ℝ × ℝ | q.2 < 2 * Real.pi} ∩ {q : ℝ × ℝ | |proj q.2 x + q.1| < 1})) := by
    ext q; simp [U_x, Set.mem_Ioo, and_assoc]
  rw [heq]
  have hcont : Continuous (fun q : ℝ × ℝ => |proj q.2 x + q.1|) := by
    unfold proj; fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt hcont continuous_const)))

private lemma measurableSet_U_x (x : ℂ) : MeasurableSet (U_x x) :=
  (isOpen_U_x x).measurableSet

private lemma psiPlus_mapsTo (x : ℂ) :
    MapsTo (psiPlus x) (U_x x) (Set.Ioc (-1 : ℝ) 2 ×ˢ Set.Ioc (-1 : ℝ) 2) := by
  intro q hq
  have hφ := arccos_mem_Ioo hq.2.2
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  simp only [psiPlus, Set.mem_prod, Set.mem_Ioc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ h2pi]; linarith [hq.2.1.1, hφ.2]
  · rw [div_le_iff₀ h2pi]; linarith [hq.2.1.2, hφ.1]
  · rw [lt_div_iff₀ h2pi]; linarith [hq.2.1.1, hφ.1]
  · rw [div_le_iff₀ h2pi]; linarith [hq.2.1.2, hφ.2]

private lemma psiMinus_mapsTo (x : ℂ) :
    MapsTo (psiMinus x) (U_x x) (Set.Ioc (-1 : ℝ) 2 ×ˢ Set.Ioc (-1 : ℝ) 2) := by
  intro q hq
  have h := psiPlus_mapsTo x hq
  exact ⟨h.2, h.1⟩

private def fderivPsiPlus (x : ℂ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  let p0 := proj q.2 x + q.1
  let A := (Real.sqrt (1 - p0 ^ 2))⁻¹
  let D := -x.re * Real.sin q.2 + x.im * Real.cos q.2
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![A / (2 * Real.pi), (1 + A * D) / (2 * Real.pi);
       -A / (2 * Real.pi), (1 - A * D) / (2 * Real.pi)]).toContinuousLinearMap

private lemma hasFDerivAt_psiPlus {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) :
    HasFDerivAt (psiPlus x) (fderivPsiPlus x q) q := by
  set p0 := proj q.2 x + q.1
  have hp0_ne1 : p0 ≠ 1 := by linarith [(abs_lt.mp hq.2.2).2]
  have hp0_ne_neg1 : p0 ≠ -1 := by linarith [(abs_lt.mp hq.2.2).1]
  have hfst : HasFDerivAt (fun r : ℝ × ℝ => r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun r : ℝ × ℝ => r.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have hcos := (Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hsnd
  have hsin := (Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hsnd
  have hp0_deriv := ((hcos.const_mul x.re).add (hsin.const_mul x.im)).add hfst
  have harccos := (Real.hasDerivAt_arccos hp0_ne_neg1 hp0_ne1).comp_hasFDerivAt q hp0_deriv
  have h1 := (hsnd.sub harccos).const_mul (2 * Real.pi)⁻¹
  have h2 := (hsnd.add harccos).const_mul (2 * Real.pi)⁻¹
  have hprod := (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun r => by
    change psiPlus x r = _
    ext <;> simp [psiPlus, proj, div_eq_inv_mul])
  refine hprod.congr_fderiv ?_
  unfold fderivPsiPlus
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  apply Prod.ext
  · simp [p0, proj, div_eq_mul_inv]; ring
  · simp [p0, proj, div_eq_mul_inv]; ring

private lemma det_fderivPsiPlus {x : ℂ} {q : ℝ × ℝ} :
    (fderivPsiPlus x q).det = chordDensity x q / 2 := by
  unfold fderivPsiPlus chordDensity
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

private lemma chordDensity_pos {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) :
    0 < chordDensity x q := by
  unfold chordDensity
  have hu := abs_lt.mp hq.2.2
  have h1 : 0 < 1 - (proj q.2 x + q.1) ^ 2 := by nlinarith
  positivity

private lemma chordLaw_eq_volume : chordLaw = (volume : Measure (Angle × Angle)) := by
  unfold chordLaw
  have h1 : (volume : Measure Angle) = AddCircle.haarAddCircle (T := 1) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← h1, Measure.volume_eq_prod]

private lemma lintegral_quot2_image {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ioc (-1 : ℝ) 2 ×ˢ Set.Ioc (-1 : ℝ) 2)
    (hinj : InjOn quot2 S) (g : Angle × Angle → ℝ≥0∞) :
    ∫⁻ z in quot2 '' S, g z ∂chordLaw = ∫⁻ y in S, g (quot2 y) := by
  rw [chordLaw_eq_volume]
  let cells : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)
  let box (kl : ℤ × ℤ) : Set (ℝ × ℝ) :=
    Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) ×ˢ Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1)
  have hbox_meas : ∀ kl, MeasurableSet (box kl) := fun _ =>
    measurableSet_Ioc.prod measurableSet_Ioc
  have hcover : S = ⋃ kl ∈ cells, (S ∩ box kl) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · intro hy
      have hy1 := (hS_sub hy).1
      have hy2 := (hS_sub hy).2
      have h1 : ∃ k ∈ ({-1, 0, 1} : Finset ℤ), y.1 ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
        by_cases h0 : y.1 ≤ 0
        · exact ⟨-1, by simp, by norm_num; exact hy1.1, by norm_num; exact h0⟩
        · by_cases h1' : y.1 ≤ 1
          · exact ⟨0, by simp, by norm_num; linarith, by norm_num; exact h1'⟩
          · exact ⟨1, by simp, by norm_num; linarith, by norm_num; exact hy1.2⟩
      have h2 : ∃ l ∈ ({-1, 0, 1} : Finset ℤ), y.2 ∈ Set.Ioc (l : ℝ) ((l : ℝ) + 1) := by
        by_cases h0 : y.2 ≤ 0
        · exact ⟨-1, by simp, by norm_num; exact hy2.1, by norm_num; exact h0⟩
        · by_cases h1' : y.2 ≤ 1
          · exact ⟨0, by simp, by norm_num; linarith, by norm_num; exact h1'⟩
          · exact ⟨1, by simp, by norm_num; linarith, by norm_num; exact hy2.2⟩
      rcases h1 with ⟨k, hk, hyk⟩
      rcases h2 with ⟨l, hl, hyl⟩
      exact ⟨(k, l), Finset.mem_product.mpr ⟨hk, hl⟩, hy, hyk, hyl⟩
    · rintro ⟨_, _, hy, _⟩; exact hy
  have hdisj_boxes : Set.PairwiseDisjoint (cells : Set (ℤ × ℤ)) (fun kl => S ∩ box kl) := by
    intro kl1 _ kl2 _ hne
    exact Set.disjoint_left.mpr fun y ⟨_, hy1⟩ ⟨_, hy2⟩ => by
      apply hne
      apply Prod.ext
      · by_contra hk
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hle : (kl1.1 : ℝ) + 1 ≤ (kl2.1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          linarith [hy1.1.2, hy2.1.1]
        · have hle : (kl2.1 : ℝ) + 1 ≤ (kl1.1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          linarith [hy2.1.2, hy1.1.1]
      · by_contra hl
        rcases lt_or_gt_of_ne hl with hlt | hgt
        · have hle : (kl1.2 : ℝ) + 1 ≤ (kl2.2 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
          linarith [hy1.2.2, hy2.2.1]
        · have hle : (kl2.2 : ℝ) + 1 ≤ (kl1.2 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
          linarith [hy2.2.2, hy1.2.1]
  have hpiece : ∀ kl : ℤ × ℤ,
      MeasurableSet (quot2 '' (S ∩ box kl)) ∧
      ∫⁻ z in quot2 '' (S ∩ box kl), g z = ∫⁻ y in S ∩ box kl, g (quot2 y) := by
    intro kl
    let e1 := AddCircle.measurableEquivIoc (1 : ℝ) (kl.1 : ℝ)
    let e2 := AddCircle.measurableEquivIoc (1 : ℝ) (kl.2 : ℝ)
    let e : Angle × Angle ≃ᵐ (Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) × Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1)) :=
      e1.prodCongr e2
    let T : Set (Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) × Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1)) :=
      {p | (p.1.val, p.2.val) ∈ S}
    have hT_meas : MeasurableSet T :=
      hS.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk
        (measurable_subtype_coe.comp measurable_snd))
    have himg_eq : quot2 '' (S ∩ box kl) = e ⁻¹' T := by
      ext z
      simp only [mem_image, mem_inter_iff, mem_preimage, T, mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨hyS, hy1, hy2⟩, rfl⟩
        have h1 : (e1 (y.1 : Angle)).val = y.1 := congrArg Subtype.val (e1.right_inv ⟨y.1, hy1⟩)
        have h2 : (e2 (y.2 : Angle)).val = y.2 := congrArg Subtype.val (e2.right_inv ⟨y.2, hy2⟩)
        show ((e1 (y.1 : Angle)).val, (e2 (y.2 : Angle)).val) ∈ S
        rw [h1, h2]; exact hyS
      · intro hz
        refine ⟨((e1 z.1).val, (e2 z.2).val), ⟨hz, (e1 z.1).property, (e2 z.2).property⟩, ?_⟩
        apply Prod.ext
        · exact e1.symm_apply_apply z.1
        · exact e2.symm_apply_apply z.2
    refine ⟨himg_eq ▸ hT_meas.preimage e.measurable, ?_⟩
    have hmp : MeasurePreserving (fun y : ℝ × ℝ => quot2 y) (volume.restrict (box kl)) volume := by
      have hmp1 : MeasurePreserving ((↑) : ℝ → Angle) (volume.restrict (Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1))) volume :=
        AddCircle.measurePreserving_mk 1 (kl.1 : ℝ)
      have hmp2 : MeasurePreserving ((↑) : ℝ → Angle) (volume.restrict (Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1))) volume :=
        AddCircle.measurePreserving_mk 1 (kl.2 : ℝ)
      have hvol1 : (volume : Measure (ℝ × ℝ)).restrict (box kl) =
          (volume.restrict (Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1))).prod
          (volume.restrict (Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1))) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hvol1, Measure.volume_eq_prod]
      exact hmp1.prod hmp2
    have hmeas_img : MeasurableSet (quot2 '' (S ∩ box kl)) := himg_eq ▸ hT_meas.preimage e.measurable
    let emb1 : MeasurableEmbedding ((↑) : Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioc
    let emb2 : MeasurableEmbedding ((↑) : Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1) → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ioc
    let emb : MeasurableEmbedding (Prod.map ((↑) : Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) → ℝ)
        ((↑) : Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1) → ℝ)) := emb1.prodMap emb2
    let μ1 : Measure (Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1)) := volume.comap Subtype.val
    let μ2 : Measure (Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1)) := volume.comap Subtype.val
    have hmap1 : Measure.map ((↑) : Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) → ℝ) μ1 =
        volume.restrict (Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1)) := by
      dsimp [μ1]; rw [emb1.map_comap, Subtype.range_coe]
    have hmap2 : Measure.map ((↑) : Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1) → ℝ) μ2 =
        volume.restrict (Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1)) := by
      dsimp [μ2]; rw [emb2.map_comap, Subtype.range_coe]
    have : IsFiniteMeasure μ1 := ⟨by
      simp only [μ1, emb1.comap_apply, Set.image_univ, Subtype.range_coe]
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure μ2 := ⟨by
      simp only [μ2, emb2.comap_apply, Set.image_univ, Subtype.range_coe]
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hmap_prod : Measure.map (Prod.map ((↑) : Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) → ℝ)
        ((↑) : Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1) → ℝ)) (μ1.prod μ2) = volume.restrict (box kl) := by
      have hp1 : MeasurePreserving ((↑) : Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) → ℝ) μ1
          (volume.restrict (Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1))) := ⟨emb1.measurable, hmap1⟩
      have hp2 : MeasurePreserving ((↑) : Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1) → ℝ) μ2
          (volume.restrict (Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1))) := ⟨emb2.measurable, hmap2⟩
      have hvol1 : (volume : Measure (ℝ × ℝ)).restrict (box kl) =
          (volume.restrict (Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1))).prod
          (volume.restrict (Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1))) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hvol1]
      exact (hp1.prod hp2).map_eq
    have hmp_e : MeasurePreserving e.symm (μ1.prod μ2) volume := by
      refine ⟨e.symm.measurable, ?_⟩
      have hcomp : (e.symm : _ → Angle × Angle) =
          quot2 ∘ Prod.map ((↑) : Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) → ℝ)
            ((↑) : Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1) → ℝ) := by
        ext ⟨a, b⟩ <;> rfl
      rw [hcomp, ← Measure.map_map hmp.measurable emb.measurable, hmap_prod, hmp.map_eq]
    have hstep1 : ∫⁻ z in quot2 '' (S ∩ box kl), g z =
        ∫⁻ p, (quot2 '' (S ∩ box kl)).indicator g (e.symm p) ∂(μ1.prod μ2) := by
      rw [← lintegral_indicator hmeas_img, ← hmp_e.lintegral_comp_emb e.symm.measurableEmbedding]
    have hstep2 : ∫⁻ y in S ∩ box kl, g (quot2 y) =
        ∫⁻ p, (S ∩ box kl).indicator (fun y => g (quot2 y)) (p.1.val, p.2.val) ∂(μ1.prod μ2) := by
      rw [← Measure.restrict_restrict hS, ← lintegral_indicator hS,
        ← hmap_prod, emb.lintegral_map]
      refine lintegral_congr fun p => ?_
      simp [Set.indicator, p.1.property, p.2.property, box]
      rfl
    rw [hstep1, hstep2]
    refine lintegral_congr fun p => ?_
    have hiff : e.symm p ∈ quot2 '' (S ∩ box kl) ↔ (p.1.val, p.2.val) ∈ S ∩ box kl := by
      rw [himg_eq, mem_preimage, e.apply_symm_apply]
      simp [T, box, p.1.property, p.2.property]
    by_cases h : (p.1.val, p.2.val) ∈ S ∩ box kl
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
  have hdisj_img : Set.PairwiseDisjoint (cells : Set (ℤ × ℤ)) (fun kl => quot2 '' (S ∩ box kl)) := by
    intro kl1 hkl1 kl2 hkl2 hne
    exact Set.disjoint_left.mpr fun z ⟨y1, hy1, hy1eq⟩ ⟨y2, hy2, hy2eq⟩ => by
      have hy12 : y1 = y2 := hinj hy1.1 hy2.1 (hy1eq.trans hy2eq.symm)
      subst hy12
      exact Set.disjoint_left.mp (hdisj_boxes hkl1 hkl2 hne) hy1 hy2
  have hunion_img : quot2 '' S = ⋃ kl ∈ cells, quot2 '' (S ∩ box kl) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hcover] at hy
      simp only [mem_iUnion] at hy ⊢
      rcases hy with ⟨kl, hkl, hykl⟩
      exact ⟨kl, hkl, y, hykl, rfl⟩
    · simp only [mem_iUnion]
      rintro ⟨kl, _, y, hy, rfl⟩
      exact ⟨y, hy.1, rfl⟩
  rw [hunion_img, lintegral_biUnion_finset hdisj_img (fun kl _ => (hpiece kl).1)]
  conv_rhs => rw [hcover]
  rw [lintegral_biUnion_finset hdisj_boxes (fun kl _ => hS.inter (hbox_meas kl))]
  refine Finset.sum_congr rfl fun kl _ => (hpiece kl).2

private lemma measurableSet_psiPlus_image (x : ℂ) : MeasurableSet (psiPlus x '' U_x x) := by
  have hinj_psi : InjOn (psiPlus x) (U_x x) := fun q1 hq1 q2 hq2 h =>
    injOn_phiPlus x hq1 hq2 (congrArg quot2 h)
  have hemb := measurableEmbedding_of_fderivWithin (measurableSet_U_x x)
    (fun q hq => (hasFDerivAt_psiPlus hq).hasFDerivWithinAt) hinj_psi
  have hrange : Set.range (Set.domRestrict (U_x x) (psiPlus x)) = psiPlus x '' U_x x :=
    Set.range_domRestrict (psiPlus x) (U_x x)
  rw [← hrange]
  exact hemb.measurableSet_range

private lemma measurableSet_phiPlus_image (x : ℂ) : MeasurableSet (phiPlus x '' U_x x) := by
  have hmeas_psi := measurableSet_psiPlus_image x
  have hsub : psiPlus x '' U_x x ⊆ Set.Ioc (-1 : ℝ) 2 ×ˢ Set.Ioc (-1 : ℝ) 2 :=
    Set.image_subset_iff.mpr (psiPlus_mapsTo x)
  let cells : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)
  let box (kl : ℤ × ℤ) : Set (ℝ × ℝ) :=
    Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) ×ˢ Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1)
  have hcover : psiPlus x '' U_x x = ⋃ kl ∈ cells, ((psiPlus x '' U_x x) ∩ box kl) := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · intro hy
      have hy1 := (hsub hy).1
      have hy2 := (hsub hy).2
      have h1 : ∃ k ∈ ({-1, 0, 1} : Finset ℤ), y.1 ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
        by_cases h0 : y.1 ≤ 0
        · exact ⟨-1, by simp, by norm_num; exact hy1.1, by norm_num; exact h0⟩
        · by_cases h1' : y.1 ≤ 1
          · exact ⟨0, by simp, by norm_num; linarith, by norm_num; exact h1'⟩
          · exact ⟨1, by simp, by norm_num; linarith, by norm_num; exact hy1.2⟩
      have h2 : ∃ l ∈ ({-1, 0, 1} : Finset ℤ), y.2 ∈ Set.Ioc (l : ℝ) ((l : ℝ) + 1) := by
        by_cases h0 : y.2 ≤ 0
        · exact ⟨-1, by simp, by norm_num; exact hy2.1, by norm_num; exact h0⟩
        · by_cases h1' : y.2 ≤ 1
          · exact ⟨0, by simp, by norm_num; linarith, by norm_num; exact h1'⟩
          · exact ⟨1, by simp, by norm_num; linarith, by norm_num; exact hy2.2⟩
      rcases h1 with ⟨k, hk, hyk⟩
      rcases h2 with ⟨l, hl, hyl⟩
      exact ⟨(k, l), Finset.mem_product.mpr ⟨hk, hl⟩, hy, hyk, hyl⟩
    · rintro ⟨_, _, hy, _⟩; exact hy
  have hcomp : phiPlus x '' U_x x = ⋃ kl ∈ cells, quot2 '' ((psiPlus x '' U_x x) ∩ box kl) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hy : psiPlus x q ∈ psiPlus x '' U_x x := ⟨q, hq, rfl⟩
      rw [hcover] at hy
      simp only [mem_iUnion] at hy ⊢
      rcases hy with ⟨kl, hkl, hykl⟩
      exact ⟨kl, hkl, psiPlus x q, hykl, rfl⟩
    · simp only [mem_iUnion]
      rintro ⟨kl, _, y, ⟨⟨q, hq, rfl⟩, _⟩, rfl⟩
      exact ⟨q, hq, rfl⟩
  rw [hcomp]
  refine Finset.measurableSet_biUnion _ fun kl _ => ?_
  let e1 := AddCircle.measurableEquivIoc (1 : ℝ) (kl.1 : ℝ)
  let e2 := AddCircle.measurableEquivIoc (1 : ℝ) (kl.2 : ℝ)
  let e := e1.prodCongr e2
  let T := {p : Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) × Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1) |
    (p.1.val, p.2.val) ∈ psiPlus x '' U_x x}
  have hT : MeasurableSet T :=
    hmeas_psi.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd))
  have heq : quot2 '' ((psiPlus x '' U_x x) ∩ box kl) = e ⁻¹' T := by
    ext z
    simp only [mem_image, mem_inter_iff, mem_preimage, T, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hyS, hy1, hy2⟩, rfl⟩
      have h1 : (e1 (y.1 : Angle)).val = y.1 := congrArg Subtype.val (e1.right_inv ⟨y.1, hy1⟩)
      have h2 : (e2 (y.2 : Angle)).val = y.2 := congrArg Subtype.val (e2.right_inv ⟨y.2, hy2⟩)
      show ((e1 (y.1 : Angle)).val, (e2 (y.2 : Angle)).val) ∈ psiPlus x '' U_x x
      rw [h1, h2]; exact hyS
    · intro hz
      refine ⟨((e1 z.1).val, (e2 z.2).val), ⟨hz, (e1 z.1).property, (e2 z.2).property⟩, ?_⟩
      exact Prod.ext (e1.symm_apply_apply z.1) (e2.symm_apply_apply z.2)
  exact heq ▸ hT.preimage e.measurable

private lemma measurableSet_phiMinus_image (x : ℂ) : MeasurableSet (phiMinus x '' U_x x) := by
  have : phiMinus x '' U_x x = Prod.swap ⁻¹' (phiPlus x '' U_x x) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, heq⟩
      refine ⟨q, hq, ?_⟩
      change (phiPlus x q).swap = z
      rw [heq, Prod.swap_swap]
  exact this ▸ (measurableSet_phiPlus_image x).preimage measurable_swap

private lemma lintegral_phiPlus_image (x : ℂ) (g : Angle × Angle → ℝ≥0∞) :
    ∫⁻ z in phiPlus x '' U_x x, g z ∂chordLaw =
      ∫⁻ q in U_x x, ENNReal.ofReal (chordDensity x q / 2) * g (phiPlus x q) := by
  have hinj_psi : InjOn (psiPlus x) (U_x x) := fun q1 hq1 q2 hq2 h =>
    injOn_phiPlus x hq1 hq2 (congrArg quot2 h)
  have hinj_quot : InjOn quot2 (psiPlus x '' U_x x) := by
    rintro _ ⟨q1, hq1, rfl⟩ _ ⟨q2, hq2, rfl⟩ h
    exact congrArg (psiPlus x) (injOn_phiPlus x hq1 hq2 h)
  have hmeas_img : MeasurableSet (psiPlus x '' U_x x) := measurableSet_psiPlus_image x
  have hsub : psiPlus x '' U_x x ⊆ Set.Ioc (-1 : ℝ) 2 ×ˢ Set.Ioc (-1 : ℝ) 2 :=
    Set.image_subset_iff.mpr (psiPlus_mapsTo x)
  have hcomp : phiPlus x '' U_x x = quot2 '' (psiPlus x '' U_x x) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨psiPlus x q, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
  rw [hcomp, lintegral_quot2_image hmeas_img hsub hinj_quot g]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_U_x x)
    (fun q hq => (hasFDerivAt_psiPlus hq).hasFDerivWithinAt) hinj_psi]
  refine setLIntegral_congr_fun (measurableSet_U_x x) fun q hq => ?_
  rw [det_fderivPsiPlus, abs_of_pos (half_pos (chordDensity_pos hq))]
  rfl

private lemma lintegral_phiMinus_image (x : ℂ) (g : Angle × Angle → ℝ≥0∞) :
    ∫⁻ z in phiMinus x '' U_x x, g z ∂chordLaw =
      ∫⁻ q in U_x x, ENNReal.ofReal (chordDensity x q / 2) * g (phiMinus x q) := by
  have hmp_swap : MeasurePreserving (Prod.swap : Angle × Angle → Angle × Angle) chordLaw chordLaw := by
    unfold chordLaw
    exact Measure.measurePreserving_swap
  have himg_eq : phiMinus x '' U_x x = Prod.swap '' (phiPlus x '' U_x x) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨phiPlus x q, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
  have hmeas_plus := measurableSet_phiPlus_image x
  have hmeas_minus := measurableSet_phiMinus_image x
  rw [← lintegral_indicator hmeas_minus,
    ← hmp_swap.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding]
  have heq_ind : ∀ z, (phiMinus x '' U_x x).indicator g (Prod.swap z) =
      (phiPlus x '' U_x x).indicator (fun w => g (Prod.swap w)) z := by
    intro z
    have hiff : Prod.swap z ∈ phiMinus x '' U_x x ↔ z ∈ phiPlus x '' U_x x := by
      rw [himg_eq]; simp [Prod.swap_swap]
    by_cases h : z ∈ phiPlus x '' U_x x
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
  simp_rw [heq_ind]
  rw [lintegral_indicator hmeas_plus, lintegral_phiPlus_image]
  rfl

private lemma unit_circle_angle_exists {u : ℂ} (hu : ‖u‖ = 1) (hu_ne : u ≠ 1) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), u = ⟨Real.cos θ, Real.sin θ⟩ := by
  let a := Complex.arg u
  have ha_mem : a ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc u
  have hu_eq : u = ⟨Real.cos a, Real.sin a⟩ := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at h
    apply Complex.ext
    · conv_lhs => rw [← h]
      simp only [a, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    · conv_lhs => rw [← h]
      simp only [a, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
  by_cases ha_pos : 0 < a
  · refine ⟨a, ⟨ha_pos, by linarith [ha_mem.2, Real.pi_pos]⟩, hu_eq⟩
  · have ha_neg : a < 0 := by
      rcases lt_or_eq_of_le (not_lt.mp ha_pos) with hlt | h0
      · exact hlt
      · exfalso; apply hu_ne
        rw [hu_eq, h0, Real.cos_zero, Real.sin_zero]; exact Complex.ext rfl rfl
    refine ⟨a + 2 * Real.pi, ⟨by linarith [ha_mem.1], by linarith⟩, ?_⟩
    rw [hu_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma mem_phi_union_of_good {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1)
    {ab : Angle × Angle}
    (hne : pt ab.1 ≠ pt ab.2)
    (hdet : det2 (pt ab.2 - pt ab.1) (x - pt ab.1) ≠ 0)
    (hre : (pt ab.1).re ≠ (pt ab.2).re) :
    ab ∈ phiPlus x '' U_x x ∪ phiMinus x '' U_x x := by
  set a := pt ab.1
  set b := pt ab.2
  set v := b - a
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let n0 : ℂ := ⟨-v.im / ‖v‖, v.re / ‖v‖⟩
  have hn0_norm : ‖n0‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    dsimp [n0]
    have hv_sq : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have : (-v.im / ‖v‖) * (-v.im / ‖v‖) + (v.re / ‖v‖) * (v.re / ‖v‖) = 1 := by
      field_simp [hv_pos.ne']; linarith
    rw [this, Real.sqrt_one]
  have hn0_dot : n0.re * (a - x).re + n0.im * (a - x).im =
      -det2 v (x - a) / ‖v‖ := by
    dsimp [n0, det2, v]
    field_simp [hv_pos.ne']; ring
  have hn0_ne0 : n0.re * (a - x).re + n0.im * (a - x).im ≠ 0 := by
    rw [hn0_dot]; exact div_ne_zero (neg_ne_zero.mpr hdet) hv_pos.ne'
  let σ : ℝ := if 0 < n0.re * (a - x).re + n0.im * (a - x).im then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  let u : ℂ := σ • n0
  have hu_norm : ‖u‖ = 1 := by
    change ‖σ • n0‖ = 1
    rw [norm_smul, hn0_norm, mul_one, Real.norm_eq_abs]
    dsimp [σ]; split_ifs <;> norm_num
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have him : u.im = 0 := by rw [h1]; simp
    dsimp [u, n0] at him
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at him
    have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
    have hvre : v.re = 0 := by
      have := (mul_eq_zero.mp him).resolve_left hσ_ne
      exact (div_eq_zero_iff.mp this).resolve_right hv_pos.ne'
    apply hre
    have : b.re - a.re = 0 := hvre
    linarith
  obtain ⟨θ, hθ, hu_eq⟩ := unit_circle_angle_exists hu_norm hu_ne1
  let p : ℝ := proj θ (a - x)
  have hp_pos : 0 < p := by
    have h1 : p = σ * (n0.re * (a - x).re + n0.im * (a - x).im) := by
      have hre_u : Real.cos θ = σ * n0.re := by
        have := congrArg Complex.re hu_eq; simp [u, Complex.real_smul] at this; linarith
      have him_u : Real.sin θ = σ * n0.im := by
        have := congrArg Complex.im hu_eq; simp [u, Complex.real_smul] at this; linarith
      dsimp [p, proj]; rw [hre_u, him_u]; ring
    rw [h1]
    by_cases hpos : 0 < n0.re * (a - x).re + n0.im * (a - x).im
    · have hσ1 : σ = 1 := if_pos hpos
      rw [hσ1, one_mul]; exact hpos
    · have hσ1 : σ = -1 := if_neg hpos
      have hneg : n0.re * (a - x).re + n0.im * (a - x).im < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) hn0_ne0
      rw [hσ1]; linarith
  have hproj_eq : proj θ a = proj θ b := by
    have hre_u : Real.cos θ = σ * n0.re := by
      have := congrArg Complex.re hu_eq; simp [u, Complex.real_smul] at this; linarith
    have him_u : Real.sin θ = σ * n0.im := by
      have := congrArg Complex.im hu_eq; simp [u, Complex.real_smul] at this; linarith
    unfold proj
    rw [hre_u, him_u]
    dsimp [n0, v]
    field_simp [hv_pos.ne']; ring
  have hp0_eq : proj θ x + p = proj θ a := by
    dsimp [p]; rw [proj_sub]; ring
  have hp0_lt : |proj θ x + p| < 1 := by
    rw [hp0_eq]
    have hle : |proj θ a| ≤ 1 := by
      have := abs_proj_le_norm θ a; rw [norm_pt] at this; exact this
    refine lt_of_le_of_ne hle ?_
    intro habs
    have hsq_a : a.re ^ 2 + a.im ^ 2 = 1 := norm_sq_pt ab.1
    have hsq_b : b.re ^ 2 + b.im ^ 2 = 1 := norm_sq_pt ab.2
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hpa2 : (proj θ a) ^ 2 = 1 := by
      rw [← sq_abs, habs]; norm_num
    have hpb2 : (proj θ b) ^ 2 = 1 := by rw [← hproj_eq, hpa2]
    have ha_perp : a.re * Real.sin θ - a.im * Real.cos θ = 0 := by
      have hlag : (proj θ a) ^ 2 + (a.re * Real.sin θ - a.im * Real.cos θ) ^ 2 =
          (a.re ^ 2 + a.im ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by unfold proj; ring
      rw [hpa2, hsq_a, hcs] at hlag
      nlinarith [sq_nonneg (a.re * Real.sin θ - a.im * Real.cos θ)]
    have hb_perp : b.re * Real.sin θ - b.im * Real.cos θ = 0 := by
      have hlag : (proj θ b) ^ 2 + (b.re * Real.sin θ - b.im * Real.cos θ) ^ 2 =
          (b.re ^ 2 + b.im ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by unfold proj; ring
      rw [hpb2, hsq_b, hcs] at hlag
      nlinarith [sq_nonneg (b.re * Real.sin θ - b.im * Real.cos θ)]
    apply hne
    apply Complex.ext
    · unfold proj at hproj_eq
      linear_combination Real.cos θ * hproj_eq + Real.sin θ * (ha_perp - hb_perp) -
        (a.re - b.re) * hcs
    · unfold proj at hproj_eq
      linear_combination Real.sin θ * hproj_eq - Real.cos θ * (ha_perp - hb_perp) -
        (a.im - b.im) * hcs
  have hq : (p, θ) ∈ U_x x := ⟨hp_pos, hθ, hp0_lt⟩
  set φ := Real.arccos (proj θ x + p)
  have hcos_φ : Real.cos φ = proj θ a := by
    rw [← hp0_eq]; exact Real.cos_arccos (abs_lt.mp hp0_lt).1.le (abs_lt.mp hp0_lt).2.le
  have hsin_φ : Real.sin φ ^ 2 = 1 - (proj θ a) ^ 2 := by
    have := Real.cos_sq_add_sin_sq φ; rw [hcos_φ] at this; linarith
  have hpt_cases : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = 1 → proj θ z = proj θ a →
      z = ⟨Real.cos (θ - φ), Real.sin (θ - φ)⟩ ∨
      z = ⟨Real.cos (θ + φ), Real.sin (θ + φ)⟩ := by
    intro z hz1 hzp
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hlag : (proj θ z) ^ 2 + (z.re * Real.sin θ - z.im * Real.cos θ) ^ 2 = 1 := by
      have : (proj θ z) ^ 2 + (z.re * Real.sin θ - z.im * Real.cos θ) ^ 2 =
          (z.re ^ 2 + z.im ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by unfold proj; ring
      rw [hz1, hcs] at this; linarith
    have hperp_sq : (z.re * Real.sin θ - z.im * Real.cos θ) ^ 2 = Real.sin φ ^ 2 := by
      rw [hzp] at hlag; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hperp_sq with hpos | hneg
    · left
      apply Complex.ext
      · rw [Real.cos_sub]; unfold proj at hzp hcos_φ
        linear_combination Real.cos θ * (hzp - hcos_φ) + Real.sin θ * hpos - z.re * hcs
      · rw [Real.sin_sub]; unfold proj at hzp hcos_φ
        linear_combination Real.sin θ * (hzp - hcos_φ) - Real.cos θ * hpos - z.im * hcs
    · right
      apply Complex.ext
      · rw [Real.cos_add]; unfold proj at hzp hcos_φ
        linear_combination Real.cos θ * (hzp - hcos_φ) + Real.sin θ * hneg - z.re * hcs
      · rw [Real.sin_add]; unfold proj at hzp hcos_φ
        linear_combination Real.sin θ * (hzp - hcos_φ) - Real.cos θ * hneg - z.im * hcs
  have hpts := pt_phiPlus_re_im hq
  have ha_c := hpt_cases a (norm_sq_pt ab.1) rfl
  have hb_c := hpt_cases b (norm_sq_pt ab.2) hproj_eq.symm
  have hpt_inj : Function.Injective pt :=
    Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  rcases ha_c with ha1 | ha2 <;> rcases hb_c with hb1 | hb2
  · exfalso; exact hne (ha1.trans hb1.symm)
  · left
    refine ⟨(p, θ), hq, Prod.ext (hpt_inj (hpts.1.trans ha1.symm)) (hpt_inj (hpts.2.trans hb2.symm))⟩
  · right
    refine ⟨(p, θ), hq, Prod.ext (hpt_inj (hpts.2.trans ha2.symm)) (hpt_inj (hpts.1.trans hb1.symm))⟩
  · exfalso; exact hne (ha2.trans hb2.symm)

private lemma chordLaw_compl_phi_zero {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1) :
    chordLaw (phiPlus x '' U_x x ∪ phiMinus x '' U_x x)ᶜ = 0 := by
  let Bad : Set (Angle × Angle) :=
    {ab | pt ab.1 = pt ab.2} ∪
    {ab | det2 (pt ab.2 - pt ab.1) (x - pt ab.1) = 0} ∪
    {ab | (pt ab.1).re = (pt ab.2).re}
  have hsub : (phiPlus x '' U_x x ∪ phiMinus x '' U_x x)ᶜ ⊆ Bad := by
    intro ab hab
    by_contra hnb
    simp only [Bad, mem_union, mem_ofPred_eq, not_or] at hnb
    exact hab (mem_phi_union_of_good hx hnb.1.1 hnb.1.2 hnb.2)
  have hBad_meas : MeasurableSet Bad := by
    have hpt1 : Continuous (fun ab : Angle × Angle => pt ab.1) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)
    have hpt2 : Continuous (fun ab : Angle × Angle => pt ab.2) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    have hdet : Continuous (fun ab : Angle × Angle => det2 (pt ab.2 - pt ab.1) (x - pt ab.1)) := by
      unfold det2; fun_prop
    exact ((isClosed_eq hpt1 hpt2).measurableSet.union
      (isClosed_eq hdet continuous_const).measurableSet).union
      (isClosed_eq (Complex.continuous_re.comp hpt1) (Complex.continuous_re.comp hpt2)).measurableSet
  have hBad_zero : chordLaw Bad = 0 := by
    unfold chordLaw
    rw [Measure.prod_apply hBad_meas]
    have hsec : ∀ a : Angle, AddCircle.haarAddCircle (T := 1) (Prod.mk a ⁻¹' Bad) = 0 := by
      intro a
      have hfin : (Prod.mk a ⁻¹' Bad).Finite := by
        have hpt_inj : Function.Injective pt :=
          Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
        have h1 : ({b : Angle | pt a = pt b}).Finite := by
          have : {b : Angle | pt a = pt b} = {a} := by
            ext b; simp [hpt_inj.eq_iff, eq_comm]
          rw [this]; exact Set.finite_singleton a
        have h2 : ({b : Angle | det2 (pt b - pt a) (x - pt a) = 0}).Finite := by
          set d := x - pt a
          have hd_ne : d ≠ 0 := by
            intro h0
            have hx_eq : x = pt a := sub_eq_zero.mp h0
            have h1' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
            have h2' : ‖x‖ = 1 := by rw [hx_eq]; exact norm_pt a
            linarith
          have hd_sq : d.re ^ 2 + d.im ^ 2 ≠ 0 := by
            intro h0; apply hd_ne; apply Complex.ext
            · simp; nlinarith [sq_nonneg d.re, sq_nonneg d.im]
            · simp; nlinarith [sq_nonneg d.re, sq_nonneg d.im]
          let t0 : ℝ := -2 * (d.re * (pt a).re + d.im * (pt a).im) / (d.re ^ 2 + d.im ^ 2)
          have hsub2 : pt '' {b : Angle | det2 (pt b - pt a) (x - pt a) = 0} ⊆
              {pt a, pt a + t0 • d} := by
            rintro _ ⟨b, hb, rfl⟩
            have hdet0 : det2 d (pt b - pt a) = 0 := by
              have : det2 (pt b - pt a) d = 0 := hb
              unfold det2 at this ⊢; linarith
            obtain ⟨t, ht⟩ := (det2_eq_zero_iff hd_ne).mp hdet0
            have hb_eq : pt b = pt a + t • d := eq_add_of_sub_eq' ht
            have hnorm_b : (pt b).re ^ 2 + (pt b).im ^ 2 = 1 := norm_sq_pt b
            have hnorm_a : (pt a).re ^ 2 + (pt a).im ^ 2 = 1 := norm_sq_pt a
            rw [hb_eq] at hnorm_b
            simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              add_zero] at hnorm_b
            have hquad : t * (t * (d.re ^ 2 + d.im ^ 2) + 2 * (d.re * (pt a).re + d.im * (pt a).im)) = 0 := by
              linarith
            rcases mul_eq_zero.mp hquad with rfl | ht0
            · left; simp [hb_eq]
            · right
              exact Set.mem_singleton_iff.mpr (by
                have : t = t0 := by
                  dsimp [t0]; field_simp [hd_sq]; linarith
                rw [hb_eq, this])
          exact ((Set.finite_singleton _).insert _).subset hsub2 |>.of_finite_image hpt_inj.injOn
        have h3 : ({b : Angle | (pt a).re = (pt b).re}).Finite := by
          have hsub3 : pt '' {b : Angle | (pt a).re = (pt b).re} ⊆
              {⟨(pt a).re, (pt a).im⟩, ⟨(pt a).re, -(pt a).im⟩} := by
            rintro _ ⟨b, hb, rfl⟩
            have hna := norm_sq_pt a
            have hnb := norm_sq_pt b
            have hre : (pt b).re = (pt a).re := hb.symm
            have him_sq : (pt b).im ^ 2 = (pt a).im ^ 2 := by rw [hre] at hnb; linarith
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with hpos | hneg
            · left; exact Complex.ext hre hpos
            · right; exact Complex.ext hre hneg
          exact ((Set.finite_singleton _).insert _).subset hsub3 |>.of_finite_image hpt_inj.injOn
        have hpre : Prod.mk a ⁻¹' Bad = {b : Angle | pt a = pt b} ∪
            {b : Angle | det2 (pt b - pt a) (x - pt a) = 0} ∪
            {b : Angle | (pt a).re = (pt b).re} := rfl
        rw [hpre]
        exact (h1.union h2).union h3
      have hsing : ∀ b : Angle, AddCircle.haarAddCircle (T := 1) {b} = 0 := by
        intro b
        have hvol : (AddCircle.haarAddCircle (T := 1) : Measure Angle) = volume := by
          rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
        rw [hvol]
        let e := AddCircle.measurableEquivIoc (1 : ℝ) 0
        have hpre : ((↑) : ℝ → Angle) ⁻¹' {b} ∩ Set.Ioc (0 : ℝ) ((0 : ℝ) + 1) = {(e b).val} := by
          ext t
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
          constructor
          · rintro ⟨ht, ht_ioc⟩
            have h1 : e (t : Angle) = ⟨t, ht_ioc⟩ := e.right_inv ⟨t, ht_ioc⟩
            rw [ht] at h1; exact (congrArg Subtype.val h1).symm
          · rintro rfl
            exact ⟨e.symm_apply_apply b, (e b).property⟩
        have hmp := AddCircle.measurePreserving_mk (1 : ℝ) 0
        rw [← hmp.measure_preimage (measurableSet_singleton b).nullMeasurableSet,
          Measure.restrict_apply ((measurableSet_singleton b).preimage AddCircle.measurable_mk'),
          hpre]
        simp
      rw [← hfin.coe_toFinset]
      have hle : AddCircle.haarAddCircle (T := 1) (⋃ b ∈ hfin.toFinset, ({b} : Set Angle)) ≤
          ∑ b ∈ hfin.toFinset, AddCircle.haarAddCircle (T := 1) {b} :=
        measure_biUnion_finset_le _ _
      have hunion : (hfin.toFinset : Set Angle) = ⋃ b ∈ hfin.toFinset, ({b} : Set Angle) := by
        ext b; simp
      rw [hunion]
      refine le_antisymm (hle.trans ?_) bot_le
      simp [hsing]
    simp [hsec]
  exact le_antisymm ((measure_mono hsub).trans hBad_zero.le) bot_le

private lemma lintegral_chordLaw_symm {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1)
    {g : Angle × Angle → ℝ≥0∞} (hg_symm : ∀ a b, g (b, a) = g (a, b)) :
    ∫⁻ c, g c ∂chordLaw =
      ∫⁻ q in U_x x, ENNReal.ofReal (chordDensity x q) * g (phiPlus x q) := by
  have hae : (phiPlus x '' U_x x ∪ phiMinus x '' U_x x : Set (Angle × Angle)) =ᵐ[chordLaw] Set.univ := by
    rw [ae_eq_univ]
    exact chordLaw_compl_phi_zero hx
  rw [← setLIntegral_univ, ← setLIntegral_congr hae]
  rw [lintegral_union (measurableSet_phiMinus_image x) (disjoint_phiPlus_phiMinus x)]
  rw [lintegral_phiPlus_image, lintegral_phiMinus_image]
  have heq : ∀ q, g (phiMinus x q) = g (phiPlus x q) := fun q => hg_symm _ _
  simp_rw [heq]
  have h2 : ∀ q ∈ U_x x, ENNReal.ofReal (chordDensity x q) * g (phiPlus x q) =
      (2 : ℝ≥0∞) * (ENNReal.ofReal (chordDensity x q / 2) * g (phiPlus x q)) := by
    intro q hq
    rw [← mul_assoc]
    congr 1
    have hpos := chordDensity_pos hq
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [setLIntegral_congr_fun (measurableSet_U_x x) h2, lintegral_const_mul', two_mul]
  exact ENNReal.coe_ne_top

-- Part 2b: Geometric probability bounds (6-sector, 1-ball, 2-ball)

private lemma chordLaw_prob : IsProbabilityMeasure chordLaw := by
  unfold chordLaw; infer_instance

private lemma configLaw_prob (n : ℕ) : IsProbabilityMeasure (configLaw n) := by
  unfold configLaw; have := chordLaw_prob; infer_instance

private lemma chordDensity_ge_inv_pi_sq {x : ℂ} {q : ℝ × ℝ} (hq : q ∈ U_x x) :
    1 / Real.pi ^ 2 ≤ chordDensity x q := by
  unfold chordDensity
  have hu := abs_lt.mp hq.2.2
  have h1 : 0 < 1 - (proj q.2 x + q.1) ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - (proj q.2 x + q.1) ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - (proj q.2 x + q.1) ^ 2) := Real.sqrt_pos.mpr h1
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [one_div_le_one_div hpi2 (mul_pos hpi2 hsq_pos)]
  nlinarith

private lemma chordDensity_le_of_rad {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1)
    {r0 : ℝ} (hr0 : r0 ≤ (1 - ‖x‖) / 2) {q : ℝ × ℝ} (hq1 : 0 < q.1) (hqr : q.1 ≤ r0) :
    chordDensity x q ≤ 1 / (Real.pi ^ 2 * Real.sqrt (1 - ((1 + ‖x‖) / 2) ^ 2)) := by
  unfold chordDensity
  have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hmid_lt : (1 + ‖x‖) / 2 < 1 := by linarith
  have hmid_nonneg : 0 ≤ (1 + ‖x‖) / 2 := by linarith [norm_nonneg x]
  have habs : |proj q.2 x + q.1| ≤ (1 + ‖x‖) / 2 := by
    calc |proj q.2 x + q.1| ≤ |proj q.2 x| + |q.1| := abs_add_le _ _
    _ ≤ ‖x‖ + r0 := add_le_add (abs_proj_le_norm _ _) (by rw [abs_of_pos hq1]; exact hqr)
    _ ≤ (1 + ‖x‖) / 2 := by linarith
  have hsq_le : (proj q.2 x + q.1) ^ 2 ≤ ((1 + ‖x‖) / 2) ^ 2 := by
    rw [← sq_abs (proj q.2 x + q.1)]
    nlinarith [abs_nonneg (proj q.2 x + q.1)]
  have h1_pos : 0 < 1 - ((1 + ‖x‖) / 2) ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - ((1 + ‖x‖) / 2) ^ 2) ≤ Real.sqrt (1 - (proj q.2 x + q.1) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hden1 : 0 < Real.pi ^ 2 * Real.sqrt (1 - ((1 + ‖x‖) / 2) ^ 2) :=
    mul_pos hpi2 (Real.sqrt_pos.mpr h1_pos)
  have hden2 : 0 < Real.pi ^ 2 * Real.sqrt (1 - (proj q.2 x + q.1) ^ 2) :=
    mul_pos hpi2 (Real.sqrt_pos.mpr (by linarith))
  rw [one_div_le_one_div hden2 hden1]
  exact mul_le_mul_of_nonneg_left hsqrt_le hpi2.le

private lemma sector_box_subset_U_x {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1)
    {r0 : ℝ} (hr0_lt : r0 < 1 - ‖x‖) (a : Fin 6) :
    Set.Ioo (0 : ℝ) r0 ×ˢ Set.Ioo ((a.val : ℝ) * (Real.pi / 3)) (((a.val : ℝ) + 1) * (Real.pi / 3)) ⊆
      U_x x := by
  rintro ⟨p, θ⟩ ⟨hp, hθ⟩
  refine ⟨hp.1, ⟨?_, ?_⟩, ?_⟩
  · have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [hθ.1]
  · have ha5 : (a.val : ℝ) + 1 ≤ 6 := by
      have : a.val + 1 ≤ 6 := a.isLt
      exact_mod_cast this
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [hθ.2]
  · calc |proj θ x + p| ≤ |proj θ x| + |p| := abs_add_le _ _
    _ ≤ ‖x‖ + p := add_le_add (abs_proj_le_norm _ _) (by rw [abs_of_pos hp.1])
    _ < 1 := by linarith [hp.2]

theorem prob_not_contained_in_ball_le {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1)
    (n : ℕ) {r0 : ℝ} (hr0_pos : 0 < r0) (hr0_lt : 3 * r0 < 1 - ‖x‖) :
    configLaw n {c | ¬ (∃ F : Face c, x ∈ F.val ∧ IsInner F ∧
      closure F.val ⊆ Metric.ball x (3 * r0))} ≤
      6 * ENNReal.ofReal (Real.exp (-(n : ℝ) * (r0 / (3 * Real.pi)))) := by
  have := chordLaw_prob
  have := configLaw_prob n
  let secBox (a : Fin 6) : Set (ℝ × ℝ) :=
    Set.Ioo (0 : ℝ) r0 ×ˢ Set.Ioo ((a.val : ℝ) * (Real.pi / 3)) (((a.val : ℝ) + 1) * (Real.pi / 3))
  let secEv (a : Fin 6) : Set (Angle × Angle) :=
    phiPlus x '' secBox a ∪ phiMinus x '' secBox a
  have hsec_sub : ∀ a : Fin 6, secBox a ⊆ U_x x := fun a =>
    sector_box_subset_U_x hx (by linarith) a
  have hsec_meas : ∀ a : Fin 6, MeasurableSet (secEv a) := by
    intro a
    have hbox_meas : MeasurableSet (secBox a) := measurableSet_Ioo.prod measurableSet_Ioo
    have h1 : MeasurableSet (phiPlus x '' secBox a) := by
      have hinj : InjOn (psiPlus x) (secBox a) := fun q1 hq1 q2 hq2 h =>
        injOn_phiPlus x (hsec_sub a hq1) (hsec_sub a hq2) (congrArg quot2 h)
      have hemb := measurableEmbedding_of_fderivWithin hbox_meas
        (fun q hq => (hasFDerivAt_psiPlus (hsec_sub a hq)).hasFDerivWithinAt) hinj
      have hpsi : MeasurableSet (psiPlus x '' secBox a) := by
        rw [← Set.range_domRestrict]; exact hemb.measurableSet_range
      have hsub : psiPlus x '' secBox a ⊆ Set.Ioc (-1 : ℝ) 2 ×ˢ Set.Ioc (-1 : ℝ) 2 :=
        Set.image_subset_iff.mpr fun q hq => psiPlus_mapsTo x (hsec_sub a hq)
      let cells : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)
      let box (kl : ℤ × ℤ) : Set (ℝ × ℝ) :=
        Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) ×ˢ Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1)
      have hcomp : phiPlus x '' secBox a = ⋃ kl ∈ cells, quot2 '' ((psiPlus x '' secBox a) ∩ box kl) := by
        ext z
        constructor
        · rintro ⟨q, hq, rfl⟩
          have hy := hsub ⟨q, hq, rfl⟩
          have h1' : ∃ k ∈ ({-1, 0, 1} : Finset ℤ), (psiPlus x q).1 ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
            by_cases h0 : (psiPlus x q).1 ≤ 0
            · exact ⟨-1, by simp, by norm_num; exact hy.1.1, by norm_num; exact h0⟩
            · by_cases h1'' : (psiPlus x q).1 ≤ 1
              · exact ⟨0, by simp, by norm_num; linarith, by norm_num; exact h1''⟩
              · exact ⟨1, by simp, by norm_num; linarith, by norm_num; exact hy.1.2⟩
          have h2' : ∃ l ∈ ({-1, 0, 1} : Finset ℤ), (psiPlus x q).2 ∈ Set.Ioc (l : ℝ) ((l : ℝ) + 1) := by
            by_cases h0 : (psiPlus x q).2 ≤ 0
            · exact ⟨-1, by simp, by norm_num; exact hy.2.1, by norm_num; exact h0⟩
            · by_cases h1'' : (psiPlus x q).2 ≤ 1
              · exact ⟨0, by simp, by norm_num; linarith, by norm_num; exact h1''⟩
              · exact ⟨1, by simp, by norm_num; linarith, by norm_num; exact hy.2.2⟩
          rcases h1' with ⟨k, hk, hyk⟩; rcases h2' with ⟨l, hl, hyl⟩
          exact mem_iUnion.mpr ⟨(k, l), mem_iUnion.mpr ⟨Finset.mem_product.mpr ⟨hk, hl⟩,
            psiPlus x q, ⟨⟨q, hq, rfl⟩, hyk, hyl⟩, rfl⟩⟩
        · simp only [mem_iUnion]
          rintro ⟨kl, _, y, ⟨⟨q, hq, rfl⟩, _⟩, rfl⟩
          exact ⟨q, hq, rfl⟩
      rw [hcomp]
      refine Finset.measurableSet_biUnion _ fun kl _ => ?_
      let e1 := AddCircle.measurableEquivIoc (1 : ℝ) (kl.1 : ℝ)
      let e2 := AddCircle.measurableEquivIoc (1 : ℝ) (kl.2 : ℝ)
      let e := e1.prodCongr e2
      let T := {p : Set.Ioc (kl.1 : ℝ) ((kl.1 : ℝ) + 1) × Set.Ioc (kl.2 : ℝ) ((kl.2 : ℝ) + 1) |
        (p.1.val, p.2.val) ∈ psiPlus x '' secBox a}
      have hT : MeasurableSet T :=
        hpsi.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp measurable_snd))
      have heq : quot2 '' ((psiPlus x '' secBox a) ∩ box kl) = e ⁻¹' T := by
        ext z
        simp only [mem_image, mem_inter_iff, mem_preimage, T, mem_ofPred_eq]
        constructor
        · rintro ⟨y, ⟨hyS, hy1, hy2⟩, rfl⟩
          have h1' : (e1 (y.1 : Angle)).val = y.1 := congrArg Subtype.val (e1.right_inv ⟨y.1, hy1⟩)
          have h2' : (e2 (y.2 : Angle)).val = y.2 := congrArg Subtype.val (e2.right_inv ⟨y.2, hy2⟩)
          show ((e1 (y.1 : Angle)).val, (e2 (y.2 : Angle)).val) ∈ psiPlus x '' secBox a
          rw [h1', h2']; exact hyS
        · intro hz
          refine ⟨((e1 z.1).val, (e2 z.2).val), ⟨hz, (e1 z.1).property, (e2 z.2).property⟩, ?_⟩
          exact Prod.ext (e1.symm_apply_apply z.1) (e2.symm_apply_apply z.2)
      exact heq ▸ hT.preimage e.measurable
    have h2 : MeasurableSet (phiMinus x '' secBox a) := by
      have : phiMinus x '' secBox a = Prod.swap ⁻¹' (phiPlus x '' secBox a) := by
        ext z
        constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
        · rintro ⟨q, hq, heq⟩
          refine ⟨q, hq, ?_⟩
          change (phiPlus x q).swap = z
          rw [heq, Prod.swap_swap]
      exact this ▸ h1.preimage measurable_swap
    exact h1.union h2
  have hsec_prob : ∀ a : Fin 6, ENNReal.ofReal (r0 / (3 * Real.pi)) ≤ chordLaw (secEv a) := by
    intro a
    rw [← lintegral_indicator_one (hsec_meas a)]
    change ENNReal.ofReal (r0 / (3 * Real.pi)) ≤
      ∫⁻ c, (secEv a).indicator (fun _ => (1 : ℝ≥0∞)) c ∂chordLaw
    have hsymm : ∀ u v : Angle, (secEv a).indicator (fun _ => (1 : ℝ≥0∞)) (v, u) =
        (secEv a).indicator (fun _ => (1 : ℝ≥0∞)) (u, v) := by
      intro u v
      have hiff : (v, u) ∈ secEv a ↔ (u, v) ∈ secEv a := by
        constructor
        · rintro (⟨q, hq, heq⟩ | ⟨q, hq, heq⟩)
          · right; exact ⟨q, hq, by change (phiPlus x q).swap = (u, v); rw [heq]; rfl⟩
          · left; exact ⟨q, hq, by rw [← Prod.swap_swap (phiPlus x q)]; change (phiMinus x q).swap = (u, v); rw [heq]; rfl⟩
        · rintro (⟨q, hq, heq⟩ | ⟨q, hq, heq⟩)
          · right; exact ⟨q, hq, by change (phiPlus x q).swap = (v, u); rw [heq]; rfl⟩
          · left; exact ⟨q, hq, by rw [← Prod.swap_swap (phiPlus x q)]; change (phiMinus x q).swap = (v, u); rw [heq]; rfl⟩
      by_cases h : (u, v) ∈ secEv a
      · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
    rw [lintegral_chordLaw_symm hx hsymm]
    have hbox_meas : MeasurableSet (secBox a) := measurableSet_Ioo.prod measurableSet_Ioo
    calc
      ENNReal.ofReal (r0 / (3 * Real.pi))
        = ∫⁻ _ in secBox a, ENNReal.ofReal (1 / Real.pi ^ 2) := by
          rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod,
            Real.volume_Ioo, Real.volume_Ioo,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]; ring
      _ ≤ ∫⁻ q in secBox a, ENNReal.ofReal (chordDensity x q) *
            (secEv a).indicator (fun _ => (1 : ℝ≥0∞)) (phiPlus x q) := by
          refine setLIntegral_mono' hbox_meas fun q hq => ?_
          have hmem : phiPlus x q ∈ secEv a := Or.inl ⟨q, hq, rfl⟩
          rw [Set.indicator_of_mem hmem, mul_one]
          exact ENNReal.ofReal_le_ofReal (chordDensity_ge_inv_pi_sq (hsec_sub a hq))
      _ ≤ ∫⁻ q in U_x x, ENNReal.ofReal (chordDensity x q) *
            (secEv a).indicator (fun _ => (1 : ℝ≥0∞)) (phiPlus x q) :=
          lintegral_mono_set (hsec_sub a)
  let Miss (a : Fin 6) : Set (Fin n → Angle × Angle) := {c | ∀ i : Fin n, c i ∉ secEv a}
  let BadDet : Set (Fin n → Angle × Angle) :=
    ⋃ i : Fin n, {c | c i ∉ phiPlus x '' U_x x ∪ phiMinus x '' U_x x}
  have hBadDet_zero : configLaw n BadDet = 0 := by
    refine le_antisymm ((measure_iUnion_le _).trans ?_) bot_le
    have hterm : ∀ i : Fin n, configLaw n {c | c i ∉ phiPlus x '' U_x x ∪ phiMinus x '' U_x x} = 0 := by
      intro i
      have hset : {c : Fin n → Angle × Angle | c i ∉ phiPlus x '' U_x x ∪ phiMinus x '' U_x x} =
          Set.pi Set.univ (fun k => if k = i then (phiPlus x '' U_x x ∪ phiMinus x '' U_x x)ᶜ else Set.univ) := by
        ext c; simp
      rw [hset, configLaw, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [↓reduceIte]
      exact chordLaw_compl_phi_zero hx
    have hsum0 : (∑' i : Fin n, configLaw n {c | c i ∉ phiPlus x '' U_x x ∪ phiMinus x '' U_x x}) = 0 := by
      simp_rw [hterm]; simp
    exact hsum0.le
  have hsub : {c : Fin n → Angle × Angle | ¬ (∃ F : Face c, x ∈ F.val ∧ IsInner F ∧
      closure F.val ⊆ Metric.ball x (3 * r0))} ⊆ BadDet ∪ ⋃ a : Fin 6, Miss a := by
    intro c hc
    by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨hgood_det, hhit⟩
    have hdet : ∀ i : Fin n, pt (c i).1 ≠ pt (c i).2 → chordDet c i x ≠ 0 := by
      intro i _
      have hi : c i ∈ phiPlus x '' U_x x ∪ phiMinus x '' U_x x := by
        by_contra hni
        exact hgood_det (mem_iUnion.mpr ⟨i, hni⟩)
      rcases hi with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
      · unfold chordDet; rw [← heq, det2_phiPlus hq x]
        have hsin := sin_arccos_pos hq.2.2
        have h0 : proj q.2 (x - x) = 0 := by simp [proj]
        rw [h0]; intro h; nlinarith [hq.1]
      · unfold chordDet; rw [← heq, det2_phiMinus hq x]
        have hsin := sin_arccos_pos hq.2.2
        have h0 : proj q.2 (x - x) = 0 := by simp [proj]
        rw [h0]; intro h; nlinarith [hq.1]
    have hpoly_sub_ball : polyClosed c x ⊆ Metric.ball x (3 * r0) := by
      intro w hw
      rw [Metric.mem_ball, Complex.dist_eq]
      by_cases hwx : w = x
      · rw [hwx, sub_self, norm_zero]; positivity
      have hv_pos : 0 < ‖w - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwx)
      let u : ℂ := (‖w - x‖⁻¹ : ℝ) • (w - x)
      have hu_norm : ‖u‖ = 1 := by
        change ‖(‖w - x‖⁻¹ : ℝ) • (w - x)‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      let α : ℝ := if 0 ≤ Complex.arg u then Complex.arg u else Complex.arg u + 2 * Real.pi
      have hα_mem : α ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
        have ha := Complex.arg_mem_Ioc u
        dsimp [α]; split_ifs with h0
        · exact ⟨h0, by linarith [ha.2, Real.pi_pos]⟩
        · exact ⟨by linarith [ha.1], by linarith⟩
      have hu_eq : u = ⟨Real.cos α, Real.sin α⟩ := by
        have h := Complex.norm_mul_exp_arg_mul_I u
        rw [hu_norm, Complex.ofReal_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin] at h
        dsimp [α]; split_ifs
        · apply Complex.ext
          · conv_lhs => rw [← h]
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]; ring
          · conv_lhs => rw [← h]
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]; ring
        · rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
          apply Complex.ext
          · conv_lhs => rw [← h]
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]; ring
          · conv_lhs => rw [← h]
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]; ring
      let k : ℕ := Nat.floor (α / (Real.pi / 3))
      have hk_lt : k < 6 := by
        have hdiv : α / (Real.pi / 3) < 6 := by
          rw [div_lt_iff₀ (by positivity)]; linarith [hα_mem.2]
        exact Nat.floor_lt (div_nonneg hα_mem.1 (by positivity)) |>.mpr (by exact_mod_cast hdiv)
      let a : Fin 6 := ⟨k, hk_lt⟩
      have hα_lo : (a.val : ℝ) * (Real.pi / 3) ≤ α := by
        have hle : (k : ℝ) ≤ α / (Real.pi / 3) := Nat.floor_le (div_nonneg hα_mem.1 (by positivity))
        exact (le_div_iff₀ (by positivity)).mp hle
      have hα_hi : α < ((a.val : ℝ) + 1) * (Real.pi / 3) := by
        have hlt : α / (Real.pi / 3) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        exact (div_lt_iff₀ (by positivity)).mp hlt
      have hmiss := hhit a
      simp only [Miss, mem_ofPred_eq, not_forall, not_not] at hmiss
      rcases hmiss with ⟨i, hi⟩
      have hproj_le : ∀ q ∈ secBox a, c i = phiPlus x q ∨ c i = phiMinus x q →
          proj q.2 (w - x) ≤ q.1 := by
        intro q hq hci
        have hqU := hsec_sub a hq
        rcases hci with hci | hci
        · have hne := pt_phiPlus_ne hqU
          rw [← hci] at hne
          have hside := hw i hne
          unfold chordDet at hside; rw [hci] at hside
          exact (chord_phiPlus_side_iff hqU w).2.mp hside
        · have hne := pt_phiMinus_ne hqU
          rw [← hci] at hne
          have hside := hw i hne
          unfold chordDet at hside; rw [hci] at hside
          exact (chord_phiMinus_side_iff hqU w).2.mp hside
      obtain ⟨q, hq, hci⟩ : ∃ q ∈ secBox a, c i = phiPlus x q ∨ c i = phiMinus x q := by
        rcases hi with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
        · exact ⟨q, hq, Or.inl heq.symm⟩
        · exact ⟨q, hq, Or.inr heq.symm⟩
      have hple : proj q.2 (w - x) ≤ q.1 := hproj_le q hq hci
      have hproj_eq : proj q.2 (w - x) = ‖w - x‖ * Real.cos (α - q.2) := by
        have hw_eq : w - x = ‖w - x‖ • u := by
          change w - x = ‖w - x‖ • ((‖w - x‖⁻¹ : ℝ) • (w - x))
          rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        conv_lhs => rw [hw_eq, proj_real_smul, hu_eq]
        unfold proj; rw [Real.cos_sub]
      have hdiff_le : |α - q.2| ≤ Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith [hq.2.1, hq.2.2, hα_lo, hα_hi]
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (α - q.2) := by
        have h1 : Real.cos (Real.pi / 3) ≤ Real.cos |α - q.2| :=
          Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg _, by linarith [hdiff_le, Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hdiff_le
        rw [Real.cos_abs, Real.cos_pi_div_three] at h1
        exact h1
      have hnorm_le : ‖w - x‖ ≤ 2 * r0 := by nlinarith [hq.1.2]
      linarith
    have hpoly_sub_disk : polyClosed c x ⊆ Metric.ball (0 : ℂ) 1 := by
      intro w hw
      have h1 : ‖w - x‖ < 3 * r0 := by simpa [Metric.mem_ball, Complex.dist_eq] using hpoly_sub_ball hw
      have h2 : ‖w‖ ≤ ‖w - x‖ + ‖x‖ := by simpa using norm_add_le (w - x) x
      simpa [Metric.mem_ball, dist_zero_right] using (by linarith : ‖w‖ < 1)
    obtain ⟨F, hxF, hInner⟩ := (exists_inner_face_iff c x).mpr ⟨hx, hdet, hpoly_sub_disk⟩
    have hclos := (face_eq_polyOpen_of_inner hxF hInner).2
    exact hc ⟨F, hxF, hInner, hclos ▸ hpoly_sub_ball⟩
  have hmiss_le : ∀ a : Fin 6, configLaw n (Miss a) ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * (r0 / (3 * Real.pi)))) := by
    intro a
    have hpi : Miss a = Set.pi Set.univ (fun _ : Fin n => (secEv a)ᶜ) := by
      ext c; simp [Miss]
    rw [hpi, configLaw, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcompl : chordLaw (secEv a)ᶜ ≤ ENNReal.ofReal (Real.exp (-(r0 / (3 * Real.pi)))) := by
      rw [measure_compl (hsec_meas a) (measure_ne_top _ _), measure_univ]
      have h1 : 1 - chordLaw (secEv a) ≤ 1 - ENNReal.ofReal (r0 / (3 * Real.pi)) :=
        tsub_le_tsub_left (hsec_prob a) 1
      refine h1.trans ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-(r0 / (3 * Real.pi)))])
    calc
      (chordLaw (secEv a)ᶜ) ^ n ≤ (ENNReal.ofReal (Real.exp (-(r0 / (3 * Real.pi))))) ^ n :=
        pow_le_pow_left' hcompl n
      _ = ENNReal.ofReal ((Real.exp (-(r0 / (3 * Real.pi)))) ^ n) :=
        (ENNReal.ofReal_pow (Real.exp_nonneg _) n).symm
      _ = ENNReal.ofReal (Real.exp (-(n : ℝ) * (r0 / (3 * Real.pi)))) := by
        rw [← Real.exp_nat_mul]; congr 2; ring
  calc
    configLaw n {c | ¬ (∃ F : Face c, x ∈ F.val ∧ IsInner F ∧
        closure F.val ⊆ Metric.ball x (3 * r0))}
      ≤ configLaw n (BadDet ∪ ⋃ a : Fin 6, Miss a) := measure_mono hsub
    _ ≤ configLaw n BadDet + configLaw n (⋃ a : Fin 6, Miss a) := measure_union_le _ _
    _ = configLaw n (⋃ a : Fin 6, Miss a) := by rw [hBadDet_zero, zero_add]
    _ ≤ ∑ a : Fin 6, configLaw n (Miss a) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : Fin 6, ENNReal.ofReal (Real.exp (-(n : ℝ) * (r0 / (3 * Real.pi)))) :=
        Finset.sum_le_sum fun a _ => hmiss_le a
    _ = 6 * ENNReal.ofReal (Real.exp (-(n : ℝ) * (r0 / (3 * Real.pi)))) := by
        simp

private lemma isOpen_hits_ball (x : ℂ) (r0 : ℝ) :
    IsOpen {ab : Angle × Angle | (chord ab.1 ab.2 ∩ Metric.ball x r0).Nonempty} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨a, b⟩ ⟨w, hw_ch, hw_ball⟩
  rw [chord, segment_eq_image] at hw_ch
  rcases hw_ch with ⟨t, ht, rfl⟩
  let f : Angle × Angle → ℂ := fun ab => (1 - t) • pt ab.1 + t • pt ab.2
  have hf_cont : Continuous f := by
    dsimp [f]
    have h1 : Continuous (fun ab : Angle × Angle => pt ab.1) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)
    have h2 : Continuous (fun ab : Angle × Angle => pt ab.2) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    exact (Continuous.smul (continuous_const (y := (1 - t : ℝ))) h1).add
      (Continuous.smul (continuous_const (y := (t : ℝ))) h2)
  refine ⟨f ⁻¹' Metric.ball x r0, ?_, Metric.isOpen_ball.preimage hf_cont, hw_ball⟩
  intro ab hab
  exact ⟨f ab, by rw [chord, segment_eq_image]; exact ⟨t, ht, rfl⟩, hab⟩

theorem chordLaw_hits_ball_le {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1)
    {r0 : ℝ} (hr0_pos : 0 < r0) (hr0_le : r0 ≤ (1 - ‖x‖) / 2) :
    chordLaw {ab : Angle × Angle | (chord ab.1 ab.2 ∩ Metric.ball x r0).Nonempty} ≤
      ENNReal.ofReal (2 * Real.pi * r0 / (Real.pi ^ 2 * Real.sqrt (1 - ((1 + ‖x‖) / 2) ^ 2))) := by
  let S : Set (Angle × Angle) := {ab | (chord ab.1 ab.2 ∩ Metric.ball x r0).Nonempty}
  have hsymm : ∀ u v : Angle, S.indicator (fun _ => (1 : ℝ≥0∞)) (v, u) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) (u, v) := by
    intro u v
    have hiff : (v, u) ∈ S ↔ (u, v) ∈ S := by
      simp only [S, mem_ofPred_eq, chord, segment_symm]
    by_cases h : (u, v) ∈ S
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
  have hS_le : chordLaw S ≤ ∫⁻ ab, S.indicator (fun _ => (1 : ℝ≥0∞)) ab ∂chordLaw := by
    rw [← lintegral_indicator_one (isOpen_hits_ball x r0).measurableSet]
    rfl
  refine hS_le.trans ?_
  rw [lintegral_chordLaw_symm hx hsymm]
  let B : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) r0 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)
  let C : ℝ := 1 / (Real.pi ^ 2 * Real.sqrt (1 - ((1 + ‖x‖) / 2) ^ 2))
  have hC_pos : 0 < C := by
    dsimp [C]
    have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h1 : 0 < 1 - ((1 + ‖x‖) / 2) ^ 2 := by nlinarith [norm_nonneg x]
    positivity
  have hpt_le : ∀ q ∈ U_x x,
      ENNReal.ofReal (chordDensity x q) * S.indicator (fun _ => (1 : ℝ≥0∞)) (phiPlus x q) ≤
        B.indicator (fun _ => ENNReal.ofReal C) q := by
    intro q hq
    by_cases hmem : phiPlus x q ∈ S
    · have hmem' := hmem
      rcases hmem with ⟨w, hw_ch, hw_ball⟩
      have hdet0 : det2 (pt (phiPlus x q).2 - pt (phiPlus x q).1) (w - pt (phiPlus x q).1) = 0 := by
        have hw_disk : w ∈ disk := by
          have hw1 : ‖w - x‖ < r0 := by simpa [Metric.mem_ball, Complex.dist_eq] using hw_ball
          have h2 : ‖w‖ ≤ ‖w - x‖ + ‖x‖ := by simpa using norm_add_le (w - x) x
          have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
          simpa [disk, Metric.mem_closedBall, dist_zero_right] using (by linarith : ‖w‖ ≤ 1)
        exact (mem_chord_iff_det2 (pt_phiPlus_ne hq) hw_disk).mp hw_ch
      rw [det2_phiPlus hq w] at hdet0
      have hsin := sin_arccos_pos hq.2.2
      have hproj_eq : proj q.2 (w - x) = q.1 := by nlinarith
      have hq1_lt : q.1 < r0 := by
        have hw1 : ‖w - x‖ < r0 := by simpa [Metric.mem_ball, Complex.dist_eq] using hw_ball
        linarith [proj_le_norm q.2 (w - x)]
      have hqB : q ∈ B := ⟨⟨hq.1, hq1_lt⟩, hq.2.1⟩
      rw [Set.indicator_of_mem hqB, Set.indicator_of_mem hmem', mul_one]
      exact ENNReal.ofReal_le_ofReal (chordDensity_le_of_rad hx hr0_le hq.1 hq1_lt.le)
    · rw [Set.indicator_of_notMem hmem, mul_zero]; exact bot_le
  calc
    ∫⁻ q in U_x x, ENNReal.ofReal (chordDensity x q) * S.indicator (fun _ => (1 : ℝ≥0∞)) (phiPlus x q)
      ≤ ∫⁻ q in U_x x, B.indicator (fun _ => ENNReal.ofReal C) q :=
        setLIntegral_mono' (measurableSet_U_x x) hpt_le
    _ ≤ ∫⁻ q, B.indicator (fun _ => ENNReal.ofReal C) q := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C * volume B := by
        rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), setLIntegral_const]
    _ = ENNReal.ofReal (2 * Real.pi * r0 / (Real.pi ^ 2 * Real.sqrt (1 - ((1 + ‖x‖) / 2) ^ 2))) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_pos.le]
        congr 1; dsimp [C]; ring

private lemma volume_abs_cos_lt_le (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    volume {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | |Real.cos (θ - α)| < ε} ≤
      ENNReal.ofReal (3 * Real.pi * ε) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let m : ℤ := Int.floor (-α / Real.pi)
  let I (d : Fin 3) : Set ℝ :=
    Set.Ioo (α + ((m + (d.val : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 - Real.pi / 2 * ε)
            (α + ((m + (d.val : ℤ) : ℤ) : ℝ) * Real.pi + Real.pi / 2 + Real.pi / 2 * ε)
  have hsub : {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | |Real.cos (θ - α)| < ε} ⊆ ⋃ d : Fin 3, I d := by
    rintro θ ⟨hθ, hcos⟩
    set t := θ - α
    let k : ℤ := Int.floor (t / Real.pi)
    have hk_le : (k : ℝ) * Real.pi ≤ t := by
      have := Int.floor_le (t / Real.pi)
      exact (le_div_iff₀ hpi).mp this
    have hk_lt : t < ((k : ℝ) + 1) * Real.pi := by
      have := Int.lt_floor_add_one (t / Real.pi)
      exact (div_lt_iff₀ hpi).mp this
    have hm_le_k : m ≤ k := Int.floor_mono (div_le_div_of_nonneg_right (by linarith [hθ.1]) hpi.le)
    have hk_le_m2 : k ≤ m + 2 := by
      have hm_lt : -α / Real.pi < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have ht_lt : t / Real.pi < (m : ℝ) + 3 := by
        rw [div_lt_iff₀ hpi]
        have hm1 : -α < ((m : ℝ) + 1) * Real.pi := (div_lt_iff₀ hpi).mp hm_lt
        linarith [hθ.2]
      have hk_lt3 : (k : ℝ) < (m : ℝ) + 3 := lt_of_le_of_lt (Int.floor_le _) ht_lt
      have hk_lt3' : k < m + 3 := by exact_mod_cast hk_lt3
      omega
    let dnat : ℕ := (k - m).toNat
    have hd_lt : dnat < 3 := by omega
    have hk_eq : k = m + (dnat : ℤ) := by omega
    refine mem_iUnion.mpr ⟨⟨dnat, hd_lt⟩, ?_⟩
    set s := t - ((k : ℝ) * Real.pi + Real.pi / 2)
    have hs_abs : |s| ≤ Real.pi / 2 := by
      rw [abs_le]; dsimp [s]; constructor <;> linarith
    have hsin_eq : Real.sin |s| = |Real.cos t| := by
      have h1 : t = s + Real.pi / 2 + (k : ℝ) * Real.pi := by dsimp [s]; ring
      rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        Real.cos_add_pi_div_two, abs_neg]
      rcases le_or_gt 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [(abs_le.mp hs_abs).2]))]
      · rw [abs_of_neg hs0, Real.sin_neg, abs_of_nonpos (by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hs0.le) (by linarith [(abs_le.mp hs_abs).1])
          rw [Real.sin_neg] at this; linarith)]
    have hsin_ge : 2 / Real.pi * |s| ≤ Real.sin |s| :=
      Real.mul_le_sin (abs_nonneg s) hs_abs
    have hs_lt : |s| < Real.pi / 2 * ε := by
      have h1 : 2 / Real.pi * |s| < ε := lt_of_le_of_lt hsin_ge (hsin_eq ▸ hcos)
      have h2 : |s| < ε * (Real.pi / 2) := by
        calc |s| = (Real.pi / 2) * (2 / Real.pi * |s|) := by field_simp [hpi.ne']
        _ < (Real.pi / 2) * ε := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = ε * (Real.pi / 2) := mul_comm _ _
      linarith
    have hs_bounds := abs_lt.mp hs_lt
    simp only [I, Set.mem_Ioo]
    have hk_cast : ((m + (dnat : ℤ) : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq.symm
    rw [hk_cast]
    dsimp [s, t] at hs_bounds
    constructor <;> linarith [hs_bounds.1, hs_bounds.2]
  calc
    volume {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | |Real.cos (θ - α)| < ε}
      ≤ volume (⋃ d : Fin 3, I d) := measure_mono hsub
    _ ≤ ∑ d : Fin 3, volume (I d) := measure_iUnion_fintype_le _ _
    _ = ∑ _d : Fin 3, ENNReal.ofReal (Real.pi * ε) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp [I]; rw [Real.volume_Ioo]; congr 1; ring
    _ = ENNReal.ofReal (3 * Real.pi * ε) := by
        simp [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul]
        ring_nf

theorem chordLaw_hits_two_balls_le {x y : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) 1)
    (hxy : x ≠ y) {r0 : ℝ} (hr0_pos : 0 < r0) (hr0_le : r0 ≤ (1 - ‖x‖) / 2)
    (hr0_y : r0 < 1 - ‖y‖) :
    chordLaw {ab : Angle × Angle | (chord ab.1 ab.2 ∩ Metric.ball x r0).Nonempty ∧
        (chord ab.1 ab.2 ∩ Metric.ball y r0).Nonempty} ≤
      ENNReal.ofReal (6 * Real.pi * r0 ^ 2 /
        (‖y - x‖ * Real.pi ^ 2 * Real.sqrt (1 - ((1 + ‖x‖) / 2) ^ 2))) := by
  let S : Set (Angle × Angle) :=
    {ab | (chord ab.1 ab.2 ∩ Metric.ball x r0).Nonempty ∧
          (chord ab.1 ab.2 ∩ Metric.ball y r0).Nonempty}
  have hsymm : ∀ u v : Angle, S.indicator (fun _ => (1 : ℝ≥0∞)) (v, u) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) (u, v) := by
    intro u v
    have hiff : (v, u) ∈ S ↔ (u, v) ∈ S := by
      simp only [S, mem_ofPred_eq, chord, segment_symm]
    by_cases h : (u, v) ∈ S
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
  have hS_le : chordLaw S ≤ ∫⁻ ab, S.indicator (fun _ => (1 : ℝ≥0∞)) ab ∂chordLaw := by
    have hS_meas : MeasurableSet S :=
      ((isOpen_hits_ball x r0).inter (isOpen_hits_ball y r0)).measurableSet
    rw [← lintegral_indicator_one hS_meas]
    rfl
  refine hS_le.trans ?_
  rw [lintegral_chordLaw_symm hx hsymm]
  have hd_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  let α : ℝ := Complex.arg (y - x)
  have hyx_eq : y - x = ‖y - x‖ • (⟨Real.cos α, Real.sin α⟩ : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (y - x)
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    apply Complex.ext
    · rw [← h]; simp [α, Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
    · rw [← h]; simp [α, Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
  let ε : ℝ := 2 * r0 / ‖y - x‖
  have hε_pos : 0 < ε := by positivity
  let A_ang : Set ℝ := {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | |Real.cos (θ - α)| < ε}
  let B : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) r0 ×ˢ A_ang
  let C : ℝ := 1 / (Real.pi ^ 2 * Real.sqrt (1 - ((1 + ‖x‖) / 2) ^ 2))
  have hC_pos : 0 < C := by
    dsimp [C]
    have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have h1 : 0 < 1 - ((1 + ‖x‖) / 2) ^ 2 := by nlinarith [norm_nonneg x]
    positivity
  have hA_meas : MeasurableSet A_ang :=
    measurableSet_Ioo.inter (isOpen_lt (by fun_prop : Continuous fun θ => |Real.cos (θ - α)|)
      continuous_const).measurableSet
  have hpt_le : ∀ q ∈ U_x x,
      ENNReal.ofReal (chordDensity x q) * S.indicator (fun _ => (1 : ℝ≥0∞)) (phiPlus x q) ≤
        B.indicator (fun _ => ENNReal.ofReal C) q := by
    intro q hq
    by_cases hmem : phiPlus x q ∈ S
    · have hmem' := hmem
      rcases hmem with ⟨⟨wx, hwx_ch, hwx_ball⟩, ⟨wy, hwy_ch, hwy_ball⟩⟩
      have hwx_disk : wx ∈ disk := by
        have h1 : ‖wx - x‖ < r0 := by simpa [Metric.mem_ball, Complex.dist_eq] using hwx_ball
        have h2 : ‖wx‖ ≤ ‖wx - x‖ + ‖x‖ := by simpa using norm_add_le (wx - x) x
        have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        simpa [disk, Metric.mem_closedBall, dist_zero_right] using (by linarith : ‖wx‖ ≤ 1)
      have hwy_disk : wy ∈ disk := by
        have h1 : ‖wy - y‖ < r0 := by simpa [Metric.mem_ball, Complex.dist_eq] using hwy_ball
        have h2 : ‖wy‖ ≤ ‖wy - y‖ + ‖y‖ := by simpa using norm_add_le (wy - y) y
        simpa [disk, Metric.mem_closedBall, dist_zero_right] using (by linarith : ‖wy‖ ≤ 1)
      have hdetx := (mem_chord_iff_det2 (pt_phiPlus_ne hq) hwx_disk).mp hwx_ch
      have hdety := (mem_chord_iff_det2 (pt_phiPlus_ne hq) hwy_disk).mp hwy_ch
      rw [det2_phiPlus hq wx] at hdetx
      rw [det2_phiPlus hq wy] at hdety
      have hsin := sin_arccos_pos hq.2.2
      have hpx : proj q.2 (wx - x) = q.1 := by nlinarith
      have hpy : proj q.2 (wy - x) = q.1 := by nlinarith
      have hq1_lt : q.1 < r0 := by
        have h1 : ‖wx - x‖ < r0 := by simpa [Metric.mem_ball, Complex.dist_eq] using hwx_ball
        linarith [proj_le_norm q.2 (wx - x)]
      have hcos_lt : |Real.cos (q.2 - α)| < ε := by
        have hproj_yx : proj q.2 (y - x) = ‖y - x‖ * Real.cos (q.2 - α) := by
          conv_lhs => rw [hyx_eq, proj_real_smul]
          unfold proj; rw [Real.cos_sub]; ring
        have hwy_sub : proj q.2 (y - x) = q.1 - proj q.2 (wy - y) := by
          have : y - x = (wy - x) - (wy - y) := by ring
          rw [this, proj_sub, hpy]
        have habs_wy : |proj q.2 (wy - y)| < r0 := by
          have h1 : ‖wy - y‖ < r0 := by simpa [Metric.mem_ball, Complex.dist_eq] using hwy_ball
          exact lt_of_le_of_lt (abs_proj_le_norm _ _) h1
        have habs_yx : |proj q.2 (y - x)| < 2 * r0 := by
          rw [hwy_sub]
          calc |q.1 - proj q.2 (wy - y)| ≤ |q.1| + |proj q.2 (wy - y)| := abs_sub _ _
          _ < r0 + r0 := add_lt_add (by rw [abs_of_pos hq.1]; exact hq1_lt) habs_wy
          _ = 2 * r0 := by ring
        rw [hproj_yx, abs_mul, abs_of_pos hd_pos] at habs_yx
        dsimp [ε]; rwa [lt_div_iff₀ hd_pos, mul_comm]
      have hqB : q ∈ B := ⟨⟨hq.1, hq1_lt⟩, ⟨hq.2.1, hcos_lt⟩⟩
      rw [Set.indicator_of_mem hqB, Set.indicator_of_mem hmem', mul_one]
      exact ENNReal.ofReal_le_ofReal (chordDensity_le_of_rad hx hr0_le hq.1 hq1_lt.le)
    · rw [Set.indicator_of_notMem hmem, mul_zero]; exact bot_le
  calc
    ∫⁻ q in U_x x, ENNReal.ofReal (chordDensity x q) * S.indicator (fun _ => (1 : ℝ≥0∞)) (phiPlus x q)
      ≤ ∫⁻ q in U_x x, B.indicator (fun _ => ENNReal.ofReal C) q :=
        setLIntegral_mono' (measurableSet_U_x x) hpt_le
    _ ≤ ∫⁻ q, B.indicator (fun _ => ENNReal.ofReal C) q := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C * volume B := by
        rw [lintegral_indicator (measurableSet_Ioo.prod hA_meas), setLIntegral_const]
    _ = ENNReal.ofReal C * (ENNReal.ofReal r0 * volume A_ang) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal r0 * ENNReal.ofReal (3 * Real.pi * ε)) := by
        gcongr; exact volume_abs_cos_lt_le α hε_pos
    _ = ENNReal.ofReal (6 * Real.pi * r0 ^ 2 /
          (‖y - x‖ * Real.pi ^ 2 * Real.sqrt (1 - ((1 + ‖x‖) / 2) ^ 2))) := by
        rw [← ENNReal.ofReal_mul hr0_pos.le, ← ENNReal.ofReal_mul hC_pos.le]
        congr 1; dsimp [C, ε]; field_simp [hd_pos.ne']; ring

-- ============================================================
-- Part 3a: localProb defs, Normalization from pointwise limit,
--          and 2D Polygon Redundancy Lemma
-- ============================================================

private def cell {j : ℕ} (x : Fin j → ℝ × ℝ) : Set ℂ :=
  ⋂ m : Fin j, {z : ℂ | proj (x m).2 z ≤ (x m).1}

private def valid {j : ℕ} (x : Fin j → ℝ × ℝ) : Prop :=
  Bornology.IsBounded (cell x) ∧
  ∀ m : Fin j, ∃ s : ℚ, ∀ k : Fin j, k ≠ m →
    ((x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2) * Real.cos (x k).2 +
    ((x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2) * Real.sin (x k).2 < (x k).1

private def suppFun (P : Set ℂ) (θ : ℝ) : ℝ :=
  sSup (proj θ '' P)

private def D1 : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)

private def domain (j : ℕ) : Set (Fin j → ℝ × ℝ) :=
  Set.pi Set.univ (fun _ => D1)

private def localProbENN (f : ℝ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  (j.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ x : Fin j → ℝ × ℝ in domain j,
      if valid x then
        (∏ m : Fin j, ENNReal.ofReal (f (x m).2)) *
        ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * suppFun (cell x) θ))
      else 0

private def localProb (f : ℝ → ℝ) (j : ℕ) : ℝ := (localProbENN f j).toReal

private def rad (r ψ : ℝ) : ℝ :=
  1 / (Real.pi ^ 2 * Real.sqrt (1 - r ^ 2 * Real.cos ψ ^ 2))

private def radAt (x : ℂ) (θ : ℝ) : ℝ :=
  1 / (Real.pi ^ 2 * Real.sqrt (1 - (proj θ x) ^ 2))


private lemma measurableSet_event_pt (hmeas : ∀ n j : ℕ, MeasurableSet {p : (Fin n → Angle × Angle) × ℂ | ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F}) (n j : ℕ) (x : ℂ) :
    MeasurableSet {c : Fin n → Angle × Angle | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F} := by
  have hpre : {c : Fin n → Angle × Angle | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F} =
      (fun c => (c, x)) ⁻¹' {p : (Fin n → Angle × Angle) × ℂ |
        ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F} := rfl
  rw [hpre]
  exact (hmeas n j).preimage (measurable_id.prodMk measurable_const)

private lemma event_pt_pairwise_disjoint (n : ℕ) (x : ℂ) :
    Pairwise fun j1 j2 : ℕ =>
      Disjoint {c : Fin n → Angle × Angle | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j1 F}
               {c : Fin n → Angle × Angle | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j2 F} := by
  intro j1 j2 hne
  rw [Set.disjoint_left]
  rintro c ⟨F, hxF, _, hF⟩ ⟨G, hxG, _, hG⟩
  obtain ⟨u, _, hu⟩ := F.property
  obtain ⟨v, _, hv⟩ := G.property
  have hFG : F = G := Subtype.ext (by
    rw [hu] at hxF ⊢; rw [hv] at hxG ⊢
    exact (connectedComponentIn_eq hxF).trans (connectedComponentIn_eq hxG).symm)
  subst hFG
  exact hne (hF.symm.trans hG)

private theorem thm_sum_of_pt
    (hmeas : ∀ n j : ℕ, MeasurableSet {p : (Fin n → Angle × Angle) × ℂ | ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F})
    (hpt : ∀ j : ℕ, ∀ x ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n : ℕ =>
        (configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}).toReal)
        atTop (𝓝 (localProb (rad ‖x‖) j))) :
    ∀ r ∈ Set.Ico (0 : ℝ) 1, HasSum (fun j : ℕ => localProb (rad r) j) 1 := by
  intro r hr
  let x : ℂ := (r : ℂ)
  have hx_norm : ‖x‖ = r := by simp [x, Real.norm_of_nonneg hr.1]
  have hx : x ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, hx_norm] using hr.2
  have hnonneg : ∀ j : ℕ, 0 ≤ localProb (rad r) j := fun _ => ENNReal.toReal_nonneg
  have hpt_r : ∀ j : ℕ, Tendsto (fun n : ℕ =>
      (configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}).toReal)
      atTop (𝓝 (localProb (rad r) j)) := by
    intro j; simpa [hx_norm] using hpt j x hx
  have hsum_le_one : ∀ M : ℕ, ∑ j ∈ Finset.range M, localProb (rad r) j ≤ 1 := by
    intro M
    have ht : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range M,
        (configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}).toReal)
        atTop (𝓝 (∑ j ∈ Finset.range M, localProb (rad r) j)) :=
      tendsto_finsetSum _ fun j _ => hpt_r j
    refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have := configLaw_prob n
    rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
    rw [← measure_biUnion_finset (fun j1 _ j2 _ hne => event_pt_pairwise_disjoint n x hne)
      (fun j _ => measurableSet_event_pt hmeas n j x)]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using prob_le_one)
  have hsumm : Summable (fun j : ℕ => localProb (rad r) j) :=
    summable_of_sum_range_le hnonneg hsum_le_one
  have htsum_le : ∑' j : ℕ, localProb (rad r) j ≤ 1 :=
    hsumm.tsum_le_of_sum_range_le hsum_le_one
  have htsum_ge : 1 ≤ ∑' j : ℕ, localProb (rad r) j := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpi : 0 < Real.pi := Real.pi_pos
    let R : ℝ := 9 * Real.pi * (Real.log (12 / ε) + 1)
    have hlog_pos : 0 < Real.log (12 / ε) + 1 ∨ Real.log (12 / ε) + 1 ≤ 0 := lt_or_ge _ _
    let R0 : ℝ := max 1 R
    have hR0_pos : 0 < R0 := lt_of_lt_of_le (by norm_num) (le_max_left 1 R)
    have hexp_lt : 6 * Real.exp (-R0 / (9 * Real.pi)) < ε / 2 := by
      have h1 : R ≤ R0 := le_max_right 1 R
      have h2 : -R0 / (9 * Real.pi) ≤ -(Real.log (12 / ε) + 1) := by
        have hRdiv : R / (9 * Real.pi) = Real.log (12 / ε) + 1 := by
          dsimp [R]; field_simp [hpi.ne']
        have hdiv : R / (9 * Real.pi) ≤ R0 / (9 * Real.pi) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        rw [neg_div]; linarith
      have h3 : Real.exp (-R0 / (9 * Real.pi)) < Real.exp (-Real.log (12 / ε)) := by
        exact Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h3
      linarith
    let C : ℝ := 2 * Real.pi / (Real.pi ^ 2 * Real.sqrt (1 - ((1 + r) / 2) ^ 2))
    have hC_pos : 0 < C := by
      dsimp [C]
      have h1 : 0 < 1 - ((1 + r) / 2) ^ 2 := by nlinarith [hr.1, hr.2]
      positivity
    let M : ℕ := Nat.ceil (2 * C * R0 / ε) + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hMarkov_lt : C * R0 / (M : ℝ) < ε / 2 := by
      have hle : 2 * C * R0 / ε < (M : ℝ) := by
        have := Nat.le_ceil (2 * C * R0 / ε)
        dsimp [M]; push_cast; linarith
      rw [div_lt_iff₀ hM_pos]
      have h2 : 2 * C * R0 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hle
      linarith
    have hsum_M_ge : 1 - ε ≤ ∑ j ∈ Finset.range M, localProb (rad r) j := by
      have ht : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range M,
          (configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}).toReal)
          atTop (𝓝 (∑ j ∈ Finset.range M, localProb (rad r) j)) :=
        tendsto_finsetSum _ fun j _ => hpt_r j
      refine ge_of_tendsto ht ?_
      rw [Filter.eventually_atTop]
      refine ⟨Nat.ceil (2 * R0 / (1 - r)) + 1, fun n hn => ?_⟩
      have := chordLaw_prob
      have := configLaw_prob n
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
        exact_mod_cast (by omega : 0 < n)
      have hRn_lt : R0 / (n : ℝ) < (1 - r) / 2 := by
        have h1 : 2 * R0 / (1 - r) < (n : ℝ) := by
          have := Nat.le_ceil (2 * R0 / (1 - r))
          have hn' : (Nat.ceil (2 * R0 / (1 - r)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have h2 : 2 * R0 < (n : ℝ) * (1 - r) := (div_lt_iff₀ (by linarith [hr.2])).mp h1
        rw [div_lt_iff₀ hn_pos]; linarith
      let r0 : ℝ := R0 / (3 * (n : ℝ))
      have hr0_pos : 0 < r0 := by positivity
      have hr0_3 : 3 * r0 = R0 / (n : ℝ) := by dsimp [r0]; field_simp [hn_pos.ne']
      have hr0_lt : 3 * r0 < 1 - ‖x‖ := by rw [hr0_3, hx_norm]; linarith [hr.2]
      let B1 : Set (Fin n → Angle × Angle) :=
        {c | ¬ (∃ F : Face c, x ∈ F.val ∧ IsInner F ∧ closure F.val ⊆ Metric.ball x (R0 / (n : ℝ)))}
      have hB1_le : configLaw n B1 ≤ 6 * ENNReal.ofReal (Real.exp (-R0 / (9 * Real.pi))) := by
        have h := prob_not_contained_in_ball_le hx n hr0_pos hr0_lt
        rw [hr0_3] at h
        refine h.trans_eq ?_
        have hexp_eq : -(n : ℝ) * (r0 / (3 * Real.pi)) = -R0 / (9 * Real.pi) := by
          dsimp [r0]; field_simp [hn_pos.ne', hpi.ne']; ring
        rw [hexp_eq]
      let Shit : Set (Angle × Angle) := {ab | (chord ab.1 ab.2 ∩ Metric.ball x (R0 / (n : ℝ))).Nonempty}
      have hShit_meas : MeasurableSet Shit := (isOpen_hits_ball x (R0 / (n : ℝ))).measurableSet
      let N (c : Fin n → Angle × Angle) : ℕ := (Finset.univ.filter fun i : Fin n => c i ∈ Shit).card
      let B2 : Set (Fin n → Angle × Angle) := {c | M ≤ N c}
      have hN_sum : ∀ c, (N c : ℝ≥0∞) = ∑ i : Fin n, Shit.indicator (fun _ => (1 : ℝ≥0∞)) (c i) := by
        intro c
        simp only [N, Set.indicator, Finset.sum_boole]
      have hB2_le : configLaw n B2 ≤ ENNReal.ofReal (C * R0 / (M : ℝ)) := by
        have hmarkov : (M : ℝ≥0∞) * configLaw n B2 ≤ ∫⁻ c, (N c : ℝ≥0∞) ∂configLaw n := by
          have hmeas_N : Measurable (fun c : Fin n → Angle × Angle => (N c : ℝ≥0∞)) := by
            simp_rw [hN_sum]
            refine Finset.measurable_sum _ fun i _ => ?_
            exact (measurable_const.indicator hShit_meas).comp (measurable_pi_apply i)
          have hsub : B2 ⊆ {c | (M : ℝ≥0∞) ≤ (N c : ℝ≥0∞)} := fun c hc => by exact_mod_cast hc
          exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
            (mul_meas_ge_le_lintegral₀ hmeas_N.aemeasurable _)
        have hE : ∫⁻ c, (N c : ℝ≥0∞) ∂configLaw n = (n : ℝ≥0∞) * chordLaw Shit := by
          simp_rw [hN_sum]
          rw [lintegral_finsetSum Finset.univ (fun i _ =>
            show Measurable (fun c : Fin n → Angle × Angle => Shit.indicator (fun _ => (1 : ℝ≥0∞)) (c i)) from
              (measurable_const.indicator hShit_meas).comp (measurable_pi_apply i))]
          have hterm : ∀ i : Fin n,
              ∫⁻ c, Shit.indicator (fun _ => (1 : ℝ≥0∞)) (c i) ∂configLaw n = chordLaw Shit := by
            intro i
            have hset : {c : Fin n → Angle × Angle | c i ∈ Shit} =
                Set.pi Set.univ (fun k => if k = i then Shit else Set.univ) := by ext c; simp
            have hmeas_ci : MeasurableSet {c : Fin n → Angle × Angle | c i ∈ Shit} :=
              hShit_meas.preimage (measurable_pi_apply i)
            have hind : (fun c : Fin n → Angle × Angle => Shit.indicator (fun _ => (1 : ℝ≥0∞)) (c i)) =
                {c | c i ∈ Shit}.indicator (fun _ => (1 : ℝ≥0∞)) := by
              ext c; by_cases h : c i ∈ Shit <;> simp [h]
            rw [hind, show {c : Fin n → Angle × Angle | c i ∈ Shit}.indicator (fun _ => (1 : ℝ≥0∞)) =
                {c : Fin n → Angle × Angle | c i ∈ Shit}.indicator 1 from rfl,
              lintegral_indicator_one hmeas_ci, hset, configLaw, Measure.pi_pi]
            have hprod : ∏ k : Fin n, chordLaw (if k = i then Shit else Set.univ) = chordLaw Shit := by
              rw [Finset.prod_eq_single i]
              · simp
              · intro k _ hki; simp [hki]
              · intro h; exact absurd (Finset.mem_univ i) h
            exact hprod
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hShit_le : chordLaw Shit ≤ ENNReal.ofReal (C * (R0 / (n : ℝ))) := by
          have h := chordLaw_hits_ball_le hx (by positivity : 0 < R0 / (n : ℝ))
            (by rw [hx_norm]; exact hRn_lt.le)
          refine h.trans_eq ?_
          congr 1; dsimp [C]; rw [hx_norm]; ring
        have hE_le : ∫⁻ c, (N c : ℝ≥0∞) ∂configLaw n ≤ ENNReal.ofReal (C * R0) := by
          rw [hE]
          calc (n : ℝ≥0∞) * chordLaw Shit
            ≤ ENNReal.ofReal (n : ℝ) * ENNReal.ofReal (C * (R0 / (n : ℝ))) := by
                rw [ENNReal.ofReal_natCast]; gcongr
          _ = ENNReal.ofReal ((n : ℝ) * (C * (R0 / (n : ℝ)))) :=
                (ENNReal.ofReal_mul hn_pos.le).symm
          _ = ENNReal.ofReal (C * R0) := by congr 1; field_simp [hn_pos.ne']
        have hle_mul : ENNReal.ofReal (M : ℝ) * configLaw n B2 ≤ ENNReal.ofReal (C * R0) := by
          rw [ENNReal.ofReal_natCast]; exact hmarkov.trans hE_le
        rw [ENNReal.ofReal_div_of_pos hM_pos]
        exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hM_pos).ne')
          (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hle_mul)
      let U : Set (Fin n → Angle × Angle) :=
        ⋃ j ∈ Finset.range M, {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}
      have hU_meas : MeasurableSet U :=
        Finset.measurableSet_biUnion _ fun j _ => measurableSet_event_pt hmeas n j x
      have hcompl_sub : Uᶜ ⊆ B1 ∪ B2 := by
        intro c hc
        by_contra hnot
        simp only [mem_union, not_or] at hnot
        rcases hnot with ⟨h1, h2⟩
        simp only [B1, mem_ofPred_eq, not_not] at h1
        simp only [B2, mem_ofPred_eq, not_le] at h2
        rcases h1 with ⟨F, hxF, hInner, hclos⟩
        have hcard_le : sideCount c F ≤ N c := by
          rw [sideCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine Finset.card_le_card fun i hi => ?_
          have hsup : supportsEdge c i F.val := (Finset.mem_filter.mp hi).2
          rcases hsup with ⟨w1, _, _, hseg⟩
          have hw1 := hseg (left_mem_segment ℝ w1 _)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨w1, hw1.1, hclos hw1.2⟩⟩
        have hlt : sideCount c F < M := lt_of_le_of_lt hcard_le h2
        exact hc (mem_iUnion₂.mpr ⟨sideCount c F, Finset.mem_range.mpr hlt, ⟨F, hxF, hInner, rfl⟩⟩)
      have hsum_eq : ∑ j ∈ Finset.range M,
          (configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}).toReal =
          (configLaw n U).toReal := by
        rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _),
          ← measure_biUnion_finset (fun j1 _ j2 _ hne => event_pt_pairwise_disjoint n x hne)
            (fun j _ => measurableSet_event_pt hmeas n j x)]
      rw [hsum_eq]
      have hcompl_le : (configLaw n Uᶜ).toReal ≤ ε := by
        have h1 : configLaw n Uᶜ ≤ configLaw n B1 + configLaw n B2 :=
          (measure_mono hcompl_sub).trans (measure_union_le _ _)
        have h2 : configLaw n Uᶜ ≤
            ENNReal.ofReal (6 * Real.exp (-R0 / (9 * Real.pi)) + C * R0 / (M : ℝ)) := by
          refine h1.trans ((add_le_add hB1_le hB2_le).trans_eq ?_)
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
          norm_num
        have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
        rw [ENNReal.toReal_ofReal (by positivity)] at h3
        linarith
      have h1_le : (1 : ℝ) = (configLaw n U).toReal + (configLaw n Uᶜ).toReal := by
        have hadd := measure_add_measure_compl hU_meas (μ := configLaw n)
        rw [measure_univ] at hadd
        have hto := congrArg ENNReal.toReal hadd
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
        exact hto.symm
      linarith
    have hle_tsum : ∑ j ∈ Finset.range M, localProb (rad r) j ≤ ∑' j : ℕ, localProb (rad r) j :=
      hsumm.sum_le_tsum (Finset.range M) (fun j _ => hnonneg j)
    linarith
  have htsum_eq : ∑' j : ℕ, localProb (rad r) j = 1 := le_antisymm htsum_le htsum_ge
  exact htsum_eq ▸ hsumm.hasSum


private lemma pt_add_eq_mul (a b : Angle) : pt (a + b) = pt a * pt b := by
  unfold pt
  rw [AddCircle.toCircle_add, Circle.coe_mul]

private lemma det2_mul_unit {ζ : ℂ} (hζ : ζ.re ^ 2 + ζ.im ^ 2 = 1) (u v : ℂ) :
    det2 (ζ * u) (ζ * v) = det2 u v := by
  unfold det2
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination (u.re * v.im - u.im * v.re) * hζ

theorem configLaw_rot_eq (hmeas : ∀ n j : ℕ, MeasurableSet {p : (Fin n → Angle × Angle) × ℂ | ∃ F : Face p.1, p.2 ∈ F.val ∧ IsKGon p.1 j F}) (n j : ℕ) {x : ℂ} :
    configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F} =
    configLaw n {c | ∃ F : Face c, (‖x‖ : ℂ) ∈ F.val ∧ IsKGon c j F} := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  let α : Angle := ((-(Complex.arg x) / (2 * Real.pi) : ℝ) : Angle)
  have hζ_eq : pt α = Complex.exp ((-(Complex.arg x) : ℝ) * Complex.I) := by
    unfold pt α
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    congr 1
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have : 2 * Real.pi * (-(Complex.arg x) / (2 * Real.pi)) = -(Complex.arg x) := by
      field_simp [hpi]
    rw [this]
  have hζ_norm_sq : (pt α).re ^ 2 + (pt α).im ^ 2 = 1 := norm_sq_pt α
  have hζ_norm : ‖pt α‖ = 1 := norm_pt α
  have hζ_ne0 : pt α ≠ 0 := by intro h; rw [h, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hζ_x : pt α * x = (‖x‖ : ℂ) := by
    rw [hζ_eq]
    have h := Complex.norm_mul_exp_arg_mul_I x
    calc Complex.exp ((-(Complex.arg x) : ℝ) * Complex.I) * x
      = Complex.exp ((-(Complex.arg x) : ℝ) * Complex.I) *
          ((‖x‖ : ℂ) * Complex.exp ((Complex.arg x : ℂ) * Complex.I)) := by rw [h]
    _ = (‖x‖ : ℂ) * (Complex.exp (-(Complex.arg x : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg x : ℂ) * Complex.I)) := by push_cast; ring
    _ = (‖x‖ : ℂ) := by rw [← Complex.exp_add]; simp
  let rot1 : Angle × Angle → Angle × Angle := fun ab => (ab.1 + α, ab.2 + α)
  let rotN : (Fin n → Angle × Angle) → (Fin n → Angle × Angle) := fun c i => rot1 (c i)
  have hmp1 : MeasurePreserving rot1 chordLaw chordLaw := by
    unfold chordLaw rot1
    have h1 : MeasurePreserving (fun a : Angle => a + α) (AddCircle.haarAddCircle (T := 1))
        (AddCircle.haarAddCircle (T := 1)) := measurePreserving_add_right _ α
    exact h1.prod h1
  have hmpN : MeasurePreserving rotN (configLaw n) (configLaw n) := by
    have := chordLaw_prob
    have hrot_meas : Measurable rotN :=
      measurable_pi_lambda _ fun i => hmp1.measurable.comp (measurable_pi_apply i)
    refine ⟨hrot_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hrot_meas (MeasurableSet.univ_pi hs)]
    have hpre_pi : rotN ⁻¹' Set.pi Set.univ s = Set.pi Set.univ (fun i => rot1 ⁻¹' s i) := by
      ext c; simp [rotN]
    rw [hpre_pi, configLaw, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => hmp1.measure_preimage (hs i).nullMeasurableSet
  have hdet_rot : ∀ c (i : Fin n) (w : ℂ), chordDet (rotN c) i (pt α * w) = chordDet c i w := by
    intro c i w
    unfold chordDet rotN rot1
    simp only [pt_add_eq_mul, mul_comm _ (pt α), ← mul_sub]
    exact det2_mul_unit hζ_norm_sq _ _
  have hpre : rotN ⁻¹' {c | ∃ F : Face c, (‖x‖ : ℂ) ∈ F.val ∧ IsKGon c j F} =
      {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F} := by
    ext c
    simp only [mem_preimage, mem_ofPred_eq]
    have hpt_ne_iff : ∀ i : Fin n, pt ((rotN c) i).1 ≠ pt ((rotN c) i).2 ↔ pt (c i).1 ≠ pt (c i).2 := by
      intro i; simp [rotN, rot1, pt_add_eq_mul, mul_left_inj' hζ_ne0]
    have hpoly_iff : ∀ w : ℂ, pt α * w ∈ polyClosed (rotN c) (‖x‖ : ℂ) ↔ w ∈ polyClosed c x := by
      intro w
      simp only [polyClosed, mem_ofPred_eq, ← hζ_x, hdet_rot, hpt_ne_iff]
    have hinner_iff : (∃ F : Face (rotN c), (‖x‖ : ℂ) ∈ F.val ∧ IsInner F) ↔
        (∃ F : Face c, x ∈ F.val ∧ IsInner F) := by
      rw [exists_inner_face_iff, exists_inner_face_iff]
      simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
      refine and_congr Iff.rfl (and_congr ?_ ?_)
      · constructor <;> intro h i hne
        · have := h i ((hpt_ne_iff i).mpr hne); rw [← hζ_x, hdet_rot] at this; exact this
        · rw [← hζ_x, hdet_rot]; exact h i ((hpt_ne_iff i).mp hne)
      · constructor
        · intro h w hw
          have hmem : pt α * w ∈ polyClosed (rotN c) (‖x‖ : ℂ) := (hpoly_iff w).mpr hw
          have hlt := h hmem
          simpa [Metric.mem_ball, dist_zero_right, norm_mul, hζ_norm] using hlt
        · intro h w hw
          have hw' : (pt α)⁻¹ * w ∈ polyClosed c x := by
            rw [← hpoly_iff, mul_inv_cancel_left₀ hζ_ne0]; exact hw
          have hlt : ‖(pt α)⁻¹ * w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using h hw'
          simpa [Metric.mem_ball, dist_zero_right, norm_mul, hζ_norm] using hlt
    constructor
    · rintro ⟨F', hxF', hInner', hcard'⟩
      obtain ⟨F, hxF, hInner⟩ := hinner_iff.mp ⟨F', hxF', hInner'⟩
      refine ⟨F, hxF, hInner, ?_⟩
      have hsup_iff : ∀ i : Fin n, supportsEdge (rotN c) i F'.val ↔ supportsEdge c i F.val := by
        intro i
        rw [supportsEdge_iff_rat hxF' hInner' i, supportsEdge_iff_rat hxF hInner i, hpt_ne_iff i]
        refine and_congr Iff.rfl (exists_congr fun s1 => exists_congr fun s2 =>
          and_congr Iff.rfl (and_congr ?_ ?_))
        · have heq : (1 - (s1 : ℝ)) • pt (rotN c i).1 + (s1 : ℝ) • pt (rotN c i).2 =
              pt α * ((1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2) := by
            simp only [rotN, rot1, pt_add_eq_mul, Complex.real_smul]; ring
          rw [heq]; exact hpoly_iff _
        · have heq : (1 - (s2 : ℝ)) • pt (rotN c i).1 + (s2 : ℝ) • pt (rotN c i).2 =
              pt α * ((1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2) := by
            simp only [rotN, rot1, pt_add_eq_mul, Complex.real_smul]; ring
          rw [heq]; exact hpoly_iff _
      have heq_card : sideCount c F = sideCount (rotN c) F' := by
        unfold sideCount
        exact Nat.card_congr (Equiv.subtypeEquivRight fun i => (hsup_iff i).symm)
      rw [heq_card]; exact hcard'
    · rintro ⟨F, hxF, hInner, hcard⟩
      obtain ⟨F', hxF', hInner'⟩ := hinner_iff.mpr ⟨F, hxF, hInner⟩
      refine ⟨F', hxF', hInner', ?_⟩
      have hsup_iff : ∀ i : Fin n, supportsEdge (rotN c) i F'.val ↔ supportsEdge c i F.val := by
        intro i
        rw [supportsEdge_iff_rat hxF' hInner' i, supportsEdge_iff_rat hxF hInner i, hpt_ne_iff i]
        refine and_congr Iff.rfl (exists_congr fun s1 => exists_congr fun s2 =>
          and_congr Iff.rfl (and_congr ?_ ?_))
        · have heq : (1 - (s1 : ℝ)) • pt (rotN c i).1 + (s1 : ℝ) • pt (rotN c i).2 =
              pt α * ((1 - (s1 : ℝ)) • pt (c i).1 + (s1 : ℝ) • pt (c i).2) := by
            simp only [rotN, rot1, pt_add_eq_mul, Complex.real_smul]; ring
          rw [heq]; exact hpoly_iff _
        · have heq : (1 - (s2 : ℝ)) • pt (rotN c i).1 + (s2 : ℝ) • pt (rotN c i).2 =
              pt α * ((1 - (s2 : ℝ)) • pt (c i).1 + (s2 : ℝ) • pt (c i).2) := by
            simp only [rotN, rot1, pt_add_eq_mul, Complex.real_smul]; ring
          rw [heq]; exact hpoly_iff _
      have heq_card : sideCount (rotN c) F' = sideCount c F := by
        unfold sideCount
        exact Nat.card_congr (Equiv.subtypeEquivRight hsup_iff)
      rw [heq_card]; exact hcard
  rw [← hpre, hmpN.measure_preimage (measurableSet_event_pt hmeas n j (‖x‖ : ℂ)).nullMeasurableSet]


end Helpers

theorem main : H1 → H2 → OMA.R_mo_481060_R2_H1_R1.H1 := by
  rintro hmeas ⟨hpt, hpair⟩
  have hlp : ∀ (a : ℝ) (j : ℕ),
      ((j.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ x : Fin j → ℝ × ℝ in univ.pi (fun _ => Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (2 * Real.pi)),
          if Bornology.IsBounded (⋂ m : Fin j, {z : ℂ | z.re * Real.cos (x m).2 + z.im * Real.sin (x m).2 ≤ (x m).1}) ∧
            ∀ m : Fin j, ∃ s : ℚ, ∀ k : Fin j, k ≠ m →
              ((x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2) * Real.cos (x k).2 +
              ((x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2) * Real.sin (x k).2 < (x k).1 then
            (∏ m : Fin j, ENNReal.ofReal (1 / (Real.pi ^ 2 * Real.sqrt (1 - a ^ 2 * Real.cos (x m).2 ^ 2)))) *
            ENNReal.ofReal (Real.exp (- ∫ θ in (0 : ℝ)..(2 * Real.pi),
              1 / (Real.pi ^ 2 * Real.sqrt (1 - a ^ 2 * Real.cos θ ^ 2)) *
                sSup ((fun z : ℂ => z.re * Real.cos θ + z.im * Real.sin θ) ''
                  ⋂ m : Fin j, {z : ℂ | z.re * Real.cos (x m).2 + z.im * Real.sin (x m).2 ≤ (x m).1})))
          else 0).toReal =
      localProb (rad a) j := by
    intro a j
    unfold localProb localProbENN domain D1 rad
    congr 2
    refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioi.prod measurableSet_Ioo) fun x _ => ?_
    have hv_iff : (Bornology.IsBounded (⋂ m : Fin j, {z : ℂ | z.re * Real.cos (x m).2 + z.im * Real.sin (x m).2 ≤ (x m).1}) ∧
        ∀ m : Fin j, ∃ s : ℚ, ∀ k : Fin j, k ≠ m →
          ((x m).1 * Real.cos (x m).2 - (s : ℝ) * Real.sin (x m).2) * Real.cos (x k).2 +
          ((x m).1 * Real.sin (x m).2 + (s : ℝ) * Real.cos (x m).2) * Real.sin (x k).2 < (x k).1) ↔ valid x := Iff.rfl
    by_cases hv : valid x
    · rw [if_pos (hv_iff.mpr hv), if_pos hv]; rfl
    · rw [if_neg (mt hv_iff.mp hv), if_neg hv]
  have hpt' : ∀ j : ℕ, ∀ x ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun n : ℕ =>
        (configLaw n {c | ∃ F : Face c, x ∈ F.val ∧ IsKGon c j F}).toReal)
        atTop (𝓝 (localProb (rad ‖x‖) j)) := by
    intro j x hx
    have h := hpt j x hx
    dsimp only at h
    rw [hlp ‖x‖ j] at h
    exact h
  have hsum := thm_sum_of_pt hmeas hpt'
  refine ⟨hmeas, ?_, ?_, ?_⟩
  · intro j x hx
    dsimp only
    rw [hlp ‖x‖ j]
    exact hpt' j x hx
  · intro j hj x hx y hy hxy
    have h := hpair j hj x hx y hy hxy
    dsimp only at h ⊢
    rw [hlp ‖x‖ j, hlp ‖y‖ j] at h ⊢
    exact h
  · intro r hr
    dsimp only
    have hfun : (fun j : ℕ => _) = (fun j : ℕ => localProb (rad r) j) :=
      funext fun j => hlp r j
    rw [hfun]
    exact hsum r hr

end OMA.R_mo_481060_R2_H1_R1_H1_R1

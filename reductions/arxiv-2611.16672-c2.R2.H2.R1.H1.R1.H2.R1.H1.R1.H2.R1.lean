import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

/-!
# Separating the fixed radial profile from the varying width

Off the axis, write the radial coordinate as a function of width divided
by length. Its secant slope from the join is continuous across the join.

Write the displacement as a dilate of a single compactly supported smooth
map on the unit ball. Comparing two dilates gives a Lipschitz estimate
even when one width vanishes. The width controls distance to the rim only
on the base. We transfer that estimate to the whole closed tube and use
the identity map on the open exterior.
-/

namespace OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Set Filter
open scoped Topology ContDiff Classical
open OMA.S_arxiv_2611_16672_c2

noncomputable section

/-- Smoothness of the fixed multiplier in the squared radius.
The quotient takes value zero on the negative half-line and at zero. -/
def H1 : Prop :=
  let φ : ℝ → ℝ := fun u =>
    if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0
  ContDiff ℝ ∞ (fun t : ℝ => φ (Real.sqrt t) / Real.sqrt t)

/-- A local chain rule estimate for a smooth displacement at positive scale.
Only bounded inputs and normalized arguments in the unit ball occur.
No information about the zero set of the scale is required. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P : Space n →ᵃ[ℝ] Space n) (ρ : Space n → ℝ) (F : Space n → Space n),
    ContDiff ℝ ∞ F →
    (∀ x, 0 < ρ x → ContDiffAt ℝ ∞ ρ x) →
    (∀ k : ℕ, ∃ C : ℝ, ∀ x, 0 < ρ x → ‖iteratedFDeriv ℝ k ρ x‖ ≤ C) →
    let T := fun x => x + ρ (P x) • F ((ρ (P x))⁻¹ • (x - P x))
    ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ, ∀ y, ‖y‖ ≤ R → 0 < ρ (P y) → ‖y - P y‖ ≤ ρ (P y) →
      ‖iteratedFDeriv ℝ k T y‖ * ρ (P y) ^ (k + 1) ≤ C

/-- Definability of the displacement formula on a finite polyhedron.
This only requires the graph of the width and real field operations with exp. -/
def H3 : Prop :=
  ∀ (n : ℕ) (K : OMA.S_arxiv_2611_16672_c2.Complex n), K.faces.Finite →
    ∀ (P : Space n →ᵃ[ℝ] Space n) (ρ : Space n → ℝ),
    DefinableGraph true univ (fun x : (univ : Set (Space n)) => fun _ : Fin 1 => ρ x.val) →
    let φ : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0
    let d := fun v : Space n => Real.sqrt (∑ i, (v i) ^ 2)
    let F := fun v => (φ (d v) / d v - 1) • v
    DefinableGraph true univ (fun x : K.space =>
      x.val + ρ (P x.val) • F ((ρ (P x.val))⁻¹ • (x.val - P x.val)))

variable {n : ℕ}

private def len (v : Space n) := Real.sqrt (∑ i, (v i) ^ 2)

private lemma len_nn (v : Space n) : 0 ≤ len v := Real.sqrt_nonneg _

private lemma len_sq (v : Space n) : len v ^ 2 = ∑ i, (v i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma norm_len (v : Space n) : ‖v‖ ≤ len v := by
  apply (pi_norm_le_iff_of_nonneg (len_nn v)).mpr
  intro i
  have h : (v i) ^ 2 ≤ len v ^ 2 := by
    rw [len_sq]
    exact Finset.single_le_sum (f := fun j => (v j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (v i), len_nn v, abs_nonneg (v i)]

private lemma len_scale (v : Space n) {t : ℝ} (ht : 0 ≤ t) :
    len (t • v) = t * len v := by
  have h : len (t • v) ^ 2 = (t * len v) ^ 2 := by
    rw [len_sq, mul_pow, len_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_pow t (v i) 2
  nlinarith [len_nn (t • v), mul_nonneg ht (len_nn v)]

private lemma affine_smooth (P : Space n →ᵃ[ℝ] Space n) : ContDiff ℝ ∞ P := by
  let L := LinearMap.toContinuousLinearMap P.linear
  have h : ⇑P = fun x => L x + P 0 := by
    funext x
    have e : L (x - 0) = P x - P 0 := P.linearMap_vsub x 0
    rw [sub_zero] at e
    exact sub_eq_iff_eq_add.mp e.symm
  rw [h]
  exact L.contDiff.add contDiff_const

private def joinRad (t : ℝ) := if 1 < t then t⁻¹ else 2 - t

private lemma join_deriv : HasDerivAt joinRad (-1) 1 := by
  have cm : Continuous (fun t : ℝ => max 1 t) := continuous_const.max continuous_id
  have c : ContinuousAt (fun t : ℝ => -1 / max 1 t) 1 :=
    continuousAt_const.div₀ cm.continuousAt (by norm_num)
  have h : Tendsto (fun t : ℝ => -1 / max 1 t) (𝓝[≠] 1) (𝓝 (-1)) := by
    simpa only [max_self, div_one] using
      (c.continuousWithinAt (s := ({1} : Set ℝ)ᶜ)).tendsto
  rw [hasDerivAt_iff_tendsto_slope]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ne : t ≠ 1 := ht
  have e : joinRad 1 = 1 := by norm_num [joinRad]
  change -1 / max 1 t = slope joinRad 1 t
  rw [slope_def_field, e, joinRad]
  apply (eq_div_iff (sub_ne_zero.mpr ne)).mpr
  by_cases hgt : 1 < t
  · rw [if_pos hgt, max_eq_right hgt.le]
    have pos : 0 < t := zero_lt_one.trans hgt
    rw [div_mul_eq_mul_div, neg_one_mul, neg_sub, sub_div, one_div, div_self pos.ne']
  · rw [if_neg hgt, max_eq_left (le_of_not_gt hgt)]
    ring

private lemma join_diff (t : ℝ) : DifferentiableAt ℝ joinRad t := by
  rcases lt_trichotomy t 1 with h | h | h
  · have d : DifferentiableAt ℝ (fun u : ℝ => 2 - u) t :=
      (differentiableAt_const (2 : ℝ)).fun_sub differentiableAt_id
    apply d.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    rw [joinRad, if_neg (not_lt_of_ge (le_of_lt hu))]
  · subst t
    exact join_deriv.differentiableAt
  · have d : DifferentiableAt ℝ Inv.inv t := differentiableAt_inv (zero_lt_one.trans h).ne'
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    rw [joinRad, if_pos hu]

private def radius (v : Space n) (a : ℝ) :=
  if len v = 0 then (1 : ℝ) else if len v < a then len v / a else 2 - a / len v

private lemma sq_smooth : ContDiff ℝ ∞ (fun v : Space n => ∑ i, (v i) ^ 2) := by
  fun_prop

private lemma radius_diff (P : Space n →ᵃ[ℝ] Space n) {ρ : Space n → ℝ}
    (hc : ContDiff ℝ 1 ρ) (x : Space n) (hx : P x ≠ x) :
    DifferentiableAt ℝ (fun y => radius (y - P y) (ρ (P y))) x := by
  let v := fun y => y - P y
  let d := fun y => len (v y)
  have pos : 0 < d x := (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hx))).trans_le
    (norm_len (v x))
  have dv : ContDiff ℝ ∞ v := contDiff_id.sub (affine_smooth P)
  have ds : ContDiff ℝ ∞ (fun y => ∑ i, (v y i) ^ 2) := sq_smooth.comp dv
  have dd : DifferentiableAt ℝ d x := by
    apply (ds.differentiable (by simp) x).sqrt
    rw [← len_sq]
    exact pow_ne_zero _ pos.ne'
  have dw : DifferentiableAt ℝ (fun y => ρ (P y)) x :=
    (hc.differentiable (by simp) (P x)).comp x ((affine_smooth P).differentiable (by simp) x)
  have di : DifferentiableAt ℝ (fun y => (d y)⁻¹) x :=
    (differentiableAt_inv pos.ne').comp x dd
  have dq : DifferentiableAt ℝ (fun y => ρ (P y) / d y) x := by
    simpa only [div_eq_mul_inv] using dw.fun_mul di
  apply ((join_diff _).comp x dq).congr_of_eventuallyEq
  filter_upwards [dd.continuousAt.eventually (lt_mem_nhds pos)] with y hy
  change (if d y = 0 then 1 else if d y < ρ (P y) then d y / ρ (P y)
    else 2 - ρ (P y) / d y) = joinRad (ρ (P y) / d y)
  rw [if_neg (ne_of_gt hy), joinRad]
  simp only [one_lt_div hy, inv_div]

private def prof (u : ℝ) :=
  if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0

private def bump (v : Space n) := (prof (len v) / len v - 1) • v

private lemma bump_smooth (h : H1) : ContDiff ℝ ∞ (bump (n := n)) := by
  have f : ContDiff ℝ ∞ (fun t : ℝ => prof (Real.sqrt t) / Real.sqrt t) := h
  have g : ContDiff ℝ ∞ (fun v : Space n => prof (len v) / len v) := f.comp sq_smooth
  exact (g.sub (contDiff_const (c := (1 : ℝ)))).smul contDiff_id

private lemma outside {u : ℝ} (h : 1 ≤ u) : prof u / u = 1 := by
  rw [prof, if_neg (show ¬(0 < u ∧ u < 1) from fun e => h.not_gt e.2),
    max_eq_left (zero_le_one.trans h), div_self (zero_lt_one.trans_le h).ne']

private lemma bump_out {v : Space n} (h : 1 ≤ len v) : bump v = 0 := by
  rw [bump, outside h, sub_self, zero_smul]

private lemma compact_bump : HasCompactSupport (bump (n := n)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 1)
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_len v).trans (le_of_not_gt fun h => hv (bump_out h.le))

private def dilate (a : ℝ) (v : Space n) := a • bump (a⁻¹ • v)

private lemma dilate_out {a : ℝ} {v : Space n} (ha : 0 ≤ a) (h : a ≤ len v) :
    dilate a v = 0 := by
  rcases ha.eq_or_lt with e | p
  · rw [← e, dilate, zero_smul]
  have b : 1 ≤ len (a⁻¹ • v) := by
    rw [len_scale v (inv_pos.mpr p).le, mul_comm, ← div_eq_mul_inv]
    exact (one_le_div p).mpr h
  rw [dilate, bump_out b, smul_zero]

private lemma move_eq (x z : Space n) {a : ℝ} (ha : 0 ≤ a) :
    z + (prof (radius (x - z) a) / radius (x - z) a) • (x - z) =
      x + dilate a (x - z) := by
  by_cases e : len (x - z) = 0
  · have h := norm_le_zero_iff.mp ((norm_len (x - z)).trans e.le)
    rw [h, smul_zero, dilate, smul_zero, bump, smul_zero, smul_zero, add_zero, add_zero]
    exact (sub_eq_zero.mp h).symm
  have p := lt_of_le_of_ne (len_nn (x - z)) (Ne.symm e)
  rw [radius, if_neg e]
  by_cases h : len (x - z) < a
  · have w := p.trans h
    have scale : len (a⁻¹ • (x - z)) = len (x - z) / a := by
      rw [len_scale _ (inv_pos.mpr w).le, mul_comm, div_eq_mul_inv]
    rw [if_pos h, dilate, bump, scale, smul_comm a, smul_inv_smul₀ w.ne', sub_smul, one_smul]
    abel
  · have b : 1 ≤ 2 - a / len (x - z) := by linarith [(div_le_one p).mpr (le_of_not_gt h)]
    rw [if_neg h, outside b, one_smul, dilate_out ha (le_of_not_gt h), add_zero,
      add_comm, sub_add_cancel]

private def tube (P : Space n →ᵃ[ℝ] Space n) (ρ : Space n → ℝ) (x : Space n) :=
  x + dilate (ρ (P x)) (x - P x)

private lemma smooth_pos (P : Space n →ᵃ[ℝ] Space n) {ρ : Space n → ℝ}
    (h : H1) (x : Space n) (hp : 0 < ρ (P x)) (hc : ContDiffAt ℝ ∞ ρ (P x)) :
    ContDiffAt ℝ ∞ (tube P ρ) x := by
  have dp := (affine_smooth P).contDiffAt (x := x)
  have w : ContDiffAt ℝ ∞ (fun y => ρ (P y)) x := hc.comp x dp
  have v : ContDiffAt ℝ ∞ (fun y => (ρ (P y))⁻¹ • (y - P y)) x :=
    (w.inv hp.ne').smul (contDiffAt_id.sub dp)
  exact contDiffAt_id.add (w.smul ((bump_smooth h).contDiffAt.comp x v))

private lemma exterior (P : Space n →ᵃ[ℝ] Space n) {ρ : Space n → ℝ}
    (hc : Continuous ρ) (nn : ∀ z, 0 ≤ ρ z) {x : Space n} (hx : ρ (P x) < ‖x - P x‖) :
    tube P ρ =ᶠ[𝓝 x] id := by
  have dp := (affine_smooth P).continuous
  have near : ∀ᶠ y in 𝓝 x, ρ (P y) < ‖y - P y‖ :=
    (isOpen_lt (hc.comp dp) (continuous_id.sub dp).norm).mem_nhds hx
  filter_upwards [near] with y hy
  rw [tube, dilate_out (nn _) (hy.le.trans (norm_len _)), add_zero, id_eq]

private lemma outside_base (P : Space n →ᵃ[ℝ] Space n) {ρ : Space n → ℝ}
    {s : Finset (Space n)} {D : Set (Space n)} (nn : ∀ z, 0 ≤ ρ z)
    (base : ∀ y, 0 < ρ (P y) ↔ P y ∈ hull s \ D)
    {x : Space n} (hx : x ∉ D) (axis : P x = x) (pos : ¬0 < ρ (P x)) :
    tube P ρ =ᶠ[𝓝 x] id := by
  have out : P x ∈ (hull s)ᶜ := fun hin =>
    pos ((base x).mpr ⟨hin, by rwa [axis]⟩)
  have closed : IsClosed (hull s) := (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have near : ∀ᶠ y in 𝓝 x, P y ∈ (hull s)ᶜ :=
    ((affine_smooth P).continuous.tendsto x).eventually (closed.isOpen_compl.mem_nhds out)
  filter_upwards [near] with y hy
  have zero : ρ (P y) ≤ 0 := le_of_not_gt fun hp => hy (((base y).mp hp).1)
  rw [tube, dilate_out (nn _) (zero.trans (len_nn (y - P y))), add_zero, id_eq]

private lemma smooth_off (P : Space n →ᵃ[ℝ] Space n) {ρ : Space n → ℝ}
    {s : Finset (Space n)} {D : Set (Space n)} (h : H1) (hc : Continuous ρ)
    (nn : ∀ z, 0 ≤ ρ z) (hs : ∀ z, 0 < ρ z → ContDiffAt ℝ ∞ ρ z)
    (base : ∀ y, 0 < ρ (P y) ↔ P y ∈ hull s \ D) (x : Space n) (hx : x ∉ D) :
    ContDiffAt ℝ ∞ (tube P ρ) x := by
  by_cases pos : 0 < ρ (P x)
  · exact smooth_pos P h x pos (hs _ pos)
  apply contDiffAt_id.congr_of_eventuallyEq
  by_cases axis : P x = x
  · exact outside_base P nn base hx axis pos
  exact exterior P hc nn ((le_of_not_gt pos).trans_lt
    (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm axis))))

private lemma triangle (x y z : Space n) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

private lemma dilate_compare {L : ℝ} (hL : 0 ≤ L)
    (lip : ∀ u v : Space n, ‖bump u - bump v‖ ≤ L * ‖u - v‖)
    {a b : ℝ} {u v : Space n} (ha : 0 ≤ a) (hv : ‖v‖ < b) :
    ‖dilate a u - dilate b v‖ ≤ L * (‖u - v‖ + 2 * ‖a - b‖) := by
  have hb := (norm_nonneg v).trans_lt hv
  let z := b⁻¹ • v
  have bz : b • z = v := smul_inv_smul₀ hb.ne' v
  have small : ‖z‖ ≤ 1 := by
    change ‖b⁻¹ • v‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), mul_comm,
      ← div_eq_mul_inv, div_le_one hb]
    exact hv.le
  have bound : ‖bump z‖ ≤ L := by
    have h := lip z 0
    have zero : bump (0 : Space n) = 0 := by rw [bump, smul_zero]
    rw [zero, sub_zero, sub_zero] at h
    exact h.trans (mul_le_of_le_one_right hL small)
  have gap : ‖v - a • z‖ ≤ ‖a - b‖ := by
    rw [← bz, ← sub_smul, norm_smul, norm_sub_rev b a]
    exact mul_le_of_le_one_right (norm_nonneg _) small
  have left : ‖dilate a u - a • bump z‖ ≤ L * ‖u - a • z‖ := by
    rcases ha.eq_or_lt with e | p
    · rw [← e, dilate, zero_smul, zero_smul, sub_self, norm_zero]
      exact mul_nonneg hL (norm_nonneg _)
    rw [dilate, ← smul_sub, norm_smul]
    calc
      _ ≤ ‖a‖ * (L * ‖a⁻¹ • u - z‖) :=
        mul_le_mul_of_nonneg_left (lip _ _) (norm_nonneg _)
      _ = _ := by rw [mul_left_comm, ← norm_smul, smul_sub, smul_inv_smul₀ p.ne']
  have right : ‖a • bump z - dilate b v‖ ≤ ‖a - b‖ * L := by
    change ‖a • bump z - b • bump z‖ ≤ _
    rw [← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left bound (norm_nonneg _)
  refine (triangle _ (a • bump z) _).trans ((add_le_add left right).trans ?_)
  have d := (triangle u v (a • z)).trans (add_le_add le_rfl gap)
  calc
    _ ≤ L * (‖u - v‖ + ‖a - b‖) + ‖a - b‖ * L :=
      add_le_add (mul_le_mul_of_nonneg_left d hL) le_rfl
    _ = _ := by ring

private lemma dilate_lip (h : H1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ u v : Space n,
      ‖dilate a u - dilate b v‖ ≤ L * (‖u - v‖ + 2 * ‖a - b‖) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (compact_bump (n := n)) (bump_smooth h) (by simp)
  have lip (u v : Space n) : ‖bump u - bump v‖ ≤ (L : ℝ) * ‖u - v‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul u v
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro a b ha hb u v
  by_cases hv : ‖v‖ < b
  · exact dilate_compare L.coe_nonneg lip ha hv
  by_cases hu : ‖u‖ < a
  · rw [norm_sub_rev, norm_sub_rev u v, norm_sub_rev a b]
    exact dilate_compare L.coe_nonneg lip hb hu
  rw [dilate_out ha ((le_of_not_gt hu).trans (norm_len _)),
    dilate_out hb ((le_of_not_gt hv).trans (norm_len _)), sub_self, norm_zero]
  positivity

private lemma width_lip {ρ : Space n → ℝ} (hc : ContDiff ℝ 1 ρ) (nn : ∀ z, 0 ≤ ρ z)
    (bounds : ∀ k : ℕ, ∃ C : ℝ, ∀ x, 0 < ρ x → ‖iteratedFDeriv ℝ k ρ x‖ ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖ρ x - ρ y‖ ≤ B * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := bounds 1
  have bd (z : Space n) (_ : z ∈ (univ : Set (Space n))) : ‖fderiv ℝ ρ z‖ ≤ max C 0 := by
    rcases (nn z).eq_or_lt with e | p
    · have hmin : IsLocalMin ρ z := Eventually.of_forall fun y => e.ge.trans (nn y)
      rw [hmin.fderiv_eq_zero, norm_zero]
      exact le_max_right _ _
    have b := hC z p
    rw [norm_iteratedFDeriv_one] at b
    exact b.trans (le_max_left _ _)
  refine ⟨max C 0, le_max_right _ _, fun x y => ?_⟩
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hc.differentiable (by simp) z) bd (mem_univ y) (mem_univ x)

private lemma tube_lip (P : Space n →ᵃ[ℝ] Space n) {ρ : Space n → ℝ} (h : H1)
    (hc : ContDiff ℝ 1 ρ) (nn : ∀ z, 0 ≤ ρ z)
    (bounds : ∀ k : ℕ, ∃ C : ℝ, ∀ x, 0 < ρ x → ‖iteratedFDeriv ℝ k ρ x‖ ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, dist (tube P ρ x) (tube P ρ y) ≤ M * dist x y := by
  obtain ⟨L, hL, lip⟩ := dilate_lip (n := n) h
  obtain ⟨B, hB, width⟩ := width_lip hc nn bounds
  let A := LinearMap.toContinuousLinearMap P.linear
  refine ⟨1 + L * (1 + ‖A‖ + 2 * (B * ‖A‖)), by positivity, ?_⟩
  intro x y
  have proj : ‖P x - P y‖ ≤ ‖A‖ * ‖x - y‖ := by
    have e : A (x - y) = P x - P y := P.linearMap_vsub _ _
    rw [← e]
    exact A.le_opNorm _
  have vec : ‖(x - P x) - (y - P y)‖ ≤ ‖x - y‖ + ‖A‖ * ‖x - y‖ := by
    rw [show x - P x - (y - P y) = x - y - (P x - P y) by abel]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl proj)
  have wid := (width (P x) (P y)).trans (mul_le_mul_of_nonneg_left proj hB)
  have disp := (lip _ _ (nn (P x)) (nn (P y)) (x - P x) (y - P y)).trans
    (mul_le_mul_of_nonneg_left (add_le_add vec (mul_le_mul_of_nonneg_left wid zero_le_two)) hL)
  rw [dist_eq_norm, dist_eq_norm, tube, tube, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add le_rfl disp).trans (le_of_eq (by ring)))

private lemma transfer {D : Set (Space n)} {x z : Space n} {w C : ℝ} {m : ℕ}
    (near : Metric.infDist x D < 1) (hw : 0 ≤ w) (hv : ‖x - z‖ ≤ w)
    (base : Metric.infDist z D ^ (m + 1) ≤ C * w) :
    Metric.infDist x D ^ (m + 1) ≤ max 2 (2 ^ (m + 1) * C) * w := by
  have tri : Metric.infDist x D ≤ Metric.infDist z D + w :=
    (Metric.infDist_le_infDist_add_dist (y := z)).trans
      (add_le_add le_rfl (by rwa [dist_eq_norm]))
  rcases le_total (Metric.infDist z D) w with le | le
  · calc
      _ ≤ Metric.infDist x D := pow_le_of_le_one Metric.infDist_nonneg near.le (by simp)
      _ ≤ 2 * w := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
  · calc
      _ ≤ (2 * Metric.infDist z D) ^ (m + 1) :=
        pow_le_pow_left₀ Metric.infDist_nonneg (by linarith) _
      _ = 2 ^ (m + 1) * Metric.infDist z D ^ (m + 1) := mul_pow _ _ _
      _ ≤ 2 ^ (m + 1) * (C * w) := mul_le_mul_of_nonneg_left base (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hw

private lemma growth (P : Space n →ᵃ[ℝ] Space n) {ρ : Space n → ℝ}
    {s : Finset (Space n)} {D : Set (Space n)} (sub : D ⊆ hull s) (h : H1) (est : H2)
    (hc : Continuous ρ) (nn : ∀ z, 0 ≤ ρ z) (hs : ∀ z, 0 < ρ z → ContDiffAt ℝ ∞ ρ z)
    (bounds : ∀ k : ℕ, ∃ C : ℝ, ∀ x, 0 < ρ x → ‖iteratedFDeriv ℝ k ρ x‖ ≤ C)
    (base : ∀ y, 0 < ρ (P y) ↔ P y ∈ hull s \ D)
    (lower : ∃ (m : ℕ) (C : ℝ), ∀ z ∈ hull s \ D, Metric.infDist z D ^ (m + 1) ≤ C * ρ z)
    (k : ℕ) : ∃ (l : ℕ) (B : ℝ), ∀ y ∉ D, Metric.infDist y D < 1 →
      ‖iteratedFDeriv ℝ k (tube P ρ) y‖ * Metric.infDist y D ^ (l + 1) ≤ B := by
  rcases D.eq_empty_or_nonempty with e | hd
  · subst D
    exact ⟨0, 0, by simp⟩
  have compact : IsCompact (hull s) := s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨R, hR⟩ := compact.exists_bound_of_continuousOn continuous_id.continuousOn
  have ci : Continuous (iteratedFDeriv ℝ k (id : Space n → Space n)) :=
    (contDiff_id : ContDiff ℝ k (id : Space n → Space n)).continuous_iteratedFDeriv'
  obtain ⟨I, hI⟩ := (isCompact_closedBall (0 : Space n) (1 + R)).exists_bound_of_continuousOn
    ci.continuousOn
  obtain ⟨m, C, low⟩ := lower
  obtain ⟨J, hJ⟩ := est n P ρ bump (bump_smooth h) hs bounds k (1 + R)
  let A := max 2 (2 ^ (m + 1) * C)
  have ha : 0 ≤ A := zero_le_two.trans (le_max_left _ _)
  let l := k * (m + 1) + m
  refine ⟨l, max I (A ^ (k + 1) * J), ?_⟩
  intro y hy near
  have yn : ‖y‖ ≤ 1 + R := by
    obtain ⟨z, hz, yz⟩ := (Metric.infDist_lt_iff hd).mp near
    rw [dist_eq_norm] at yz
    calc
      _ = ‖y - z + z‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add yz.le (hR z (sub hz)))
  have out (he : tube P ρ =ᶠ[𝓝 y] id) :
      ‖iteratedFDeriv ℝ k (tube P ρ) y‖ * Metric.infDist y D ^ (l + 1) ≤ I := by
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ Metric.infDist_nonneg near.le)).trans
        (hI y (by rwa [Metric.mem_closedBall, dist_zero_right]))
  by_cases far : ρ (P y) < ‖y - P y‖
  · exact (out (exterior P hc nn far)).trans (le_max_left _ _)
  have small := le_of_not_gt far
  by_cases pos : 0 < ρ (P y)
  · have d : Metric.infDist y D ^ (m + 1) ≤ A * ρ (P y) :=
      transfer near pos.le small (low _ ((base y).mp pos))
    have ex : l + 1 = (m + 1) * (k + 1) := by unfold l; ring
    refine le_trans ?_ (le_max_right _ _)
    rw [ex, pow_mul]
    calc
      _ ≤ ‖iteratedFDeriv ℝ k (tube P ρ) y‖ * (A * ρ (P y)) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (pow_nonneg Metric.infDist_nonneg _) d _) (norm_nonneg _)
      _ = A ^ (k + 1) * (‖iteratedFDeriv ℝ k (tube P ρ) y‖ * ρ (P y) ^ (k + 1)) := by
        rw [mul_pow, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hJ y yn pos small) (pow_nonneg ha _)
  have axis := (sub_eq_zero.mp (norm_le_zero_iff.mp (small.trans (le_of_not_gt pos)))).symm
  exact (out (outside_base P nn base hy axis pos)).trans (le_max_left _ _)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h est defin n K fin s _ D _A P ρ image _ graph hc nn hs bounds base lower _φ _d _r G
  have onBase (x) : 0 < ρ (P x) ↔ P x ∈ hull s \ D := base _ (image x)
  have sub : D ⊆ hull s := by
    rintro x ⟨q, _, hq, hx⟩
    exact convexHull_mono (show (q : Set (Space n)) ⊆ (s : Set (Space n)) from
      fun _ hi => hq.1 hi) hx
  have eq : G = tube P ρ := funext fun x => move_eq x (P x) (nn (P x))
  refine ⟨radius_diff P hc, ?_⟩
  rw [eq]
  exact ⟨smooth_off P h hc.continuous nn hs onBase,
    growth P sub h est hc.continuous nn hs bounds onBase lower,
    tube_lip P h hc nn bounds, defin n K fin P ρ graph⟩

end

end OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

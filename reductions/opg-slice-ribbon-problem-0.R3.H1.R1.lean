import OMAReductions.R_opg_slice_ribbon_problem_0_R3
import Mathlib

-- Credit: @Qwert-ly

/-!
# Relative Morse perturbation and separation of critical values

A uniform lower bound on tangent maps controls short chords. Compactness controls
the remaining chords and the distance of the support image from the sphere.
This gives a separate perturbation tolerance for each of the two steps.
Boundary regularity and local inversion make the intermediate critical set finite.
-/

namespace OMA.R_opg_slice_ribbon_problem_0_R3_H1_R1

open OMA.S_opg_slice_ribbon_problem_0 Filter
open scoped ContDiff Topology

/-- An interior perturbation makes the radial height Morse. The compact region
can be fixed before prescribing how small the perturbation must be. -/
def H1 : Prop :=
  ∀ f : Euclidean 2 → Euclidean 4, IsSliceDisk f →
    ∃ K : Set (Euclidean 2), IsCompact K ∧ K ⊆ Metric.ball 0 1 ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ h : Euclidean 2 → Euclidean 4, ContDiff ℝ ∞ h ∧ tsupport h ⊆ K ∧
          (∀ x, ‖h x‖ < ε ∧ ‖fderiv ℝ h x‖ < ε) ∧
          ∀ x ∈ {y ∈ Metric.ball (0 : Euclidean 2) 1 |
              fderiv ℝ (radialHeight (f + h)) y = 0},
            Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight (f + h))) x)

/-- Separate the values in any prescribed open neighborhood of the finite
critical set, for instance a union of disjoint balls around its points. -/
def H2 : Prop :=
  let C := fun g : Euclidean 2 → Euclidean 4 =>
    {x ∈ Metric.ball (0 : Euclidean 2) 1 | fderiv ℝ (radialHeight g) x = 0}
  ∀ g : Euclidean 2 → Euclidean 4, IsSliceDisk g →
    (∀ x ∈ C g, Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight g)) x)) →
    (C g).Finite →
    ∀ U : Set (Euclidean 2), IsOpen U → C g ⊆ U → U ⊆ Metric.ball 0 1 →
      ∃ K : Set (Euclidean 2), IsCompact K ∧ K ⊆ U ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ h : Euclidean 2 → Euclidean 4, ContDiff ℝ ∞ h ∧ tsupport h ⊆ K ∧
            (∀ x, ‖h x‖ < ε ∧ ‖fderiv ℝ h x‖ < ε) ∧
            C (g + h) = C g ∧
            (∀ x ∈ C g, Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight (g + h))) x)) ∧
            Set.InjOn (radialHeight (g + h)) (C g)

section Helpers

private lemma positive_bound {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) (u : X → ℝ) (hu : ContinuousOn u S) (hp : ∀ x ∈ S, 0 < u x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ S, a ≤ u x := by
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hs hu
    exact ⟨u x, hp x hx, fun _ hy => hmin hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hs ⟨x, hx⟩).elim⟩

private lemma tangent_bound {f : Euclidean 2 → Euclidean 4} (hf : IsSliceDisk f) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ UnitDisk, ∀ v : Euclidean 2,
      a * ‖v‖ ≤ ‖fderiv ℝ f x v‖ := by
  have hd : Continuous (fderiv ℝ f) := (hf.1.fderiv_right (by simp) :
    ContDiff ℝ ∞ (fderiv ℝ f)).continuous
  have hc : IsCompact UnitDisk := isCompact_closedBall _ _
  let F := fun p : Euclidean 2 × Euclidean 2 => ‖fderiv ℝ f p.1 p.2‖
  have hF : Continuous F := ((hd.comp continuous_fst).clm_apply continuous_snd).norm
  have hp : ∀ p ∈ UnitDisk ×ˢ BoundaryCircle, 0 < F p := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    change 0 < ‖fderiv ℝ f x v‖
    apply norm_pos_iff.mpr
    intro he
    have hv0 : v = 0 := (hf.2.2 x hx).1 (he.trans (map_zero (fderiv ℝ f x)).symm)
    have hv1 : ‖v‖ = 1 := by simpa only [dist_zero_right] using Metric.mem_sphere.mp hv
    rw [hv0, norm_zero] at hv1
    exact zero_ne_one hv1
  have hs : IsCompact BoundaryCircle := isCompact_sphere _ _
  obtain ⟨a, ha, h⟩ := positive_bound (hc.prod hs) F hF.continuousOn hp
  refine ⟨a, ha, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv]
  have hn := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ BoundaryCircle := by
    apply Metric.mem_sphere.mpr
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have hm : a ≤ ‖fderiv ℝ f x (‖v‖⁻¹ • v)‖ := h (x, ‖v‖⁻¹ • v) ⟨hx, hu⟩
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    ← div_eq_inv_mul] at hm
  exact (le_div_iff₀ hn).mp hm

private lemma chord_upper {u : Euclidean 2 → Euclidean 4} (hu : Differentiable ℝ u)
    {S : Set (Euclidean 2)} (hs : Convex ℝ S) {b : ℝ}
    (hb : ∀ z ∈ S, ‖fderiv ℝ u z‖ ≤ b) {x y : Euclidean 2} (hx : x ∈ S) (hy : y ∈ S) :
    ‖u y - u x‖ ≤ b * ‖y - x‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hu z) hb hx hy

/- On a small convex neighborhood subtract the linearization at the first
endpoint, then apply the mean value inequality to the remainder. -/
private lemma short_chords {f : Euclidean 2 → Euclidean 4} (hf : IsSliceDisk f)
    {a : ℝ} (ha : 0 < a) (ht : ∀ x ∈ UnitDisk, ∀ v : Euclidean 2,
      a * ‖v‖ ≤ ‖fderiv ℝ f x v‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ UnitDisk, ∀ y ∈ UnitDisk, ‖y - x‖ < δ →
      a / 2 * ‖y - x‖ ≤ ‖f y - f x‖ := by
  have hc : IsCompact UnitDisk := isCompact_closedBall _ _
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  have hu := hc.uniformContinuousOn_of_continuous hd.continuous.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu (a / 2) (half_pos ha)
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  let L := fderiv ℝ f x
  let R := fun z => f z - L z
  have hR : ∀ z, HasFDerivAt R (fderiv ℝ f z - L) z :=
    fun z => (hf.1.differentiable (by simp) z).hasFDerivAt.sub L.hasFDerivAt
  have hs : Convex ℝ (UnitDisk ∩ Metric.ball x δ) :=
    (convex_closedBall _ _).inter (convex_ball _ _)
  have hb : ∀ z ∈ UnitDisk ∩ Metric.ball x δ, ‖fderiv ℝ R z‖ ≤ a / 2 := by
    intro z hz
    rw [(hR z).fderiv, ← dist_eq_norm]
    exact (@hclose z hz.1 x hx (Metric.mem_ball.mp hz.2)).le
  have hy' : y ∈ Metric.ball x δ := Metric.mem_ball.mpr (by rwa [dist_eq_norm])
  have herr : ‖R y - R x‖ ≤ a / 2 * ‖y - x‖ :=
    chord_upper (fun z => (hR z).differentiableAt) hs hb
      ⟨hx, Metric.mem_ball_self hδ⟩ ⟨hy, hy'⟩
  have he : L (y - x) = (f y - f x) - (R y - R x) := by
    dsimp only [R]
    rw [map_sub]
    abel
  have hlow : a * ‖y - x‖ ≤ ‖L (y - x)‖ := ht x hx _
  rw [he] at hlow
  linarith only [hlow, herr, norm_sub_le (f y - f x) (R y - R x)]

private lemma chord_lower {f : Euclidean 2 → Euclidean 4} (hf : IsSliceDisk f)
    {a : ℝ} (ha : 0 < a) (ht : ∀ x ∈ UnitDisk, ∀ v : Euclidean 2,
      a * ‖v‖ ≤ ‖fderiv ℝ f x v‖) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ UnitDisk, ∀ y ∈ UnitDisk,
      b * ‖y - x‖ ≤ ‖f y - f x‖ := by
  obtain ⟨δ, hδ, hshort⟩ := short_chords hf ha ht
  let S := (UnitDisk ×ˢ UnitDisk) ∩ {p : Euclidean 2 × Euclidean 2 | δ ≤ ‖p.2 - p.1‖}
  have hc : IsCompact UnitDisk := isCompact_closedBall _ _
  have hs : IsCompact S := (hc.prod hc).inter_right
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst).norm)
  let q := fun p : Euclidean 2 × Euclidean 2 => ‖f p.2 - f p.1‖ / ‖p.2 - p.1‖
  have hn : ∀ p ∈ S, 0 < ‖p.2 - p.1‖ := fun _ hp => hδ.trans_le hp.2
  have hq : ContinuousOn q S :=
    ((hf.1.continuous.comp continuous_snd).sub
      (hf.1.continuous.comp continuous_fst)).norm.continuousOn.div
        (continuous_snd.sub continuous_fst).norm.continuousOn (fun p hp => (hn p hp).ne')
  have hp : ∀ p ∈ S, 0 < q p := by
    intro p h
    change 0 < ‖f p.2 - f p.1‖ / ‖p.2 - p.1‖
    refine div_pos ?_ (hn p h)
    apply norm_pos_iff.mpr
    intro he
    have heq := hf.2.1 h.1.2 h.1.1 (sub_eq_zero.mp he)
    exact (norm_pos_iff.mp (hn p h)) (sub_eq_zero.mpr heq)
  obtain ⟨c, hcp, hfar⟩ := positive_bound hs q hq hp
  refine ⟨min (a / 2) c, lt_min (half_pos ha) hcp, ?_⟩
  intro x hx y hy
  rcases lt_or_ge ‖y - x‖ δ with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (hshort x hx y hy h)
  · have hq' : c ≤ ‖f y - f x‖ / ‖y - x‖ := hfar (x, y) ⟨⟨hx, hy⟩, h⟩
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
      ((le_div_iff₀ (hδ.trans_le h)).mp hq')

private lemma no_cancel {u v : Euclidean 4} (hlt : ‖v‖ < ‖u‖) (he : u + v = 0) :
    False := by
  have hu : u = -v := by
    calc
      u = u + v - v := (add_sub_cancel_right u v).symm
      _ = -v := by rw [he, zero_sub]
  rw [hu, norm_neg] at hlt
  exact (lt_irrefl _ hlt)

private lemma preserve_injOn {f h : Euclidean 2 → Euclidean 4}
    (hh : ContDiff ℝ ∞ h) {b ε : ℝ} (hε : ε < b)
    (hb : ∀ x ∈ UnitDisk, ∀ y ∈ UnitDisk, b * ‖y - x‖ ≤ ‖f y - f x‖)
    (hd : ∀ x, ‖fderiv ℝ h x‖ < ε) :
    Set.InjOn (f + h) UnitDisk := by
  intro x hx y hy he
  by_contra hne
  have hp : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hs : Convex ℝ UnitDisk := convex_closedBall _ _
  have hu : ‖h y - h x‖ ≤ ε * ‖y - x‖ :=
    chord_upper (hh.differentiable (by simp)) hs (fun z _ => (hd z).le) hx hy
  apply no_cancel ((hu.trans_lt (mul_lt_mul_of_pos_right hε hp)).trans_le (hb x hx y hy))
  calc
    f y - f x + (h y - h x) = (f + h) y - (f + h) x := by
      simp only [Pi.add_apply]
      abel
    _ = 0 := sub_eq_zero.mpr he.symm

private lemma preserve_immersion {f h : Euclidean 2 → Euclidean 4}
    (hf : IsSliceDisk f) (hh : ContDiff ℝ ∞ h) {a : ℝ}
    (ht : ∀ x ∈ UnitDisk, ∀ v : Euclidean 2, a * ‖v‖ ≤ ‖fderiv ℝ f x v‖)
    (hd : ∀ x, ‖fderiv ℝ h x‖ < a) {x : Euclidean 2} (hx : x ∈ UnitDisk) :
    Function.Injective (fderiv ℝ (f + h) x) := by
  have he : fderiv ℝ (f + h) x = fderiv ℝ f x + fderiv ℝ h x :=
    ((hf.1.differentiable (by simp) x).hasFDerivAt.add
      (hh.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [he]
  intro v w hvw
  by_contra hne
  have hp : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hl := ((fderiv ℝ h x).le_opNorm (v - w)).trans_lt
    (mul_lt_mul_of_pos_right (hd x) hp)
  apply no_cancel (hl.trans_le (ht x hx (v - w)))
  change (fderiv ℝ f x + fderiv ℝ h x) (v - w) = 0
  rw [map_sub, hvw, sub_self]

private lemma off_boundary {x : Euclidean 2} (hx : x ∈ Metric.ball (0 : Euclidean 2) 1) :
    x ∉ BoundaryCircle :=
  fun hb => (Metric.mem_ball.mp hx).ne (Metric.mem_sphere.mp hb)

/-- Stability for perturbations supported in a fixed compact interior region. -/
private lemma stable {f : Euclidean 2 → Euclidean 4} (hf : IsSliceDisk f)
    {K : Set (Euclidean 2)} (hc : IsCompact K) (hk : K ⊆ Metric.ball 0 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : Euclidean 2 → Euclidean 4, ContDiff ℝ ∞ h →
      tsupport h ⊆ K → (∀ x, ‖h x‖ < ε ∧ ‖fderiv ℝ h x‖ < ε) →
      Set.EqOn (f + h) f BoundaryCircle ∧ IsSliceDisk (f + h) := by
  obtain ⟨a, ha, ht⟩ := tangent_bound hf
  obtain ⟨b, hb, hch⟩ := chord_lower hf ha ht
  have hp : ∀ x ∈ K, 0 < 1 - ‖f x‖ := by
    intro x hx
    have hd := hf.2.2 x (Metric.ball_subset_closedBall (hk hx))
    exact sub_pos.mpr (lt_of_le_of_ne hd.2.1 fun he => off_boundary (hk hx) (hd.2.2.1.mp he))
  obtain ⟨c, hcpos, hgap⟩ := positive_bound hc (fun x => 1 - ‖f x‖)
    (continuous_const.sub hf.1.continuous.norm).continuousOn hp
  let ε := min (min a (b / 2)) c
  have hεa : ε ≤ a := (min_le_left (min a (b / 2)) c).trans (min_le_left _ _)
  have hεb : ε < b := lt_of_le_of_lt
    ((min_le_left (min a (b / 2)) c).trans (min_le_right _ _)) (half_lt_self hb)
  have hεc : ε ≤ c := min_le_right _ _
  refine ⟨ε, lt_min (lt_min ha (half_pos hb)) hcpos, ?_⟩
  intro h hh hs hsmall
  have hout : ∀ x ∉ K, f + h =ᶠ[𝓝 x] f := by
    intro x hx
    have hn : Kᶜ ∈ 𝓝 x := hc.isClosed.isOpen_compl.mem_nhds hx
    filter_upwards [hn] with y hy
    have hz : h y = 0 := by
      by_contra hne
      exact hy (hs (subset_closure (show y ∈ Function.support h from hne)))
    rw [Pi.add_apply, hz, add_zero]
  refine ⟨?_, hf.1.add hh, preserve_injOn hh hεb hch (fun x => (hsmall x).2), ?_⟩
  · intro x hx
    exact (hout x fun hxk => off_boundary (hk hxk) hx).eq_of_nhds
  intro x hx
  refine ⟨preserve_immersion hf hh ht (fun z => (hsmall z).2.trans_le hεa) hx, ?_⟩
  by_cases hxk : x ∈ K
  · have hlt : ‖(f + h) x‖ < 1 := by
      have hu : ‖h x‖ < 1 - ‖f x‖ := (hsmall x).1.trans_le (hεc.trans (hgap x hxk))
      exact lt_of_le_of_lt (norm_add_le (f x) (h x)) (by linarith only [hu])
    have hx' := off_boundary (hk hxk)
    exact ⟨hlt.le, iff_of_false hlt.ne hx', fun hbx => (hx' hbx).elim⟩
  · have he := hout x hxk
    have hr : radialHeight (f + h) =ᶠ[𝓝 x] radialHeight f := by
      filter_upwards [he] with y hy
      exact congrArg (fun z : Euclidean 4 => ‖z‖ ^ 2) hy
    rw [he.eq_of_nhds, hr.fderiv_eq (𝕜 := ℝ)]
    exact (hf.2.2 x hx).2

private noncomputable def critical (f : Euclidean 2 → Euclidean 4) : Set (Euclidean 2) :=
  {x ∈ Metric.ball (0 : Euclidean 2) 1 | fderiv ℝ (radialHeight f) x = 0}

/- A continuous linear left inverse turns the derivative into the identity.
   This avoids choosing coordinates on the dual of the plane. -/
private lemma local_injectivity
    {D : Euclidean 2 → (Euclidean 2 →L[ℝ] ℝ)} {x : Euclidean 2}
    (hd : ContDiff ℝ ∞ D) (hi : Function.Injective (fderiv ℝ D x)) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ Set.InjOn D U := by
  obtain ⟨L, hL⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hprod : L.comp (fderiv ℝ D x) =
      (ContinuousLinearEquiv.refl ℝ (Euclidean 2) : Euclidean 2 →L[ℝ] Euclidean 2) :=
    ContinuousLinearMap.ext fun v => hL v
  have hs : HasStrictFDerivAt D (fderiv ℝ D x) x := hd.hasStrictFDerivAt (by simp)
  have hc := L.hasStrictFDerivAt.comp x hs
  rw [hprod] at hc
  let e := hc.toOpenPartialHomeomorph (fun y => L (D y))
  refine ⟨e.source, e.open_source, hc.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro y hy z hz he
  exact e.injOn hy hz (congrArg L he)

private lemma finite_critical {f : Euclidean 2 → Euclidean 4} (hf : IsSliceDisk f)
    (hm : ∀ x ∈ critical f, Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)) :
    (critical f).Finite := by
  have hr : ContDiff ℝ ∞ (radialHeight f) := hf.1.norm_sq ℝ
  have hd : ContDiff ℝ ∞ (fderiv ℝ (radialHeight f)) := hr.fderiv_right (by simp)
  have heq : critical f = UnitDisk ∩ (fderiv ℝ (radialHeight f)) ⁻¹' {0} := by
    ext x
    constructor
    · intro hx
      exact ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
    · rintro ⟨hx, hz⟩
      refine ⟨Metric.mem_ball.mpr ?_, hz⟩
      exact lt_of_le_of_ne (Metric.mem_closedBall.mp hx) fun he =>
        (hf.2.2 x hx).2.2.2 (Metric.mem_sphere.mpr he) hz
  have hcompact : IsCompact (critical f) := by
    rw [heq]
    exact (isCompact_closedBall (0 : Euclidean 2) 1).inter_right
      (isClosed_singleton.preimage hd.continuous)
  apply hcompact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨U, hu, hxu, hinj⟩ := local_injectivity hd (hm x hx)
  refine ⟨U, hu, Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨hy, hyc⟩
    exact Set.mem_singleton_iff.mpr (hinj hy hxu (hyc.2.trans hx.2.symm))
  · intro hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨hxu, hx⟩

end Helpers

theorem main : H1 → H2 → OMA.R_opg_slice_ribbon_problem_0_R3.H1 := by
  intro h₁ h₂ f hf
  obtain ⟨K, hc, hk, hmorse⟩ := h₁ f hf
  obtain ⟨ε, hε, hs⟩ := stable hf hc hk
  obtain ⟨h, hh, hsupp, hsmall, hm⟩ := hmorse ε hε
  obtain ⟨he, hg⟩ := hs h hh hsupp hsmall
  have hfin := finite_critical hg hm
  obtain ⟨L, hl, hsub, hsep⟩ := h₂ (f + h) hg hm hfin (Metric.ball 0 1)
    Metric.isOpen_ball (fun _ hx => hx.1) (Set.Subset.refl _)
  obtain ⟨δ, hδ, hs'⟩ := stable hg hl hsub
  obtain ⟨k, hdiff, hloc, hbound, hsame, hnd, hinj⟩ := hsep δ hδ
  obtain ⟨he', hdisk⟩ := hs' k hdiff hloc hbound
  have hc' : critical (f + h + k) = critical (f + h) := hsame
  refine ⟨f + h + k, ?_, hdisk, ?_, ?_⟩
  · intro x hx
    exact (he' hx).trans (he hx)
  · intro x hx
    change x ∈ critical (f + h + k) at hx
    rw [hc'] at hx
    exact hnd x hx
  · change Set.InjOn (radialHeight (f + h + k)) (critical (f + h + k))
    rw [hc']
    exact hinj

end OMA.R_opg_slice_ribbon_problem_0_R3_H1_R1

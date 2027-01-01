import OMAStatements.S_opg_slice_ribbon_problem_0

-- Credit: @Qwert-ly

/-!
# Slice–ribbon by deletion of the highest radial cap

In a radial Morse movie with distinct critical values, list the heights of the
interior maxima in increasing order. H1 puts a disk in this position relative
to its boundary. H2 removes the last cap up to a smooth isotopy of the boundary
sphere, allowing further caps to disappear. H3 extends the endpoint of such an
isotopy across the ball preserving radius.

We prove finiteness by applying the inverse function theorem to the differential
of the height after postcomposition with a left inverse of the Hessian. Boundary
transversality makes the critical set compact. Fermat's theorem and separation
of critical values identify the number of caps with the length of the list.
Induction shortens the list, and the chain rule transports the resulting ribbon
disk back along each boundary change.
-/

namespace OMA.R_opg_slice_ribbon_problem_0_R3

open OMA.S_opg_slice_ribbon_problem_0
open scoped ContDiff

private noncomputable def critical (f : Euclidean 2 → Euclidean 4) : Set (Euclidean 2) :=
  {x ∈ Metric.ball (0 : Euclidean 2) 1 | fderiv ℝ (radialHeight f) x = 0}

private noncomputable def caps (f : Euclidean 2 → Euclidean 4) : Set (Euclidean 2) :=
  {x ∈ Metric.ball (0 : Euclidean 2) 1 | IsLocalMax (radialHeight f) x}

private def excellent (f : Euclidean 2 → Euclidean 4) : Prop :=
  IsSliceDisk f ∧
    (∀ x ∈ critical f, Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)) ∧
    Set.InjOn (radialHeight f) (critical f)

private lemma caps_subset (f : Euclidean 2 → Euclidean 4) : caps f ⊆ critical f := by
  intro x hx
  exact ⟨hx.1, hx.2.fderiv_eq_zero⟩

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

private lemma finite_caps {f : Euclidean 2 → Euclidean 4} (hf : excellent f) :
    (caps f).Finite :=
  (finite_critical hf.1 hf.2.1).subset (caps_subset f)

private lemma list_caps {f : Euclidean 2 → Euclidean 4} (hf : excellent f)
    {n : ℕ} (hn : (caps f).ncard = n) :
    ∃ t : Fin n ↪o ℝ, Set.range t = radialHeight f '' caps f := by
  have hs := (finite_caps hf).image (radialHeight f)
  have hinj := hf.2.2.mono (caps_subset f)
  have hcard : hs.toFinset.card = n := by
    rw [← Set.ncard_eq_toFinset_card _ hs, hinj.ncard_image, hn]
  refine ⟨hs.toFinset.orderEmbOfFin hcard, ?_⟩
  exact (hs.toFinset.range_orderEmbOfFin hcard).trans hs.coe_toFinset

private lemma remaining_bound {f : Euclidean 2 → Euclidean 4} (hf : excellent f)
    {m : ℕ} (t : Fin (m + 1) ↪o ℝ)
    (h : radialHeight f '' caps f ⊆ Set.range (fun i : Fin m => t i.castSucc)) :
    (caps f).ncard ≤ m := by
  have hi : Function.Injective (fun i : Fin m => t i.castSucc) :=
    t.injective.comp (Fin.castSucc_injective m)
  have hle := Set.ncard_le_ncard h (Set.finite_range _)
  rw [(hf.2.2.mono (caps_subset f)).ncard_image, Set.ncard_range_of_injective hi,
    Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  exact hle

private lemma ribbon_of_zero {f : Euclidean 2 → Euclidean 4} (hf : excellent f)
    (hn : (caps f).ncard ≤ 0) : IsRibbonPosition f := by
  intro x hx hcrit
  refine ⟨hf.2.1 x ⟨hx, hcrit⟩, fun hmax => ?_⟩
  exact (not_lt_of_ge hn) ((Set.ncard_pos (finite_caps hf)).mpr ⟨x, hx, hmax⟩)

private lemma transport {f : Euclidean 2 → Euclidean 4} (hf : IsSliceDisk f)
    (hr : IsRibbonPosition f) {F A : Euclidean 4 → Euclidean 4}
    (hs : ContDiff ℝ ∞ F) (hi : Function.Injective F)
    (hd : ∀ y, Function.Injective (fderiv ℝ F y))
    (hn : ∀ y, ‖F y‖ = ‖y‖) (ha : ∀ y, ‖y‖ = 1 → F y = A y) :
    IsSliceDisk (F ∘ f) ∧ (F ∘ f) '' BoundaryCircle = A '' (f '' BoundaryCircle) ∧
      IsRibbonPosition (F ∘ f) := by
  have he : radialHeight (F ∘ f) = radialHeight f := by
    funext x
    simp only [radialHeight, Function.comp_apply, hn]
  refine ⟨⟨hs.comp hf.1, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy h
    exact hf.2.1 hx hy (hi h)
  · intro x hx
    obtain ⟨hdf, hle, hb, hreg⟩ := hf.2.2 x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fderiv_comp x (hs.differentiable (by simp) (f x)) (hf.1.differentiable (by simp) x)]
      exact (hd (f x)).comp hdf
    · exact (hn (f x)).trans_le hle
    · simpa only [Function.comp_apply, hn] using hb
    · rw [he]
      exact hreg
  · rw [Set.image_comp]
    apply Set.image_congr
    rintro _ ⟨x, hx, rfl⟩
    exact ha (f x) ((hf.2.2 x (Metric.sphere_subset_closedBall hx)).2.2.1.mpr hx)
  · unfold IsRibbonPosition
    rw [he]
    exact hr

def H1 : Prop :=
  ∀ f : Euclidean 2 → Euclidean 4, IsSliceDisk f →
    ∃ g : Euclidean 2 → Euclidean 4, Set.EqOn g f BoundaryCircle ∧
      IsSliceDisk g ∧
      (∀ x ∈ {y ∈ Metric.ball (0 : Euclidean 2) 1 | fderiv ℝ (radialHeight g) y = 0},
        Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight g)) x)) ∧
      Set.InjOn (radialHeight g)
        {x ∈ Metric.ball (0 : Euclidean 2) 1 | fderiv ℝ (radialHeight g) x = 0}

def H2 : Prop :=
  let C := fun f : Euclidean 2 → Euclidean 4 =>
    {x ∈ Metric.ball (0 : Euclidean 2) 1 | fderiv ℝ (radialHeight f) x = 0}
  let M := fun f : Euclidean 2 → Euclidean 4 =>
    {x ∈ Metric.ball (0 : Euclidean 2) 1 | IsLocalMax (radialHeight f) x}
  let P := fun f : Euclidean 2 → Euclidean 4 =>
    IsSliceDisk f ∧
      (∀ x ∈ C f, Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)) ∧
      Set.InjOn (radialHeight f) (C f)
  ∀ (f : Euclidean 2 → Euclidean 4), P f →
    ∀ (m : ℕ) (t : Fin (m + 1) ↪o ℝ), Set.range t = radialHeight f '' M f →
      ∃ g : Euclidean 2 → Euclidean 4, P g ∧
        radialHeight g '' M g ⊆ Set.range (fun i : Fin m => t i.castSucc) ∧
        ∃ A B : ℝ → Euclidean 4 → Euclidean 4,
          ContDiff ℝ ∞ (Function.uncurry A) ∧ ContDiff ℝ ∞ (Function.uncurry B) ∧
          (∀ y, ‖y‖ = 1 → A 0 y = y) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, ‖y‖ = 1 →
            ‖A s y‖ = 1 ∧ ‖B s y‖ = 1 ∧ B s (A s y) = y ∧ A s (B s y) = y) ∧
          A 1 '' (g '' BoundaryCircle) = f '' BoundaryCircle

def H3 : Prop :=
  ∀ A B : ℝ → Euclidean 4 → Euclidean 4,
    ContDiff ℝ ∞ (Function.uncurry A) → ContDiff ℝ ∞ (Function.uncurry B) →
    (∀ y, ‖y‖ = 1 → A 0 y = y) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, ‖y‖ = 1 →
      ‖A s y‖ = 1 ∧ ‖B s y‖ = 1 ∧ B s (A s y) = y ∧ A s (B s y) = y) →
    ∃ F : Euclidean 4 → Euclidean 4, ContDiff ℝ ∞ F ∧ Function.Injective F ∧
      (∀ y, Function.Injective (fderiv ℝ F y)) ∧
      (∀ y, ‖F y‖ = ‖y‖) ∧ (∀ y, ‖y‖ = 1 → F y = A 1 y)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_slice_ribbon_problem_0.main := by
  intro h₁ h₂ h₃ K hK
  have solveCaps : ∀ n : ℕ, ∀ f : Euclidean 2 → Euclidean 4,
      excellent f → (caps f).ncard ≤ n →
      ∃ r : Euclidean 2 → Euclidean 4,
        IsSliceDisk r ∧ r '' BoundaryCircle = f '' BoundaryCircle ∧ IsRibbonPosition r := by
    intro n
    induction n with
    | zero =>
      intro f hf hn
      exact ⟨f, hf.1, rfl, ribbon_of_zero hf hn⟩
    | succ m ih =>
      intro f hf hn
      rcases lt_or_eq_of_le hn with hlt | heq
      · exact ih f hf (Nat.le_of_lt_succ hlt)
      obtain ⟨t, ht⟩ := list_caps hf heq
      obtain ⟨g, hg, hlevels, A, B, hA, hB, hstart, hiso, hend⟩ := h₂ f hf m t ht
      have hbound : (caps g).ncard ≤ m := remaining_bound hg t hlevels
      obtain ⟨r, hr, hrg, hpos⟩ := ih g hg hbound
      obtain ⟨F, hs, hi, hd, hnorm, ha⟩ := h₃ A B hA hB hstart hiso
      obtain ⟨hdisk, himage, hribbon⟩ := transport hr hpos hs hi hd hnorm ha
      refine ⟨F ∘ r, hdisk, ?_, hribbon⟩
      rw [himage, hrg, hend]
  obtain ⟨f, hf, hboundary⟩ := hK
  obtain ⟨g, hgf, hg⟩ := h₁ f hf
  obtain ⟨r, hr, hrg, hpos⟩ := solveCaps (caps g).ncard g hg le_rfl
  exact ⟨r, hr, hrg.trans (hgf.image_eq.trans hboundary), hpos⟩

end OMA.R_opg_slice_ribbon_problem_0_R3

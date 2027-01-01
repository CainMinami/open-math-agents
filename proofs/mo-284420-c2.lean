import OMAStatements.S_mo_284420_c2

open OMA.S_mo_284420_c2
open scoped Topology

namespace Argmin284420

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {f : X × Y → ℝ} {μ : ℝ}

def Bound (f : X × Y → ℝ) (μ : ℝ) : Prop :=
  ∀ x y w, f (x,y) + partialY f (x,y) (w-y) + μ * ‖w-y‖ ^ 2 ≤ f (x,w)

lemma lineDeriv (a d : X) (t : ℝ) : HasDerivAt (fun r : ℝ => a + r • d) d t := by
  simpa using ((hasDerivAt_id' t).smul_const d).const_add a

lemma regular (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (partialY f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_comp contDiff_const

lemma stationary (hf : ContDiff ℝ 2 f) (x : X) (y : Y)
    (h : ∀ w, f (x,y) ≤ f (x,w)) : partialY f (x,y) = 0 := by
  have hm : IsLocalMin (fun w => f (x,w)) y := Filter.Eventually.of_forall h
  have hd : HasFDerivAt (fun w : Y => (x,w)) (ContinuousLinearMap.inr ℝ X Y) y :=
    (hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id _)
  exact ((hf.differentiable (by norm_num) (x,y)).hasFDerivAt.comp y hd).fderiv.symm.trans
    hm.fderiv_eq_zero

variable [FiniteDimensional ℝ Y]

lemma minimum (hf : ContDiff ℝ 2 f) (hp : 0 < μ) (hb : Bound f μ) (x : X) :
    ∃ y : Y, ∀ w, f (x,y) ≤ f (x,w) := by
  have hc : Continuous (fun y : Y => f (x,y)) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  apply hc.exists_forall_le_of_isBounded 0
  rw [Metric.isBounded_iff_subset_closedBall (0 : Y)]
  refine ⟨‖partialY f (x,0)‖ / μ, ?_⟩
  intro y hy
  change f (x,y) ≤ f (x,0) at hy
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hp]
  have h := hb x 0 y
  rw [sub_zero] at h
  have hl := (abs_le.mp ((partialY f (x,0)).le_opNorm y)).1
  by_cases he : y = 0
  · simp [he]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr he)
  nlinarith

set_option maxHeartbeats 1000000 in
lemma invertible (hg : ContDiff ℝ 1 (partialY f)) (hp : 0 < μ) (hb : Bound f μ)
    (x : X) (y : Y) :
    ((fderiv ℝ (partialY f) (x,y)).comp (ContinuousLinearMap.inr ℝ X Y)).IsInvertible := by
  let A := (fderiv ℝ (partialY f) (x,y)).comp (ContinuousLinearMap.inr ℝ X Y)
  have hi : Function.Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    change fderiv ℝ (partialY f) (x,y) (0,v) = 0 at hv
    let l := fun t : ℝ => y + t • v
    let g := fun t : ℝ => partialY f (x,l t) v - t * (μ * ‖v‖ ^ 2)
    have hm : Monotone g := by
      intro a b hab
      rcases hab.eq_or_lt with rfl | hlt
      · exact le_rfl
      have h₁ := hb x (l a) (l b)
      have h₂ := hb x (l b) (l a)
      have he : l b - l a = (b-a) • v := by simp [l, sub_smul]
      rw [he, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h₁
      rw [← neg_sub (l b), he, map_neg, map_smul, smul_eq_mul, norm_neg,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h₂
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
      unfold g
      linarith only [h₁, h₂, show 0 ≤ μ * (b-a)^2 * ‖v‖^2 by positivity]
    have hd : HasDerivAt (fun t => (x,l t)) (0,v) (0 : ℝ) :=
      (hasDerivAt_const (0 : ℝ) x).prodMk (lineDeriv y v 0)
    have hj := ((hg.differentiable one_ne_zero (x,l 0)).hasFDerivAt.comp_hasDerivAt (f := fun t => (x,l t)) 0 hd).clm_apply
      (hasDerivAt_const (0 : ℝ) v)
    have hk := (hj.sub ((hasDerivAt_id' (0 : ℝ)).mul_const (μ * ‖v‖^2))).nonneg_of_monotone hm
    simp [l, hv] at hk
    by_contra hn
    exact (not_lt_of_ge hk) (by positivity)
  have hr : Module.finrank ℝ Y = Module.finrank ℝ (Y →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ Y).toLinearEquiv.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hi
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv, rfl⟩

omit [FiniteDimensional ℝ Y] in
lemma transport (hg : ContDiff ℝ 1 (partialY f)) (s : X → Y) (hs : ContDiff ℝ 1 s)
    (hz : ∀ x y, partialY f (x,y) = 0 ↔ y = s x) (a b : X) :
    (∃! z : ℝ → Y, Transport f a b (s a) z) ∧
    (∀ w : ℝ → Y, Transport f a b (s a) w → w 1 = s b) := by
  let l := fun t : ℝ => a + t • (b-a)
  have hl (t : ℝ) : HasDerivAt l (b-a) t := lineDeriv a (b-a) t
  have chain (w : ℝ → Y) (t : ℝ) (v : Y) (hw : HasDerivAt w v t) :
      HasDerivAt (fun r => partialY f (l r,w r))
        (fderiv ℝ (partialY f) (l t,w t) (b-a,v)) t :=
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (f := fun r => (l r,w r)) t ((hl t).prodMk hw)
  have uniq (w : ℝ → Y) (hw : Transport f a b (s a) w) : w = s ∘ l := by
    have hd (t : ℝ) : HasDerivAt (fun r => partialY f (l r,w r)) 0 t := by
      obtain ⟨v,hv,he⟩ := hw.2 t
      rw [← he]; exact chain w t v hv
    funext t
    apply (hz (l t) (w t)).mp
    exact (is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) t 0).trans ((hz (l 0) (w 0)).mpr (by simp [l,hw.1]))
  refine ⟨⟨s ∘ l, ⟨by simp [l], ?_⟩, uniq⟩, ?_⟩
  · intro t
    have hd := (hs.differentiable one_ne_zero (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
    refine ⟨_,hd, (chain _ t _ hd).unique ?_⟩
    have he : (fun r => partialY f (l r,(s ∘ l) r)) = fun _ => 0 :=
      funext fun r => (hz _ _).mpr rfl
    rw [he]
    exact hasDerivAt_const _ _
  · intro w hw
    rw [uniq w hw]
    simp [l]

end Argmin284420

open Argmin284420

theorem OMA.solution : type_of% @OMA.S_mo_284420_c2.main := by
  intro X Y _ _ _ _ _ _ f hf h
  obtain ⟨μ,hp,hb⟩ := h
  have hc : Bound f μ := by
    intro x y w
    have he : (x,w) - (x,y) = ContinuousLinearMap.inr ℝ X Y (w-y) := by
      ext <;> simp
    have hh := hb (x,y) (x,w)
    rw [he] at hh
    simpa [partialY] using hh
  choose s hs using minimum hf hp hc
  have hg := regular hf
  have hz (x : X) (y : Y) : partialY f (x,y) = 0 ↔ y = s x := by
    constructor
    · intro hy
      have hi := hc x y (s x)
      rw [hy, zero_apply] at hi
      by_contra hn
      have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
      linarith only [hi, hs x y, show 0 < μ * ‖s x - y‖^2 by positivity]
    · rintro rfl
      exact stationary hf x _ (hs x)
  have hd : ContDiff ℝ 1 s := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hu := hg.contDiffAt (x := (x,s x))
    have hi := invertible hg hp hc x (s x)
    apply (hu.contDiffAt_implicitFunction one_ne_zero hi).congr_of_eventuallyEq
    filter_upwards [hu.eventually_apply_implicitFunction one_ne_zero hi] with w hw
    exact ((hz w _).mp (hw.trans ((hz x _).mpr rfl))).symm
  refine ⟨s,hd,?_,transport hg s hd hz⟩
  intro x y
  exact ⟨fun h => (hz x y).mp (stationary hf x y h), fun e => e.symm ▸ hs x⟩

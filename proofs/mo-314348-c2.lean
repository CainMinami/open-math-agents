import OMAStatements.S_mo_314348_c2
import Mathlib

namespace Aff314348
open OMA.S_mo_314348_c2
open scoped BoundedContinuousFunction

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

open Classical in
noncomputable def ext0 {D : Set E} (f : (D →ᵇ ℝ)) (x : E) : ℝ := if h : x ∈ D then f ⟨x, h⟩ else 0

lemma ext0_eq {D : Set E} (f : (D →ᵇ ℝ)) (x : D) : ext0 f x = f x := by
  simp [ext0]

lemma ext0_aff {D : Set E} (hD : Convex ℝ D) (f : A D) {x y : E} (hx : x ∈ D) (hy : y ∈ D)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ext0 f.1 (a • x + b • y) = a * ext0 f.1 x + b * ext0 f.1 y := by
  have h := f.2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, hD hx hy ha hb hab⟩ a b ha hb hab rfl
  rw [← ext0_eq, ← ext0_eq, ← ext0_eq] at h
  exact h

lemma cvx {D : Set E} (hD : Convex ℝ D) (f : A D) : ConvexOn ℝ D (ext0 f.1) :=
  ⟨hD, fun _ hx _ hy _ _ ha hb hab => (ext0_aff hD f hx hy ha hb hab).le⟩

lemma ccv {D : Set E} (hD : Convex ℝ D) (f : A D) : ConcaveOn ℝ D (ext0 f.1) :=
  ⟨hD, fun _ hx _ hy _ _ ha hb hab => (ext0_aff hD f hx hy ha hb hab).ge⟩

lemma jensen {ι : Type} [Fintype ι] {D : Set E} (hD : Convex ℝ D) (f : A D) (t : ι → ℝ) (p : ι → E)
    (ht : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1) (hp : ∀ i, p i ∈ D) :
    ext0 f.1 (∑ i, t i • p i) = ∑ i, t i * ext0 f.1 (p i) :=
  le_antisymm
    ((cvx hD f).map_sum_le (fun i _ => ht i) h1 (fun i _ => hp i))
    ((ccv hD f).le_map_sum (fun i _ => ht i) h1 (fun i _ => hp i))

/-- restriction to the extreme points -/
def R (D : Set E) : A D →ₗ[ℝ] (D.extremePoints ℝ → ℝ) where
  toFun f v := f.1 (pt v)
  map_add' f g := rfl
  map_smul' c f := rfl

lemma dep_kills {D : Set E} [Fintype (D.extremePoints ℝ)] (hD : Convex ℝ D)
    (u : D.extremePoints ℝ → ℝ) (h0 : ∑ v, u v = 0) (h1 : ∑ v, u v • (v : E) = 0) (f : A D) :
    ∑ v, u v * f.1 (pt v) = 0 := by
  set P := fun v => max (u v) 0 with hP
  set N := fun v => max (-u v) 0 with hN
  have hPN : ∀ v, u v = P v - N v := by
    intro v; simp only [hP, hN]
    rcases le_total 0 (u v) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hPp : ∀ v, 0 ≤ P v := fun v => le_max_right _ _
  have hNp : ∀ v, 0 ≤ N v := fun v => le_max_right _ _
  have e0 : ∑ v, P v = ∑ v, N v := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h0]
    exact Finset.sum_congr rfl fun v _ => (hPN v).symm
  have e1 : ∑ v, P v • (v : E) = ∑ v, N v • (v : E) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
    exact Finset.sum_congr rfl fun v _ => by rw [hPN v, sub_smul]
  have hval : ∀ v : D.extremePoints ℝ, f.1 (pt v) = ext0 f.1 (v : E) := fun v =>
    (ext0_eq f.1 (pt v)).symm
  have hsplit : ∑ v, u v * f.1 (pt v) =
      ∑ v, P v * ext0 f.1 (v : E) - ∑ v, N v * ext0 f.1 (v : E) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hval, hPN v]; ring
  rw [hsplit]
  rcases (Finset.sum_nonneg fun v _ => hPp v : 0 ≤ ∑ v, P v).eq_or_lt with hs | hs
  · have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hPp v).mp hs.symm
    have a2 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hNp v).mp (e0 ▸ hs.symm)
    rw [Finset.sum_eq_zero fun v hv => by rw [a1 v hv, zero_mul],
      Finset.sum_eq_zero fun v hv => by rw [a2 v hv, zero_mul], sub_zero]
  · set s := ∑ v, P v with hsdef
    have j : ∀ Q : D.extremePoints ℝ → ℝ, (∀ v, 0 ≤ Q v) → ∑ v, Q v = s →
        s * ext0 f.1 (s⁻¹ • ∑ v, Q v • (v : E)) = ∑ v, Q v * ext0 f.1 (v : E) := by
      intro Q hQ hQs
      have := jensen hD f (fun v => s⁻¹ * Q v) (fun v : D.extremePoints ℝ => (v : E))
        (fun v => mul_nonneg (inv_nonneg.mpr hs.le) (hQ v))
        (by rw [← Finset.mul_sum, hQs, inv_mul_cancel₀ hs.ne']) (fun v => v.2.1)
      simp only [mul_smul, mul_assoc] at this
      rw [← Finset.smul_sum, ← Finset.mul_sum] at this
      rw [this, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [← j P hPp rfl, ← j N hNp e0.symm, e1, sub_self]

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

lemma hull {D : Set E} [CompactSpace D] [Fintype (D.extremePoints ℝ)] (hD : Convex ℝ D) :
    convexHull ℝ (D.extremePoints ℝ) = D := by
  have h := closure_convexHull_extremePoints (isCompact_iff_compactSpace.mpr ‹_›) hD
  rwa [((Set.toFinite (D.extremePoints ℝ)).isClosed_convexHull ℝ).closure_eq] at h

lemma R_norm {D : Set E} [CompactSpace D] [Fintype (D.extremePoints ℝ)] (hD : Convex ℝ D)
    (f : A D) : ‖R D f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun v => f.1.norm_coe_le_norm (pt v)
  · change ‖f.1‖ ≤ _
    rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro x
    have hx : (x : E) ∈ convexHull ℝ (D.extremePoints ℝ) := by rw [hull hD]; exact x.2
    obtain ⟨y, hy, h1⟩ := (cvx hD f).exists_ge_of_mem_convexHull extremePoints_subset hx
    obtain ⟨z, hz, h2⟩ := (ccv hD f).exists_le_of_mem_convexHull extremePoints_subset hx
    have k1 := norm_le_pi_norm (R D f) ⟨y, hy⟩
    have k2 := norm_le_pi_norm (R D f) ⟨z, hz⟩
    rw [ext0_eq] at h1 h2
    have e1 : ext0 f.1 y = R D f ⟨y, hy⟩ := ext0_eq f.1 (pt ⟨y, hy⟩)
    have e2 : ext0 f.1 z = R D f ⟨z, hz⟩ := ext0_eq f.1 (pt ⟨z, hz⟩)
    rw [e1] at h1
    rw [e2] at h2
    rw [Real.norm_eq_abs] at *
    rw [abs_le] at *
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

lemma R_inj {D : Set E} [CompactSpace D] [Fintype (D.extremePoints ℝ)] (hD : Convex ℝ D) :
    Function.Injective (R D) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h := R_norm hD f
  rw [hf, norm_zero] at h
  exact Subtype.ext (norm_eq_zero.mp (h.symm : ‖f.1‖ = 0))

lemma exists_rep {D : Set E} [CompactSpace D] [Fintype (D.extremePoints ℝ)] (hD : Convex ℝ D)
    (L : A D →L[ℝ] ℝ) : ∃ w : D.extremePoints ℝ → ℝ,
      (∀ f : A D, L f = ∑ v, w v * f.1 (pt v)) ∧
      IsLeast {C : ℝ | 0 ≤ C ∧ ∀ f : A D, |L f| ≤ C * ‖f‖} (∑ v, |w v|) := by
  classical
  let e := LinearEquiv.ofInjective (R D) (R_inj hD)
  let L' : (LinearMap.range (R D)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((L : A D →ₗ[ℝ] ℝ).comp (e.symm : _ →ₗ[ℝ] A D))
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq _ L'
  have hL' : ∀ x, L' x = L (e.symm x) := fun x => rfl
  have hgs : ∀ h : D.extremePoints ℝ → ℝ, g h = ∑ v, g (Pi.single v 1) * h v := by
    intro h
    conv_lhs => rw [pi_eq_sum_univ' h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have rep : ∀ f : A D, L f = ∑ v, g (Pi.single v 1) * f.1 (pt v) := by
    intro f
    have h1 := hg (e f)
    rw [hL', e.symm_apply_apply] at h1
    rw [← h1, hgs]
    rfl
  refine ⟨fun v => g (Pi.single v 1), rep, ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩, ?_⟩
  · intro f
    rw [rep, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (f.1.norm_coe_le_norm (pt v)) (abs_nonneg _)
  · rintro C ⟨hC, hb⟩
    have hLC : ‖L'‖ ≤ C := by
      refine L'.opNorm_le_bound hC fun x => ?_
      have h1 := hb (e.symm x)
      rw [← R_norm hD] at h1
      have h2 : R D (e.symm x) = x := congrArg Subtype.val (e.apply_symm_apply x)
      rw [h2] at h1
      exact h1
    have h1 := g.le_opNorm (fun v => SignType.sign (g (Pi.single v 1)) : D.extremePoints ℝ → ℝ)
    rw [hgs] at h1
    have h2 : ‖(fun v => SignType.sign (g (Pi.single v 1)) : D.extremePoints ℝ → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun v => ?_
      rcases SignType.sign (g (Pi.single v 1)) with _ | _ | _ <;> simp
    have h3 : ∑ v, |g (Pi.single v 1)| ≤ ‖g‖ * 1 := by
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (h1.trans
        (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))))
      exact Finset.sum_congr rfl fun v _ => (self_mul_sign _).symm
    rw [mul_one, hgn] at h3
    exact h3.trans hLC

/-- restriction of a continuous affine function `φ + c` to `D` -/
noncomputable def resA (D : Set E) [CompactSpace D] (φ : StrongDual ℝ E) (c : ℝ) : A D :=
  ⟨BoundedContinuousFunction.mkOfCompact ⟨fun x => φ x + c, by fun_prop⟩, by
    intro x y z a b _ _ hab hz
    change φ z + c = a * (φ x + c) + b * (φ y + c)
    rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (-c) * hab⟩

lemma unique_iff {D : Set E} [CompactSpace D] [Fintype (D.extremePoints ℝ)] (hD : Convex ℝ D) :
    (∀ L : A D →L[ℝ] ℝ, ∃! w : D.extremePoints ℝ → ℝ,
      ∀ f : A D, L f = ∑ v, w v * f.1 (pt v)) ↔
      AffineIndependent ℝ (fun v : D.extremePoints ℝ => (v : E)) := by
  rw [affineIndependent_iff_of_fintype]
  constructor
  · intro H u h0 h1
    rw [Finset.weightedVSub_eq_linear_combination _ h0] at h1
    obtain ⟨w, _, hw⟩ := H 0
    have a := hw 0 (fun f => by simp)
    have b := hw u (fun f => by rw [dep_kills hD u h0 h1 f]; rfl)
    intro i
    rw [b, ← a]; rfl
  · intro H L
    obtain ⟨w, hw, -⟩ := exists_rep hD L
    refine ⟨w, hw, fun w' hw' => ?_⟩
    have key : ∀ f : A D, ∑ v, (w' v - w v) * f.1 (pt v) = 0 := by
      intro f
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hw, ← hw', sub_self]
    have h0 : ∑ v, (w' v - w v) = 0 := by
      have := key (resA D 0 1)
      simpa [resA] using this
    have h1 : ∑ v, (w' v - w v) • (v : E) = 0 := by
      by_contra hne
      obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_point hne
      have := key (resA D φ 0)
      rw [map_zero, map_sum] at hφ
      apply hφ.ne
      rw [← this]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_smul, smul_eq_mul]
      change _ = _ * (φ v + 0)
      rw [add_zero]
    funext v
    exact sub_eq_zero.mp (H _ h0 (by rw [Finset.weightedVSub_eq_linear_combination _ h0]; exact h1) v)

end Aff314348

theorem OMA.solution : type_of% @OMA.S_mo_314348_c2.main := by
  intro E _ _ _ _ _ _ _ D _ _ hD
  exact ⟨Aff314348.exists_rep hD, Aff314348.unique_iff hD⟩

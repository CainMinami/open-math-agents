import OMAStatements.S_mo_314348_c2
import Mathlib

open OMA.S_mo_314348_c2
open scoped BigOperators BoundedContinuousFunction
open Set

theorem OMA.solution : type_of% @OMA.S_mo_314348_c2.main := by
  classical
  intro E _ _ _ _ _ _ _ D _ _ hD
  letI : NormedAddCommGroup (A D) := Submodule.normedAddCommGroup (A D)
  letI : NormedSpace ℝ (A D) := Submodule.normedSpace (A D)
  let V := D.extremePoints ℝ
  have hfin : V.Finite := Set.toFinite _
  have hc : IsCompact D := isCompact_iff_compactSpace.mpr inferInstance
  have hh : convexHull ℝ V = D := by
    have hcompact : IsCompact (convexHull ℝ V) := hfin.isCompact_convexHull ℝ
    have hkm : closure (convexHull ℝ V) = D := closure_convexHull_extremePoints hc hD
    rwa [hcompact.isClosed.closure_eq] at hkm
  let R : A D →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f v => f.1 (pt v)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hn (f : A D) : ‖R f‖ = ‖f‖ := by
    have hb : 0 ≤ ‖R f‖ := norm_nonneg _
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun v =>
        BoundedContinuousFunction.norm_coe_le_norm f.1 (pt v)
    · change ‖f.1‖ ≤ _
      apply (BoundedContinuousFunction.norm_le hb).2
      let S : Set E := {x | ∃ y : D, (y : E) = x ∧ ‖f.1 y‖ ≤ ‖R f‖}
      have hv : V ⊆ S := fun x hx =>
        ⟨pt ⟨x, hx⟩, rfl, norm_le_pi_norm (R f) ⟨x, hx⟩⟩
      have hs : Convex ℝ S := by
        rintro x ⟨x', rfl, hx⟩ y ⟨y', rfl, hy⟩ a b ha hb' hab
        have hz := hD x'.2 y'.2 ha hb' hab
        refine ⟨⟨_, hz⟩, rfl, ?_⟩
        rw [f.2 x' y' ⟨_, hz⟩ a b ha hb' hab rfl]
        calc
          _ ≤ ‖a * f.1 x'‖ + ‖b * f.1 y'‖ := norm_add_le _ _
          _ ≤ a * ‖R f‖ + b * ‖R f‖ := by
            simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb'] using
              add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb')
          _ = _ := by rw [← add_mul, hab, one_mul]
      intro x
      have hx : (x : E) ∈ convexHull ℝ V := hh.symm ▸ x.2
      obtain ⟨y, hy, h⟩ := convexHull_min hv hs hx
      rwa [show y = x from Subtype.ext hy] at h
  have hi : Function.Injective R := by
    intro f g h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hn, map_sub, h, sub_self, norm_zero]
  have hex (L : A D →L[ℝ] ℝ) : ∃ w : V → ℝ,
      (∀ f : A D, L f = ∑ v, w v * f.1 (pt v)) ∧
      IsLeast {C : ℝ | 0 ≤ C ∧ ∀ f : A D, |L f| ≤ C * ‖f‖} (∑ v, |w v|) := by
    let j := LinearEquiv.ofInjective R hi
    have hj (f : A D) : ‖j f‖ = ‖f‖ := hn f
    let i : A D ≃ₗᵢ[ℝ] R.range := ⟨j, hj⟩
    let M := L.comp i.symm.toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨N, hN, hnorm⟩ : ∃ N : (V → ℝ) →L[ℝ] ℝ,
        (∀ x : R.range, N x = M x) ∧ ‖N‖ = ‖M‖ := exists_extension_norm_eq R.range M
    have hML : ‖M‖ = ‖L‖ := by
      apply le_antisymm
      · apply M.opNorm_le_bound (norm_nonneg L)
        intro x
        simpa [M] using L.le_opNorm (i.symm x)
      · apply L.opNorm_le_bound (norm_nonneg M)
        intro f
        simpa [M] using M.le_opNorm (i f)
    let w : V → ℝ := fun v => N (Pi.single v 1)
    have hrep (x : V → ℝ) : N x = ∑ v, w v * x v := by
      have hsum : ∑ v, x v • Pi.single v (1 : ℝ) = x := by
        ext v
        simp [Pi.single_apply]
      conv_lhs => rw [← hsum]
      simp [w, mul_comm]
    have hw : ∑ v, |w v| = ‖L‖ := by
      apply le_antisymm
      · let s : V → ℝ := fun v => if 0 ≤ w v then 1 else -1
        have hsw : N s = ∑ v, |w v| := by
          rw [hrep]
          apply Finset.sum_congr rfl
          intro v _
          by_cases h : 0 ≤ w v <;> simp [s, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
        have hs : ‖s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun v => by
          unfold s
          split <;> simp)
        calc
          _ = N s := hsw.symm
          _ ≤ ‖N s‖ := le_abs_self _
          _ ≤ ‖N‖ * ‖s‖ := N.le_opNorm s
          _ ≤ ‖L‖ := by simpa [hnorm, hML] using
              mul_le_mul_of_nonneg_left hs (norm_nonneg N)
      · rw [← hML, ← hnorm]
        apply N.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        intro x
        rw [hrep]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun v _ => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x v) (abs_nonneg _)
    refine ⟨w, fun f => ?_, ?_⟩
    · have h := hN (i f)
      change N (R f) = L (i.symm (i f)) at h
      rw [i.symm_apply_apply, hrep] at h
      exact h.symm
    · rw [hw]
      exact ⟨⟨norm_nonneg _, L.le_opNorm⟩, fun C h => L.opNorm_le_bound h.1 h.2⟩
  refine ⟨hex, ?_⟩
  have hrel : AffineIndependent ℝ (fun v : V => (v : E)) ↔
      ∀ w : V → ℝ, (∑ v, w v) = 0 →
        (∑ v, w v • (v : E)) = 0 → w = 0 := by
    rw [affineIndependent_iff_of_fintype]
    have heq (w : V → ℝ) (hw : ∑ v, w v = 0) :
        Finset.univ.weightedVSub (fun v : V => (v : E)) w = ∑ v, w v • (v : E) := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : E)]
      simp [Finset.weightedVSubOfPoint_apply]
    constructor
    · intro h w hw hz
      exact funext (h w hw ((heq w hw).trans hz))
    · intro h w hw hz v
      exact congrFun (h w hw ((heq w hw).symm.trans hz)) v
  have hadd (F : E →L[ℝ] ℝ) : ∃ f : A D, ∀ x : D, f.1 x = F x := by
    let g : C(D, ℝ) := ⟨fun x => F x, F.continuous.comp continuous_subtype_val⟩
    let b := BoundedContinuousFunction.mkOfCompact g
    refine ⟨⟨b, ?_⟩, fun _ => rfl⟩
    intro x y z a b' _ _ _ hz
    change F (z : E) = _
    rw [hz, map_add, map_smul, map_smul] <;> rfl
  have hone : ∃ f : A D, ∀ x : D, f.1 x = 1 := by
    refine ⟨⟨BoundedContinuousFunction.const D 1, ?_⟩, fun _ => rfl⟩
    intro x y z a b _ _ hab _
    simpa using hab.symm
  constructor
  · intro hu
    rw [hrel]
    intro w hw hz
    obtain ⟨u, _, hu⟩ := hu 0
    have hzero : ∀ f : A D, (0 : A D →L[ℝ] ℝ) f = ∑ v, (0 : V → ℝ) v * f.1 (pt v) := by
      simp
    apply (hu w ?_).trans (hu 0 hzero).symm
    intro f
    change 0 = _
    have hg : Convex ℝ {p : E × ℝ | ∃ x : D, ((x : E), f.1 x) = p} := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
      have hz' := hD x.2 y.2 ha hb hab
      exact ⟨⟨_, hz'⟩, Prod.ext rfl (f.2 x y ⟨_, hz'⟩ a b ha hb hab rfl)⟩
    let t : ℝ := ∑ v, |w v|
    have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rcases ht.eq_or_lt with ht | ht
    · have hzero' := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => abs_nonneg (w v)).mp ht.symm
      exact (Finset.sum_eq_zero fun v hv => by simp [(abs_eq_zero.mp (hzero' v hv))]).symm
    let p : V → E × ℝ := fun v => (v, f.1 (pt v))
    have hp (v : V) : p v ∈ {p : E × ℝ | ∃ x : D, ((x : E), f.1 x) = p} := ⟨pt v, rfl⟩
    have lift (a : V → ℝ) (ha : ∀ v, 0 ≤ a v) (hs : ∑ v, a v = t) :=
      hg.sum_mem (w := fun v => t⁻¹ * a v) (z := p)
        (fun v _ => mul_nonneg (inv_nonneg.mpr ht.le) (ha v))
        (by rw [← Finset.mul_sum, hs, inv_mul_cancel₀ ht.ne']) (fun v _ => hp v)
    obtain ⟨x, hx⟩ := lift (fun v => |w v|) (fun v => abs_nonneg _) rfl
    obtain ⟨y, hy⟩ := lift (fun v => |w v| + w v) (fun v => by linarith [neg_abs_le (w v)])
      (by rw [Finset.sum_add_distrib, hw, add_zero])
    have hab (a : V → ℝ) :
        (∑ v, (t⁻¹ * a v) • p v) = t⁻¹ • (∑ v, a v • p v) := by
      simp only [Finset.smul_sum, smul_smul]
    rw [hab] at hx hy
    simp only [add_smul, Finset.sum_add_distrib] at hy
    have hxy : x = y := by
      apply Subtype.ext
      have h1 := congrArg (LinearMap.fst ℝ E ℝ) hx
      have h2 := congrArg (LinearMap.fst ℝ E ℝ) hy
      simp only [map_smul, map_add, map_sum, LinearMap.fst_apply, p, hz, add_zero] at h1 h2
      exact h1.trans h2.symm
    have h1 := congrArg (LinearMap.snd ℝ E ℝ) hx
    have h2 := congrArg (LinearMap.snd ℝ E ℝ) hy
    simp only [map_smul, map_add, map_sum, LinearMap.snd_apply, p, smul_eq_mul, hxy] at h1 h2
    have h := h1.symm.trans h2
    rw [mul_add] at h
    have hmul : t⁻¹ * (∑ v, w v * f.1 (pt v)) = 0 := by linarith
    exact ((mul_eq_zero.mp hmul).resolve_left (inv_ne_zero ht.ne')).symm
  · intro ha L
    obtain ⟨w, hw, _⟩ := hex L
    refine ⟨w, hw, fun u hu => ?_⟩
    have he (f : A D) : ∑ v, (u - w) v * f.1 (pt v) = 0 := by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((hu f).symm.trans (hw f))
    apply sub_eq_zero.mp
    apply hrel.mp ha (u - w)
    · obtain ⟨f, hf⟩ := hone
      simpa [hf] using he f
    · by_contra h
      obtain ⟨F, hF⟩ : ∃ F : E →L[ℝ] ℝ, F (∑ v, (u - w) v • (v : E)) ≠ 0 := SeparatingDual.exists_ne_zero h
      obtain ⟨f, hf⟩ := hadd F
      apply hF
      simpa [hf, pt, map_sum, map_smul, smul_eq_mul] using he f

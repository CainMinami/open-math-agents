import OMAStatements.S_mo_253087_c2
import Mathlib

namespace P253087
open OMA.S_mo_253087_c2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma exists_unit (V : Submodule ℝ E) (h : V ≠ ⊥) : ∃ x, x ∈ greatSphere V := by
  obtain ⟨x, hx, h0⟩ := V.exists_mem_ne_zero_of_ne_bot h
  exact ⟨‖x‖⁻¹ • x, V.smul_mem _ hx, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩

lemma neg_mem' {V : Submodule ℝ E} {x : E} (h : x ∈ greatSphere V) : -x ∈ greatSphere V :=
  ⟨V.neg_mem h.1, by rw [norm_neg]; exact h.2⟩

lemma norm_sq (V : Submodule ℝ E) (a b : ℝ) {p u : E} (hp : p ∈ greatSphere V)
    (hu : u ∈ greatSphere Vᗮ) : ‖a • p + b • u‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h : inner ℝ (a • p) (b • u) = 0 := by
    rw [inner_smul_left, inner_smul_right, hu.1 p hp.1]; simp
  rw [norm_add_sq_real, h, norm_smul, norm_smul, hp.2, hu.2]
  simp

lemma norm_one (V : Submodule ℝ E) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) {p u : E}
    (hp : p ∈ greatSphere V) (hu : u ∈ greatSphere Vᗮ) : ‖a • p + b • u‖ = 1 := by
  have h := norm_sq V a b hp hu
  rw [hab] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

lemma d1 (p u : E) (t : ℝ) : HasDerivAt (fun t => Real.cos t • p + Real.sin t • u)
    ((-Real.sin t) • p + Real.cos t • u) t :=
  ((Real.hasDerivAt_cos t).smul_const p).add ((Real.hasDerivAt_sin t).smul_const u)

lemma d2 (p u : E) (t : ℝ) : HasDerivAt (fun t => (-Real.sin t) • p + Real.cos t • u)
    (-(Real.cos t • p + Real.sin t • u)) t := by
  have h := ((Real.hasDerivAt_sin t).neg.smul_const p).add ((Real.hasDerivAt_cos t).smul_const u)
  rw [neg_smul, neg_smul, ← neg_add] at h
  exact h

lemma proj (V : Submodule ℝ E) [V.HasOrthogonalProjection] (a b : ℝ) {p u : E} (hp : p ∈ V)
    (hu : u ∈ Vᗮ) : V.starProjection (a • p + b • u) = a • p := by
  rw [map_add, map_smul, map_smul, V.starProjection_eq_self_iff.mpr hp,
    (V.starProjection_apply_eq_zero_iff).mpr hu]
  simp

/-- A vector of norm `|c|` in a nonzero submodule is `c` times a unit vector of it. -/
lemma scale (V : Submodule ℝ E) (h : V ≠ ⊥) (c : ℝ) {x : E} (hx : x ∈ V) (hn : ‖x‖ = |c|) :
    ∃ p ∈ greatSphere V, c • p = x := by
  by_cases hc : c = 0
  · obtain ⟨p, hp⟩ := exists_unit V h
    refine ⟨p, hp, ?_⟩
    rw [hc, abs_zero, norm_eq_zero] at hn
    rw [hc, hn, zero_smul]
  · refine ⟨c⁻¹ • x, ⟨V.smul_mem _ hx, ?_⟩, smul_inv_smul₀ hc x⟩
    rw [norm_smul, hn, norm_inv, Real.norm_eq_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hc)]

lemma range_eq (V : Submodule ℝ E) [V.HasOrthogonalProjection] (hV : V ≠ ⊥) (hW : Vᗮ ≠ ⊥)
    (t : ℝ) : Set.range (flow V t) = {x | ‖x‖ = 1 ∧ ‖V.starProjection x‖ = |Real.cos t|} := by
  ext x
  constructor
  · rintro ⟨⟨⟨p, hp⟩, ⟨u, hu⟩⟩, rfl⟩
    refine ⟨norm_one V _ _ (Real.cos_sq_add_sin_sq t) hp hu, ?_⟩
    change ‖V.starProjection (Real.cos t • p + Real.sin t • u)‖ = _
    rw [proj V _ _ hp.1 hu.1, norm_smul, hp.2, mul_one, Real.norm_eq_abs]
  · rintro ⟨h1, h2⟩
    have hy : x - V.starProjection x ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
    have hpy := V.starProjection_apply_mem x
    have hs : ‖x - V.starProjection x‖ = |Real.sin t| := by
      have e : ‖x‖ ^ 2 = ‖V.starProjection x‖ ^ 2 + ‖x - V.starProjection x‖ ^ 2 := by
        have h0 : inner ℝ (V.starProjection x) (x - V.starProjection x) = 0 := hy _ hpy
        have := norm_add_sq_real (V.starProjection x) (x - V.starProjection x)
        rw [h0, add_sub_cancel] at this
        linarith
      rw [h1, h2, sq_abs] at e
      rw [← Real.sqrt_sq (norm_nonneg (x - _)), ← Real.sqrt_sq_eq_abs]
      congr 1
      have := Real.cos_sq_add_sin_sq t
      linarith
    obtain ⟨p, hp, ep⟩ := scale V hV _ hpy h2
    obtain ⟨u, hu, eu⟩ := scale Vᗮ hW _ hy hs
    refine ⟨(⟨p, hp⟩, ⟨u, hu⟩), ?_⟩
    change Real.cos t • p + Real.sin t • u = x
    rw [ep, eu, add_sub_cancel]

lemma neg_ne {V : Submodule ℝ E} {x : E} (h : x ∈ greatSphere V) : -x ≠ x := by
  intro e
  have h0 : x = 0 := by
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]; nth_rewrite 1 [← e]; exact neg_add_cancel x
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have := h.2
  rw [h0, norm_zero] at this
  exact zero_ne_one this

lemma inj_iff (V : Submodule ℝ E) [V.HasOrthogonalProjection] (hV : V ≠ ⊥) (hW : Vᗮ ≠ ⊥)
    (t : ℝ) : Function.Injective (flow V t) ↔ ¬ ∃ k : ℤ, t = k * (Real.pi / 2) := by
  have key : (∃ k : ℤ, t = k * (Real.pi / 2)) ↔ Real.sin t = 0 ∨ Real.cos t = 0 := by
    have h2 : Real.sin (2 * t) = 0 ↔ Real.sin t = 0 ∨ Real.cos t = 0 := by
      rw [Real.sin_two_mul]; simp
    rw [← h2, Real.sin_eq_zero_iff]
    exact exists_congr fun k => ⟨fun h => by rw [h]; ring, fun h => by linarith⟩
  rw [key]
  obtain ⟨p, hp⟩ := exists_unit V hV
  obtain ⟨u, hu⟩ := exists_unit Vᗮ hW
  constructor
  · rintro hi (h | h)
    · have := @hi (⟨p, hp⟩, ⟨u, hu⟩) (⟨p, hp⟩, ⟨-u, neg_mem' hu⟩) (by simp [flow, h])
      simp only [Prod.mk.injEq, Subtype.mk.injEq, true_and] at this
      exact neg_ne hu this.symm
    · have := @hi (⟨p, hp⟩, ⟨u, hu⟩) (⟨-p, neg_mem' hp⟩, ⟨u, hu⟩) (by simp [flow, h])
      simp only [Prod.mk.injEq, Subtype.mk.injEq, and_true] at this
      exact neg_ne hp this.symm
  · rintro h ⟨⟨p, hp⟩, ⟨u, hu⟩⟩ ⟨⟨p', hp'⟩, ⟨u', hu'⟩⟩ e
    change Real.cos t • p + Real.sin t • u = Real.cos t • p' + Real.sin t • u' at e
    push Not at h
    have e1 := congrArg V.starProjection e
    rw [proj V _ _ hp.1 hu.1, proj V _ _ hp'.1 hu'.1] at e1
    have e2 : p = p' := smul_right_injective E h.2 e1
    subst e2
    have e3 : u = u' := smul_right_injective E h.1 (add_left_cancel e)
    subst e3
    rfl

end P253087

open P253087 OMA.S_mo_253087_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_253087_c2.main := by
  intro E _ _ V _ hV hW
  refine ⟨?_, range_eq V hV hW, inj_iff V hV hW, ?_, ?_⟩
  · rintro ⟨⟨p, hp⟩, ⟨u, hu⟩⟩
    have hd : deriv (fun t => flow V t (⟨p, hp⟩, ⟨u, hu⟩))
        = fun t => (-Real.sin t) • p + Real.cos t • u := funext fun t => (d1 p u t).deriv
    refine ⟨by simp [flow], by rw [hd]; simp, fun t => ⟨?_, ?_, ?_⟩⟩
    · exact norm_one V _ _ (Real.cos_sq_add_sin_sq t) hp hu
    · rw [hd]
      exact norm_one V _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq t) hp hu
    · rw [hd]; exact (d2 p u t).deriv
  · intro k
    rw [range_eq V hV hW]
    have hc : Real.cos (k * Real.pi + Real.pi / 2) = 0 := by
      rw [Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
    ext x
    simp only [hc, abs_zero, norm_eq_zero, Set.mem_ofPred_eq, greatSphere,
      V.starProjection_apply_eq_zero_iff]
    exact and_comm
  · intro k
    have hs := Real.sin_int_mul_pi k
    have hc : |Real.cos (k * Real.pi)| = 1 := by rw [Real.abs_cos_int_mul_pi]
    ext x
    constructor
    · rintro ⟨⟨⟨p, hp⟩, ⟨u, hu⟩⟩, rfl⟩
      simp only [flow, hs, zero_smul, add_zero]
      exact ⟨V.smul_mem _ hp.1, by rw [norm_smul, hp.2, mul_one, Real.norm_eq_abs, hc]⟩
    · intro hx
      rw [range_eq V hV hW]
      exact ⟨hx.2, by rw [V.starProjection_eq_self_iff.mpr hx.1, hc, hx.2]⟩

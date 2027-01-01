import OMAStatements.S_mo_143924_c2
import Mathlib

namespace W143924
open OMA.S_mo_143924_c2 Set

/-- The scalar equation `dP = P² ℓ` along segments. -/
private lemma fwd {U : Set (ℝ × ℝ)} (hc : Convex ℝ U) {P : ℝ × ℝ → ℝ} {l : ℝ × ℝ →L[ℝ] ℝ}
    (hP : ∀ p ∈ U, HasFDerivAt P (P p ^ 2 • l) p) {a z : ℝ × ℝ} (ha : a ∈ U) (hz : z ∈ U) :
    P z * (1 - P a * l (z - a)) = P a := by
  set k := l (z - a) with hk
  let γ : ℝ → ℝ × ℝ := fun t => a + t • (z - a)
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht => hc.add_smul_sub_mem ha hz ht
  have dγ : ∀ t, HasDerivAt γ (z - a) t := fun t => by
    simpa [γ] using ((hasDerivAt_id t).smul_const (z - a)).const_add a
  have dg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => P (γ t)) (P (γ t) ^ 2 * k) t := fun t ht => by
    have := (hP _ (hγ t ht)).comp_hasDerivAt t (dγ t)
    exact this
  let E : ℝ → ℝ := fun t => P (γ t) * (1 - P a * (k * t)) - P a
  have dE : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt E (k * P (γ t) * E t) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - P a * (k * t)) (-(P a * k)) t := by
      simpa using (((hasDerivAt_id t).const_mul k).const_mul (P a)).const_sub 1
    refine (((dg t ht).mul h1).sub_const (P a)).congr_deriv ?_
    simp only [E]; ring
  have cg : ContinuousOn (fun t => P (γ t)) (Icc 0 1) := fun t ht => (dg t ht).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (cg.const_smul k)
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := E) (f' := fun t => k * P (γ t) * E t) (δ := 0) (K := C) (ε := 0)
    (a := 0) (b := 1) (fun t ht => (dE t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dE t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [E, γ])
    (fun t ht => by
      rw [norm_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (by simpa using hC t (Ico_subset_Icc_self ht)) (norm_nonneg _)) 1 (by simp)
  rw [gronwallBound_ε0_δ0, norm_le_zero_iff] at this
  simp only [E, γ, one_smul, add_sub_cancel, mul_one] at this
  linarith

private lemma bwd {U : Set (ℝ × ℝ)} (ho : IsOpen U) {P : ℝ × ℝ → ℝ} {l : ℝ × ℝ →L[ℝ] ℝ} {a : ℝ × ℝ}
    (h : ∀ z ∈ U, P z * (1 - P a * l (z - a)) = P a) : ∀ p ∈ U, HasFDerivAt P (P p ^ 2 • l) p := by
  intro p hp
  by_cases h0 : P a = 0
  · have hz : ∀ z ∈ U, P z = 0 := fun z hz => by simpa [h0] using h z hz
    have : P =ᶠ[nhds p] fun _ => (0 : ℝ) := by
      filter_upwards [ho.mem_nhds hp] with z hz' using hz z hz'
    rw [hz p hp]
    simpa using (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq this
  · have hne : ∀ z ∈ U, 1 - P a * l (z - a) ≠ 0 := fun z hz e => h0 (by rw [← h z hz, e, mul_zero])
    have e : P =ᶠ[nhds p] fun z => P a * (1 - P a * l (z - a))⁻¹ := by
      filter_upwards [ho.mem_nhds hp] with z hz
      rw [eq_mul_inv_iff_mul_eq₀ (hne z hz)]; exact h z hz
    have d1 : HasFDerivAt (fun z => 1 - P a * l (z - a)) (-(P a • l)) p :=
      ((l.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const a)).const_mul (P a)).const_sub 1
    have d2 := ((hasDerivAt_inv (hne p hp)).comp_hasFDerivAt p d1).const_mul (P a)
    refine (d2.congr_of_eventuallyEq e).congr_fderiv ?_
    rw [e.self_of_nhds]
    ext <;> simp <;> field_simp

private noncomputable def lq : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
private noncomputable def lm : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma split (U : Set (ℝ × ℝ)) (u v : ℝ × ℝ → ℝ) : Solves U u v ↔
    (∀ p ∈ U, HasFDerivAt (fun q => u q + v q) ((u p + v p) ^ 2 • lq) p) ∧
    (∀ p ∈ U, HasFDerivAt (fun q => u q - v q) ((u p - v p) ^ 2 • lm) p) := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨du, dv, h1, h2, h3, h4⟩ := h p hp
    · refine (du.hasFDerivAt.add dv.hasFDerivAt).congr_fderiv ?_
      ext <;> simp [lq] <;> linarith
    · refine (du.hasFDerivAt.sub dv.hasFDerivAt).congr_fderiv ?_
      ext <;> simp [lm] <;> linarith
  · rintro ⟨h1, h2⟩ p hp
    have du : HasFDerivAt u ((1 / 2 : ℝ) • ((u p + v p) ^ 2 • lq + (u p - v p) ^ 2 • lm)) p := by
      refine (((h1 p hp).add (h2 p hp)).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      simp; ring
    have dv : HasFDerivAt v ((1 / 2 : ℝ) • ((u p + v p) ^ 2 • lq - (u p - v p) ^ 2 • lm)) p := by
      refine (((h1 p hp).sub (h2 p hp)).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      simp; ring
    refine ⟨du.differentiableAt, dv.differentiableAt, ?_⟩
    rw [du.fderiv, dv.fderiv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lq, lm] <;> ring

private lemma part1 {U : Set (ℝ × ℝ)} (u v : ℝ × ℝ → ℝ) {a : ℝ × ℝ} (ho : IsOpen U) (hc : Convex ℝ U) (ha : a ∈ U) :
    Solves U u v ↔ ∀ z ∈ U, hmul (u z, v z) ((1, 0) - hmul (u a, v a) (z - a)) = (u a, v a) := by
  rw [split]
  constructor
  · rintro ⟨h1, h2⟩ z hz
    have e1 := fwd hc h1 ha hz
    have e2 := fwd hc h2 ha hz
    simp [lq, lm] at e1 e2
    ext <;> simp [hmul] <;> linarith
  · intro h
    refine ⟨bwd (a := a) ho fun z hz => ?_, bwd (a := a) ho fun z hz => ?_⟩ <;>
    · have := h z hz
      simp [hmul] at this
      simp [lq, lm]
      linarith [this.1, this.2]

private lemma part2 {U : Set (ℝ × ℝ)} (u v : ℝ × ℝ → ℝ) {a : ℝ × ℝ} (hc : Convex ℝ U) (ha : a ∈ U)
    (h : Solves U u v) (hn : u a ^ 2 ≠ v a ^ 2) : ∃ s t : ℝ, ∀ z ∈ U,
        (z.1 + s) ^ 2 - (z.2 + t) ^ 2 ≠ 0 ∧
        u z = -(z.1 + s) / ((z.1 + s) ^ 2 - (z.2 + t) ^ 2) ∧
        v z = (z.2 + t) / ((z.1 + s) ^ 2 - (z.2 + t) ^ 2) := by
  obtain ⟨h1, h2⟩ := (split U u v).1 h
  have n1 : u a + v a ≠ 0 := fun e => hn (by linear_combination (u a - v a) * e)
  have n2 : u a - v a ≠ 0 := fun e => hn (by linear_combination (u a + v a) * e)
  refine ⟨-a.1 - (1 / (u a + v a) + 1 / (u a - v a)) / 2, -a.2 - (1 / (u a + v a) - 1 / (u a - v a)) / 2, fun z hz => ?_⟩
  have e1 := fwd hc h1 ha hz
  have e2 := fwd hc h2 ha hz
  simp [lq, lm] at e1 e2
  set s := -a.1 - (1 / (u a + v a) + 1 / (u a - v a)) / 2 with hs
  set t := -a.2 - (1 / (u a + v a) - 1 / (u a - v a)) / 2 with ht
  have f1 : (u z + v z) * ((z.1 + s) + (z.2 + t)) = -1 := by
    have : (z.1 + s) + (z.2 + t) = -(1 - (u a + v a) * (z.1 - a.1 + (z.2 - a.2))) / (u a + v a) := by
      rw [hs, ht]; field_simp; ring
    rw [this, mul_div_assoc', div_eq_iff n1]; linarith
  have f2 : (u z - v z) * ((z.1 + s) - (z.2 + t)) = -1 := by
    have : (z.1 + s) - (z.2 + t) = -(1 - (u a - v a) * (z.1 - a.1 - (z.2 - a.2))) / (u a - v a) := by
      rw [hs, ht]; field_simp; ring
    rw [this, mul_div_assoc', div_eq_iff n2]; linarith
  have m1 : (z.1 + s) + (z.2 + t) ≠ 0 := fun e => by rw [e] at f1; norm_num at f1
  have m2 : (z.1 + s) - (z.2 + t) ≠ 0 := fun e => by rw [e] at f2; norm_num at f2
  have m : (z.1 + s) ^ 2 - (z.2 + t) ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero m1 m2
  refine ⟨m, ?_, ?_⟩
  · rw [eq_div_iff m]
    linear_combination ((z.1 + s) - (z.2 + t)) / 2 * f1 + ((z.1 + s) + (z.2 + t)) / 2 * f2
  · rw [eq_div_iff m]
    linear_combination ((z.1 + s) - (z.2 + t)) / 2 * f1 - ((z.1 + s) + (z.2 + t)) / 2 * f2

private lemma entire {P : ℝ × ℝ → ℝ} {l : ℝ × ℝ →L[ℝ] ℝ} (hl : l (1, 0) = 1)
    (hP : ∀ p ∈ (univ : Set (ℝ × ℝ)), HasFDerivAt P (P p ^ 2 • l) p) (a : ℝ × ℝ) : P a = 0 := by
  by_contra h
  have := fwd convex_univ hP (mem_univ a) (mem_univ (a + (P a)⁻¹ • ((1 : ℝ), (0 : ℝ))))
  rw [add_sub_cancel_left, map_smul, hl, smul_eq_mul, mul_one, mul_inv_cancel₀ h, sub_self, mul_zero] at this
  exact h this.symm

end W143924

open W143924 OMA.S_mo_143924_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_143924_c2.main := by
  refine ⟨fun U u v a ho hc ha => ⟨part1 u v ho hc ha, fun h hn => part2 u v hc ha h hn⟩, fun u v => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (split _ u v).1 h
    have e1 := entire (by simp [lq]) h1
    have e2 := entire (by simp [lm]) h2
    constructor <;> funext z <;> have a1 := e1 z <;> have a2 := e2 z <;> simp only [Pi.zero_apply] <;> linarith
  · rintro ⟨rfl, rfl⟩ p -
    simp

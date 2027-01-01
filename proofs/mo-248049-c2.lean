import OMAStatements.S_mo_248049_c2

open OMA.S_mo_248049_c2

namespace Fractional
variable {m : ℕ} {a b : Coeff m}

private lemma scaled (a : Coeff m) (x : Vec m) (r : ℝ) :
    form a (r • x) = r ^ 2 * form a x := by
  unfold form
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma nonzero {z : Bits m} (hz : valid a b z) : bit ∘ z ≠ 0 := by
  intro h
  have hp := hz.2
  rw [quad, h] at hp
  simp [form] at hp

private lemma bound (hne : ∃ z, valid a b z) : rayleighBound a b := by
  intro pd
  obtain ⟨z, hz⟩ := hne
  have unit : ∀ x : Vec m, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec m) 1 := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have nz : ∀ x ∈ Metric.sphere (0 : Vec m) 1, x ≠ 0 := by
    intro x hx h
    simp [h] at hx
  have ct (c : Coeff m) : Continuous (form c) := by
    unfold form
    fun_prop
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : Vec m) 1).exists_isMaxOn
    ⟨_, unit _ (nonzero hz)⟩ ((ct a).continuousOn.div (ct b).continuousOn
      (fun x hx => (pd x (nz x hx)).ne'))
  have allx : ∀ x : Vec m, x ≠ 0 → form a x / form b x ≤ form a u / form b u := by
    intro x hx
    have h : form a (‖x‖⁻¹ • x) / form b (‖x‖⁻¹ • x) ≤ form a u / form b u :=
      hmax (unit x hx)
    rw [scaled, scaled, mul_div_mul_left _ _ (pow_ne_zero 2
      (inv_ne_zero (norm_ne_zero_iff.mpr hx)))] at h
    exact h
  exact ⟨u, by simpa [Metric.mem_sphere] using hu, allx, fun _ hw => allx _ (nonzero hw)⟩

private lemma product {M t y : ℝ} (ht : 0 ≤ t) (hm : t ≤ M) (p q : Bool) :
    (0 ≤ y ∧ y ≤ t ∧ y ≤ M * bit p ∧ y ≤ M * bit q ∧
      t - M * (2 - bit p - bit q) ≤ y) ↔ y = t * bit p * bit q := by
  cases p <;> cases q <;> simp only [bit, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one] <;>
    (constructor
     · intro h
       rcases h with ⟨h₁,h₂,h₃,h₄,h₅⟩
       linarith
     · intro h
       subst y
       exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)

private lemma evaluate {z : Bits m} {t : ℝ} {y : Coeff m}
    (hy : ∀ i j, y i j = t * bit (z i) * bit (z j)) (c : Coeff m) :
    obj c y = t * quad c z := by
  unfold obj quad form
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hy]
  simp only [Function.comp_apply]
  ring

private lemma recover {M ε t : ℝ} {z : Bits m} {y : Coeff m}
    (he : 0 < ε) (h : program a b M ε z t y) :
    valid a b z ∧ obj a y = ratio a b z := by
  obtain ⟨ht, hm, hb, ha, hc⟩ := h
  have ev := evaluate (z := z) (y := y) (t := t)
    (fun i j => (product ht hm _ _).mp (hc i j))
  rw [ev b] at hb
  rw [ev a] at ha
  have ht' : 0 < t := ht.lt_of_ne (by intro e; rw [← e, zero_mul] at hb; norm_num at hb)
  have bp : 0 < quad b z := pos_of_mul_pos_right (show 0 < t * quad b z by rw [hb]; norm_num) ht
  refine ⟨⟨pos_of_mul_pos_right (he.trans_le ha) ht, bp⟩, ?_⟩
  rw [ev a, ratio, eq_div_iff bp.ne', mul_right_comm, hb, one_mul]

end Fractional

open Fractional

theorem OMA.solution : type_of% @OMA.S_mo_248049_c2.main := by
  classical
  intro m a b _ha _hb hne
  refine ⟨bound hne, ?_⟩
  let S := Finset.univ.filter (valid a b)
  have mem (z : Bits m) : z ∈ S ↔ valid a b z := by simp [S]
  obtain ⟨z₀, h₀⟩ := hne
  have hS : S.Nonempty := ⟨z₀, (mem _).mpr h₀⟩
  obtain ⟨p, hp, hM⟩ := S.exists_max_image (fun z => (quad b z)⁻¹) hS
  obtain ⟨q, hq, he⟩ := S.exists_min_image (ratio a b) hS
  obtain ⟨r, hr, hR⟩ := S.exists_max_image (ratio a b) hS
  let M := (quad b p)⁻¹
  let ε := ratio a b q
  have hq' := (mem _).mp hq
  have ep : 0 < ε := div_pos hq'.1 hq'.2
  have liftZ (z : Bits m) : valid a b z ↔ ∃ t y, program a b M ε z t y := by
    constructor
    · intro hz
      let t := (quad b z)⁻¹
      have ht : 0 ≤ t := (inv_pos.mpr hz.2).le
      have hm : t ≤ M := hM z ((mem _).mpr hz)
      let y : Coeff m := fun i j => t * bit (z i) * bit (z j)
      have ev := evaluate (z := z) (y := y) (t := t) (fun _ _ => rfl)
      refine ⟨t, y, ht, hm, ?_, ?_, fun i j => (product ht hm _ _).mpr rfl⟩
      · rw [ev b]
        exact inv_mul_cancel₀ hz.2.ne'
      · rw [ev a, mul_comm]
        unfold t
        rw [← div_eq_mul_inv]
        exact he z ((mem _).mpr hz)
    · rintro ⟨t,y,h⟩
      exact (recover ep h).1
  refine ⟨M, ε, inv_pos.mpr ((mem _).mp hp).2, ep, liftZ,
    fun _ _ _ h => (recover ep h).2, ⟨r, (mem _).mp hr, fun w hw => hR w ((mem _).mpr hw)⟩, ?_⟩
  intro z
  constructor
  · rintro ⟨hz, hbest⟩
    obtain ⟨t,y,h⟩ := (liftZ z).mp hz
    refine ⟨t,y,h, ?_⟩
    intro w s v hw
    rw [(recover ep hw).2, (recover ep h).2]
    exact hbest w (recover ep hw).1
  · rintro ⟨t,y,h,hbest⟩
    refine ⟨(recover ep h).1, ?_⟩
    intro w hw
    obtain ⟨s,v,hv⟩ := (liftZ w).mp hw
    rw [← (recover ep hv).2, ← (recover ep h).2]
    exact hbest w s v hv

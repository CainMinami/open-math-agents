import OMAStatements.S_mo_445087_c2

open OMA.S_mo_445087_c2
open scoped unitInterval

namespace BandProof
noncomputable section

variable {X : Type} [TopologicalSpace X]

lemma twice (a : ModB X) : a + a = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

lemma swapTerm {a b c : ModB X} (h : a + b = c) : b = a + c := by
  rw [← h, ← add_assoc, twice, zero_add]

lemma point (x : X) : edge (fun _ => x) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero (boundaries X)).mpr
  exact Submodule.subset_span (Or.inl ⟨x, rfl⟩)

lemma faces (H : I × I → X) (hc : Continuous H) :
    edge (fun t => H (0,t)) + edge (fun t => H (1,t)) =
    edge (fun s => H (s,0)) + edge (fun s => H (s,1)) := by
  apply sub_eq_zero.mp
  unfold edge
  rw [← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨H, hc, rfl⟩)

variable {L : Plane → Plane → X}
  (hL : ContinuousOn (fun z : Plane × Plane => L z.1 z.2) {z | z.2 ≠ 0})
  {p : Plane} {d : ℝ}

include hL in
lemma pushContinuous {Y : Type} [TopologicalSpace Y] {f g : Y → Plane}
    (hf : Continuous f) (hg : Continuous g) (hne : ∀ y, g y ≠ 0) :
    Continuous (fun y => L (f y) (g y)) :=
  hL.comp_continuous (hf.prodMk hg) hne

/-- The track of a vector at a cut point as we contract the base. -/
def track (L : Plane → Plane → X) (p v : Plane) : ModB X :=
  edge (fun t => L ((t : ℝ) • p) v)

include hL in
lemma contractBase (f g : I → Plane) (hf : Continuous f) (hg : Continuous g)
    (hne : ∀ t, g t ≠ 0) :
    edge (fun t => L 0 (g t)) + edge (fun t => L (f t) (g t)) =
      track L (f 0) (g 0) + track L (f 1) (g 1) := by
  have h := faces (fun z => L ((z.1 : ℝ) • f z.2) (g z.2))
    (pushContinuous hL ((continuous_subtype_val.comp continuous_fst).smul
      (hf.comp continuous_snd)) (hg.comp continuous_snd) (fun z => hne z.2))
  simpa [track] using h

include hL in
lemma straight (p : Plane) (hd : d ≠ 0) :
    old L p d = track L p (d,0) + track L (p + (d,0)) (d,0) := by
  have h := contractBase hL (fun t => p + ((t : ℝ) * d, 0)) (fun _ => (d,0))
    (by fun_prop) continuous_const (fun _ h => hd (congrArg Prod.fst h))
  simpa [old, point, show ((0,0) : Plane) = 0 from rfl] using h

/-- The integral of the velocity on an affine segment extends the
divided difference continuously over the diagonal. -/
lemma secants (a : Bridge p d) :
    Continuous (fun z : I × I => dslope a.γ (z.1 : ℝ) (z.2 : ℝ)) := by
  have hc := a.smooth.continuous_deriv (by simp)
  have formula (u v : ℝ) :
      dslope a.γ u v = ∫ t in (0 : ℝ)..1, deriv a.γ ((v - u) * t + u) := by
    by_cases h : v = u
    · simp [h, dslope_same, intervalIntegral.integral_const]
    apply (smul_right_inj (sub_ne_zero.mpr h)).mp
    rw [sub_smul_dslope, intervalIntegral.smul_integral_comp_mul_add,
      mul_zero, zero_add, mul_one, sub_add_cancel]
    exact (intervalIntegral.integral_deriv_eq_sub
      (fun x _ => a.smooth.differentiable (by simp) x) (hc.intervalIntegrable u v)).symm
  simp_rw [formula]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hc.comp (f := fun z : (I × I) × ℝ =>
    ((z.1.2 : ℝ) - (z.1.1 : ℝ)) * z.2 + (z.1.1 : ℝ)) (by fun_prop)

lemma nonzeroSlope (a : Bridge p d) (s t : I) :
    dslope a.γ (s : ℝ) (t : ℝ) ≠ 0 := by
  intro hz
  have h := sub_smul_dslope a.γ (s : ℝ) (t : ℝ)
  rw [hz, smul_zero] at h
  have he := a.simple t.property s.property (sub_eq_zero.mp h.symm)
  rw [he, dslope_same] at hz
  exact a.regular s hz

/- A collapsed triangle of secants with vertices at the two endpoints
and the moving point. The diagonal gives the actual tangent field. -/
include hL in
lemma triangle (a : Bridge p d) :
    edge (fun t => L 0 (deriv a.γ t)) =
      edge (fun t => L 0 (dslope a.γ 0 (t : ℝ))) +
      edge (fun t => L 0 (dslope a.γ (t : ℝ) 1)) := by
  have hc : Continuous (fun z : I × I => (z.1 * z.2, z.2)) := by fun_prop
  have h := faces (fun z => L 0 (dslope a.γ ((z.1 * z.2 : I) : ℝ) (z.2 : ℝ)))
    (pushContinuous hL continuous_const ((secants a).comp hc)
      (fun z => nonzeroSlope a (z.1 * z.2) z.2))
  simp [dslope_same, point] at h
  exact swapTerm h

lemma chord (a : Bridge p d) : dslope a.γ 0 1 = (0,d) := by
  simpa [a.start, a.finish] using sub_smul_dslope a.γ 0 1

lemma firstSign (a : Bridge p d) (t : I) :
    0 ≤ d * (dslope a.γ 0 (t : ℝ)).2 := by
  rcases (unitInterval.nonneg t).eq_or_lt with ht | ht
  · simp [← ht, dslope_same, a.initial]
  have h := congrArg Prod.snd (sub_smul_dslope a.γ 0 (t : ℝ))
  simp only [sub_zero, Prod.smul_snd, smul_eq_mul, Prod.snd_sub, a.start] at h
  apply nonneg_of_mul_nonneg_right _ ht
  rw [mul_left_comm, h]
  exact (a.strip t).1

lemma secondSign (a : Bridge p d) (t : I) :
    0 ≤ d * (dslope a.γ (t : ℝ) 1).2 := by
  rcases (unitInterval.le_one t).eq_or_lt with ht | ht
  · simp [ht, dslope_same, a.terminal]
  have h := congrArg Prod.snd (sub_smul_dslope a.γ (t : ℝ) 1)
  simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_sub, a.finish, Prod.snd_add] at h
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ht)
  rw [mul_left_comm, h]
  exact (a.strip t).2

@[simp] lemma segZero (u v : Plane) : segmentVec u v 0 = u := by
  simp [segmentVec]

@[simp] lemma segOne (u v : Plane) : segmentVec u v 1 = v := by
  simp [segmentVec]

@[simp] lemma segSame (u : Plane) (t : I) : segmentVec u u t = u := by
  rw [segmentVec, ← add_smul, sub_add_cancel, one_smul]

lemma segmentContinuous {Y : Type} [TopologicalSpace Y] {u v : Y → Plane} {t : Y → I}
    (hu : Continuous u) (hv : Continuous v) (ht : Continuous t) :
    Continuous (fun z => segmentVec (u z) (v z) (t z)) := by
  unfold segmentVec
  fun_prop

/- Straighten a path of secants in a closed half-plane. At interior
parameters the target lies in the open half-plane, so the homotopy
cannot hit zero, even if the original arc doubles back. -/
include hL in
lemma quarter {u v : Plane} (f : I → Plane)
    (hc : Continuous f) (hn : ∀ t, f t ≠ 0) (h0 : f 0 = u) (h1 : f 1 = v)
    (hs : ∀ t, 0 ≤ d * (f t).2)
    (hpos : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → 0 < d * (segmentVec u v t).2) :
    edge (fun t => L 0 (f t)) = edge (fun t => L 0 (segmentVec u v t)) := by
  let F := fun z : I × I => segmentVec (f z.2) (segmentVec u v z.2) z.1
  have hF : Continuous F := segmentContinuous (hc.comp continuous_snd)
    (segmentContinuous continuous_const continuous_const continuous_snd) continuous_fst
  have hne : ∀ z, F z ≠ 0 := by
    rintro ⟨s,t⟩
    change segmentVec (f t) (segmentVec u v t) s ≠ 0
    by_cases h : s = 0
    · simpa [h] using hn t
    by_cases ht : t = 0
    · simpa [ht, h0] using hn 0
    by_cases ht' : t = 1
    · simpa [ht', h1] using hn 1
    have sp : 0 < (s : ℝ) := unitInterval.pos_iff_ne_zero.mpr h
    have hp := hpos t (unitInterval.pos_iff_ne_zero.mpr ht)
      (unitInterval.lt_one_iff_ne_one.mpr ht')
    have pos : 0 < d * (segmentVec (f t) (segmentVec u v t) s).2 := by
      change 0 < d * ((1 - (s : ℝ)) * (f t).2 + (s : ℝ) * (segmentVec u v t).2)
      rw [mul_add, mul_left_comm d (1 - (s : ℝ)), mul_left_comm d (s : ℝ)]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (unitInterval.one_minus_nonneg s) (hs t)) (mul_pos sp hp)
    intro hz
    simp [hz] at pos
  have h := faces (fun z => L 0 (F z)) (pushContinuous hL continuous_const hF hne)
  simp only [F, segZero, segOne, h0, h1, segSame, point, add_zero] at h
  exact add_right_cancel (h.trans (twice _).symm)

include hL in
lemma half (a : Bridge p d) (hd : d ≠ 0) :
    edge (fun t => L 0 (deriv a.γ t)) = halfFiber L d := by
  rw [triangle hL a, halfFiber]
  congr 1
  · refine quarter (d := d) hL (fun t => dslope a.γ 0 (t : ℝ))
      ((secants a).comp (continuous_const.prodMk continuous_id : Continuous (fun t : I => ((0 : I),t))))
      (nonzeroSlope a 0) ?_ (chord a) (firstSign a) ?_
    · simp [dslope_same, a.initial]
    · intro t ht _
      simp only [segmentVec, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add]
      rw [mul_left_comm]
      exact mul_pos ht (mul_self_pos.mpr hd)
  · refine quarter (d := d) hL (fun t => dslope a.γ (t : ℝ) 1)
      ((secants a).comp (continuous_id.prodMk continuous_const : Continuous (fun t : I => (t,(1 : I)))))
      (fun t => nonzeroSlope a t 1) (chord a) ?_ (secondSign a) ?_
    · simp [dslope_same, a.terminal]
    · intro t _ ht
      simp only [segmentVec, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero]
      rw [mul_left_comm]
      exact mul_pos (sub_pos.mpr ht) (mul_self_pos.mpr hd)

include hL in
lemma bridgeFormula (a : Bridge p d) (hd : d ≠ 0) :
    lifted L a = halfFiber L d +
      (track L p (d,0) + track L (p + (0,d)) (-d,0)) := by
  have hc : Continuous (fun t : I => deriv a.γ t) :=
    (a.smooth.continuous_deriv (by simp)).comp continuous_subtype_val
  have h := contractBase hL (fun t => a.γ t) (fun t => deriv a.γ t)
    (a.smooth.continuous.comp continuous_subtype_val) hc a.regular
  rw [half hL a hd] at h
  simpa [lifted, a.start, a.finish, a.initial, a.terminal] using swapTerm h

end
end BandProof

open BandProof

theorem OMA.solution : type_of% @OMA.S_mo_445087_c2.main := by
  intro M _ _ _ _ _ _ _ B x y _
  rw [straight B.continuous _ one_ne_zero, straight B.continuous _ (neg_ne_zero.mpr one_ne_zero),
    bridgeFormula B.continuous x one_ne_zero,
    bridgeFormula B.continuous y (neg_ne_zero.mpr one_ne_zero)]
  rw [show ((0,0) : Plane) + (1,0) = (1,0) by ext <;> simp,
      show ((1,1) : Plane) + (-1,0) = (0,1) by ext <;> simp,
      show ((0,0) : Plane) + (0,1) = (0,1) by ext <;> simp,
      show ((1,1) : Plane) + (0,-1) = (1,0) by ext <;> simp, neg_neg]
  conv_rhs =>
    rw [add_add_add_comm, ← fiberZ, add_comm (fiberZ _), add_assoc, twice, add_zero]
  ac_rfl

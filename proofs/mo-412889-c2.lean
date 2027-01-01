import OMAStatements.S_mo_412889_c2

open OMA.S_mo_412889_c2
open scoped ContDiff
noncomputable section

private abbrev Smooth (f : Field) := ContDiff ℝ ∞ f

private lemma smoothD {f : Field} (hf : Smooth f) (v : E) : Smooth (D v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := v))

private lemma diff {f : Field} (hf : Smooth f) (z : E) :
    HasFDerivAt f (fderiv ℝ f z) z :=
  (hf.differentiable (by simp) z).hasFDerivAt

private lemma commuteD {f : Field} (hf : Smooth f) (v w : E) :
    D v (D w f) = D w (D v f) := by
  funext z
  have h := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have he (a b : E) : D a (D b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
    unfold D
    rw [(h.clm_apply (hasFDerivAt_const b z)).fderiv]
    simp
  rw [he, he]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)) v w

private lemma sumD (f : Velocity) (hf : ∀ i, Smooth (f i)) (v z : E) :
    D v (fun y => ∑ i, f i y) z = ∑ i, D v (f i) z := by
  unfold D
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => diff (hf i) z)).fderiv]
  simp

private def sol (u : Velocity) : Prop :=
  ∀ z, ∑ i, D (e i) (u i) z = 0

private lemma solD {u : Velocity} (hu : ∀ i, Smooth (u i)) (h : sol u) (v : E) :
    sol (fun i => D v (u i)) := by
  intro z
  simp_rw [commuteD (hu _) _ v]
  rw [← sumD (fun i => D (e i) (u i)) (fun i => smoothD (hu i) _) v z,
      show (fun y => ∑ i, D (e i) (u i) y) = fun _ => 0 from funext h]
  simp [D]

private lemma solLap {u : Velocity} (hu : ∀ i, Smooth (u i)) (h : sol u) :
    sol (fun i => lap (u i)) := by
  intro z
  have hl (i : I) : D (e i) (lap (u i)) z =
      ∑ j, D (e i) (D (e j) (D (e j) (u i))) z :=
    sumD (fun j => D (e j) (D (e j) (u i)))
      (fun j => smoothD (smoothD (hu i) _) _) _ _
  simp_rw [hl]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ =>
    solD (fun i => smoothD (hu i) (e j)) (solD hu h (e j)) (e j) z

private def scaleX : E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ (I → ℝ)).prod
    ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ (I → ℝ))

private lemma scaleD {f : Field} (hf : Smooth f) (i : I) (z : E) :
    D (e i) (f ∘ scaleX) z = 2 * D (e i) f (scaleX z) := by
  have hs : scaleX (e i) = (2 : ℝ) • e i := by
    ext <;> simp [scaleX, e]
  unfold D
  rw [((diff hf (scaleX z)).comp z scaleX.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hs, map_smul, smul_eq_mul]

private lemma pressureHarmonic {ν : ℝ} {u : Velocity} {p : Field}
    (h : NS ν u p) (hx : extra u) (z : E) : lap p z = 0 := by
  obtain ⟨hu, hp, hd, hm⟩ := h
  have eqn (i : I) : D (e i) p = fun y =>
      ν * lap (u i) y - (D (1, 0) (u i) y + (u i ∘ scaleX) y) := by
    funext y
    change _ = _ - (_ + u i (doubling y))
    rw [hx]
    linarith [hm i y]
  have term (i : I) : D (e i) (D (e i) p) z =
      ν * D (e i) (lap (u i)) z -
        (D (e i) (D (1, 0) (u i)) z + 2 * D (e i) (u i) (scaleX z)) := by
    have hl : HasFDerivAt (lap (u i)) (fderiv ℝ (lap (u i)) z) z := by
      exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        diff (smoothD (smoothD (hu i) (e j)) (e j)) z)).differentiableAt.hasFDerivAt
    have hc : Smooth (u i ∘ scaleX) := (hu i).comp scaleX.contDiff
    rw [eqn, ← scaleD (hu i) i z]
    unfold D
    have H := ((hl.const_mul ν).sub
      ((diff (smoothD (hu i) (1, 0)) z).add (diff hc z))).fderiv
    exact congrArg (fun L : E →L[ℝ] ℝ => L (e i)) H
  unfold lap
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      solLap hu hd z, solD hu hd (1, 0) z, hd (scaleX z)]
  ring

private lemma uniformFlow (ν c : ℝ) : NS ν (fun _ _ => c) (fun _ => 0) := by
  refine ⟨fun _ => contDiff_const, contDiff_const, ?_, ?_⟩ <;> simp only [adv, lap] <;> unfold D <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_412889_c2.main := by
  intro ν _
  refine ⟨⟨_, _, uniformFlow ν 0, ?_⟩, ⟨_, _, uniformFlow ν 1, ?_⟩,
    fun _ _ h hx => pressureHarmonic h hx⟩
  · simp [extra, adv]
  · intro h
    simpa [adv, D] using h 0 0

end

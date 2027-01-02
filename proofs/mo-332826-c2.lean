import OMAStatements.S_mo_332826_c2
open OMA.S_mo_332826_c2
noncomputable section
private def e : E := EuclideanSpace.single 2 1
private def A : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (3 : ℝ) • (innerSL ℝ e).smulRight e

private lemma aval (x : E) : A x = x - (3 : ℝ) • (inner ℝ e x • e) := rfl

private lemma symmA (u v : E) : inner ℝ (A u) v = inner ℝ u (A v) := by
  rw [aval, aval, inner_sub_left, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm u e]
  ring

private lemma kerA (x : E) (h : A x = 0) : x = 0 := by
  have he : inner ℝ e e = 1 := by simp [e]
  have h' := congrArg (inner ℝ e) h
  rw [aval, inner_sub_right, real_inner_smul_right, real_inner_smul_right, he,
    inner_zero_right] at h'
  have hz : inner ℝ e x = 0 := by linarith
  simpa [aval, hz] using h

private lemma harm (x : E) : ∑ i : Fin 3, inner ℝ (fderiv ℝ A x (EuclideanSpace.single i 1))
    (EuclideanSpace.single i 1) = 0 := by
  rw [A.hasFDerivAt.fderiv, Fin.sum_univ_succ]
  norm_num [Fin.sum_univ_succ, aval, e, inner_sub_left, real_inner_smul_left,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.single_apply]
  norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private lemma gradA : IsGradient (fun x => (1/2 : ℝ) * inner ℝ (A x) x) A := by
  refine ⟨A.contDiff, ?_, fun x u v => ?_⟩
  · intro x
    have h := (A.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)
    have hh := h.const_mul (1/2 : ℝ)
    convert hh using 1 <;> try rfl
    ext v
    rw [innerSL_apply_apply, smul_apply, smul_eq_mul, ← h.fderiv,
      fderiv_inner_apply ℝ A.differentiableAt differentiableAt_id,
      A.hasFDerivAt.fderiv, fderiv_id]
    change inner ℝ (A x) v = 1 / 2 * (inner ℝ (A x) v + inner ℝ (A v) x)
    rw [symmA v x, real_inner_comm v (A x)]
    ring
  · rw [A.hasFDerivAt.fderiv, symmA]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332826_c2.main) := by
  intro hall
  obtain ⟨g, G, hg, ⟨p, q, hpq⟩, h⟩ := hall _ A gradA harm
  apply hpq
  apply is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (hg.2.1 x).differentiableAt)
  have off (x : E) (hne : inner ℝ (A x) x ≠ 0) : G x = 0 := by
    have orth : (fun t => inner ℝ (A t) (G t)) = fun _ => 0 := funext fun t => (h t).1
    have eq (v : E) := fderiv_inner_apply ℝ (A.differentiableAt (x := x))
      (hg.1.differentiable one_ne_zero x) v
    have rel (v : E) : 0 = inner ℝ (fderiv ℝ G x (A x)) v + inner ℝ (A (G x)) v := by
      specialize eq v
      rw [orth, fderiv_const_apply, A.hasFDerivAt.fderiv, ← hg.2.2 x (A x) v,
        real_inner_comm (G x) (A v), ← symmA] at eq
      exact eq
    show G x = 0
    focus
      rcases (h x).2 with hx | ⟨a, ha⟩
      · apply kerA
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        simpa [hx] using (rel (A (G x))).symm
      · unfold VectorField.lieBracket at ha
        rw [A.hasFDerivAt.fderiv] at ha
        have k : (2 : ℝ) • G x + a • x = 0 := by
          apply kerA
          apply (inner_self_eq_zero (𝕜 := ℝ)).mp
          suffices hz : ∀ v : E, inner ℝ (A ((2 : ℝ) • G x + a • x)) v = 0 from hz _
          intro v
          rw [map_add, map_smul, map_smul, ← ha, inner_add_left,
            real_inner_smul_left, inner_sub_left]
          linarith [rel v]
        have b := congrArg (fun w => inner ℝ (A x) w) k
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          (h x).1, inner_zero_right] at b
        have m : a * inner ℝ (A x) x = 0 := by linarith
        rcases mul_eq_zero.mp m with az | z
        · simpa [az, smul_eq_zero] using k
        · exact False.elim (hne z)
  intro x
  have zero : G x = 0 := by
    by_contra hn
    have ev : (fun y => (1/2 : ℝ) * inner ℝ (A y) y) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [hg.1.continuous.continuousAt.eventually_ne hn] with y hy
      have z : inner ℝ (A y) y = 0 := by
        by_contra hny
        exact hy (off y hny)
      simp [z]
    have hz := ev.fderiv_eq (𝕜 := ℝ)
    rw [(gradA.2.1 x).fderiv, fderiv_const_apply] at hz
    have ax : A x = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [← innerSL_apply_apply, hz]
      rfl
    have eq := fderiv_inner_apply ℝ (A.differentiableAt (x := x))
      (hg.1.differentiable one_ne_zero x) (A (G x))
    have orth : (fun t => inner ℝ (A t) (G t)) = fun _ => 0 := funext fun t => (h t).1
    rw [orth, fderiv_const_apply, A.hasFDerivAt.fderiv, ax, inner_zero_left,
      zero_add, symmA] at eq
    exact hn (kerA _ ((inner_self_eq_zero (𝕜 := ℝ)).mp eq.symm))
  rw [(hg.2.1 x).fderiv, zero, map_zero]

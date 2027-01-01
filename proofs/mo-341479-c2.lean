import OMAStatements.S_mo_341479_c2

open OMA.S_mo_341479_c2

noncomputable section

private def scaleMap (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f) : Hom n n :=
  ⟨fun x => f x • ContinuousLinearMap.id ℝ (Fiber n), hf.smul continuous_const⟩

private theorem scale_apply (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ)
    (u : Fiber n) : scaleMap n f hf x u = f x • u := rfl

private abbrev loopDiagram : Diagram Unit Unit where
  src _ := ()
  dst _ := ()
  vertex _ := 1
  edge _ := 1
  left _ := ContinuousMap.const ℝ (ContinuousLinearMap.id ℝ (Fiber 1))
  right _ := scaleMap 1 (fun x => 1 + max x 0) (by fun_prop)
  left_inj _ _ := fun _ _ h => h
  right_inj _ x := by
    intro u v h
    simp only [scale_apply] at h
    exact smul_right_injective (Fiber 1) (show (1 : ℝ) + max x 0 ≠ 0 by positivity) h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341479_c2.main) := by
  intro H
  obtain ⟨n, q, hq, univ⟩ := H Unit Unit loopDiagram
  have kill (x : ℝ) (u : Fiber 1) : max x 0 • q () x u = 0 := by
    have h := hq () x u
    change q () x u = q () x (((1 : ℝ) + max x 0) • u) at h
    rw [map_smul, add_smul, one_smul] at h
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  have uniq := (univ n (fun _ => 0) (by intro e x u; rfl))
  have eq : scaleMap n (fun x => max x 0) (by fun_prop) = 0 := by
    apply uniq.unique
    · intro v x u
      exact kill x u
    · intro v x u
      rfl
  have trivial (w : Fiber n) : w = 0 := by
    have h := congrArg (fun a : Hom n n => a 1 w) eq
    change max (1 : ℝ) 0 • w = 0 at h
    simpa using h
  let g := scaleMap 1 (fun x => max (-x) 0) (by fun_prop)
  have hg : Compatible loopDiagram (fun _ => g) := by
    intro e x u
    change max (-x) 0 • u = max (-x) 0 • (((1 : ℝ) + max x 0) • u)
    rcases le_total x 0 with hx | hx
    · simp [max_eq_right hx]
    · simp [max_eq_right (neg_nonpos.mpr hx)]
  obtain ⟨h, hh, _⟩ := univ 1 (fun _ => g) hg
  have bad := hh () (-1) (fun _ => 1)
  rw [trivial (q () (-1) (fun _ => 1)), map_zero] at bad
  change (0 : Fiber 1) = max (-(-1 : ℝ)) 0 • (fun _ : Fin 1 => (1 : ℝ)) at bad
  have := congrFun bad 0
  norm_num at this

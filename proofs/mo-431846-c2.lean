import OMAStatements.S_mo_431846_c2

open OMA.S_mo_431846_c2 MeasureTheory

private def pull {X : Type} (t : X → X) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f := fun y => f (t y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_431846_c2.main := by
  intro G X _ _ θ n _hn hθ o trans stab s hs
  have base (g : G) : s o (g • o) = θ g • o := by
    simpa using hs 1 g
  have twist (g : G) (y : X) : s o (g • y) = θ g • s o y := by
    obtain ⟨h, rfl⟩ := trans y
    rw [← mul_smul, base, map_mul, mul_smul, base]
  have cov (a : G) (x y : X) : s (a • x) (a • y) = a • s x y := by
    obtain ⟨g, rfl⟩ := trans x
    obtain ⟨h, rfl⟩ := trans y
    rw [← mul_smul, ← mul_smul, hs, hs, ← mul_smul]
    simp [mul_assoc]
  have sur : Function.Surjective (s o) := by
    intro x
    obtain ⟨g, rfl⟩ := trans x
    exact ⟨θ.symm g • o, by rw [base, θ.apply_symm_apply]⟩
  constructor
  · have inj : Function.Injective (s o) := by
      intro x y h
      obtain ⟨a, rfl⟩ := trans x
      obtain ⟨b, rfl⟩ := trans y
      rw [base, base] at h
      have eq : θ (b⁻¹ * a) • o = o := by
        rw [map_mul, map_inv, mul_smul, h, inv_smul_smul]
      have fix := (stab _).mp eq
      exact (inv_smul_eq_iff.mp (by
        rw [← mul_smul]
        exact (stab _).mpr (θ.injective fix)))
    let e := Equiv.ofBijective (s o) ⟨inj, sur⟩
    have step (d : Commutant G X) : ∃ b : Commutant G X,
        ∀ x f y, d.val (fun z => f (s x z)) y = b.val f (s x y) := by
      obtain ⟨D, hD⟩ := d
      let E := (pull e.symm).comp (D.comp (pull (s o)))
      have he (f : X → ℂ) (y : X) : E f (s o y) = D (fun z => f (s o z)) y := by
        change D (fun z => f (s o z)) (e.symm (e y)) = _
        rw [e.symm_apply_apply]
      have hi : Invariant (G := G) E := by
        intro g f y
        obtain ⟨a, rfl⟩ := θ.surjective g
        obtain ⟨z, rfl⟩ := sur y
        rw [he, ← twist, he, ← hD a]
        simp only [twist]
      refine ⟨⟨E, hi⟩, ?_⟩
      · intro x f y
        change _ = E f (s x y)
        obtain ⟨a, rfl⟩ := trans x
        have hx (z : X) : s (a • o) z = a • s o (a⁻¹ • z) := by
          rw [← cov, smul_inv_smul]
        simp only [hx]
        rw [← hi a, he, ← hD a⁻¹]
    choose Φ hΦ using step
    refine ⟨Φ, ?_, hΦ⟩
    have iter (k : ℕ) (g : G) : (s o)^[k] (g • o) = (θ ^ k) g • o := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, base, pow_succ']
        rfl
    have period (y : X) : (s o)^[n] y = y := by
      obtain ⟨g, rfl⟩ := trans y
      rw [iter, hθ]
      rfl
    funext d
    apply Subtype.ext
    ext f y
    have repeated (k : ℕ) (u : X → ℂ) :
        (Φ^[k] d).val u ((s o)^[k] y) = d.val (fun z => u ((s o)^[k] z)) y := by
      induction k generalizing u with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        rw [← hΦ, ih]
    simpa only [period, id_eq] using repeated n f
  · intro _ _ _ _ _ μ _ _ V _ _ _ _ F hF R S hc hci hr hs0 irr
    let _ := NormedSpace.restrictScalars ℝ ℂ V
    let _ := FiniteDimensional.complete ℂ V
    let T (g : G) := (R g⁻¹).comp (S.comp (R g))
    have ht (g : G) (v : V) (y : X) : F (T g v) y = F v (s (g • o) y) := by
      change F (R g⁻¹ (S (R g v))) y = _
      rw [hr, hs0, hr, ← cov, smul_inv_smul]
    have ti : Integrable T μ :=
      (hci.clm_comp (continuous_const.clm_comp hc)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let A := ∫ g, T g ∂μ
    have comm (a : G) (v : V) : A (R a v) = R a (A v) := by
      unfold A
      rw [ContinuousLinearMap.integral_apply ti, ContinuousLinearMap.integral_apply ti,
        ← (R a).integral_comp_comm (ti.apply_continuousLinearMap v),
        ← integral_mul_left_eq_self (μ := μ) (fun g => R a (T g v)) a]
      apply integral_congr_ae
      filter_upwards with g
      apply hF
      funext y
      rw [ht, hr, hr, ht, mul_smul, cov]
    obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue A.toLinearMap
    have full : Module.End.eigenspace A.toLinearMap c = ⊤ := by
      refine (irr _ ?_).resolve_left hc'
      intro g v hv
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      change A v = _ at hv
      change A (R g v) = _
      rw [comm, hv, map_smul]
    have scalar (v : V) : A v = c • v :=
      Module.End.mem_eigenspace_iff.mp (show v ∈ Module.End.eigenspace A.toLinearMap c by
        rw [full]; trivial)
    have ha : A.toLinearMap = c • (LinearMap.id : V →ₗ[ℂ] V) := by
      ext v
      exact scalar v
    let tr : (V →L[ℂ] V) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ))
    have traceT (g : G) : tr (T g) = LinearMap.trace ℂ V S.toLinearMap := by
      change LinearMap.trace ℂ V ((R g⁻¹).toLinearMap *
        (S.toLinearMap * (R g).toLinearMap)) = _
      rw [LinearMap.trace_mul_comm, mul_assoc]
      have cancel : (R g).toLinearMap * (R g⁻¹).toLinearMap = 1 := by
        ext v
        apply hF
        funext y
        change F (R g (R g⁻¹ v)) y = F v y
        rw [hr, hr, inv_smul_smul]
      rw [cancel, mul_one]
    have traceA : tr A = LinearMap.trace ℂ V S.toLinearMap := by
      unfold A
      rw [← tr.integral_comp_comm ti]
      simp [traceT]
    change LinearMap.trace ℂ V A.toLinearMap = _ at traceA
    rw [ha, map_smul, LinearMap.trace_id, smul_eq_mul] at traceA
    have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by
      exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
    intro v y
    let ev : V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ((LinearMap.proj y).comp F)
    rw [← traceA, mul_div_cancel_right₀ _ hd]
    calc
      _ = ∫ g, ev (T g v) ∂μ := by simp only [← ht]; rfl
      _ = ev (A v) := by
        unfold A
        rw [ContinuousLinearMap.integral_apply ti, ev.integral_comp_comm (ti.apply_continuousLinearMap v)]
      _ = _ := by rw [scalar, map_smul]; rfl

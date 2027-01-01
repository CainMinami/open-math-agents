import OMAStatements.S_mo_355549_c2
open OMA.S_mo_355549_c2
open scoped ContDiff


private theorem compactBounds (B : ℕ → E → ℝ) :
    IsCompact {a : Data | ∀ n x, ‖a n x‖ ≤ B n x} := by
  have fd (n : ℕ) : FiniteDimensional ℝ (J n) := by
    induction n with
    | zero => exact (continuousMultilinearCurryFin0 ℝ E ℝ).toLinearEquiv.symm.finiteDimensional
    | succ n ih =>
      let := ih
      exact (splitJet n).toLinearEquiv.symm.finiteDimensional
  apply isCompact_pi_infinite (s := fun n => {b : E → J n | ∀ x, ‖b x‖ ≤ B n x})
  intro n
  let := fd n
  let := FiniteDimensional.proper ℝ (J n)
  apply isCompact_pi_infinite (s := fun x => {v : J n | ‖v‖ ≤ B n x})
  intro x
  simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : J n) (B n x)

private theorem closedTest (F : E → E) (G H : E → ℝ) (δ : ℕ → E → ℝ → ℝ)
    (t : Test) : IsClosed {a : Data | passes F G H δ a t} := by
  obtain ⟨n,x,y,e⟩ := t
  have ev (k : ℕ) (z : E) : Continuous (fun a : Data => a k z) :=
    (continuous_apply z).comp (continuous_apply k)
  have c₁ : Continuous (fun a : Data => a 1 x (Fin.snoc 0 (F x))) :=
    ((continuousMultilinearCurryFin1 ℝ E ℝ).continuous.comp (ev 1 x)).clm_apply
      (continuous_const (y := F x))
  have c₀ : Continuous (fun a : Data => a 0 x 0) :=
    (continuousMultilinearCurryFin0 ℝ E ℝ).continuous.comp (ev 0 x)
  have c := ((splitJet n).continuous.comp (ev (n+1) x)).clm_apply
    (continuous_const (y := y-x))
  simp only [passes, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq ((c₁.add (continuous_const.mul c₀)).add continuous_const)
    continuous_const).inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (((ev n y).sub (ev n x)).sub c).norm continuous_const)

private theorem globalData (F : E → E) (G H : E → ℝ) (δ : ℕ → E → ℝ → ℝ)
    (B : ℕ → E → ℝ)
    (h : ∀ s : Finset Test, ∃ a : Data, (∀ n x, ‖a n x‖ ≤ B n x) ∧
      ∀ t ∈ s, passes F G H δ a t) : ∃ a : Data, ∀ t, passes F G H δ a t := by
  classical
  let K := {a : Data | ∀ n x, ‖a n x‖ ≤ B n x}
  let T := fun s : Finset Test => K ∩ {a : Data | ∀ t ∈ s, passes F G H δ a t}
  have cl (s : Finset Test) : IsClosed {a : Data | ∀ t ∈ s, passes F G H δ a t} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => closedTest F G H δ t
  have dir : Directed (· ⊇ ·) T := by
    intro s r
    exact ⟨s ∪ r, fun _ ha => ⟨ha.1, fun t ht => ha.2 t (Finset.mem_union_left _ ht)⟩,
      fun _ ha => ⟨ha.1, fun t ht => ha.2 t (Finset.mem_union_right _ ht)⟩⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T dir h (fun s => (compactBounds B).inter_right (cl s))
      (fun s => (compactBounds B).isClosed.inter (cl s))
  exact ⟨a, fun t => (Set.mem_iInter.mp ha {t}).2 t (by simp)⟩

private theorem nextJet (u : E → ℝ) (n : ℕ) (x : E) :
    splitJet n (iteratedFDeriv ℝ (n+1) u x) = fderiv ℝ (iteratedFDeriv ℝ n u) x := by
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
  exact (splitJet n).apply_symm_apply _

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_355549_c2.main := by
  intro F G H _ _ _
  constructor
  · rintro ⟨u,hu,pde⟩
    let a : Data := fun n => iteratedFDeriv ℝ n u
    have bounds (n : ℕ) (x : E) (e : ℝ) : ∃ r : ℝ, 0 < r ∧
        (0 < e → ∀ y : E, dist y x < r →
          ‖a n y - a n x - splitJet n (a (n+1) x) (y-x)‖ ≤ e * ‖y-x‖) := by
      by_cases he : 0 < e
      · have hd : HasFDerivAt (a n) (splitJet n (a (n+1) x)) x := by
          unfold a
          rw [nextJet]
          exact (hu.differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n) x).hasFDerivAt
        obtain ⟨r,hr,hy⟩ := Metric.eventually_nhds_iff.mp
          (Asymptotics.isLittleO_iff.mp hd.isLittleO he)
        exact ⟨r,hr,fun _ y h => hy h⟩
      exact ⟨1,one_pos,fun h => (he h).elim⟩
    choose δ pos est using bounds
    refine ⟨fun n x => ‖a n x‖, δ, fun n x e _ => pos n x e,
      fun s => ⟨a, fun _ _ => le_rfl, ?_⟩⟩
    rintro ⟨n,x,y,e⟩ _
    refine ⟨?_, fun he h => est n x e he y h⟩
    simpa [a, iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply, Fin.snoc] using pde x
  · rintro ⟨B,δ,pos,h⟩
    obtain ⟨a,ha⟩ := globalData F G H δ B h
    have hd (n : ℕ) (x : E) : HasFDerivAt (a n) (splitJet n (a (n+1) x)) x := by
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro e he
      exact Metric.eventually_nhds_iff.mpr ⟨δ n x e,pos n x e he,
        fun y hy => (ha (n,x,y,e)).2 he hy⟩
    let u := (continuousMultilinearCurryFin0 ℝ E ℝ) ∘ a 0
    have jets (n : ℕ) : iteratedFDeriv ℝ n u = a n := by
      induction n with
      | zero =>
        rw [iteratedFDeriv_zero_eq_comp]
        funext x
        exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm_apply_apply _
      | succ n ih =>
        funext x
        apply (splitJet n).injective
        rw [nextJet, ih, (hd n x).fderiv]
    refine ⟨u, contDiff_of_differentiable_iteratedFDeriv (n := ⊤) ?_, ?_⟩
    · intro n _
      rw [jets]
      exact fun x => (hd n x).differentiableAt
    · intro x
      have eq : a 1 x (Fin.snoc 0 (F x)) + G x * a 0 x 0 + H x = 0 :=
        (ha (0,x,x,1)).1
      rw [← jets 1, ← jets 0, iteratedFDeriv_one_apply, iteratedFDeriv_zero_apply] at eq
      exact eq

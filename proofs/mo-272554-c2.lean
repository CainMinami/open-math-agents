import OMAStatements.S_mo_272554_c2

namespace OMA.S_mo_272554_c2
open ContinuousMap
open scoped unitInterval

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

private theorem descend {p : E → Y} (hp : IsCoveringMap p) {e : E}
    (h : (ContinuousMap.id E).HomotopicRel (ContinuousMap.const E e) {e})
    (f : C(X,Y)) (F : C(X,E)) (hf : p ∘ F = f) (S : Set X)
    (hs : ∀ x ∈ S, F x = e) :
    f.HomotopicRel (ContinuousMap.const X (p e)) S := by
  obtain ⟨H⟩ := h
  refine ⟨{ toFun := fun z => p (H (z.1, F z.2))
            continuous_toFun := by have := hp.continuous; fun_prop
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_
            prop' := fun t x hx => ?_ }⟩
  · exact (congrArg p (H.apply_zero (F x))).trans (congrFun hf x)
  · exact congrArg p (H.apply_one (F x))
  · exact (congrArg p (H.eq_fst t (show F x ∈ ({e} : Set E) from hs x hx))).trans
      (congrFun hf x)

private theorem criterion [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (x : X) (f : C(X,Y)) (hc : HasPointedCover (f x)) :
    f.HomotopicRel (ContinuousMap.const X (f x)) {x} ↔
      ∀ γ : Path x x, (γ.map f.continuous).Homotopic (Path.refl (f x)) := by
  constructor
  · rintro ⟨H⟩ γ
    refine ⟨{ toFun := fun z => H (z.1, γ z.2)
              continuous_toFun := by fun_prop
              map_zero_left := fun t => H.apply_zero (γ t)
              map_one_left := fun t => H.apply_one (γ t)
              prop' := fun t s hs => H.eq_fst t (show γ s ∈ ({x} : Set X) from ?_) }⟩
    rcases hs with rfl | hs
    · exact γ.source
    · change s = 1 at hs
      exact hs.symm ▸ γ.target
  · intro h
    obtain ⟨E, τ, p, e, hp, he, H⟩ := hc
    obtain ⟨F, ⟨hx, hf⟩, _⟩ := hp.existsUnique_continuousMap_lifts_of_range_le
      (f := f) (a₀ := x) he (by
        rintro _ ⟨a, rfl⟩
        refine ⟨1, ?_⟩
        rw [map_one]
        obtain ⟨γ⟩ := a
        exact (Path.Homotopic.Quotient.eq.mpr (h γ)).symm)
    rw [← he]
    exact descend hp H f F hf _ (by rintro _ rfl; exact hx)

private theorem higher {y : Y} (hc : HasPointedCover y) (n : ℕ) :
    Subsingleton (HomotopyGroup.Pi (n + 2) Y y) := by
  obtain ⟨E, τ, p, e, hp, rfl, h⟩ := hc
  let N := Fin (n + 2)
  let Q := N → I
  have null : ∀ f : GenLoop N Y (p e), GenLoop.Homotopic f GenLoop.const := by
    intro f
    have b : f.1 0 = p e := f.2 0 ⟨0, Or.inl rfl⟩
    let H : C(I × Q, Y) := ⟨fun z => f.1 (fun i => z.1 * z.2 i), by fun_prop⟩
    let c := ContinuousMap.const Q e
    have h0 : ∀ a, H (0, a) = p (c a) := by
      intro a
      change f.1 (fun i => (0 : I) * a i) = p e
      simp only [zero_mul]; exact b
    let L := hp.liftHomotopy H c h0
    have hl : ∀ t a, p (L (t, a)) = f.1 (fun i => t * a i) :=
      fun t a => congrFun (hp.liftHomotopy_lifts H c h0) (t,a)
    let F : C(Q,E) := ⟨fun a => L (1,a), by fun_prop⟩
    have hf : p ∘ F = f.1 := by
      funext a
      simpa only [one_mul] using! hl 1 a
    have base : F 0 = e := by
      have heq : ∀ t : I, p (L (t, 0)) = p e := by
        intro t
        rw [hl]
        change f.1 (fun _ => t * (0 : I)) = p e
        simp only [mul_zero]; exact b
      exact (hp.const_of_comp (g := fun t : I => L (t,0)) (by fun_prop)
        (fun t s => (heq t).trans (heq s).symm) 1 0).trans (hp.liftHomotopy_zero H c h0 0)
    refine descend hp h f.1 F hf (Cube.boundary N) ?_
    have face (w : Q) (i : N) (hi : w i = 0 ∨ w i = 1) :
        F w = F (Function.update (0 : Q) i (w i)) := by
      let g : I → Q := fun t => Function.update (fun k => t * w k) i (w i)
      have hg (t : I) : p (F (g t)) = p e := by
        apply (congrFun hf (g t)).trans
        exact f.2 _ ⟨i, by simpa [g] using hi⟩
      have eq := hp.const_of_comp (g := fun t => F (g t)) (by unfold g; fun_prop)
        (fun t s => (hg t).trans (hg s).symm) 1 0
      simpa [g, Pi.zero_def] using! eq
    rintro w ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_ne i
    let u := Function.update (0 : Q) i (w i)
    have hu : u j = 0 := by unfold u; rw [Function.update_of_ne hj]; rfl
    rw [face w i hi]
    exact (face u j (.inl hu)).trans (by rw [hu]; change F (Function.update (0 : Q) j ((0 : Q) j)) = e; rw [Function.update_eq_self]; exact base)
  constructor
  refine Quotient.ind₂ fun a b => Quotient.sound ?_
  exact (null a).trans (null b).symm

private theorem circleCover (z : Circle) : HasPointedCover z := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  refine ⟨ℝ, inferInstance, Circle.exp, a, Circle.isCoveringMap_exp, rfl, ⟨?_⟩⟩
  exact { toFun := fun z => (1 - (z.1 : ℝ)) * z.2 + (z.1 : ℝ) * a
          continuous_toFun := by fun_prop
          map_zero_left := by intro x; simp
          map_one_left := by intro x; simp
          prop' := by
            intro t x hx; change x = a at hx; subst x
            change (1 - (t : ℝ)) * a + (t : ℝ) * a = a
            ring }

end OMA.S_mo_272554_c2

open OMA.S_mo_272554_c2

theorem OMA.solution : type_of% @OMA.S_mo_272554_c2.main := by
  refine ⟨fun Y _ y hc => ⟨?_, higher hc⟩, ?_, circleCover, ?_⟩
  · rintro X _ _ _ x f rfl
    exact criterion x f hc
  · intro D _ _
    constructor
    · intro d
      refine ⟨Unit, inferInstance, fun _ => d, (), IsCoveringMap.of_discreteTopology _, rfl, ?_⟩
      exact ContinuousMap.HomotopicRel.refl _
    · intro X _ _ x f g
      have const (u : C(X,D)) : u = ContinuousMap.const X (u x) :=
        ContinuousMap.ext fun _ => PreconnectedSpace.constant inferInstance u.continuous
      refine ⟨const f, ?_, ?_⟩
      · rintro ⟨H⟩
        let γ := H.evalAt x
        exact γ.source.symm.trans ((PreconnectedSpace.constant inferInstance γ.continuous
          (x := 0) (y := 1)).trans γ.target)
      · intro h
        have he := (const f).trans ((congrArg (ContinuousMap.const X) h).trans (const g).symm)
        rw [he]
  · intro X _ _ _ x f
    have null (u : C(X, Circle)) :=
      (criterion x u (circleCover _)).mpr fun γ =>
        (SimplyConnectedSpace.paths_homotopic γ (Path.refl x)).map u
    refine ⟨null f, fun g => (null f).homotopic.trans ?_⟩
    exact (ContinuousMap.homotopic_const_iff.mpr
      (PathConnectedSpace.joined (f x) (g x))).trans (null g).homotopic.symm

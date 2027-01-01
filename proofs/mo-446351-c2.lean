import OMAStatements.S_mo_446351_c2

open Topology
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_446351_c2.main := by
  intro S X G _ _ _ _ _ p hp
  let R := MulAction.orbitRel G X
  let Q := Quotient R
  have hq : IsQuotientMap (Quotient.mk R) := isQuotientMap_quotient_mk'
  let q : C(X, Q) := ⟨Quotient.mk R, hq.continuous⟩
  have desc (Y : Type) [TopologicalSpace Y] (f : C(X, Y))
      (hf : ∀ (g : G) (x : X), f (g • x) = f x) :
      ∃ d : C(Q, Y), ∀ x, d (q x) = f x := by
    let d : Q → Y := Quotient.lift f (by
      intro x y h
      obtain ⟨g, hg⟩ := (show ∃ g : G, g • y = x from h)
      rw [← hg, hf])
    have hd : Continuous d := hq.continuous_iff.mpr f.continuous
    exact ⟨⟨d, hd⟩, fun _ => rfl⟩
  obtain ⟨r, hr⟩ := desc S p hp
  have orbit (x y : X) : q x = q y ↔ ∃ g : G, g • y = x :=
    by
      change Quotient.mk R x = Quotient.mk R y ↔ R.r x y
      exact Quotient.eq
  refine ⟨Q, inferInstance, q, r, hq, hr, fun g x => (orbit _ _).mpr ⟨g, rfl⟩,
    orbit, ?_, ?_⟩
  · intro Y _ s f hs hf
    obtain ⟨d, hd⟩ := desc Y f hf
    refine ⟨d, ⟨?_, hd⟩, ?_⟩
    · intro z
      obtain ⟨x, rfl⟩ := (show Function.Surjective q from hq.surjective) z
      rw [hd, hs, hr]
    · intro e he
      apply ContinuousMap.ext
      intro z
      obtain ⟨x, rfl⟩ := (show Function.Surjective q from hq.surjective) z
      exact (he.2 x).trans (hd x).symm
  · intro _ _ _ _
    have hc : IsQuotientCoveringMap q G :=
      isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := X)
    have cov := hc.isCoveringMap
    refine ⟨cov, ?_, ?_⟩
    · intro γ x h
      exact ⟨cov.liftPath γ x h, ⟨cov.liftPath_lifts γ x h, cov.liftPath_zero γ x h⟩,
        fun _ hδ => (cov.eq_liftPath_iff' h).mpr hδ⟩
    · intro A _ H f h
      exact ⟨cov.liftHomotopy H f h,
        ⟨cov.liftHomotopy_lifts H f h, cov.liftHomotopy_zero H f h⟩,
        fun L hL => (cov.eq_liftHomotopy_iff' h L).mpr hL⟩

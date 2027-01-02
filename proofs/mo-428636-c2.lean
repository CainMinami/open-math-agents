import OMAStatements.S_mo_428636_c2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open OMA.S_mo_428636_c2

private theorem glueTwo (W : Scheme.{0}) (A : Bool → Scheme.{0}) (f : ∀ i, W ⟶ A i)
    (hf : ∀ i, IsOpenImmersion (f i)) :
    ∃ (Z : Scheme.{0}) (j : ∀ i, A i ⟶ Z), Gluing f j := by
  let F := WidePushoutShape.wideSpan W A f
  let : ∀ {i j} (a : i ⟶ j), IsOpenImmersion (F.map a) := by
    intro i j a
    change WidePushoutShape.Hom i j at a
    cases a with
    | id i => exact inferInstanceAs (IsOpenImmersion (𝟙 (F.obj i)))
    | init i => exact hf i
  refine ⟨colimit F, fun i => colimit.ι F (some i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact inferInstanceAs (IsOpenImmersion (colimit.ι F (some i)))
  · intro z
    obtain ⟨i, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F z
    cases i with
    | some i => exact ⟨i, x, rfl⟩
    | none =>
      refine ⟨false, f false x, ?_⟩
      exact congrArg (fun a : W ⟶ colimit F => a x) (colimit.w F (.init false))
  · exact (colimit.w F (.init false)).trans (colimit.w F (.init true)).symm
  · intro x y
    refine (Scheme.IsLocallyDirected.ι_eq_ι_iff F (i := some false) (j := some true)
      (xi := x) (xj := y)).trans ?_
    constructor
    · rintro ⟨k, a, b, w, hx, hy⟩
      change WidePushoutShape.Hom k (some false) at a
      change WidePushoutShape.Hom k (some true) at b
      cases a <;> cases b
      exact ⟨w, hx, hy⟩
    · rintro ⟨w, hx, hy⟩
      exact ⟨none, .init false, .init true, w, hx, hy⟩
  · intro Y g h
    have e : ∀ i, f i ≫ g i = f false ≫ g false := by
      rintro (_ | _)
      · rfl
      · exact h.symm
    refine ⟨WidePushout.desc _ g e, WidePushout.ι_desc f _ g e, ?_⟩
    intro m hm
    apply WidePushout.eq_desc_of_comp_eq f _ g e m hm
    rw [← WidePushout.arrow_ι f false, Category.assoc, hm]

theorem OMA.solution : type_of% @OMA.S_mo_428636_c2.main := by
  refine ⟨glueTwo, ?_⟩
  have hmax : (Ideal.span {X} : Ideal ℂ[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible irreducible_X
  let o : PrimeSpectrum ℂ[X] := ⟨Ideal.span {X}, hmax.isPrime⟩
  let U : line.Opens := ⟨{o}ᶜ, ((PrimeSpectrum.isClosed_singleton_iff_isMaximal o).mpr hmax).isOpen_compl⟩
  obtain ⟨Z, j, hj⟩ := glueTwo U.toScheme (fun _ => line) (fun _ => U.ι) (fun _ => inferInstance)
  have cross (x y : line) : j false x = j true y ↔ x = y ∧ x ≠ o := by
    rw [hj.2.2.2.1 x y]
    constructor
    · rintro ⟨w, rfl, rfl⟩
      exact ⟨rfl, w.2⟩
    · rintro ⟨rfl, hx⟩
      exact ⟨⟨x, hx⟩, rfl, rfl⟩
  exact ⟨o, U, Z, j, rfl, fun _ => Iff.rfl, hj, fun h => ((cross o o).mp h).2 rfl, cross⟩

import OMAStatements.S_mo_235484_c2

-- Upstream: lefttosolve statements/mo-235484-c2.lean (declaration OMA.S_mo_235484_c2.main)
-- Credit: @TataSatyaPratheek
-- Disproof (paper argument of Cameron-Lyons in #269405, as summarised in #352148): Y is of finite
-- type over k, hence locally Noetherian and Jacobson; f is flat and locally of finite presentation,
-- hence open. Two nonempty opens U, V of X have open images meeting in the irreducible Y, at a
-- closed point y; the fibre over y is irreducible and meets U and V, so U and V meet.

namespace OMA.S_mo_235484_c2.Pf

open AlgebraicGeometry CategoryTheory OMA.S_mo_235484_c2

universe u

lemma proj_lft (k : Type u) [Field k] (n : ℕ) :
    LocallyOfFiniteType (projectiveSpaceOver k n).hom := by
  unfold projectiveSpaceOver
  dsimp only [Over.mk_hom]
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  have hsurj : Function.Surjective (algebraMap k (𝒜 0)) := by
    intro x
    have hx : (x : MvPolynomial (Fin (n + 1)) k) ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0 :=
      x.2
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hx
    obtain ⟨c, hc⟩ := hx
    exact ⟨c, Subtype.ext (by rw [← hc]; rfl)⟩
  have h2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.FiniteType.of_surjective _ hsurj
  have : IsScalarTower k (𝒜 0) (MvPolynomial (Fin (n + 1)) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := 𝒜 0) (A := MvPolynomial (Fin (n + 1)) k)
      (fun _ => rfl)
  have hft : Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin (n + 1)) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (𝒜 0) _
  infer_instance

lemma irreducible (k : Type u) [Field k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    (X : Scheme.{u}) (f : X ⟶ Y) [IsIntegral Y] (hq : QuasiProjectiveOverField p) [Flat f]
    [LocallyOfFiniteType f] (hfib : ∀ y : Y, IsClosed ({y} : Set Y) → IsIntegral (f.fiber y)) :
    IrreducibleSpace X := by
  obtain ⟨n, i, hi, hp⟩ := hq
  have := proj_lft k n
  have : LocallyOfFiniteType p := by rw [← hp]; infer_instance
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace p
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have hopen : IsOpenMap f := f.isOpenMap
  -- a closed point in every nonempty open subset of Y
  have hcl : ∀ W : Set Y, IsOpen W → W.Nonempty → ∃ y ∈ W, IsClosed ({y} : Set Y) := by
    intro W hW hne
    obtain ⟨y, hy, hy'⟩ := nonempty_inter_closedPoints hne hW.isLocallyClosed
    exact ⟨y, hy, hy'⟩
  -- the preimage of a closed point is irreducible
  have hirr : ∀ y : Y, IsClosed ({y} : Set Y) → IsIrreducible (f ⁻¹' {y}) := by
    intro y hy
    have := hfib y hy
    rw [← f.range_fiberι y]
    have h := (IrreducibleSpace.isIrreducible_univ (f.fiber y)).image (f.fiberι y)
      (f.fiberι y).continuous.continuousOn
    rwa [Set.image_univ] at h
  obtain ⟨y0, -, hy0⟩ := hcl Set.univ isOpen_univ Set.univ_nonempty
  have := hfib y0 hy0
  obtain ⟨x0⟩ : Nonempty (f.fiber y0) := inferInstance
  rw [irreducibleSpace_def]
  refine ⟨⟨f.fiberι y0 x0, trivial⟩, ?_⟩
  rintro U V hU hV ⟨x, -, hx⟩ ⟨x', -, hx'⟩
  have hW : IsOpen (f '' U ∩ f '' V) := (hopen U hU).inter (hopen V hV)
  have hne : (f '' U ∩ f '' V).Nonempty := by
    obtain ⟨z, -, hz⟩ := (IrreducibleSpace.isIrreducible_univ Y).2 _ _ (hopen U hU) (hopen V hV)
      ⟨f x, trivial, x, hx, rfl⟩ ⟨f x', trivial, x', hx', rfl⟩
    exact ⟨z, hz⟩
  obtain ⟨y, ⟨⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩, hy⟩ := hcl _ hW hne
  obtain ⟨c, -, hcU, hcV⟩ := (hirr y hy).2 U V hU hV ⟨a, hay, ha⟩ ⟨b, hby, hb⟩
  exact ⟨c, trivial, hcU, hcV⟩

end OMA.S_mo_235484_c2.Pf

open AlgebraicGeometry OMA.S_mo_235484_c2 OMA.S_mo_235484_c2.Pf in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235484_c2.main) := by
  intro h
  obtain ⟨d, Y, p, X, f, -, hY, hq, hf, hlft, hfib, hX⟩ := h (AlgebraicClosure (ULift ℚ))
  exact hX (irreducible _ Y p X f hq (fun y hy => (hfib y hy).2.1))

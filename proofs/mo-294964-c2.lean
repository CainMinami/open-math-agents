import OMAStatements.S_mo_294964_c2
open OMA.S_mo_294964_c2 AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

private theorem affineAmple (X : Scheme.{0}) [IsAffine X] : HasAmpleLineBundle X := by
  refine ⟨inferInstance, structureModule X, ?_, ?_⟩
  · intro x
    exact ⟨⊤, trivial, ⟨Iso.refl _⟩⟩
  · intro x
    refine ⟨1, Nat.zero_lt_one, 𝟙 (structureModule X), ⊤, isAffineOpen_top X, trivial, ?_⟩
    intro y
    refine ⟨fun _ => ⟨⊤, trivial, ?_⟩, fun _ => trivial⟩
    change IsIso ((Scheme.Modules.restrictFunctor (⊤ : X.Opens).ι).map (𝟙 (structureModule X)))
    infer_instance

private theorem obstruction {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    (f : X ⟶ padicBase p) (U : X.Opens) (x : U.toScheme)
    (hd : Disjoint (Set.range U.ι) (Set.range (pullback.fst f (residueInclusion p)))) :
    ¬ (completionOnEtale f).IsEquivalence := by
  intro he
  let F := completionOnEtale f
  let A : X.Etale := Scheme.Etale.mk U.ι
  let B : X.Etale := Scheme.Etale.mk (⊥ : X.Opens).ι
  let : IsEmpty (F.obj A).left :=
    Scheme.isEmpty_pullback U.ι (pullback.fst f (residueInclusion p)) hd
  let h : IsInitial (F.obj A).left := isInitialOfIsEmpty
  let g : F.obj A ⟶ F.obj B :=
    MorphismProperty.Over.homMk (h.to _) (h.hom_ext _ _) trivial
  let y : (⊥ : X.Opens).toScheme := (F.preimage g).left x
  exact y.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294964_c2.main) := by
  intro hall
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let R := CommRingCat.of ℤ_[2]
  let X := padicBase 2
  let f := 𝟙 (padicBase 2)
  let i := residueInclusion 2
  let q := pullback.snd f i
  have hf : FlatCompletion f := by
    intro n
    dsimp [f]
    infer_instance
  let : IsIso q := by unfold q f; infer_instance
  let : IsAffine (specialFiber f) := by
    have h := IsAffine.of_isIso q
    exact h
  have hn : Nonempty (specialFiber f) :=
    ⟨inv q (⊥ : PrimeSpectrum (ZMod 2))⟩
  let : IsProper f := inferInstanceAs (IsProper (𝟙 X))
  have he := (hall 2 X f hf hn (affineAmple _)).1
  let r : R := 2
  let U := X.basicOpen ((Scheme.ΓSpecIso R).inv r)
  have hu : U = PrimeSpectrum.basicOpen r := basicOpen_eq_of_affine r
  have hx : (⊥ : PrimeSpectrum ℤ_[2]) ∈ U := by
    rw [hu]
    change (⊥ : PrimeSpectrum ℤ_[2]) ∈ PrimeSpectrum.basicOpen (2 : ℤ_[2])
    rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
    norm_num
  apply obstruction f U ⟨_, hx⟩ _ he
  have e : pullback.fst f i = q ≫ i := by
    simpa only [f, q, Category.comp_id] using (pullback.condition (f := f) (g := i))
  rw [e, Scheme.Opens.range_ι, hu, Set.disjoint_left]
  rintro _ hz ⟨y, rfl⟩
  apply (PrimeSpectrum.mem_basicOpen r _).mp hz
  change PadicInt.toZMod (p := 2) ((2 : ℕ) : ℤ_[2]) ∈ (q y : PrimeSpectrum (ZMod 2)).asIdeal
  rw [map_natCast, ZMod.natCast_self]
  exact Ideal.zero_mem _

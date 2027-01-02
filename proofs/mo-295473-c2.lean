import OMAStatements.S_mo_295473_c2

open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_295473_c2

theorem OMA.solution : type_of% @OMA.S_mo_295473_c2.main := by
  intro X X₀ i hi V
  let D := i '' ((V : Set X₀)ᶜ)
  have hd : IsClosed D := i.isClosedEmbedding.isClosedMap _ V.isOpen.isClosed_compl
  let U : X.Opens := ⟨Dᶜ, hd.isOpen_compl⟩
  refine ⟨U, rfl, ?_⟩
  let F := completion (Set.range i) U
  let G := formalOpen i V
  have inside (T : Scheme.{0}ᵒᵖ) (g : G.obj T) : Set.range g.val ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    exact (g.property t).2
  let a : F ⟶ G := {
    app := fun T => TypeCat.ofHom fun f => ⟨f.val ≫ U.ι, fun t =>
      ⟨f.property t, show U.ι (f.val t) ∈ (U : Set X) from
        (Scheme.Opens.range_ι U) ▸ (show U.ι (f.val t) ∈ Set.range U.ι from ⟨_, rfl⟩)⟩⟩
    naturality := by
      intro T S k
      apply ConcreteCategory.hom_ext; intro f
      apply Subtype.ext
      exact Category.assoc k.unop f.val U.ι }
  have bij (T : Scheme.{0}ᵒᵖ) : Function.Bijective (a.app T) := by
    constructor
    · intro f g h
      apply Subtype.ext
      apply (cancel_mono U.ι).mp
      exact congrArg Subtype.val h
    · intro g
      let l := IsOpenImmersion.lift U.ι g.val (inside T g)
      have hl : l ≫ U.ι = g.val := IsOpenImmersion.lift_fac _ _ _
      have h : ∀ t, U.ι (l t) ∈ Set.range i := by
        intro t
        change (l ≫ U.ι) t ∈ Set.range i
        rw [hl]
        exact (g.property t).1
      exact ⟨⟨l, h⟩, Subtype.ext hl⟩
  let e := NatIso.ofComponents (fun T => (Equiv.ofBijective (fun f => a.app T f) (bij T)).toIso)
    (fun k => a.naturality k)
  exact ⟨e, fun _ _ => rfl⟩

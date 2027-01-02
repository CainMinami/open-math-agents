import OMAStatements.S_mo_117540_c2

open CategoryTheory TopCat OMA.S_mo_117540_c2 TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ImmersionProof

variable {X Y A B : TopCat.{0}}

/- 点的直像作用在单点空间上的空摩天楼层，所得层恰在避开该点的开集上有截面。 -/
private theorem distinguish [T1Space X] (x y : X) (h : Nonempty (pt x ≅ pt y)) :
    x = y := by
  classical
  by_contra hxy
  let U : Opens X := ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
  let S := skyscraperSheaf (X := TopCat.of Unit) () (C := Type 0) Empty
  have test (z : X) : Nonempty (((pt z).obj S).obj.obj (op U)) ↔ z ∉ U := by
    change Nonempty (if z ∈ U then Empty else Limits.terminal (Type 0)) ↔ _
    by_cases hz : z ∈ U
    · simp [hz]
    · simp only [if_neg hz]
      exact iff_of_true ⟨(Limits.terminal.from (C := Type 0) Unit) ()⟩ hz
  obtain ⟨e⟩ := h
  obtain ⟨s⟩ := (test x).mpr (by simp [U])
  exact (test y).mp ⟨(e.hom.app S).hom.app (op U) s⟩ (show y ≠ x from Ne.symm hxy)

private theorem imagePoint [T1Space Y] (f : X ⟶ Y) (x y : X) :
    Nonempty (pt x ⋙ direct f ≅ pt y ⋙ direct f) ↔ f x = f y := by
  change Nonempty (pt (f x) ≅ pt (f y)) ↔ _
  exact ⟨distinguish _ _, fun e => ⟨eqToIso (congrArg (pt (X := Y)) e)⟩⟩

private theorem criterion [T1Space A] [T1Space X] [T1Space B]
    (p : A ⟶ X) (q : B ⟶ Y) (g : X ⟶ Y) (t : A ⟶ B)
    (comm : p ≫ g = t ≫ q) :
    Immersive (direct p) (direct q) (direct g) (direct t) ↔
      ∀ a b : A, p a = p b → t a = t b → a = b := by
  constructor
  · intro h a b hab ht
    exact distinguish a b (h.2 a b ((imagePoint p a b).mpr hab) ((imagePoint t a b).mpr ht))
  · intro h
    refine ⟨⟨eqToIso (congrArg (direct (X := A) (Y := Y)) comm)⟩, ?_⟩
    intro a b hp ht
    obtain rfl := h a b ((imagePoint p a b).mp hp) ((imagePoint t a b).mp ht)
    exact ⟨Iso.refl _⟩

private theorem tangentT1 (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    T1Space (TangentBundle 𝓘(ℝ, E) M) := by
  constructor
  rintro ⟨x, v⟩
  let _ := FiberBundle.t1Space E (TangentSpace 𝓘(ℝ, E)) x
  simpa only [Set.image_singleton] using
    (FiberBundle.totalSpaceMk_isClosedEmbedding E (TangentSpace 𝓘(ℝ, E)) x).isClosedMap
      {v} isClosed_singleton

end ImmersionProof

open ImmersionProof

theorem OMA.solution : type_of% @OMA.S_mo_117540_c2.main := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf
  let _ := tangentT1 E M
  let _ := tangentT1 F N
  rw [criterion _ _ _ _ (by rfl)]
  constructor
  · intro h x v w hv
    apply Bundle.TotalSpace.mk_injective (F := E) (E := TangentSpace 𝓘(ℝ, E)) x
    exact h ⟨x, v⟩ ⟨x, w⟩ rfl (congrArg (Bundle.TotalSpace.mk (F := F)
      (E := TangentSpace 𝓘(ℝ, F)) (f x)) hv)
  · rintro h ⟨x, v⟩ ⟨y, w⟩ hxy ht
    change x = y at hxy
    subst y
    have hv := h x (a₁ := v) (a₂ := w)
      (Bundle.TotalSpace.mk_injective (F := F) (E := TangentSpace 𝓘(ℝ, F)) (f x) ht)
    cases hv
    rfl

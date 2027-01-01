import OMAStatements.S_mo_492323_c2

open CategoryTheory HomotopicalAlgebra OMA.S_mo_492323_c2
open scoped OnePoint

namespace OMA.CHomotopyObstruction

/-- A C-contractible space is preconnected, by testing maps to a discrete pair. -/
private lemma preconnected {I : Type} [TopologicalSpace I] (p : C(I, Unit))
    (h : CHomotopyEquiv p) : PreconnectedSpace I := by
  obtain ⟨g, _, Z, t, hZ, a, b, H, ha, hb⟩ := h
  apply preconnectedSpace_of_forall_constant
  intro f hf x y
  have e (i : I) : f (g ()) = f i := by
    have hc : Continuous (fun z : Z => f (H (z, i))) :=
      hf.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    have eq := PreconnectedSpace.constant (inferInstance : PreconnectedSpace Z) hc
      (x := a) (y := b)
    change f (H (a, i)) = f (H (b, i)) at eq
    rw [ha, hb] at eq
    exact eq
  exact (e x).symm.trans (e y)

/-- Every complete densely ordered interval contracts using its own minimum map. -/
private lemma contract {L : Type} [CompleteLinearOrder L] [DenselyOrdered L]
    [TopologicalSpace L] [OrderTopology L] :
    CHomotopyEquiv (ContinuousMap.const L ()) := by
  refine ⟨ContinuousMap.const Unit (⊥ : L), ?_, ?_⟩
  · exact ⟨Unit, inferInstance, inferInstance, (), (), ContinuousMap.const _ (),
      fun _ => rfl, fun _ => rfl⟩
  · have : ConnectedSpace L := { toPreconnectedSpace := inferInstance, toNonempty := ⟨⊥⟩ }
    refine ⟨L, inferInstance, inferInstance, ⊥, ⊤,
      ⟨fun p => min p.1 p.2, continuous_fst.min continuous_snd⟩, ?_, ?_⟩
    · exact fun x => min_eq_left bot_le
    · exact fun x => min_eq_right le_top

/-- Attach a convergent sequence at each x. The nth point on this sequence
has a clopen tag forcing its projection to be x. This property persists
under C-homotopy and extends to the limit by Hausdorffness. -/
private lemma mark (X : Type) [TopologicalSpace X] [T2Space X] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (e : C(X, Y)) (r : C(Y, X)),
      ∀ f : C(Y, Y), CHomotopic f (ContinuousMap.id Y) → ∀ x, r (f (e x)) = x := by
  classical
  let Y := {p : X × (X → OnePoint ℕ) // ∀ x, p.2 x ≠ ∞ → p.1 = x}
  let e : C(X, Y) := ⟨fun x => ⟨(x, fun _ => ∞), fun _ h => (h rfl).elim⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let r : C(Y, X) := ⟨fun y => y.val.1, continuous_fst.comp continuous_subtype_val⟩
  refine ⟨Y, inferInstance, e, r, ?_⟩
  rintro f ⟨Z, t, hZ, a, b, H, ha, hb⟩ x
  let tag : Y → OnePoint ℕ := fun y => y.val.2 x
  have ht : Continuous tag :=
    (continuous_apply x).comp (continuous_snd.comp continuous_subtype_val)
  let seq : OnePoint ℕ → Y := fun s =>
    ⟨(x, fun y => if y = x then s else ∞), by
      intro y h
      by_cases hy : y = x
      · exact hy.symm
      · exact (h (if_neg hy)).elim⟩
  have hs : Continuous seq := by
    apply Continuous.subtype_mk
    refine continuous_const.prodMk (continuous_pi fun y => ?_)
    by_cases hy : y = x
    · simp only [if_pos hy]
      exact continuous_id
    · simp only [if_neg hy]
      exact continuous_const
  have hlim : seq ∞ = e x := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun y => ?_)
    change (if y = x then (∞ : OnePoint ℕ) else ∞) = ∞
    simp
  rw [← hlim]
  suffices h : (fun s => r (f (seq s))) = (fun _ : OnePoint ℕ => x) from congrFun h ∞
  apply (OnePoint.denseRange_coe (X := ℕ)).equalizer
    (r.continuous.comp (f.continuous.comp hs)) continuous_const
  funext n
  let y := seq (↑n)
  have ho : IsOpen ({(↑n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa only [Set.image_singleton] using
      (OnePoint.isOpenMap_coe (X := ℕ) {n} (isOpen_discrete _))
  have hc : IsClopen ({(↑n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
    ⟨isClosed_singleton, ho⟩
  let k : Z → OnePoint ℕ := fun z => tag (H (z, y))
  have hk : Continuous k := ht.comp (H.continuous.comp
    (continuous_id.prodMk continuous_const))
  have hmem : k b = ↑n := by
    change tag (H (b, y)) = ↑n
    rw [hb]
    exact if_pos rfl
  have heq : k a = ↑n := Set.eq_univ_iff_forall.mp
    ((hc.preimage hk).eq_univ ⟨b, hmem⟩) a
  change tag (H (a, y)) = ↑n at heq
  rw [ha] at heq
  exact (f y).property x (fun h => OnePoint.coe_ne_infty n (heq.symm.trans h))

/-- The completion contains the given dense linear order via principal cuts. -/
private lemma completeOrder (A : Type) [LinearOrder A] [DenselyOrdered A] :
    ∃ (L : Type) (_ : CompleteLinearOrder L), DenselyOrdered L ∧ Nonempty (A ↪ L) :=
  ⟨DedekindCut A, inferInstance, inferInstance, ⟨DedekindCut.principalEmbedding.toEmbedding⟩⟩

private lemma largeOrder (S : Type) [LinearOrder S] :
    ∃ (L : Type) (_ : CompleteLinearOrder L), DenselyOrdered L ∧ Nonempty (S ↪ L) := by
  obtain ⟨L, ord, dense, ⟨e⟩⟩ := completeOrder (S ×ₗ ℚ)
  refine ⟨L, ord, dense, ⟨⟨fun s => e (toLex (s, 0)), ?_⟩⟩⟩
  intro s t h
  exact congrArg Prod.fst (toLex.injective (e.injective h))

section Model
variable [ModelCategory TopCat.{0}]
  (hw : ∀ {A B : TopCat.{0}} (f : A ⟶ B), WeakEquivalence f ↔ CHomotopyEquiv f.hom)

include hw

/-- The marked space lets us extend the identity of any Hausdorff space
across a trivial cofibration, by lifting against a fibrant replacement's
map to the point and composing with a C-homotopy inverse. -/
private lemma split {X : Type} [TopologicalSpace X] [T2Space X]
    {E : TopCat.{0}} (j : TopCat.of X ⟶ E) [Cofibration j] [WeakEquivalence j] :
    ∃ r : C(E, X), ∀ x : X, r (j x) = x := by
  obtain ⟨Y, t, e, r, hfix⟩ := mark X
  let d := MorphismProperty.factorizationData (trivialCofibrations TopCat)
    (fibrations TopCat) (TopCat.ofHom (ContinuousMap.const Y ()))
  have : Fibration d.p := ⟨d.hp⟩
  have : WeakEquivalence d.i := ⟨d.hi.2⟩
  obtain ⟨g, _, hg⟩ := (hw d.i).mp inferInstance
  have sq : CommSq (TopCat.ofHom e ≫ d.i) j d.p
      (TopCat.ofHom (ContinuousMap.const E ())) :=
    ⟨TopCat.ext fun _ => Subsingleton.elim _ _⟩
  refine ⟨r.comp (g.comp sq.lift.hom), fun x => ?_⟩
  have he : sq.lift (j x) = d.i (e x) :=
    congrArg (fun u : TopCat.of X ⟶ d.Z => u x) sq.fac_left
  change r (g (sq.lift (j x))) = x
  rw [he]
  exact hfix _ hg x

/-- Factor the map to a point. For a C-contractible Hausdorff X the second
factor is a trivial fibration, and the first factor has a strict retraction.
Thus every map to X extends along every cofibration. -/
private lemma extend {X : Type} [TopologicalSpace X] [T2Space X]
    (hx : CHomotopyEquiv (ContinuousMap.const X ()))
    {A I : TopCat.{0}} (i : A ⟶ I) [Cofibration i] (f : C(A, X)) :
    ∃ k : C(I, X), ∀ a : A, k (i a) = f a := by
  let p := TopCat.ofHom (ContinuousMap.const X ())
  let d := MorphismProperty.factorizationData (trivialCofibrations TopCat)
    (fibrations TopCat) p
  have : WeakEquivalence p := (hw p).mpr hx
  have : Cofibration d.i := ⟨d.hi.1⟩
  have : WeakEquivalence d.i := ⟨d.hi.2⟩
  have : Fibration d.p := ⟨d.hp⟩
  have : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
  obtain ⟨r, hr⟩ := split hw (X := X) d.i
  have sq : CommSq (TopCat.ofHom f ≫ d.i) i d.p
      (TopCat.ofHom (ContinuousMap.const I ())) :=
    ⟨TopCat.ext fun _ => Subsingleton.elim _ _⟩
  refine ⟨r.comp sq.lift.hom, fun a => ?_⟩
  have he : sq.lift (i a) = d.i (f a) :=
    congrArg (fun u : A ⟶ d.Z => u a) sq.fac_left
  change r (sq.lift (i a)) = f a
  rw [he]
  exact hr (f a)


/-- A single factorization of the fold map would produce a preconnected
space mapping onto every complete densely ordered interval. -/
private lemma universal :
    ∃ I : TopCat.{0}, PreconnectedSpace I ∧
      ∀ (L : Type) [CompleteLinearOrder L] [DenselyOrdered L],
        ∃ k : I → L, Function.Surjective k := by
  let d := MorphismProperty.factorizationData (cofibrations TopCat)
    (trivialFibrations TopCat) (TopCat.ofHom (ContinuousMap.const Bool ()))
  have : Cofibration d.i := ⟨d.hi⟩
  have : WeakEquivalence d.p := ⟨d.hp.2⟩
  have hI : PreconnectedSpace d.Z := preconnected d.p.hom ((hw d.p).mp inferInstance)
  refine ⟨d.Z, hI, ?_⟩
  intro L ord dense
  let : TopologicalSpace L := Preorder.topology L
  have : OrderTopology L := ⟨rfl⟩
  let f : C(Bool, L) := ⟨fun b => if b then ⊤ else ⊥, continuous_of_discreteTopology⟩
  obtain ⟨k, hk⟩ := extend hw (contract (L := L)) d.i f
  refine ⟨k, fun x => intermediate_value_univ (d.i false) (d.i true) k.continuous ?_⟩
  rw [hk, hk]
  exact ⟨bot_le, le_top⟩

/-- The Dedekind completion of the lexicographic sum of copies of ℚ
indexed by a well-order of the power set of I contains a copy of that
power set. A surjection from I would contradict Cantor's theorem. -/
private lemma obstruction : False := by
  obtain ⟨I, _, h⟩ := universal hw
  let : LinearOrder (Set I) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨L, ord, dense, ⟨e⟩⟩ := largeOrder (Set I)
  obtain ⟨k, hk⟩ := h L
  exact Function.cantor_injective (Function.surjInv hk ∘ e)
    ((Function.injective_surjInv hk).comp e.injective)

end Model
end OMA.CHomotopyObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492323_c2.main) := by
  rintro ⟨M, hw⟩
  exact OMA.CHomotopyObstruction.obstruction hw

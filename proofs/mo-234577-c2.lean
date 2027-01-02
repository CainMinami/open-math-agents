import OMAStatements.S_mo_234577_c2

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CochainComplex
open scoped ZeroObject
open OMA.S_mo_234577_c2

namespace TateProof
noncomputable section

variable {C : Type 1} [Category.{0} C] [Abelian C]
variable {P Y : Ch C} {k l : ℕ}

lemma product (P M : Ch C) (hp : ∀ i, Projective (P.X i)) (n : ℤ) :
    Function.Bijective (productComparison P M n) := by
  have ht : ((projTests C).shiftClosure ℤ) ((q C).obj P) :=
    (projTests C).le_shiftClosure _ ⟨P, hp, rfl⟩
  have ho : ((projTests C).shiftClosure ℤ).rightOrthogonal.leftOrthogonal ((q C).obj P) :=
    fun _ f h => h f ht
  exact (ho.map_bijective_of_isTriangulated (contraQ C) ((q C).obj (M⟦n⟧))).comp
    ((HomComplex.CohomologyClass.toHom_bijective P M n).comp
      (HomComplex.homologyAddEquiv P M n).bijective)

/- 逐次取原对象或零对象。用分裂表示，以免对依赖类型做指标搬运。 -/
lemma piece (X : C) (p : Prop) :
    ∃ (Z : C) (a : X ⟶ Z) (b : Z ⟶ X),
      b ≫ a = 𝟙 Z ∧ (p → a ≫ b = 𝟙 X) ∧ (¬p → IsZero Z) := by
  by_cases h : p
  · exact ⟨X, 𝟙 _, 𝟙 _, by simp, by simp, fun e => (e h).elim⟩
  · exact ⟨0, 0, 0, (isZero_zero C).eq_of_src _ _, fun e => (h e).elim,
      fun _ => isZero_zero C⟩

lemma windows (P Y : Ch C) (k : ℕ) : Nonempty (Window P Y k) := by
  choose A a s ha using fun i : ℤ => piece (P.X i) (i ≤ (k : ℤ))
  choose B b r hb using fun i : ℤ => piece (Y.X i) (-(k : ℤ) ≤ i)
  have above (i : ℤ) (h : (k : ℤ) < i) := (ha i).2.2 (not_le.mpr h)
  have below (i : ℤ) (h : i < -(k : ℤ)) := (hb i).2.2 (not_le.mpr h)
  let X : Ch C := {
    X := A
    d := fun i j => s i ≫ P.d i j ≫ a j
    shape := fun i j hij => by simp [P.shape i j hij]
    d_comp_d' := by
      intro i j m hij hjm
      change j + 1 = m at hjm
      by_cases h : j ≤ (k : ℤ)
      · simp only [assoc, ← assoc (a j) (s j), (ha j).2.1 h, id_comp,
          HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
      · exact (above m (by omega)).eq_of_tgt _ _ }
  let Z : Ch C := {
    X := B
    d := fun i j => r i ≫ Y.d i j ≫ b j
    shape := fun i j hij => by simp [Y.shape i j hij]
    d_comp_d' := by
      intro i j m hij hjm
      change i + 1 = j at hij
      by_cases h : -(k : ℤ) ≤ j
      · simp only [assoc, ← assoc (b j) (r j), (hb j).2.1 h, id_comp,
          HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]
      · exact (below i (by omega)).eq_of_src _ _ }
  let π : P ⟶ X := {
    f := a
    comm' := by
      intro i j hij
      change i + 1 = j at hij
      by_cases h : i ≤ (k : ℤ)
      · change a i ≫ s i ≫ P.d i j ≫ a j = _
        rw [← assoc, (ha i).2.1 h, id_comp]
      · exact (above j (by omega)).eq_of_tgt _ _ }
  let ι : Z ⟶ Y := {
    f := r
    comm' := by
      intro i j hij
      change i + 1 = j at hij
      by_cases h : -(k : ℤ) ≤ j
      · change _ = (r i ≫ Y.d i j ≫ b j) ≫ r j
        rw [assoc, assoc, (hb j).2.1 h, comp_id]
      · exact (below i (by omega)).eq_of_src _ _ }
  exact ⟨⟨X, Z, π, ι, s, b, fun i => (ha i).1, fun i => (hb i).1,
    fun i => (ha i).2.1, fun i => (hb i).2.1, above, below⟩⟩

variable (U : Window P Y k)

lemma kproj (hp : ∀ i, Projective (P.X i)) : U.A.IsKProjective := by
  have : U.A.IsStrictlyLE (k : ℤ) := (isStrictlyLE_iff _ _).mpr U.above
  have : ∀ i, Projective (U.A.X i) := by
    intro i
    by_cases h : i ≤ (k : ℤ)
    · exact Projective.of_iso ⟨U.π.f i, U.s i, U.πs i h, U.sπ i⟩ (hp i)
    · exact (U.above i (by omega)).projective
  exact isKProjective_of_projective _ (k : ℤ)

lemma onto (hp : ∀ i, Projective (P.X i)) :
    Function.Surjective ((D C).map : (U.A ⟶ U.B) → _) := by
  let _ := HasDerivedCategory.standard C
  have := kproj U hp
  exact (IsKProjective.Qh_map_bijective U.A ((q C).obj U.B)).surjective.comp
    ((q C).map_surjective (X := U.A) (Y := U.B))

lemma derivedEq (hp : ∀ i, Projective (P.X i)) (f g : U.A ⟶ U.B) :
    (D C).map f = (D C).map g ↔ Nonempty (Homotopy f g) := by
  let _ := HasDerivedCategory.standard C
  have := kproj U hp
  constructor
  · intro h
    exact ⟨HomotopyCategory.homotopyOfEq f g
      ((IsKProjective.Qh_map_bijective U.A ((q C).obj U.B)).injective h)⟩
  · rintro ⟨h⟩
    exact congrArg DerivedCategory.Qh.map (HomotopyCategory.eq_of_homotopy f g h)

lemma cancelπ (i : ℤ) {Z : C} {a b : U.A.X i ⟶ Z}
    (h : U.π.f i ≫ a = U.π.f i ≫ b) : a = b := by
  simpa only [← assoc, U.sπ, id_comp] using congrArg (U.s i ≫ ·) h

lemma cancelι (i : ℤ) {Z : C} {a b : Z ⟶ U.B.X i}
    (h : a ≫ U.ι.f i = b ≫ U.ι.f i) : a = b := by
  simpa only [assoc, U.ιr, comp_id] using congrArg (· ≫ U.r i) h

lemma cutSource {L : Ch C} (f : P ⟶ L) (h : ∀ i, (k : ℤ) < i → f.f i = 0) :
    ∃ g : U.A ⟶ L, U.π ≫ g = f := by
  have e (i : ℤ) : U.π.f i ≫ U.s i ≫ f.f i = f.f i := by
    by_cases hi : i ≤ (k : ℤ)
    · rw [← assoc, U.πs i hi, id_comp]
    · simp [h i (by omega)]
  refine ⟨⟨fun i => U.s i ≫ f.f i, ?_⟩, HomologicalComplex.hom_ext _ _ e⟩
  intro i j _
  apply cancelπ U i
  rw [← assoc, e, ← assoc, U.π.comm, assoc, e, f.comm]

lemma cutTarget {L : Ch C} (f : L ⟶ Y) (h : ∀ i, i < -(k : ℤ) → f.f i = 0) :
    ∃ g : L ⟶ U.B, g ≫ U.ι = f := by
  have e (i : ℤ) : (f.f i ≫ U.r i) ≫ U.ι.f i = f.f i := by
    by_cases hi : -(k : ℤ) ≤ i
    · rw [assoc, U.rι i hi, comp_id]
    · simp [h i (by omega)]
  refine ⟨⟨fun i => f.f i ≫ U.r i, ?_⟩, HomologicalComplex.hom_ext _ _ e⟩
  intro i j _
  apply cancelι U j
  rw [assoc, ← U.ι.comm, ← assoc, e, assoc, e, f.comm]

lemma step (V : Window P Y l) (h : k ≤ l) : Nonempty (Transition U V) := by
  obtain ⟨a, ha⟩ := cutSource V U.π fun i hi => (U.above i (by omega)).eq_of_tgt _ _
  obtain ⟨b, hb⟩ := cutTarget V U.ι fun i hi => (U.below i (by omega)).eq_of_src _ _
  exact ⟨⟨a, b, ha, hb⟩⟩

lemma cycles (T : ∀ k, Window P Y k) (f : P ⟶ Y) :
    sumCycle f ↔ ∃ k g, (T k).extend g = f := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨g, hg⟩ := cutSource (T k) f fun i hi => h i (.inr hi)
    obtain ⟨a, ha⟩ := cutTarget (T k) g (by
      intro i hi
      apply cancelπ (T k) i
      change ((T k).π ≫ g).f i = _
      rw [hg, h i (.inl hi), comp_zero])
    exact ⟨k, a, by rw [Window.extend, ha, hg]⟩
  · rintro ⟨k, g, rfl⟩
    refine ⟨k, ?_⟩
    intro i hi
    change (T k).π.f i ≫ g.f i ≫ (T k).ι.f i = 0
    rcases hi with hi | hi
    · rw [((T k).below i hi).eq_of_tgt (g.f i) 0, zero_comp, comp_zero]
    · rw [((T k).above i hi).eq_of_src (g.f i) 0, zero_comp, comp_zero]

/- 同伦也要有有限支撑。分裂本身不必是链映射，因此通过投影和包含
消去两端后，才使用原同伦的等式。 -/
lemma cutHomotopy (f g : U.A ⟶ U.B)
    (w : ∃ h : Homotopy (U.extend f) (U.extend g),
      ∀ i j : ℤ, (k : ℤ) < i ∨ j < -(k : ℤ) → h.hom i j = 0) :
    Nonempty (Homotopy f g) := by
  obtain ⟨h, hs⟩ := w
  let t := fun i j => U.s i ≫ h.hom i j ≫ U.r j
  have e : (fun i j => U.π.f i ≫ t i j ≫ U.ι.f j) = h.hom := by
    funext i j
    dsimp only [t]
    by_cases hi : i ≤ (k : ℤ)
    · by_cases hj : -(k : ℤ) ≤ j
      · rw [assoc, assoc, U.rι j hj, comp_id, ← assoc, U.πs i hi, id_comp]
      · simp [hs i j (.inr (by omega))]
    · simp [hs i j (.inl (by omega))]
  refine ⟨⟨t, ?_, ?_⟩⟩
  · intro i j hij
    simp [t, h.zero i j hij]
  · intro i
    apply cancelπ U i
    apply cancelι U i
    rw [assoc, assoc, Preadditive.add_comp, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.comp_add,
      ← dNext_comp_right, ← prevD_comp_right, ← dNext_comp_left, ← prevD_comp_left, e]
    exact h.comm i

lemma extendHomotopy (f g : U.A ⟶ U.B) (h : Homotopy f g) :
    sumHomotopic (U.extend f) (U.extend g) := by
  refine ⟨(h.compRight U.ι).compLeft U.π, k, ?_⟩
  intro i j hij
  change U.π.f i ≫ h.hom i j ≫ U.ι.f j = 0
  rcases hij with hi | hj
  · rw [(U.above i hi).eq_of_src (h.hom i j) 0, zero_comp, comp_zero]
  · rw [(U.below j hj).eq_of_tgt (h.hom i j) 0, zero_comp, comp_zero]

variable {U} {V : Window P Y l}

lemma extStep (u : Transition U V) (f : U.A ⟶ U.B) :
    V.extend (u.left ≫ f ≫ u.right) = U.extend f := by
  rw [Window.extend, Window.extend, assoc, assoc, u.incl, ← assoc, u.proj]

lemma pushStep (u : Transition U V) (f : U.A ⟶ U.B) :
    u.push ((D C).map f) = (D C).map (u.left ≫ f ≫ u.right) := by
  rw [Transition.push, Functor.map_comp, Functor.map_comp]

lemma formula (P Y : Ch C) (hp : ∀ i, Projective (P.X i)) : sumFormula P Y := by
  refine ⟨windows P Y, ?_⟩
  intro T
  refine ⟨fun k => onto (T k) hp, fun k l => step (T k) (T l), cycles T, ?_⟩
  intro k l f g
  constructor
  · rintro ⟨h, b, hb⟩
    let m := k + l + b
    have hk : k ≤ m := by omega
    have hl : l ≤ m := by omega
    obtain ⟨u⟩ := step (T k) (T m) hk
    obtain ⟨v⟩ := step (T l) (T m) hl
    refine ⟨m, hk, hl, u, v, ?_⟩
    rw [pushStep, pushStep, derivedEq (T m) hp]
    apply cutHomotopy (T m)
    rw [extStep u, extStep v]
    exact ⟨h, fun i j hij => hb i j (by omega)⟩
  · rintro ⟨m, _, _, u, v, e⟩
    rw [pushStep, pushStep, derivedEq (T m) hp] at e
    rw [← extStep u f, ← extStep v g]
    exact extendHomotopy (T m) _ _ e.some

open HomComplex

variable {A B : Ch C}

lemma actV (a : P ⟶ A) (b : B ⟶ Y) (n : ℤ) (x : Cochain A B n)
    (i j : ℤ) (h : i + n = j) :
    Cochain.v ((act a b).f n x : Cochain P Y n) i j h =
      a.f i ≫ x.v i j h ≫ b.f j := by
  change (((Cochain.ofHom a).comp x (zero_add n)).comp (Cochain.ofHom b)
    (add_zero n)).v i j h = _
  simp [Cochain.ofHom]

lemma actExt {a b : HomComplex A B ⟶ HomComplex P Y}
    (h : ∀ (n : ℤ) (x : Cochain A B n) (i j : ℤ) (e : i + n = j),
      Cochain.v (a.f n x : Cochain P Y n) i j e =
        Cochain.v (b.f n x : Cochain P Y n) i j e) : a = b := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  exact Cochain.ext _ _ (h n x)

lemma complexFormula (P Y : Ch C) (hp : ∀ i, Projective (P.X i)) :
    sumComplexFormula P Y := by
  refine ⟨windows P Y, ?_⟩
  intro T
  refine ⟨fun k l => step (T k) (T l), fun k => kproj (T k) hp, ?_, ?_, ?_⟩
  · intro k n x y h
    apply Cochain.ext
    intro i j e
    apply cancelι (T k) j
    apply cancelπ (T k) i
    exact (actV (T k).π (T k).ι n x i j e).symm.trans
      ((Cochain.congr_v (F := P) (G := Y) (n := n) h i j e).trans
        (actV (T k).π (T k).ι n y i j e))
  · intro k l _ u
    apply actExt
    intro n x i j e
    change Cochain.v ((act (T l).π (T l).ι).f n ((act u.left u.right).f n x)
      : Cochain P Y n) i j e = _
    erw [actV, actV, actV]
    have he := congrArg (fun a : P ⟶ (T k).A => a.f i) u.proj
    have hi := congrArg (fun a : (T k).B ⟶ Y => a.f j) u.incl
    simp only [HomologicalComplex.comp_f] at he hi
    rw [assoc, assoc, hi, ← assoc, he]
  · intro n x
    constructor
    · rintro ⟨k, h⟩
      let y : Cochain (T k).A (T k).B n :=
        Cochain.mk fun i j e => (T k).s i ≫ x.v i j e ≫ (T k).r j
      refine ⟨k, y, ?_⟩
      apply Cochain.ext
      intro i j e
      rw [actV]
      dsimp only [y, Cochain.mk_v]
      by_cases hi : i ≤ (k : ℤ)
      · by_cases hj : -(k : ℤ) ≤ j
        · rw [assoc, assoc, (T k).rι j hj, comp_id, ← assoc, (T k).πs i hi, id_comp]
        · simp [h i j e (.inr (by omega))]
      · simp [h i j e (.inl (by omega))]
    · rintro ⟨k, y, hy⟩
      refine ⟨k, ?_⟩
      intro i j e hij
      erw [← Cochain.congr_v (F := P) (G := Y) (n := n) hy i j e, actV]
      rcases hij with hi | hj
      · rw [((T k).above i hi).eq_of_tgt ((T k).π.f i) 0, zero_comp]
      · rw [((T k).below j hj).eq_of_src ((T k).ι.f j) 0, comp_zero, comp_zero]

def prodFunctor (P : Ch C) : Ch C ⥤ Ch AddCommGrpCat where
  obj Y := HomComplex P Y
  map f := act (𝟙 P) f
  map_id Y := by
    apply actExt
    intro n x i j h
    exact (actV (𝟙 P) (𝟙 Y) n x i j h).trans (by
      simp only [HomologicalComplex.id_f, id_comp, comp_id]
      rfl)
  map_comp {Y Z W} f g := by
    apply actExt
    intro n x i j h
    refine (actV (𝟙 P) (f ≫ g) n x i j h).trans ?_
    refine Eq.trans ?_ (actV (𝟙 P) g n ((act (𝟙 P) f).f n x) i j h).symm
    erw [actV]
    simp

lemma postBij (P : Ch C) (hp : ∀ i, Projective (P.X i)) (f : Y ⟶ B)
    (hf : contraW C ((q C).map f)) (n : ℤ) :
    Function.Bijective (fun a : (q C).obj P ⟶ (q C).obj (Y⟦n⟧) =>
      a ≫ (q C).map (f⟦n⟧')) := by
  have ht : ((projTests C).shiftClosure ℤ) ((q C).obj P) :=
    (projTests C).le_shiftClosure _ ⟨P, hp, rfl⟩
  have ho : ((projTests C).shiftClosure ℤ).rightOrthogonal.leftOrthogonal ((q C).obj P) :=
    fun _ g h => h g ht
  rw [← ObjectProperty.isColocal_trW] at ho
  have hs : contraW C ((q C).map (f⟦n⟧')) :=
    ((contraW C).arrow_mk_iso_iff
      (Arrow.isoOfNatIso ((q C).commShiftIso n) (Arrow.mk f))).mpr (hf.shift n)
  exact ho _ hs

lemma prodQuasi (P : Ch C) (hp : ∀ i, Projective (P.X i)) (f : Y ⟶ B)
    (hf : contraW C ((q C).map f)) : QuasiIso (act (𝟙 P) f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff]
  let γ : ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor _ _ n).map (act (𝟙 P) f))
      (leftHomologyData P Y n) (leftHomologyData P B n) := default
  rw [γ.quasiIso_iff, ConcreteCategory.isIso_iff_bijective]
  let H : CohomologyClass P Y n → CohomologyClass P B n := fun x => γ.φH x
  change Function.Bijective H
  have he (x : Cocycle P Y n) :
      H (CohomologyClass.mk x) = CohomologyClass.mk (x.postcomp f) := by
    have hK : (γ.φK x : Cocycle P B n) = x.postcomp f := by
      have eqK : (γ.φK x : Cocycle P B n).val =
          ((act (𝟙 P) f).f n x.val : Cochain P B n) := by
        have w := ConcreteCategory.congr_hom γ.commi
          (show (leftHomologyData P Y n).K from x)
        exact w
      refine Cocycle.ext (eqK.trans ?_)
      apply Cochain.ext
      intro i j h
      refine (actV (𝟙 P) f n x.val i j h).trans ?_
      change _ = (x.val.comp (Cochain.ofHom f) (add_zero n)).v i j h
      simp [Cochain.ofHom]
    rw [← hK]
    exact ConcreteCategory.congr_hom γ.commπ x
  rw [← Function.Bijective.of_comp_iff' (CohomologyClass.toHom_bijective P B n)]
  have hh : (CohomologyClass.toHom ∘ H) =
      (fun a : (q C).obj P ⟶ (q C).obj (Y⟦n⟧) => a ≫ (q C).map (f⟦n⟧')) ∘
        (CohomologyClass.toHom (K := P) (L := Y) (n := n)) := by
    funext z
    obtain ⟨x, rfl⟩ := CohomologyClass.mk_surjective z
    simp only [Function.comp_apply, he, CohomologyClass.toHom_mk,
      Cocycle.equivHomShift_symm_postcomp, Functor.map_comp]
  rw [hh]
  exact (postBij P hp f hf n).comp (CohomologyClass.toHom_bijective P Y n)

lemma descent (P : Ch C) (hp : ∀ i, Projective (P.X i)) : productDescent P := by
  let _ := HasDerivedCategory.standard AddCommGrpCat.{0}
  let F := prodFunctor P ⋙ DerivedCategory.Q
  have h : ((contraW C).inverseImage (q C)).IsInvertedBy F := by
    intro X Y f hf
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso AddCommGrpCat (act (𝟙 P) f)).mpr (prodQuasi P hp f hf)
  let e := Localization.fac F h (L C)
  exact ⟨Localization.lift F h (L C), fun Y => e.app Y, fun _ _ f => e.hom.naturality f⟩

end
end TateProof

theorem OMA.solution : type_of% @OMA.S_mo_234577_c2.main := by
  intro R G _ _ _ P M hp
  exact ⟨TateProof.complexFormula P M hp, TateProof.descent P hp,
    fun n => ⟨TateProof.formula P (M⟦n⟧) hp, TateProof.product P M hp n⟩⟩

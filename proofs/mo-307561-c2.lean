import OMAStatements.S_mo_307561_c2

/-!
## A locally presentable category whose maps cannot be separated by LFP targets

Work in towers of sets. Let Y n be the representable tower at n and
T their sequential colimit. The tower B of tails of the natural numbers
receives a map from each Y n, but no map from T. Take C to be the small
orthogonality class for the single inclusion T ⟶ T ⨿ B. This is locally
presentable. An object of C receiving a map from T admits just one map
from B, by the coproduct universal property.

Each B ⨿ Y n retracts onto B and so still belongs to C. The inclusions
of B are compatible along the chain, though the retractions need not be.
Every cocone vertex in C receives a map from T via the second summands.
Consequently the map from B to the colimit identifies the identity and
the successor endomorphism of B.

In any locally finitely presentable target, such a compatible family of
split monomorphisms stays monic on passage to the filtered colimit.
Indeed, test on finitely presentable objects and use the retraction at
the stage witnessing equality. Thus every left adjoint to such a target
already identifies the two endomorphisms. This rules out even a jointly
faithful family of left adjoints, regardless of the transition functors.
-/

open CategoryTheory CategoryTheory.Limits Opposite Cardinal
open OMA.S_mo_307561_c2

namespace TowerCounterexample
noncomputable section

abbrev Towers := ℕᵒᵖ ⥤ Type
abbrev Y : ℕ ⥤ Towers := yoneda
abbrev T : Towers := colimit Y

def B : Towers where
  obj k := {m : ℕ // k.unop ≤ m}
  map f := ↾fun m => ⟨m.val, le_trans (leOfHom f.unop) m.property⟩
  map_id _ := by rfl
  map_comp _ _ := by rfl

def toB (n : ℕ) : Y.obj n ⟶ B :=
  yonedaEquiv.symm (show B.obj (op n) from ⟨n, le_rfl⟩)

lemma noSection (s : T ⟶ B) : False := by
  let x (n : ℕ) : B.obj (op n) := yonedaEquiv (colimit.ι Y n ≫ s)
  let n := (x 0).val + 1
  let f : 0 ⟶ n := homOfLE (Nat.zero_le n)
  have h : B.map f.op (x n) = x 0 := by
    dsimp only [x]
    rw [yonedaEquiv_naturality, ← Category.assoc, colimit.w]
  have he : (x n).val = (x 0).val := congrArg Subtype.val h
  have hn : (x 0).val + 1 ≤ (x n).val := (x n).property
  omega

abbrev w : T ⟶ T ⨿ B := coprod.inl
abbrev W := MorphismProperty.single w
abbrev C := W.isLocal.FullSubcategory

lemma localPresentable : IsLocallyPresentable.{0} C := by
  have h₁ : IsPresentable.{0} T := inferInstance
  have h₂ : IsPresentable.{0} (T ⨿ B) := inferInstance
  obtain ⟨κ, _, hκ⟩ := h₁.exists_cardinal
  obtain ⟨μ, _, hμ⟩ := h₂.exists_cardinal
  have : Fact (κ ⊔ μ).IsRegular := ⟨iteInduction (fun _ ↦ Fact.out) (fun _ ↦ Fact.out)⟩
  refine ⟨⟨κ ⊔ μ, inferInstance, W.isLocallyPresentable_isLocal _ ?_⟩⟩
  rintro _ _ _ ⟨i⟩
  exact ⟨isCardinalPresentable_of_le T (show κ ≤ κ ⊔ μ from le_sup_left),
    isCardinalPresentable_of_le (T ⨿ B) (show μ ≤ κ ⊔ μ from le_sup_right)⟩

lemma localOfMap {Z : Towers} (r : Z ⟶ B) : W.isLocal Z := by
  rintro _ _ _ ⟨i⟩
  exact ⟨fun a _ _ => (noSection (w ≫ a ≫ r)).elim, fun b => (noSection (b ≫ r)).elim⟩

abbrev base : C := ⟨B, localOfMap (𝟙 B)⟩

def shift : B ⟶ B where
  app _ := ↾fun m => ⟨m.val + 1, Nat.le.step m.property⟩
  naturality _ _ _ := by rfl

def stepMap : base ⟶ base := ObjectProperty.homMk shift

lemma step_ne : stepMap ≠ 𝟙 base := by
  intro h
  have he : shift = 𝟙 B := congrArg (fun f : base ⟶ base => f.hom) h
  have bad := congrArg (fun f : B ⟶ B => (f.app (op 0) ⟨0, le_rfl⟩).val) he
  exact Nat.one_ne_zero bad

abbrev stages : ℕ ⥤ Towers where
  obj n := B ⨿ Y.obj n
  map f := coprod.map (𝟙 B) (Y.map f)
  map_id _ := by rw [Y.map_id, coprod.map_id_id]
  map_comp _ _ := by rw [coprod.map_map, Category.id_comp, Y.map_comp]

abbrev chain : ℕ ⥤ C :=
  W.isLocal.lift stages (fun n => localOfMap (coprod.desc (𝟙 B) (toB n)))

def inc (n : ℕ) : base ⟶ chain.obj n :=
  ObjectProperty.homMk (coprod.inl : B ⟶ B ⨿ Y.obj n)

def ret (n : ℕ) : chain.obj n ⟶ base :=
  ObjectProperty.homMk (coprod.desc (𝟙 B) (toB n))

lemma inc_ret (n : ℕ) : inc n ≫ ret n = 𝟙 base := by
  apply W.isLocal.ι.map_injective
  exact coprod.inl_desc (𝟙 B) (toB n)

lemma inc_map {i j : ℕ} (f : i ⟶ j) : inc i ≫ chain.map f = inc j := by
  apply W.isLocal.ι.map_injective
  change coprod.inl ≫ coprod.map (𝟙 B) (Y.map f) = coprod.inl
  simp

/-- At the vertex of any cocone, the second summands induce a map from T. -/
def sectionAt (c : Cocone chain) : T ⟶ c.pt.obj :=
  colimit.desc Y {
    pt := c.pt.obj
    ι := {
      app := fun n => (coprod.inr : Y.obj n ⟶ B ⨿ Y.obj n) ≫ (c.ι.app n).hom
      naturality := by
        intro i j f
        have hc := congrArg (fun a : chain.obj i ⟶ c.pt => a.hom) (c.w f)
        change coprod.map (𝟙 B) (Y.map f) ≫ (c.ι.app j).hom = (c.ι.app i).hom at hc
        dsimp
        rw [Category.comp_id, ← hc, coprod.inr_map_assoc]
    }
  }

lemma collapse (c : Cocone chain) (a b : base ⟶ c.pt) : a = b := by
  let s := sectionAt c
  have h : coprod.desc s a.hom = coprod.desc s b.hom := by
    apply (c.pt.property w (MorphismProperty.prop_single w)).injective
    change coprod.inl ≫ coprod.desc s a.hom = coprod.inl ≫ coprod.desc s b.hom
    exact (coprod.inl_desc s a.hom).trans (coprod.inl_desc s b.hom).symm
  apply W.isLocal.ι.map_injective
  exact (coprod.inr_desc s a.hom).symm.trans
    ((congrArg (fun f : T ⨿ B ⟶ c.pt.obj => coprod.inr ≫ f) h).trans
      (coprod.inr_desc s b.hom))

section
variable {A : Type 1} [Category.{0} A] [IsLocallyFinitelyPresentable.{0} A]

/-- Test equality on finitely presentable generators, then postcompose
at the stage witnessing equality with the corresponding map back to X. -/
lemma detect {G : ℕ ⥤ A} {c : Cocone G} (hc : IsColimit c)
    {X : A} (a b : X ⟶ G.obj 0) (h : a ≫ c.ι.app 0 = b ≫ c.ι.app 0)
    (r : ∀ n, G.obj n ⟶ X)
    (ha : ∀ n (u : 0 ⟶ n), a ≫ G.map u ≫ r n = a ≫ r 0)
    (hb : ∀ n (u : 0 ⟶ n), b ≫ G.map u ≫ r n = b ≫ r 0) :
    a ≫ r 0 = b ≫ r 0 := by
  have := fact_isRegular_aleph0.{0}
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator A ℵ₀
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
  refine p.isColimit.hom_ext fun j => ?_
  have : IsFinitelyPresentable.{0} (p.diag.obj j) :=
    hP.le_isCardinalPresentable _ (p.prop_diag_obj j)
  obtain ⟨n, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    hc (p.ι.app j ≫ a) (p.ι.app j ≫ b) (by rw [Category.assoc, h, Category.assoc])
  simpa only [Category.assoc, ha, hb] using congrArg (fun t => t ≫ r n) huv

lemma invisible (F : C ⥤ A) [F.IsLeftAdjoint] (a b : base ⟶ base) :
    F.map a = F.map b := by
  obtain ⟨κ, _, _⟩ := localPresentable.exists_cardinal
  let c := colimit.cocone chain
  have hc : IsColimit (F.mapCocone c) := isColimitOfPreserves F (colimit.isColimit chain)
  have eq : F.map (a ≫ inc 0) ≫ (F.mapCocone c).ι.app 0 =
      F.map (b ≫ inc 0) ≫ (F.mapCocone c).ι.app 0 := by
    change F.map _ ≫ F.map (c.ι.app 0) = F.map _ ≫ F.map (c.ι.app 0)
    rw [← F.map_comp, ← F.map_comp]
    exact F.congr_map (collapse c _ _)
  have aux (d : base ⟶ base) (n : ℕ) (u : 0 ⟶ n) :
      F.map (d ≫ inc 0) ≫ (chain ⋙ F).map u ≫ F.map (ret n) =
        F.map (d ≫ inc 0) ≫ F.map (ret 0) := by
    rw [CategoryTheory.Functor.comp_map, ← F.map_comp, ← F.map_comp, ← F.map_comp,
      Category.assoc, ← Category.assoc (inc 0), inc_map, inc_ret, Category.assoc, inc_ret]
  have hh := detect hc _ _ eq (fun n => F.map (ret n)) (aux a) (aux b)
  simpa only [← F.map_comp, Category.assoc, inc_ret, Category.comp_id] using hh

end
end
end TowerCounterexample

open TowerCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307561_c2.main) := by
  intro h
  obtain ⟨I, _, D, ⟨hD, _⟩, P, e, hP, _, full, _⟩ := h C localPresentable
  have hu := full base base (fun i => (P i).map stepMap)
    (fun _ _ f => (e f).hom.naturality stepMap)
  apply step_ne
  exact hu.unique (fun _ => rfl) (fun i => by
    have := hD i
    have := hP i
    exact invisible (P i) _ _)

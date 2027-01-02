import OMAStatements.S_mo_452231_c2

open CategoryTheory Limits Opposite OMA.S_mo_452231_c2

namespace FullSupport
noncomputable section
open scoped Classical

variable {E : Type} [Category.{0} E]

/-- Record a finite family of arrows into a common vertex. -/
structure FanData (E : Type) [Category.{0} E] where
  pt : E
  src : Finset E
  leg : ∀ {X : E}, X ∈ src → (X ⟶ pt)

def Links (a b : FanData E) : Prop :=
  ∃ h : a.pt ∈ b.src, ∀ {X : E} (ha : X ∈ a.src) (hb : X ∈ b.src),
    a.leg ha ≫ b.leg h = b.leg hb

variable [IsFiltered E]

/-- Include all old legs as constraints in a single finite cocone problem. -/
theorem joinFans (D : Finset E) (A : Finset (FanData E)) :
    ∃ b : FanData E, D ⊆ b.src ∧ ∀ a ∈ A, Links a b := by
  let O := D ∪ A.biUnion fun a => insert a.pt a.src
  have topMem (a : ↥A) : a.val.pt ∈ O :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a.val, a.property, Finset.mem_insert_self _ _⟩)
  have srcMem (a : ↥A) (x : ↥a.val.src) : x.val ∈ O :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a.val, a.property, Finset.mem_insert_of_mem x.property⟩)
  let H : Finset (Σ' (X Y : E) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    A.attach.biUnion fun a => a.val.src.attach.image fun x =>
      ⟨x.val, a.val.pt, srcMem a x, topMem a, a.val.leg x.property⟩
  obtain ⟨Z, t, ht⟩ := IsFiltered.sup_exists O H
  refine ⟨⟨Z, O, t⟩, fun _ hx => Finset.mem_union_left _ hx, ?_⟩
  intro a ha
  refine ⟨topMem ⟨a, ha⟩, ?_⟩
  intro X hx hy
  exact ht hy (topMem ⟨a, ha⟩) (f := a.leg hx)
    (Finset.mem_biUnion.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _,
      Finset.mem_image.mpr ⟨⟨X, hx⟩, Finset.mem_attach _ _, rfl⟩⟩)

variable {C : Type} (p : C → E)

theorem step (S : Finset C) (f : ∀ T : Finset C, T ⊂ S → FanData E) :
    ∃ b : FanData E, S.image p ⊆ b.src ∧ ∀ T (h : T ⊂ S), Links (f T h) b := by
  let L := S.powerset.filter fun T => T ⊂ S
  have smaller (i : ↥L) : i.val ⊂ S := by
    have hi := i.property
    unfold L at hi
    rw [Finset.mem_filter] at hi
    exact hi.2
  let A := L.attach.image fun i => f i.val (smaller i)
  obtain ⟨b, hb, w⟩ := joinFans (S.image p) A
  refine ⟨b, hb, fun T h => w _ ?_⟩
  have ht : T ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h⟩
  exact Finset.mem_image.mpr ⟨⟨T, ht⟩, Finset.mem_attach _ _, rfl⟩

def build (S : Finset C) : FanData E :=
  Finset.strongInductionOn (p := fun _ => FanData E) S fun s f => (step p s f).choose

theorem spec (S : Finset C) :
    S.image p ⊆ (build p S).src ∧ ∀ T, T ⊂ S → Links (build p T) (build p S) := by
  have eq : build p S = (step p S (fun T _ => build p T)).choose :=
    Finset.strongInductionOn_eq (p := fun _ => FanData E) S fun s f => (step p s f).choose
  rw [eq]
  exact (step p S (fun T _ => build p T)).choose_spec

def edge (S T : Finset C) (h : S ⊆ T) : (build p S).pt ⟶ (build p T).pt :=
  if e : S = T then eqToHom (congrArg (fun U => (build p U).pt) e)
  else (build p T).leg ((spec p T).2 S (Finset.ssubset_iff_subset_ne.mpr ⟨h,e⟩)).choose

theorem edge_id (S : Finset C) : edge p S S (le_refl S) = 𝟙 _ := by
  simp [edge]

theorem edge_comp (S T U : Finset C) (h : S ⊆ T) (k : T ⊆ U) :
    edge p S T h ≫ edge p T U k = edge p S U (h.trans k) := by
  by_cases e : S = T
  · subst T
    rw [edge_id, Category.id_comp]
  by_cases d : T = U
  · subst U
    rw [edge_id, Category.comp_id]
  have a := Finset.ssubset_iff_subset_ne.mpr ⟨h,e⟩
  have b := Finset.ssubset_iff_subset_ne.mpr ⟨k,d⟩
  have c : S ⊂ U := lt_trans a b
  simp only [edge, dif_neg e, dif_neg d, dif_neg (Finset.ssubset_iff_subset_ne.mp c).2]
  exact ((spec p U).2 T b).choose_spec ((spec p T).2 S a).choose ((spec p U).2 S c).choose

end
end FullSupport

open FullSupport

theorem OMA.solution : type_of% @OMA.S_mo_452231_c2.main := by
  classical
  intro C inst
  constructor
  · rintro ⟨P, hp, hs⟩
    let _ := hp.isFiltered
    let p : C → CostructuredArrow yoneda P := fun X =>
      CostructuredArrow.mk (yonedaEquiv.symm (hs X).some)
    let F := CostructuredArrow.proj yoneda P
    refine ⟨fun S => F.obj (build p S).pt, fun S T h => F.map (edge p S T h), ?_, ?_, ?_⟩
    · intro S X hx
      exact ⟨F.map ((build p S).leg ((spec p S).1 (Finset.mem_image_of_mem p hx)))⟩
    · intro S
      exact (congrArg (fun f => F.map f) (edge_id p S)).trans (F.map_id _)
    · intro S T U h k
      rw [← F.map_comp, edge_comp]
  · rintro ⟨B, t, cover, hid, comp⟩
    let F : Finset C ⥤ C :=
      { obj := B
        map := fun {S T} f => t S T (leOfHom f)
        map_id := hid
        map_comp := fun {S T U} f g => (comp S T U (leOfHom f) (leOfHom g)).symm }
    refine ⟨colimit (F ⋙ yoneda), IsIndObject.mk
      (IndObjectPresentation.ofCocone (F := F) (colimit.cocone (F ⋙ yoneda))
        (colimit.isColimit _)), ?_⟩
    intro X
    exact ⟨(colimit.ι (F ⋙ yoneda) {X}).app (op X)
      (cover {X} X (Finset.mem_singleton_self X)).some⟩

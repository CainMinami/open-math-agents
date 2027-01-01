import OMAStatements.S_mo_352333_c2

open CategoryTheory AlgebraicGeometry Opposite OMA.S_mo_352333_c2

namespace SchemePoints

variable {D : Type 1} [Category.{0} D] {J : D ⥤ Scheme.{0}}
  {S R X : Scheme.{0}} {f : S ⟶ R} {p : X ⟶ S}
  {P : (CostructuredArrow J R)ᵒᵖ ⥤ Type}

noncomputable def extend
    (α : points J p ⟶ (CostructuredArrow.map (S := J) f).op ⋙ P) :
    points J (p ≫ f) ⟶ P where
  app T := ↾fun z => by
    rcases T with ⟨⟨A, ⟨⟨⟩⟩, a⟩⟩
    rcases z with ⟨x, hx⟩
    change J.obj A ⟶ X at x
    change x ≫ p ≫ f = a at hx
    rw [← Category.assoc] at hx
    subst a
    exact α.app (op (CostructuredArrow.mk (x ≫ p))) ⟨x, rfl⟩
  naturality T U g := by
    apply ConcreteCategory.hom_ext
    intro z
    rcases T with ⟨⟨A, ⟨⟨⟩⟩, a⟩⟩
    rcases U with ⟨⟨B, ⟨⟨⟩⟩, b⟩⟩
    rcases z with ⟨x, hx⟩
    change J.obj A ⟶ X at x
    change x ≫ p ≫ f = a at hx
    rw [← Category.assoc] at hx
    subst a
    obtain ⟨k, hk, hg⟩ := CostructuredArrow.homMk_surjective g.unop
    change B ⟶ A at k
    change J.map k ≫ (x ≫ p) ≫ f = b at hk
    rw [← Category.assoc, ← Category.assoc] at hk
    subst b
    let l : CostructuredArrow.mk ((J.map k ≫ x) ≫ p) ⟶ CostructuredArrow.mk (x ≫ p) :=
      CostructuredArrow.homMk k (Category.assoc _ _ _).symm
    have h : g = (CostructuredArrow.map f).op.map l.op := by
      apply Quiver.Hom.unop_inj
      rw [hg]
      rfl
    rw [h]
    exact α.naturality_apply l.op ⟨x, rfl⟩

end SchemePoints

theorem OMA.solution : type_of% @OMA.S_mo_352333_c2.main := by
  intro D inst J S R X f p P
  constructor
  · intro β γ h
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro z
    rcases T with ⟨⟨A, ⟨⟨⟩⟩, a⟩⟩
    rcases z with ⟨x, hx⟩
    change J.obj A ⟶ X at x
    change x ≫ p ≫ f = a at hx
    rw [← Category.assoc] at hx
    subst a
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app h (op (CostructuredArrow.mk (x ≫ p)))) ⟨x, rfl⟩
  · intro α
    refine ⟨SchemePoints.extend α, ?_⟩
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro z
    rcases T with ⟨⟨A, ⟨⟨⟩⟩, a⟩⟩
    rcases z with ⟨x, hx⟩
    change J.obj A ⟶ X at x
    change x ≫ p = a at hx
    subst a
    rfl

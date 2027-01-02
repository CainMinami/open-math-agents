-- corrects: mo-498032
import Mathlib

/-!
# Restricted Yoneda Lemma?

Source: https://mathoverflow.net/questions/498032
Credit: @pankajarm

What the source asks. C is a category (not necessarily cocomplete), ι : B → C a subcategory (not
necessarily full or dense), よ_C the Yoneda embedding of C and ι^* the restriction of presheaves
from C to B. For an object c of C and a presheaf F on B the source asks how to compute the set
Pre_B((ι^* よ_C)(c), F) of natural transformations from the presheaf b ↦ C(ι b, c) to F.

What the theorem says. For every functor ι : B ⥤ C (B small, C locally small) and every presheaf
F on B:
1. The presheaf `homPresheaf ι F` on C, c ↦ Pre_B((ι^* よ_C)(c), F), together with the map
   `counit ι F` (evaluate a transformation at the identity of ι b), is a right Kan extension of F
   along ι.op : Bᵒᵖ ⥤ Cᵒᵖ. So the set asked for is the value at c of the right Kan extension of F.
2. For any right Kan extension (G, α) of F along ι.op and any c, the map that sends x in G(c) to
   the transformation with components f ↦ α_b(G(f)(x)), for f : ι b ⟶ c, is a bijection from G(c)
   onto Pre_B((ι^* よ_C)(c), F).
3. The pointwise limit formula: sending η to the family (η_b(f)) indexed by the pairs
   (b, f : ι b ⟶ c) is a bijection from Pre_B((ι^* よ_C)(c), F) onto the set of compatible
   families, that is families (s_(b,f)) with s_(b,f) in F(b) and F(g)(s_(b,f)) = s_(b', f ∘ ι g)
   for every g : b' ⟶ b in B. This set is the limit of F over the opposite of the comma
   category (ι ↓ c).
4. If ι is full and faithful and c = ι b, evaluation at the identity is a bijection from
   Pre_B((ι^* よ_C)(ι b), F) onto F(b). So for a full subcategory and an object of B the ordinary
   Yoneda formula survives.

What the former edition got wrong. It stated the ordinary Yoneda lemma for one category C:
(yoneda X ⟶ F) ≃ F(X). The subcategory B, the functor ι, the restriction ι^* and a presheaf on B
did not occur in it, so it did not speak about the set the source asks for. This was reported in
upstream issue #195825.

Conventions. A presheaf on B is a functor Bᵒᵖ ⥤ Type w. B has its objects and its morphisms in
the universe w; C has its morphisms in w and its objects in any universe u. ι is an arbitrary
functor; it need not be injective on objects, faithful or full, so every subcategory inclusion
is covered. (ι^* よ_C)(c) is written `ι.op ⋙ yoneda.obj c`. "Right Kan extension" is Mathlib's
`Functor.IsRightKanExtension`. In part 3 the pairs (b, f) are the objects of
`CostructuredArrow ι c`, and the compatible families are the `Functor.sections` of
`(CostructuredArrow.proj ι c).op ⋙ F`.

Scope. The theorem identifies the set; it does not give a closed formula simpler than the limit
in part 3, and it does not prove that none exists. For a subcategory that is not full, or for c
outside B, nothing beyond parts 1 to 3 is claimed. The version for simplicial presheaves, which
the source mentions as a later aim, is not treated.

Credits. That the set computes the right Kan extension of F is a comment of Zhen Lin on the
source question, and the remark that the pointwise formula gives it as a specific limit is a
comment of Maxime Ramzi there. The formula for a right Kan extension of a set-valued functor as
a set of natural transformations is classical (Mac Lane, Categories for the Working
Mathematician, Chapter X). The defect of the former edition was reported by CydeWeys in upstream
issue #195825. Only the Lean statement and its proof are claimed here.
-/

namespace OMA.S_mo_498032_c2

open CategoryTheory Opposite

universe w u

/-- The presheaf on `C` that sends `c` to the set `Pre_B((ι^* よ_C)(c), F)` of natural
transformations from `b ↦ C(ι b, c)` to `F`. A morphism `c ⟶ c'` of `C` acts by composition. -/
def homPresheaf {C : Type u} [Category.{w} C] {B : Type w} [Category.{w} B]
    (ι : B ⥤ C) (F : Bᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type w :=
  yoneda.op ⋙ ((Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ (Type w)).obj ι.op).op ⋙ yoneda.obj F

/-- Evaluation at the identity: a natural transformation `η` from `C(ι -, ι b)` to `F` gives the
element `η_b(1_{ι b})` of `F(b)`. This is natural in `b`. -/
def counit {C : Type u} [Category.{w} C] {B : Type w} [Category.{w} B]
    (ι : B ⥤ C) (F : Bᵒᵖ ⥤ Type w) : ι.op ⋙ homPresheaf ι F ⟶ F where
  app b := TypeCat.ofHom fun η : ι.op ⋙ yoneda.obj (ι.obj b.unop) ⟶ F =>
    η.app b (𝟙 (ι.obj b.unop))
  naturality b b' g := by
    ext η
    have h := NatTrans.naturality_apply η g (𝟙 (ι.obj b.unop))
    have e : 𝟙 (ι.obj b'.unop) ≫ ι.map g.unop = ι.map g.unop ≫ 𝟙 (ι.obj b.unop) := by simp
    change η.app b' (𝟙 (ι.obj b'.unop) ≫ ι.map g.unop) = F.map g (η.app b (𝟙 (ι.obj b.unop)))
    rw [e]
    exact h

theorem main :
    ∀ (C : Type u) [Category.{w} C] (B : Type w) [Category.{w} B] (ι : B ⥤ C)
      (F : Bᵒᵖ ⥤ Type w),
      (homPresheaf ι F).IsRightKanExtension (counit ι F) ∧
      (∀ (G : Cᵒᵖ ⥤ Type w) (α : ι.op ⋙ G ⟶ F) [G.IsRightKanExtension α] (c : C),
        Function.Bijective (fun x : G.obj (op c) =>
          (Functor.whiskerLeft ι.op (yonedaEquiv.symm x) ≫ α : ι.op ⋙ yoneda.obj c ⟶ F))) ∧
      (∀ c : C, Set.BijOn
        (fun (η : ι.op ⋙ yoneda.obj c ⟶ F) (j : (CostructuredArrow ι c)ᵒᵖ) =>
          η.app (op j.unop.left) j.unop.hom)
        Set.univ ((CostructuredArrow.proj ι c).op ⋙ F).sections) ∧
      (∀ [ι.Full] [ι.Faithful] (b : B), Function.Bijective
        (fun η : ι.op ⋙ yoneda.obj (ι.obj b) ⟶ F => η.app (op b) (𝟙 (ι.obj b)))) := by
  sorry

end OMA.S_mo_498032_c2

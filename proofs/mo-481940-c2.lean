import OMAStatements.S_mo_481940_c2
import Mathlib

open CategoryTheory Quiver

namespace W2C481940

/-- a composable string `top → ⋯ → base` -/
structure Str (C : Type) [SmallCategory C] where
  top : C
  base : C
  path : Quiver.Path top base

variable {C : Type} [SmallCategory C]

theorem path_eq {b c : C} {q q' : Path b c} (h : (⟨b, c, q⟩ : Str C) = ⟨b, c, q'⟩) : q = q' := by
  simpa using h

def le (B A : Str C) : Prop := ∃ q : Path B.top A.top, (⟨B.top, A.base, q.comp A.path⟩ : Str C) = B

theorem le_refl' (A : Str C) : le A A := ⟨Path.nil, by simp⟩

theorem le_trans' (X Y Z : Str C) : le X Y → le Y Z → le X Z := by
  rintro ⟨q1, h1⟩ ⟨q2, h2⟩
  rcases X with ⟨x1, x2, px⟩
  rcases Y with ⟨y1, y2, py⟩
  rcases Z with ⟨z1, z2, pz⟩
  simp only [Str.mk.injEq, true_and] at h1 h2
  obtain ⟨rfl, h2⟩ := h2
  obtain ⟨rfl, h1⟩ := h1
  rw [heq_iff_eq] at h1 h2
  refine ⟨q1.comp q2, ?_⟩
  simp only [Str.mk.injEq, true_and, heq_iff_eq]
  rw [← h1, ← h2, Path.comp_assoc]

theorem le_antisymm' (B A : Str C) : le B A → le A B → B = A := by
  rintro ⟨q1, h1⟩ ⟨q2, h2⟩
  have l1 := congrArg (fun S : Str C => S.path.length) h1
  have l2 := congrArg (fun S : Str C => S.path.length) h2
  simp only [Path.length_comp] at l1 l2
  rcases A with ⟨a1, a2, pa⟩
  rcases B with ⟨b1, b2, pb⟩
  simp only at q1 q2 h1 h2 l1 l2
  cases q1 with
  | nil => rw [← h1, Path.nil_comp]
  | cons q e => simp only [Path.length_cons] at l1; omega

instance : PartialOrder (Str C) where
  le := le
  le_refl := le_refl'
  le_trans := le_trans'
  le_antisymm := le_antisymm'

theorem comp_spec {X Y Z : Str C} (q1 : Path X.top Y.top) (q2 : Path Y.top Z.top)
    (h1 : (⟨X.top, Y.base, q1.comp Y.path⟩ : Str C) = X)
    (h2 : (⟨Y.top, Z.base, q2.comp Z.path⟩ : Str C) = Y) :
    (⟨X.top, Z.base, (q1.comp q2).comp Z.path⟩ : Str C) = X := by
  rcases X with ⟨x1, x2, px⟩
  rcases Y with ⟨y1, y2, py⟩
  rcases Z with ⟨z1, z2, pz⟩
  simp only [Str.mk.injEq, true_and] at h1 h2 ⊢
  obtain ⟨rfl, h2⟩ := h2
  obtain ⟨rfl, h1⟩ := h1
  rw [heq_iff_eq] at h1 h2 ⊢
  refine ⟨rfl, ?_⟩
  rw [← h1, ← h2, Path.comp_assoc]

/-- the extension path witnessing `B ≤ A` -/
noncomputable def ext {B A : Str C} (h : B ≤ A) : Path B.top A.top :=
  Classical.choose (show le B A from h)

theorem ext_spec {B A : Str C} (h : B ≤ A) :
    (⟨B.top, A.base, (ext h).comp A.path⟩ : Str C) = B :=
  Classical.choose_spec (show le B A from h)

theorem choose_eq (B A : Str C) (h : B ≤ A) (q : Path B.top A.top)
    (hq : (⟨B.top, A.base, q.comp A.path⟩ : Str C) = B) : ext h = q := by
  have hs : (⟨B.top, A.base, (ext h).comp A.path⟩ : Str C) = B :=
    Classical.choose_spec (show le B A from h)
  exact Path.comp_inj_left.mp (path_eq (hs.trans hq.symm))

noncomputable def proj : Str C ⥤ C where
  obj B := B.top
  map {B A} f := composePath (ext (leOfHom f))
  map_id A := by
    rw [choose_eq A A _ Path.nil (by simp)]
    rfl
  map_comp {X Y Z} f g := by
    have h1 := ext_spec (leOfHom f)
    have h2 := ext_spec (leOfHom g)
    rw [← composePath_comp]
    apply congrArg
    exact choose_eq _ _ _ _ (comp_spec _ _ h1 h2)

theorem lift (A : Str C) (c : C) (f : c ⟶ A.top) :
    ∃ (B : Str C) (g : B ⟶ A), Arrow.mk (proj.map g) = Arrow.mk f := by
  let B : Str C := ⟨c, A.base, f.toPath.comp A.path⟩
  have hle : B ≤ A := ⟨f.toPath, rfl⟩
  refine ⟨B, homOfLE hle, ?_⟩
  change Arrow.mk (composePath (ext (leOfHom (homOfLE hle)))) = _
  rw [choose_eq B A _ f.toPath rfl, composePath_toPath]

end W2C481940

open W2C481940 in
theorem OMA.solution : type_of% @OMA.S_mo_481940_c2.main := by
  intro C _
  refine ⟨Str C, inferInstance, proj, fun c => ⟨⟨c, c, Path.nil⟩, rfl⟩, fun f => ?_, lift⟩
  obtain ⟨B, g, hg⟩ := lift ⟨f.right, f.right, Path.nil⟩ f.left f.hom
  exact ⟨B, _, g, hg.trans (Arrow.mk_eq f)⟩

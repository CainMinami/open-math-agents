import OMAStatements.S_mo_489326_c2
import Mathlib

/-!
Components are forced pointwise; naturality holds because both sides of each square lie in a set with one element.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_489326_c2.main := by
  intro C D _ _ F G
  have sub : (∀ c : C, Subsingleton (F.obj c ⟶ G.obj c)) → Subsingleton (F ⟶ G) := by
    intro h
    refine ⟨fun α β => ?_⟩
    ext c
    exact (h c).elim _ _
  refine ⟨sub, fun hne hsq => ?_⟩
  have hs : ∀ c : C, Subsingleton (F.obj c ⟶ G.obj c) := fun c => hsq c c (𝟙 c)
  choose η _ using fun c => (hne c).elim fun f => (⟨f, trivial⟩ : ∃ _ : F.obj c ⟶ G.obj c, True)
  let α : F ⟶ G :=
    { app := η
      naturality := by
        intro c c' f
        exact (hsq c c' f).elim _ _ }
  haveI := sub hs
  exact ⟨⟨⟨α⟩, fun β => Subsingleton.elim _ _⟩⟩

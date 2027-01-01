import OMAStatements.S_mo_351384_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_351384_c2

namespace DirectImageTest
variable {E F : Type 1} [Category.{0} E] [Category.{0} F]
  {G : E ⥤ F} {L : F ⥤ E} (adj : L ⊣ G)

private lemma operation_ext {Y : E} {X : F} {a b : Operation G Y X}
    (h : a.app = b.app) : a = b := by
  cases a
  cases b
  congr

noncomputable def evaluate (Y : E) (X : F) :
    Operation G Y X ≃ (Y ⟶ L.obj X) where
  toFun a := a.app _ (adj.unit.app X)
  invFun h := {
    app A u := h ≫ (adj.homEquiv X A).symm u
    natural u v := by rw [adj.homEquiv_naturality_right_symm, Category.assoc] }
  left_inv a := by
    apply operation_ext
    funext A u
    change a.app _ (adj.unit.app X) ≫ (adj.homEquiv X A).symm u = a.app A u
    rw [← a.natural, ← adj.homEquiv_unit, Equiv.apply_symm_apply]
  right_inv h := by
    change h ≫ (adj.homEquiv X _).symm (adj.unit.app X) = h
    have e : (adj.homEquiv X _).symm (adj.unit.app X) = 𝟙 (L.obj X) := by
      rw [Equiv.symm_apply_eq, adj.homEquiv_unit, G.map_id]
      simp
    rw [e, Category.comp_id]

lemma evaluate_push {Y : E} {X X' : F} (a : Operation G Y X) (f : X ⟶ X') :
    evaluate adj Y X' (a.push f) = evaluate adj Y X a ≫ L.map f := by
  change a.app _ (f ≫ adj.unit.app X') = a.app _ (adj.unit.app X) ≫ L.map f
  rw [← adj.unit_naturality, a.natural]

include adj in
lemma glues_of_exact [PreservesFiniteLimits L] : Glues G := by
  intro Y J _ _ D c hc a ha
  let s : Cone (D ⋙ L) := {
    pt := Y
    π := {
      app j := evaluate adj Y _ (a j)
      naturality := by
        intro i j f
        change 𝟙 Y ≫ evaluate adj Y _ (a j) =
          evaluate adj Y _ (a i) ≫ L.map (D.map f)
        rw [Category.id_comp, ← evaluate_push, ha] } }
  obtain ⟨l, hl, hu⟩ := (isLimitOfPreserves L hc).existsUnique s
  refine ⟨(evaluate adj Y c.pt).symm l, ?_, ?_⟩
  · intro j
    apply (evaluate adj Y _).injective
    rw [evaluate_push, Equiv.apply_symm_apply]
    exact hl j
  · intro b hb
    apply (evaluate adj Y _).injective
    rw [Equiv.apply_symm_apply]
    apply hu
    intro j
    change evaluate adj Y _ b ≫ L.map (c.π.app j) = evaluate adj Y _ (a j)
    rw [← evaluate_push, hb]

include adj in
lemma exact_of_glues (hg : Glues G) : PreservesFiniteLimits L := by
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨IsLimit.ofExistsUnique ?_⟩⟩⟩⟩
  intro s
  let a : ∀ j, Operation G s.pt (D.obj j) :=
    fun j => (evaluate adj s.pt (D.obj j)).symm (s.π.app j)
  have ea (j : J) : evaluate adj s.pt _ (a j) = s.π.app j :=
    Equiv.apply_symm_apply _ _
  have ha : ∀ {i j : J} (f : i ⟶ j), (a i).push (D.map f) = a j := by
    intro i j f
    apply (evaluate adj s.pt _).injective
    rw [evaluate_push, ea, ea]
    exact s.w f
  obtain ⟨b, hb, hu⟩ := hg s.pt J D c hc a ha
  refine ⟨evaluate adj s.pt _ b, ?_, ?_⟩
  · intro j
    change evaluate adj s.pt _ b ≫ L.map (c.π.app j) = s.π.app j
    rw [← evaluate_push, hb, ea]
  · intro l hl
    apply (evaluate adj s.pt c.pt).symm.injective
    rw [Equiv.symm_apply_apply]
    apply hu
    intro j
    apply (evaluate adj s.pt _).injective
    rw [evaluate_push, Equiv.apply_symm_apply, ea]
    exact hl j

end DirectImageTest

theorem OMA.solution : type_of% @OMA.S_mo_351384_c2.main := by
  intro E F _ _ _ G
  constructor
  · rintro ⟨L, ⟨adj⟩, hL⟩
    let _ : G.IsRightAdjoint := ⟨L, ⟨adj⟩⟩
    exact ⟨adj.rightAdjoint_preservesLimits, solutionSetCondition_of_isRightAdjoint G,
      DirectImageTest.glues_of_exact adj⟩
  · rintro ⟨hp, hs, hg⟩
    obtain ⟨L, ⟨adj⟩⟩ :=
      (isRightAdjoint_of_preservesLimits_of_solutionSetCondition G hs).exists_leftAdjoint
    exact ⟨L, ⟨adj⟩, DirectImageTest.exact_of_glues adj hg⟩

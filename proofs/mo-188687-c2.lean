import OMAStatements.S_mo_188687_c2

open CategoryTheory

private theorem postTest {B : Type 1} [Category.{0} B] {X Y : B} (u : X ⟶ Y)
    (p : ∀ b : B, Function.Bijective (fun v : b ⟶ X => v ≫ u)) : IsIso u := by
  obtain ⟨v, hv⟩ := (p Y).2 (𝟙 Y)
  change v ≫ u = 𝟙 Y at hv
  refine ⟨⟨v, ?_, hv⟩⟩
  apply (p X).1
  simp [hv]

theorem OMA.solution : type_of% @OMA.S_mo_188687_c2.main := by
  intro A B C D _ _ _ _ L G M F K R H S g f k h θ T detect
  let l (b : B) : M.obj (H.obj b) ⟶ K.obj (L.obj b) := M.map (H.map (g.unit.app b)) ≫
    M.map (θ.hom.app (L.obj b)) ≫ f.counit.app (K.obj (L.obj b))
  let r (Z : C) : G.obj (R.obj Z) ⟶ S.obj (F.obj Z) := h.unit.app (G.obj (R.obj Z)) ≫
    S.map (θ.hom.app (R.obj Z)) ≫ S.map (F.map (k.counit.app Z))
  have transfer (b : B) (Z : C) :
      Function.Bijective (fun v : K.obj (L.obj b) ⟶ Z => l b ≫ v) ↔
      Function.Bijective (fun w : b ⟶ G.obj (R.obj Z) => w ≫ r Z) := by
    let e := (k.homEquiv (L.obj b) Z).trans (g.homEquiv b (R.obj Z))
    let d := (f.homEquiv (H.obj b) Z).trans (h.homEquiv b (F.obj Z))
    have sq : (fun v => d (l b ≫ v)) = (fun v => e v ≫ r Z) := by
      funext v
      let a := k.homEquiv (L.obj b) Z v
      have av : K.map a ≫ k.counit.app Z = v := by
        erw [← k.homEquiv_symm_apply]
        exact (k.homEquiv _ _).symm_apply_apply v
      have nat : H.map (G.map a) ≫ θ.hom.app (R.obj Z) =
          θ.hom.app (L.obj b) ≫ F.map (K.map a) := θ.hom.naturality a
      have lv : l b = (f.homEquiv _ _).symm
          (H.map (g.unit.app b) ≫ θ.hom.app (L.obj b)) := by
        simp only [l, Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc]
      change h.homEquiv _ _ (f.homEquiv _ _ (l b ≫ v)) = g.homEquiv _ _ a ≫ r Z
      erw [lv, f.homEquiv_naturality_right, Equiv.apply_symm_apply]
      have rr : r Z = h.homEquiv _ _ (θ.hom.app (R.obj Z) ≫ F.map (k.counit.app Z)) := by
        simp only [r, Adjunction.homEquiv_apply, Functor.map_comp]
      erw [rr, ← h.homEquiv_naturality_left, g.homEquiv_apply, H.map_comp,
        Category.assoc, Category.assoc, ← Category.assoc (H.map (G.map a)), nat, Category.assoc,
        ← F.map_comp, av]
      rfl
    exact (d.bijective.of_comp_iff' (fun v => l b ≫ v)).symm.trans (by
      change Function.Bijective (fun v => d (l b ≫ v)) ↔ _
      rw [sq]
      exact e.bijective.of_comp_iff (fun w => w ≫ r Z))
  constructor
  · intro p Z _
    apply postTest (r Z)
    intro b
    apply (transfer b Z).mp
    let : IsIso (l b) := p b
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun w => inv (l b) ≫ w, by intro w; simp, by intro w; simp⟩
  · intro p b
    apply detect _ _ (l b)
    intro Z hz
    apply (transfer b Z).mpr
    let : IsIso (r Z) := p Z hz
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun w => w ≫ inv (r Z), by intro w; simp, by intro w; simp⟩

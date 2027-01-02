import OMAStatements.S_mo_499393_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_499393_c2
open scoped CategoryTheory.MonObj

private theorem descend {S : Scheme.{0}} {G Q K X : Over S} [GrpObj G] [GrpObj Q]
    (f : G ⟶ Q) [IsMonHom f] (q : K ⟶ Q) (p : X ⟶ K)
    [Flat p.left] [Surjective p.left] [QuasiCompact p.left]
    (a : X ⟶ G) (ha : a ≫ f = p ≫ q) (hv : KernelH1Vanishes f K) :
    ∃ z : K.left ⟶ G.left, z ≫ f.left = q.left := by
  obtain ⟨b, hb, hc⟩ := hv X p inferInstance inferInstance inferInstance
    (fun _ u v _ => (u ≫ a)⁻¹ * (v ≫ a))
    (by
      intro T u v h
      rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc, ha,
        ← Category.assoc u, ← Category.assoc v, h, inv_mul_cancel])
    (by
      intro T u v h U r
      rw [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc, Category.assoc])
    (by
      intro T u v w h j
      rw [mul_assoc, mul_inv_cancel_left])
  let d := a * b
  have hd : d ≫ f = p ≫ q := by rw [show d = a * b from rfl, MonObj.mul_comp, hb, mul_one, ha]
  have he : ∀ {Z : Scheme} (u v : Z ⟶ X.left), u ≫ p.left = v ≫ p.left →
      u ≫ d.left = v ≫ d.left := by
    intro Z u v h
    let T : Over S := Over.mk (u ≫ X.hom)
    let i : T ⟶ X := Over.homMk u rfl
    let j : T ⟶ X := Over.homMk v (by
      change v ≫ X.hom = u ≫ X.hom
      rw [← Over.w p, ← Category.assoc, ← Category.assoc, h])
    have e : i ≫ p = j ≫ p := Over.OverMorphism.ext h
    have eq : i ≫ d = j ≫ d := by
      dsimp only [d]
      rw [MonObj.comp_mul, MonObj.comp_mul]
      have hh := hc T i j e
      rw [inv_mul_eq_iff_eq_mul.mp hh]
      group
    exact congrArg (fun m : T ⟶ G => m.left) eq
  refine ⟨EffectiveEpi.desc p.left d.left he, (cancel_epi p.left).mp ?_⟩
  rw [← Category.assoc, EffectiveEpi.fac]
  exact congrArg (fun m : X ⟶ Q => m.left) hd

theorem OMA.solution : type_of% @OMA.S_mo_499393_c2.main := by
  intro k _ G Q _ _ _ _ _ _ _ _ _ f _ _ _ _ _ hv
  let etaQ := Q.left.fromSpecStalk (genericPoint Q.left)
  let K := Over.mk (etaQ ≫ Q.hom)
  let q : K ⟶ Q := Over.homMk etaQ rfl
  let X := Over.mk (pullback.snd f.left etaQ ≫ K.hom)
  let p : X ⟶ K := Over.homMk (pullback.snd f.left etaQ) rfl
  let a : X ⟶ G := Over.homMk (pullback.fst f.left etaQ) (by
    change pullback.fst f.left etaQ ≫ G.hom = pullback.snd f.left etaQ ≫ etaQ ≫ Q.hom
    rw [← Over.w f, ← Category.assoc, pullback.condition, Category.assoc])
  have ha : a ≫ f = p ≫ q := Over.OverMorphism.ext pullback.condition
  haveI : Flat p.left := inferInstanceAs (Flat (pullback.snd f.left etaQ))
  haveI : Surjective p.left := inferInstanceAs (Surjective (pullback.snd f.left etaQ))
  haveI : QuasiCompact p.left := inferInstanceAs (QuasiCompact (pullback.snd f.left etaQ))
  obtain ⟨z, hz⟩ := descend f q p a ha hv
  obtain ⟨s, hs⟩ := ((Scheme.RationalMap.equivFunctionField (𝟙 Q.left) f.left)
    ⟨z, hz.trans (Category.comp_id etaQ).symm⟩)
  exact ⟨s, hs⟩

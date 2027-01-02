import OMAStatements.S_mo_402371_c2

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_402371_c2
noncomputable section
namespace OMA.S_mo_402371_c2

variable {C : Type} [SmallCategory C] [Preadditive C] [HasBinaryBiproducts C]
variable {D : Duality C}

omit [HasBinaryBiproducts C] in
private theorem pull {X Y : C} (D : Duality C) (a : X ⟶ D.obj X) (f : Y ⟶ X) :
    transpose D (f ≫ a ≫ D.star f) = f ≫ transpose D a ≫ D.star f := by
  simp only [transpose, D.comp, Category.assoc]
  rw [← Category.assoc f, D.natural, Category.assoc]

private def block (A B : Form D 1) : (A.X ⊞ B.X) ⟶ D.obj (A.X ⊞ B.X) :=
  (biprod.fst ≫ A.q ≫ D.star biprod.fst) + (biprod.snd ≫ B.q ≫ D.star biprod.snd)

private theorem blockPolar (A B : Form D 1) :
    polar D 1 (block A B) =
      (biprod.fst ≫ polar D 1 A.q ≫ D.star biprod.fst) +
      (biprod.snd ≫ polar D 1 B.q ≫ D.star biprod.snd) := by
  have ha {X : C} (a b : X ⟶ D.obj X) :
      transpose D (a + b) = transpose D a + transpose D b := by
    simp [transpose, Preadditive.comp_add]
  simp only [block, polar, one_smul, ha, pull, Preadditive.add_comp, Preadditive.comp_add]
  abel

omit [HasBinaryBiproducts C] in
private theorem starPair (D : Duality C) {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : D.obj X ⟶ W) : D.star g ≫ D.star f ≫ a = D.star (f ≫ g) ≫ a := by
  rw [D.comp, Category.assoc]

private def plus (A B : Form D 1) : Form D 1 where
  X := A.X ⊞ B.X
  q := block A B
  regular := by
    let := A.regular
    let := B.regular
    rw [blockPolar]
    refine ⟨⟨(D.star biprod.inl ≫ inv (polar D 1 A.q) ≫ biprod.inl) +
      (D.star biprod.inr ≫ inv (polar D 1 B.q) ≫ biprod.inr), ?_, ?_⟩⟩
    · simp [Preadditive.add_comp, Preadditive.comp_add, starPair, D.ident, biprod.total]
    · simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
      simp
      rw [← D.comp, ← D.comp, ← map_add, biprod.total, D.ident]

private def opposite (A : Form D 1) : Form D 1 where
  X := A.X
  q := -A.q
  regular := by
    have h : polar D 1 (-A.q) = -polar D 1 A.q := by simp [polar, transpose, add_comm]
    rw [h]
    let := A.regular
    exact ⟨⟨-inv (polar D 1 A.q), by simp, by simp⟩⟩

private theorem diagonal (A : Form D 1) : Nonempty (Lag (plus A (opposite A))) := by
  let d : A.X ⟶ A.X ⊞ A.X := biprod.lift (𝟙 _) (𝟙 _)
  let a := polar D 1 A.q
  let h : IsIso a := A.regular
  let q : (A.X ⊞ A.X) ⟶ D.obj (A.X ⊞ A.X) :=
    (biprod.fst ≫ A.q ≫ D.star biprod.fst) + (biprod.snd ≫ (-A.q) ≫ D.star biprod.snd)
  have hn : polar D 1 (-A.q) = -a := by simp [a, polar, transpose, add_comm]
  have hp : polar D 1 q ≫ D.star d =
      (biprod.fst ≫ a) - (biprod.snd ≫ a) := by
    have hb : polar D 1 q = (biprod.fst ≫ a ≫ D.star biprod.fst) +
        (biprod.snd ≫ polar D 1 (-A.q) ≫ D.star biprod.snd) := blockPolar A (opposite A)
    rw [hb, hn]
    simp [d, Preadditive.add_comp, ← D.comp, D.ident, sub_eq_add_neg]
  refine ⟨⟨A.X, d, ?_, ?_⟩⟩
  · change QZero D 1 (d ≫ q ≫ D.star d)
    refine ⟨0, ?_⟩
    simp [q, d, Preadditive.add_comp, Preadditive.comp_add, ← D.comp, D.ident, transpose]
  · change ∃ (r : (A.X ⊞ A.X) ⟶ A.X) (s : D.obj A.X ⟶ (A.X ⊞ A.X)),
      d ≫ r = 𝟙 _ ∧ d ≫ polar D 1 q ≫ D.star d = 0 ∧
      s ≫ polar D 1 q ≫ D.star d = 𝟙 _ ∧
      r ≫ d + (polar D 1 q ≫ D.star d) ≫ s = 𝟙 _
    rw [hp]
    refine ⟨biprod.snd, inv a ≫ biprod.inl, ?_, ?_, ?_, ?_⟩
    · simp [d]
    · simp [d, Preadditive.comp_sub]
    · simp [Preadditive.comp_sub]
    · apply biprod.hom_ext <;> simp [d, Preadditive.add_comp, Preadditive.sub_comp]

private def project (D : Duality C) : FreeAbelianGroup (Form D 1) →+ Even D 1 :=
  QuotientAddGroup.mk' _

private theorem vanishes {x : FreeAbelianGroup (Form D 1)} (hx : EvenRel D 1 x) :
    project D x = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure hx)

private theorem addClass (A B T : Form D 1) (f : (A.X ⊞ B.X) ≅ T.X)
    (hf : orthogonal A B T f) : classOf A + classOf B = classOf T := by
  have h := vanishes (EvenRel.sum A B T f hf)
  rw [map_sub, map_add, sub_eq_zero] at h
  exact h

private theorem plusClass (A B : Form D 1) :
    classOf A + classOf B = classOf (plus A B) := by
  apply addClass A B _ (Iso.refl _)
  change QZero D 1 (block A B - 𝟙 _ ≫ block A B ≫ D.star (𝟙 _))
  exact ⟨0, by simp [D.ident, transpose]⟩

private theorem cancelClass (A : Form D 1) : classOf A + classOf (opposite A) = 0 := by
  rw [plusClass]
  obtain ⟨U⟩ := diagonal A
  exact vanishes (EvenRel.metabolic _ U)

private theorem allClasses [HasZeroObject C] (D : Duality C) :
    Function.Surjective (classOf (D := D)) := by
  intro y
  change Even D 1 at y
  change ∃ x : Form D 1, project D (FreeAbelianGroup.of x) = y
  refine QuotientAddGroup.induction_on y ?_
  intro z
  change ∃ x : Form D 1, project D (FreeAbelianGroup.of x) = project D z
  refine FreeAbelianGroup.induction_on z ?_ (fun x => ⟨x, rfl⟩) ?_ ?_
  · obtain ⟨Z, hZ⟩ : ∃ Z : C, IsZero Z := ⟨_, isZero_zero C⟩
    have hz : IsZero (D.obj Z) := by
      rw [IsZero.iff_id_eq_zero, ← D.ident, hZ.eq_of_src (𝟙 Z) 0, map_zero]
    let A : Form D 1 := ⟨Z, 0, ⟨⟨0, hZ.eq_of_src _ _, hz.eq_of_src _ _⟩⟩⟩
    refine ⟨plus A (opposite A), ?_⟩
    rw [map_zero]
    exact (plusClass A (opposite A)).symm.trans (cancelClass A)
  · intro A _
    refine ⟨opposite A, ?_⟩
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (cancelClass A))
  · rintro x y ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨plus A B, ?_⟩
    rw [map_add, ← hA, ← hB]
    exact (plusClass A B).symm

end OMA.S_mo_402371_c2

theorem OMA.solution : type_of% @OMA.S_mo_402371_c2.main := by
  intro C _ _ _ _ D
  refine ⟨?_, allClasses D, ?_, addClass, ?_⟩
  · intro n
    have step (k : ℤ) : koszul ((k + 2) / 2) = -koszul (k / 2) := by
      unfold koszul
      split_ifs <;> omega
    refine ⟨step n, ?_⟩
    have e : L D n = L D (n + 4) := by
      unfold L
      rw [show (n + 4) % 2 = n % 2 by omega, show n + 4 = n + 2 + 2 by omega,
        step, step, neg_neg]
    exact ⟨AddEquiv.cast (M := fun G : AddCommGrpCat.{0} => ↥G) e⟩
  · intro A B f hf
    have h := vanishes (EvenRel.iso A B f hf)
    rw [map_sub, sub_eq_zero] at h
    exact h
  · intro A U
    exact vanishes (EvenRel.metabolic A U)
end

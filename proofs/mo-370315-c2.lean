import OMAStatements.S_mo_370315_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_370315_c2
open scoped ENNReal

noncomputable section

private def sumTensor : InfTensor ℝ≥0∞ where
  T X := ∑' i, X i
  act X Y e f := homOfLE ((ENNReal.tsum_le_tsum
    (g := fun i => Y (e i)) (fun i => leOfHom (f i))).trans_eq (e.tsum_eq Y))
  one A := eqToIso (tsum_eq_single (f := fun _ : Unit => A) () (by simp))
  flat X := eqToIso (ENNReal.tsum_sigma X).symm
  identity := by intros; exact Subsingleton.elim _ _
  composition := by intros; exact Subsingleton.elim _ _
  one_nat := by intros; exact Subsingleton.elim _ _
  flat_nat := by intros; exact Subsingleton.elim _ _
  left := by intros; exact Subsingleton.elim _ _
  right := by intros; exact Subsingleton.elim _ _
  assoc := by intros; exact Subsingleton.elim _ _

variable {C : Type 1} [Category.{1} C] [HasCoproducts.{0} C]

private def singleIso (A : C) : (∐ fun _ : Unit => A) ≅ A where
  hom := Limits.Sigma.desc (fun _ => 𝟙 A)
  inv := Sigma.ι (fun _ : Unit => A) ()
  hom_inv_id := by apply Sigma.hom_ext; rintro ⟨⟩; simp
  inv_hom_id := by simp

private def flattenIso {I : Type} {J : I → Type} (X : ∀ i, J i → C) :
    (∐ fun i => ∐ X i) ≅ (∐ fun p : Σ i, J i => X p.1 p.2) where
  hom := Limits.Sigma.desc (fun i => Limits.Sigma.desc (fun j =>
    Sigma.ι (fun p : Σ i, J i => X p.1 p.2) ⟨i, j⟩))
  inv := Limits.Sigma.desc (fun p => Sigma.ι (X p.1) p.2 ≫ Sigma.ι (fun i => ∐ X i) p.1)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro i
    simp
    apply Sigma.hom_ext
    intro j
    simp
  inv_hom_id := by
    apply Sigma.hom_ext
    rintro ⟨i,j⟩
    simp

private def copTensor (C : Type 1) [Category.{1} C] [HasCoproducts.{0} C] :
    InfTensor C where
  T X := ∐ X
  act X Y e f := Limits.Sigma.desc (fun i => f i ≫ Sigma.ι Y (e i))
  one := singleIso
  flat := flattenIso
  identity := by
    intros
    apply Sigma.hom_ext
    intro i
    simp
  composition := by
    intros
    apply Sigma.hom_ext
    intro i
    simp
  one_nat := by
    intros
    apply Sigma.hom_ext
    intro i
    simp [singleIso]
  flat_nat := by
    intros
    apply Sigma.hom_ext
    intro i
    simp [flattenIso]
    apply Sigma.hom_ext
    intro j
    simp [Equiv.sigmaCongr]; rfl
  left := by
    intros
    apply Sigma.hom_ext
    rintro ⟨⟩
    simp [flattenIso, singleIso]
    apply Sigma.hom_ext
    intro i
    simp [dropLeft]
  right := by
    intros
    apply Sigma.hom_ext
    intro i
    simp [flattenIso, singleIso]
    apply Sigma.hom_ext
    rintro ⟨⟩
    simp [dropRight]
  assoc := by
    intros
    apply Sigma.hom_ext
    intro i
    simp [flattenIso]
    apply Sigma.hom_ext
    intro j
    simp
    apply Sigma.hom_ext
    intro k
    simp [Equiv.sigmaAssoc]

theorem OMA.solution : type_of% @OMA.S_mo_370315_c2.main := by
  constructor
  · intro C inst has
    exact ⟨copTensor C, fun _ => rfl⟩
  · refine ⟨sumTensor, fun _ => rfl, tsum_empty, fun X => tsum_bool X, ?_⟩
    change (∑' _ : Bool, (1 : ℝ≥0∞)) ≠ _
    rw [tsum_bool, sup_idem]
    norm_num

import OMAStatements.S_mo_321788_c2

namespace OMA.Proof_mo_321788_c2

section Part1

open CategoryTheory MonoidalCategory BraidedCategory
/-! Nothing in this section is claimed. Uniqueness of the antipode (`antipode_unique`) is
Mathlib's (`HopfObj.hom_antipode`; for Hopf algebras `HopfAlgebra.eq_antipode_of_convMul_id_eq_one`
in current Mathlib), and the fusion criterion is earlier Lean in Ce Shen's CatLib
(`CatLib.Bimonad.Galois.fusion_iff`, `Galois.op_iso`). The definitions below were moved here from
the statement file, unchanged, for these helper lemmas. -/

/-- Middle-four interchange `(A ⊗ B) ⊗ (C ⊗ D) ⟶ (A ⊗ C) ⊗ (B ⊗ D)` in a braided monoidal
category. -/
noncomputable def midSwap {V : Type} [Category V] [MonoidalCategory V] [BraidedCategory V]
    (A B C D : V) : (A ⊗ B) ⊗ (C ⊗ D) ⟶ (A ⊗ C) ⊗ (B ⊗ D) :=
  (α_ A B (C ⊗ D)).hom ≫
    (A ◁ ((α_ B C D).inv ≫ ((β_ B C).hom ▷ D) ≫ (α_ C B D).hom)) ≫
    (α_ A C (B ⊗ D)).inv

/-- A bimonoid in a braided monoidal category `V` (equivalently, a one-object strict comonoid in
`V-Cat`). -/
structure Bimonoid (V : Type) [Category V] [MonoidalCategory V] [BraidedCategory V] where
  obj : V
  mul : obj ⊗ obj ⟶ obj
  one : 𝟙_ V ⟶ obj
  comul : obj ⟶ obj ⊗ obj
  counit : obj ⟶ 𝟙_ V
  mul_assoc : (mul ▷ obj) ≫ mul = (α_ obj obj obj).hom ≫ (obj ◁ mul) ≫ mul
  one_mul : (one ▷ obj) ≫ mul = (λ_ obj).hom
  mul_one : (obj ◁ one) ≫ mul = (ρ_ obj).hom
  comul_coassoc : comul ≫ (comul ▷ obj) = comul ≫ (obj ◁ comul) ≫ (α_ obj obj obj).inv
  counit_comul : comul ≫ (counit ▷ obj) = (λ_ obj).inv
  comul_counit : comul ≫ (obj ◁ counit) = (ρ_ obj).inv
  comul_mul : mul ≫ comul =
    (comul ⊗ₘ comul) ≫ midSwap obj obj obj obj ≫ (mul ⊗ₘ mul)
  comul_one : one ≫ comul = (λ_ (𝟙_ V)).inv ≫ (one ⊗ₘ one)
  counit_mul : mul ≫ counit = (counit ⊗ₘ counit) ≫ (λ_ (𝟙_ V)).hom
  counit_one : one ≫ counit = 𝟙 (𝟙_ V)

/-- `S : B.obj ⟶ B.obj` is a two-sided antipode for a bimonoid `B` in `V`. -/
def IsAntipode {V : Type} [Category V] [MonoidalCategory V] [BraidedCategory V]
    (B : Bimonoid V) (S : B.obj ⟶ B.obj) : Prop :=
  B.comul ≫ (S ▷ B.obj) ≫ B.mul = B.counit ≫ B.one ∧
  B.comul ≫ (B.obj ◁ S) ≫ B.mul = B.counit ≫ B.one

/-- `B` is a Hopf monoid in `V` iff it admits a two-sided antipode. -/
def HasAntipode {V : Type} [Category V] [MonoidalCategory V] [BraidedCategory V]
    (B : Bimonoid V) : Prop :=
  ∃ S : B.obj ⟶ B.obj, IsAntipode B S

/-- Left Galois/fusion (shear) morphism `a ⊗ b ↦ a b_(1) ⊗ b_(2)` of a bimonoid `B`. -/
def leftFusion {V : Type} [Category V] [MonoidalCategory V] [BraidedCategory V]
    (B : Bimonoid V) : B.obj ⊗ B.obj ⟶ B.obj ⊗ B.obj :=
  (B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj)

/-- Right Galois/fusion (shear) morphism `a ⊗ b ↦ a_(1) ⊗ a_(2) b` of a bimonoid `B`. -/
def rightFusion {V : Type} [Category V] [MonoidalCategory V] [BraidedCategory V]
    (B : Bimonoid V) : B.obj ⊗ B.obj ⟶ B.obj ⊗ B.obj :=
  (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul)

/-- A left module over a bimonoid `B` in `V` (equivalently, a `V`-functor `C_B -> V`). -/
structure LeftMod {V : Type} [Category V] [MonoidalCategory V] [BraidedCategory V]
    (B : Bimonoid V) where
  carrier : V
  act : B.obj ⊗ carrier ⟶ carrier
  act_one : (B.one ▷ carrier) ≫ act = (λ_ carrier).hom
  act_mul : (B.mul ▷ carrier) ≫ act = (α_ B.obj B.obj carrier).hom ≫ (B.obj ◁ act) ≫ act

/-- Module fusion morphism `B ⊗_triv M ⟶ B ⊗_Δ M` (`a ⊗ m ↦ a_(1) ⊗ a_(2) · m`) for a left
`B`-module `M`. -/
def modFusion {V : Type} [Category V] [MonoidalCategory V] [BraidedCategory V]
    (B : Bimonoid V) (M : LeftMod B) : B.obj ⊗ M.carrier ⟶ B.obj ⊗ M.carrier :=
  (B.comul ▷ M.carrier) ≫ (α_ B.obj B.obj M.carrier).hom ≫ (B.obj ◁ M.act)


variable {V : Type} [Category V] [MonoidalCategory V] [BraidedCategory V]

/-- Convolution product on endomorphisms of a bimonoid `B`. -/
def conv (B : Bimonoid V) (f g : B.obj ⟶ B.obj) : B.obj ⟶ B.obj :=
  B.comul ≫ (f ⊗ₘ g) ≫ B.mul

lemma conv_unit_left (B : Bimonoid V) (f : B.obj ⟶ B.obj) :
    conv B (B.counit ≫ B.one) f = f := by
  unfold conv
  calc
    B.comul ≫ ((B.counit ≫ B.one) ⊗ₘ f) ≫ B.mul
      = B.comul ≫ (B.counit ▷ B.obj) ≫ (𝟙_ V ◁ f) ≫ (B.one ▷ B.obj) ≫ B.mul := by
          rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc,
            ← whisker_exchange_assoc]
    _ = (λ_ B.obj).inv ≫ (𝟙_ V ◁ f) ≫ (λ_ B.obj).hom := by
          rw [B.one_mul, ← Category.assoc B.comul, B.counit_comul]
    _ = f := by
          rw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

lemma conv_unit_right (B : Bimonoid V) (f : B.obj ⟶ B.obj) :
    conv B f (B.counit ≫ B.one) = f := by
  unfold conv
  calc
    B.comul ≫ (f ⊗ₘ (B.counit ≫ B.one)) ≫ B.mul
      = B.comul ≫ (B.obj ◁ B.counit) ≫ (f ▷ 𝟙_ V) ≫ (B.obj ◁ B.one) ≫ B.mul := by
          rw [MonoidalCategory.tensorHom_def', whiskerLeft_comp, Category.assoc, Category.assoc,
            whisker_exchange_assoc]
    _ = (ρ_ B.obj).inv ≫ (f ▷ 𝟙_ V) ≫ (ρ_ B.obj).hom := by
          rw [B.mul_one, ← Category.assoc B.comul, B.comul_counit]
    _ = f := by
          rw [← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

lemma conv_assoc (B : Bimonoid V) (f g h : B.obj ⟶ B.obj) :
    conv B (conv B f g) h = conv B f (conv B g h) := by
  unfold conv
  calc
    B.comul ≫ ((B.comul ≫ (f ⊗ₘ g) ≫ B.mul) ⊗ₘ h) ≫ B.mul
      = (B.comul ≫ (B.comul ▷ B.obj)) ≫ (((f ⊗ₘ g) ⊗ₘ h) ≫ ((B.mul ▷ B.obj) ≫ B.mul)) := by
          simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc,
            whisker_exchange_assoc]
    _ = (B.comul ≫ (B.obj ◁ B.comul)) ≫
          ((α_ B.obj B.obj B.obj).inv ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ B.obj B.obj B.obj).hom) ≫
          (B.obj ◁ B.mul) ≫ B.mul := by
          rw [B.comul_coassoc, B.mul_assoc]
          simp only [Category.assoc]
    _ = (B.comul ≫ (B.obj ◁ B.comul)) ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ (B.obj ◁ B.mul) ≫ B.mul := by
          rw [← associator_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    _ = B.comul ≫ (f ⊗ₘ (B.comul ≫ (g ⊗ₘ h) ≫ B.mul)) ≫ B.mul := by
          rw [MonoidalCategory.tensorHom_def' f (g ⊗ₘ h),
            MonoidalCategory.tensorHom_def' f (B.comul ≫ (g ⊗ₘ h) ≫ B.mul)]
          simp only [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

lemma isAntipode_iff_conv (B : Bimonoid V) (S : B.obj ⟶ B.obj) :
    IsAntipode B S ↔
      conv B S (𝟙 B.obj) = B.counit ≫ B.one ∧ conv B (𝟙 B.obj) S = B.counit ≫ B.one := by
  simp only [IsAntipode, conv, tensorHom_id, id_tensorHom]

/-- Uniqueness of the antipode. Not claimed: it is the case `f` = identity of Mathlib's
`HopfObj.hom_antipode`; kept as a helper, unused below. -/
lemma antipode_unique (B : Bimonoid V) (S₁ S₂ : B.obj ⟶ B.obj)
    (h₁ : IsAntipode B S₁) (h₂ : IsAntipode B S₂) : S₁ = S₂ := by
  rw [isAntipode_iff_conv] at h₁ h₂
  calc
    S₁ = conv B S₁ (B.counit ≫ B.one) := (conv_unit_right B S₁).symm
    _ = conv B S₁ (conv B (𝟙 B.obj) S₂) := by rw [h₂.2]
    _ = conv B (conv B S₁ (𝟙 B.obj)) S₂ := (conv_assoc B S₁ (𝟙 B.obj) S₂).symm
    _ = conv B (B.counit ≫ B.one) S₂ := by rw [h₁.1]
    _ = S₂ := conv_unit_left B S₂

/-- Generalized left shear morphism `a ⊗ b ↦ a f(b_(1)) ⊗ b_(2)`. -/
def leftShear (B : Bimonoid V) (f : B.obj ⟶ B.obj) : B.obj ⊗ B.obj ⟶ B.obj ⊗ B.obj :=
  (B.obj ◁ B.comul) ≫ (B.obj ◁ (f ▷ B.obj)) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj)

lemma leftShear_id (B : Bimonoid V) : leftShear B (𝟙 B.obj) = leftFusion B := by
  simp [leftShear, leftFusion]

lemma leftShear_unit (B : Bimonoid V) :
    leftShear B (B.counit ≫ B.one) = 𝟙 (B.obj ⊗ B.obj) := by
  unfold leftShear
  calc
    (B.obj ◁ B.comul) ≫ (B.obj ◁ ((B.counit ≫ B.one) ▷ B.obj)) ≫
        (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj)
      = (B.obj ◁ (B.comul ≫ (B.counit ▷ B.obj))) ≫ (B.obj ◁ (B.one ▷ B.obj)) ≫
          (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = (B.obj ◁ (λ_ B.obj).inv) ≫ (α_ B.obj (𝟙_ V) B.obj).inv ≫
          (((B.obj ◁ B.one) ≫ B.mul) ▷ B.obj) := by
          rw [B.counit_comul, comp_whiskerRight, associator_inv_naturality_middle_assoc]
    _ = (B.obj ◁ (λ_ B.obj).inv) ≫ (α_ B.obj (𝟙_ V) B.obj).inv ≫ ((ρ_ B.obj).hom ▷ B.obj) := by
          rw [B.mul_one]
    _ = 𝟙 (B.obj ⊗ B.obj) := by monoidal

lemma leftShear_comp (B : Bimonoid V) (f g : B.obj ⟶ B.obj) :
    leftShear B f ≫ leftShear B g = leftShear B (conv B f g) := by
  unfold leftShear conv
  simp only [Category.assoc]
  have hcoassoc : B.comul ≫ (B.obj ◁ B.comul) =
      B.comul ≫ (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom := by
    rw [← Category.assoc, B.comul_coassoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    (B.obj ◁ B.comul) ≫ (B.obj ◁ (f ▷ B.obj)) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) ≫
        (B.obj ◁ B.comul) ≫ (B.obj ◁ (g ▷ B.obj)) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj)
      = (B.obj ◁ (B.comul ≫ (f ▷ B.obj))) ≫ (α_ B.obj B.obj B.obj).inv ≫
          ((B.obj ⊗ B.obj) ◁ (B.comul ≫ (g ▷ B.obj))) ≫
          (B.mul ▷ (B.obj ⊗ B.obj)) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
          simp only [whiskerLeft_comp, Category.assoc]
          rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
    _ = (B.obj ◁ (B.comul ≫ (f ▷ B.obj) ≫ (B.obj ◁ (B.comul ≫ (g ▷ B.obj))))) ≫
          (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv ≫ (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫
          (((B.mul ▷ B.obj) ≫ B.mul) ▷ B.obj) := by
          rw [← associator_inv_naturality_right_assoc, associator_inv_naturality_left_assoc]
          simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = (B.obj ◁ (B.comul ≫ (B.obj ◁ B.comul) ≫ (f ▷ (B.obj ⊗ B.obj)) ≫
            (B.obj ◁ (g ▷ B.obj)))) ≫
          (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv ≫ (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫
          (((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) ≫ B.mul) ▷ B.obj) := by
          have hinner : (f ▷ B.obj) ≫ (B.obj ◁ (B.comul ≫ (g ▷ B.obj))) =
              (B.obj ◁ B.comul) ≫ (f ▷ (B.obj ⊗ B.obj)) ≫ (B.obj ◁ (g ▷ B.obj)) := by
            rw [whiskerLeft_comp, ← whisker_exchange_assoc]
          rw [B.mul_assoc, hinner]
    _ = (B.obj ◁ (B.comul ≫ (B.comul ▷ B.obj) ≫ ((f ⊗ₘ g) ▷ B.obj) ≫
            (B.mul ▷ B.obj))) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
          rw [reassoc_of% hcoassoc]
          have hmid : (α_ B.obj B.obj B.obj).hom ≫ (f ▷ (B.obj ⊗ B.obj)) ≫
              (B.obj ◁ (g ▷ B.obj)) = ((f ⊗ₘ g) ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom := by
            rw [← associator_naturality_left_assoc, ← associator_naturality_middle,
              MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
          have hpent : (B.obj ◁ (α_ B.obj B.obj B.obj).hom) ≫
              (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv ≫ (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫
              ((α_ B.obj B.obj B.obj).hom ▷ B.obj) =
              (α_ B.obj (B.obj ⊗ B.obj) B.obj).inv := by monoidal
          have hpent' : (B.obj ◁ (α_ B.obj B.obj B.obj).hom) ≫
              (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv ≫ (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫
              ((α_ B.obj B.obj B.obj).hom ▷ B.obj) ≫ ((B.obj ◁ B.mul) ▷ B.obj) =
              (B.obj ◁ (B.mul ▷ B.obj)) ≫ (α_ B.obj B.obj B.obj).inv := by
            rw [reassoc_of% hpent, ← associator_inv_naturality_middle]
          have hmid' : (B.obj ◁ (α_ B.obj B.obj B.obj).hom) ≫
              (B.obj ◁ (f ▷ (B.obj ⊗ B.obj))) ≫ (B.obj ◁ (B.obj ◁ (g ▷ B.obj))) =
              (B.obj ◁ ((f ⊗ₘ g) ▷ B.obj)) ≫ (B.obj ◁ (α_ B.obj B.obj B.obj).hom) := by
            rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, hmid]
          simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          rw [reassoc_of% hmid', reassoc_of% hpent']
    _ = (B.obj ◁ B.comul) ≫ (B.obj ◁ ((B.comul ≫ (f ⊗ₘ g) ≫ B.mul) ▷ B.obj)) ≫
          (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]

lemma leftShear_retract (B : Bimonoid V) (f : B.obj ⟶ B.obj) :
    (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ leftShear B f ≫
      (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom = f := by
  unfold leftShear
  calc
    (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫
        ((B.obj ◁ B.comul) ≫ (B.obj ◁ (f ▷ B.obj)) ≫ (α_ B.obj B.obj B.obj).inv ≫
          (B.mul ▷ B.obj)) ≫ (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom
      = (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫
          (B.obj ◁ (B.comul ≫ (f ▷ B.obj) ≫ (B.obj ◁ B.counit))) ≫
          (α_ B.obj B.obj (𝟙_ V)).inv ≫ (B.mul ▷ 𝟙_ V) ≫ (ρ_ B.obj).hom := by
          simp only [Category.assoc, whiskerLeft_comp]
          rw [← whisker_exchange_assoc B.mul B.counit, ← associator_inv_naturality_right_assoc]
    _ = (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫
          (B.obj ◁ (B.comul ≫ (B.obj ◁ B.counit) ≫ (f ▷ 𝟙_ V))) ≫
          (α_ B.obj B.obj (𝟙_ V)).inv ≫ (ρ_ (B.obj ⊗ B.obj)).hom ≫ B.mul := by
          rw [← whisker_exchange, rightUnitor_naturality]
    _ = (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ (B.obj ◁ (f ≫ (ρ_ B.obj).inv)) ≫
          (α_ B.obj B.obj (𝟙_ V)).inv ≫ (ρ_ (B.obj ⊗ B.obj)).hom ≫ B.mul := by
          rw [← Category.assoc B.comul, B.comul_counit, ← rightUnitor_inv_naturality]
    _ = (λ_ B.obj).inv ≫ (𝟙_ V ◁ f) ≫ (B.one ▷ B.obj) ≫
          ((B.obj ◁ (ρ_ B.obj).inv) ≫ (α_ B.obj B.obj (𝟙_ V)).inv ≫
            (ρ_ (B.obj ⊗ B.obj)).hom) ≫ B.mul := by
          simp only [whiskerLeft_comp, Category.assoc]
          rw [← whisker_exchange_assoc]
    _ = f ≫ (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ B.mul := by
          have hcoh : (B.obj ◁ (ρ_ B.obj).inv) ≫ (α_ B.obj B.obj (𝟙_ V)).inv ≫
              (ρ_ (B.obj ⊗ B.obj)).hom = 𝟙 (B.obj ⊗ B.obj) := by monoidal
          rw [hcoh, Category.id_comp, ← leftUnitor_inv_naturality_assoc]
    _ = f := by
          rw [B.one_mul, Iso.inv_hom_id, Category.comp_id]

lemma leftShear_injective (B : Bimonoid V) {f g : B.obj ⟶ B.obj}
    (h : leftShear B f = leftShear B g) : f = g := by
  have := congrArg (fun k => (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ k ≫
    (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom) h
  simpa only [leftShear_retract] using this

lemma hasAntipode_to_isIso_leftFusion (B : Bimonoid V) (h : HasAntipode B) :
    IsIso (leftFusion B) := by
  rcases h with ⟨S, hS⟩
  rw [isAntipode_iff_conv] at hS
  refine ⟨⟨leftShear B S, ?_, ?_⟩⟩
  · rw [← leftShear_id, leftShear_comp, hS.2, leftShear_unit]
  · rw [← leftShear_id, leftShear_comp, hS.1, leftShear_unit]

lemma leftFusion_leftMod_intertwine (B : Bimonoid V) :
    (B.mul ▷ B.obj) ≫ leftFusion B =
      (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ leftFusion B) ≫
        (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
  unfold leftFusion
  calc
    (B.mul ▷ B.obj) ≫ (B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj)
      = ((B.obj ⊗ B.obj) ◁ B.comul) ≫ (B.mul ▷ (B.obj ⊗ B.obj)) ≫
          (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
          rw [← whisker_exchange_assoc]
    _ = ((B.obj ⊗ B.obj) ◁ B.comul) ≫ (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫
          (((B.mul ▷ B.obj) ≫ B.mul) ▷ B.obj) := by
          rw [associator_inv_naturality_left_assoc, comp_whiskerRight]
    _ = ((B.obj ⊗ B.obj) ◁ B.comul) ≫ (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫
          (((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) ≫ B.mul) ▷ B.obj) := by
          rw [B.mul_assoc]
    _ = (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ (B.obj ◁ B.comul)) ≫
          (B.obj ◁ (α_ B.obj B.obj B.obj).inv) ≫ (B.obj ◁ (B.mul ▷ B.obj)) ≫
          (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
          have h1 : (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv ≫
              (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫ ((α_ B.obj B.obj B.obj).hom ▷ B.obj) =
              (B.obj ◁ (α_ B.obj B.obj B.obj).inv) ≫ (α_ B.obj (B.obj ⊗ B.obj) B.obj).inv := by
            monoidal
          calc
            ((B.obj ⊗ B.obj) ◁ B.comul) ≫ (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫
                (((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) ≫ B.mul) ▷ B.obj)
              = ((B.obj ⊗ B.obj) ◁ B.comul) ≫ (α_ B.obj B.obj (B.obj ⊗ B.obj)).hom ≫
                  ((α_ B.obj B.obj (B.obj ⊗ B.obj)).inv ≫
                    (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫ ((α_ B.obj B.obj B.obj).hom ▷ B.obj)) ≫
                  ((B.obj ◁ B.mul) ▷ B.obj) ≫ (B.mul ▷ B.obj) := by
                    simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
            _ = (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ (B.obj ◁ B.comul)) ≫
                  (B.obj ◁ (α_ B.obj B.obj B.obj).inv) ≫
                  (α_ B.obj (B.obj ⊗ B.obj) B.obj).inv ≫ ((B.obj ◁ B.mul) ▷ B.obj) ≫
                  (B.mul ▷ B.obj) := by
                    rw [associator_naturality_right_assoc, h1]
                    simp only [Category.assoc]
            _ = (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ (B.obj ◁ B.comul)) ≫
                  (B.obj ◁ (α_ B.obj B.obj B.obj).inv) ≫ (B.obj ◁ (B.mul ▷ B.obj)) ≫
                  (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
                    rw [← associator_inv_naturality_middle_assoc]
    _ = (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ ((B.obj ◁ B.comul) ≫
          (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj))) ≫
          (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
          simp only [whiskerLeft_comp, Category.assoc]

lemma leftFusion_rightComod_intertwine (B : Bimonoid V) :
    leftFusion B ≫ (B.obj ◁ B.comul) =
      (B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫
        (leftFusion B ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom := by
  unfold leftFusion
  calc
    ((B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj)) ≫ (B.obj ◁ B.comul)
      = (B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫ ((B.obj ⊗ B.obj) ◁ B.comul) ≫
          (B.mul ▷ (B.obj ⊗ B.obj)) := by
          simp only [Category.assoc, ← whisker_exchange]
    _ = (B.obj ◁ (B.comul ≫ (B.obj ◁ B.comul))) ≫ (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv ≫
          (B.mul ▷ (B.obj ⊗ B.obj)) := by
          rw [← associator_inv_naturality_right_assoc, whiskerLeft_comp, Category.assoc]
    _ = (B.obj ◁ (B.comul ≫ (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom)) ≫
          (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv ≫ (B.mul ▷ (B.obj ⊗ B.obj)) := by
          have hco : B.comul ≫ (B.obj ◁ B.comul) =
              B.comul ≫ (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom := by
            rw [← Category.assoc, B.comul_coassoc]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rw [hco]
    _ = (B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫
          (((B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj)) ▷ B.obj) ≫
          (α_ B.obj B.obj B.obj).hom := by
          simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          have h1 : (B.obj ◁ (B.comul ▷ B.obj)) ≫ (B.obj ◁ (α_ B.obj B.obj B.obj).hom) ≫
              (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv =
              (α_ B.obj B.obj B.obj).inv ≫ ((B.obj ◁ B.comul) ▷ B.obj) ≫
              ((α_ B.obj B.obj B.obj).inv ▷ B.obj) ≫
              (α_ (B.obj ⊗ B.obj) B.obj B.obj).hom := by
            have hpent : (B.obj ◁ (α_ B.obj B.obj B.obj).hom) ≫
                (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv =
                (α_ B.obj (B.obj ⊗ B.obj) B.obj).inv ≫
                  ((α_ B.obj B.obj B.obj).inv ▷ B.obj) ≫
                  (α_ (B.obj ⊗ B.obj) B.obj B.obj).hom := by monoidal
            rw [hpent, associator_inv_naturality_middle_assoc]
          rw [reassoc_of% h1, ← associator_naturality_left]

lemma inv_leftFusion_eq_leftShear (B : Bimonoid V) [IsIso (leftFusion B)] :
    inv (leftFusion B) =
      leftShear B
        ((λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ inv (leftFusion B) ≫
          (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom) := by
  let F := leftFusion B
  let G := inv (leftFusion B)
  let G₀ : B.obj ⟶ B.obj ⊗ B.obj := (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ G
  let S_L : B.obj ⟶ B.obj :=
    (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ G ≫ (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom
  have hGF : G ≫ F = 𝟙 (B.obj ⊗ B.obj) := IsIso.inv_hom_id F
  have hFG : F ≫ G = 𝟙 (B.obj ⊗ B.obj) := IsIso.hom_inv_id F
  have hmodG : (B.mul ▷ B.obj) ≫ G =
      (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
    have h := congrArg (fun k => ((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫
      (α_ B.obj B.obj B.obj).inv) ≫ k ≫ G) (leftFusion_leftMod_intertwine B)
    have hL : ((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv) ≫
        ((B.mul ▷ B.obj) ≫ F) ≫ G =
        (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv ≫
          (B.mul ▷ B.obj) := by
      simp only [Category.assoc]
      rw [hFG, Category.comp_id]
    have hR : ((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv) ≫
        ((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ F) ≫ (α_ B.obj B.obj B.obj).inv ≫
          (B.mul ▷ B.obj)) ≫ G =
        (B.mul ▷ B.obj) ≫ G := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← whiskerLeft_comp_assoc, hGF, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
    rw [hL, hR] at h
    exact h.symm
  have hcomodG : G ≫ (B.obj ◁ B.comul) =
      (B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom := by
    have h := congrArg (fun k => G ≫ k ≫
      ((α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom))
      (leftFusion_rightComod_intertwine B)
    have hL : G ≫ (F ≫ (B.obj ◁ B.comul)) ≫
        ((α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom) =
        (B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫
          (α_ B.obj B.obj B.obj).hom := by
      simp only [Category.assoc]
      rw [← Category.assoc G F, hGF, Category.id_comp]
    have hR : G ≫ ((B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫
        (F ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom) ≫
        ((α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom) =
        G ≫ (B.obj ◁ B.comul) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, hFG, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
        Category.comp_id]
    rw [hL, hR] at h
    exact h.symm
  have hG_from_G₀ : G = (B.obj ◁ G₀) ≫ (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
    have hunit : ((ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ B.mul) = 𝟙 B.obj := by
      rw [B.mul_one, Iso.inv_hom_id]
    calc
      G = (((ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ B.mul) ▷ B.obj) ≫ G := by
            rw [hunit, id_whiskerRight, Category.id_comp]
      _ = ((ρ_ B.obj).inv ▷ B.obj) ≫ ((B.obj ◁ B.one) ▷ B.obj) ≫
            ((B.mul ▷ B.obj) ≫ G) := by
            simp only [comp_whiskerRight, Category.assoc]
      _ = ((ρ_ B.obj).inv ▷ B.obj) ≫ ((B.obj ◁ B.one) ▷ B.obj) ≫
            (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫
            (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
            rw [hmodG]
      _ = (B.obj ◁ ((λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ G)) ≫
            (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) := by
            simp only [whiskerLeft_comp, Category.assoc]
            rw [associator_naturality_middle_assoc]
            have htri : ((ρ_ B.obj).inv ▷ B.obj) ≫ (α_ B.obj (𝟙_ V) B.obj).hom =
                (B.obj ◁ (λ_ B.obj).inv) := by monoidal
            rw [reassoc_of% htri]
  have hG₀_comod : G₀ ≫ (B.obj ◁ B.comul) = B.comul ≫ (G₀ ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom := by
    calc
      G₀ ≫ (B.obj ◁ B.comul)
        = (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ (G ≫ (B.obj ◁ B.comul)) := by
            simp only [G₀, Category.assoc]
      _ = (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ (B.obj ◁ B.comul) ≫
            (α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom := by
            rw [hcomodG]
      _ = (λ_ B.obj).inv ≫ (𝟙_ V ◁ B.comul) ≫ (α_ (𝟙_ V) B.obj B.obj).inv ≫
            ((B.one ▷ B.obj) ▷ B.obj) ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom := by
            rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
      _ = B.comul ≫ (((λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ G) ▷ B.obj) ≫
            (α_ B.obj B.obj B.obj).hom := by
            rw [← leftUnitor_inv_naturality_assoc]
            have hcoh : (λ_ (B.obj ⊗ B.obj)).inv ≫ (α_ (𝟙_ V) B.obj B.obj).inv =
                (λ_ B.obj).inv ▷ B.obj := by monoidal
            rw [reassoc_of% hcoh]
            simp only [comp_whiskerRight, Category.assoc]
  have hG₀_eq : G₀ = B.comul ≫ (S_L ▷ B.obj) := by
    have hcounit : B.comul ≫ (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom = 𝟙 B.obj := by
      rw [← Category.assoc, B.counit_comul, Iso.inv_hom_id]
    calc
      G₀ = G₀ ≫ (B.obj ◁ (B.comul ≫ (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom)) := by
            rw [hcounit, whiskerLeft_id, Category.comp_id]
      _ = (G₀ ≫ (B.obj ◁ B.comul)) ≫ (B.obj ◁ (B.counit ▷ B.obj)) ≫
            (B.obj ◁ (λ_ B.obj).hom) := by
            simp only [whiskerLeft_comp, Category.assoc]
      _ = B.comul ≫ (G₀ ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫
            (B.obj ◁ (B.counit ▷ B.obj)) ≫ (B.obj ◁ (λ_ B.obj).hom) := by
            rw [hG₀_comod]
            simp only [Category.assoc]
      _ = B.comul ≫ (S_L ▷ B.obj) := by
            rw [← associator_naturality_middle_assoc]
            have htri : (α_ B.obj (𝟙_ V) B.obj).hom ≫ (B.obj ◁ (λ_ B.obj).hom) =
                (ρ_ B.obj).hom ▷ B.obj := by monoidal
            rw [htri]
            have hSL : G₀ ≫ (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom = S_L := by
              simp only [S_L, G₀, Category.assoc]
            rw [← hSL]
            simp only [comp_whiskerRight]
  change G = leftShear B S_L
  rw [hG_from_G₀, hG₀_eq, leftShear]
  simp only [whiskerLeft_comp, Category.assoc]

lemma isAntipode_of_isIso_leftFusion (B : Bimonoid V) [IsIso (leftFusion B)] :
    IsAntipode B
      ((λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ inv (leftFusion B) ≫
        (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom) := by
  set S_L := (λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ inv (leftFusion B) ≫
    (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom
  have hG : inv (leftFusion B) = leftShear B S_L := inv_leftFusion_eq_leftShear B
  rw [isAntipode_iff_conv]
  constructor
  · apply leftShear_injective B
    rw [← leftShear_comp, ← hG, leftShear_id, IsIso.inv_hom_id, leftShear_unit]
  · apply leftShear_injective B
    rw [← leftShear_comp, leftShear_id, ← hG, IsIso.hom_inv_id, leftShear_unit]

lemma hasAntipode_iff_isIso_leftFusion (B : Bimonoid V) :
    HasAntipode B ↔ IsIso (leftFusion B) :=
  ⟨hasAntipode_to_isIso_leftFusion B, fun _ => ⟨_, isAntipode_of_isIso_leftFusion B⟩⟩

/-- Generalized module shear morphism `a ⊗ m ↦ a_(1) ⊗ f(a_(2)) · m`. -/
def modShear (B : Bimonoid V) (M : LeftMod B) (f : B.obj ⟶ B.obj) :
    B.obj ⊗ M.carrier ⟶ B.obj ⊗ M.carrier :=
  (B.comul ▷ M.carrier) ≫ ((B.obj ◁ f) ▷ M.carrier) ≫ (α_ B.obj B.obj M.carrier).hom ≫
    (B.obj ◁ M.act)

lemma modShear_id (B : Bimonoid V) (M : LeftMod B) :
    modShear B M (𝟙 B.obj) = modFusion B M := by
  simp [modShear, modFusion]

lemma modShear_unit (B : Bimonoid V) (M : LeftMod B) :
    modShear B M (B.counit ≫ B.one) = 𝟙 (B.obj ⊗ M.carrier) := by
  unfold modShear
  calc
    (B.comul ▷ M.carrier) ≫ ((B.obj ◁ (B.counit ≫ B.one)) ▷ M.carrier) ≫
        (α_ B.obj B.obj M.carrier).hom ≫ (B.obj ◁ M.act)
      = ((B.comul ≫ (B.obj ◁ B.counit)) ▷ M.carrier) ≫ ((B.obj ◁ B.one) ▷ M.carrier) ≫
          (α_ B.obj B.obj M.carrier).hom ≫ (B.obj ◁ M.act) := by
          simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    _ = ((ρ_ B.obj).inv ▷ M.carrier) ≫ (α_ B.obj (𝟙_ V) M.carrier).hom ≫
          (B.obj ◁ ((B.one ▷ M.carrier) ≫ M.act)) := by
          rw [B.comul_counit, associator_naturality_middle_assoc, whiskerLeft_comp]
    _ = ((ρ_ B.obj).inv ▷ M.carrier) ≫ (α_ B.obj (𝟙_ V) M.carrier).hom ≫
          (B.obj ◁ (λ_ M.carrier).hom) := by
          rw [M.act_one]
    _ = 𝟙 (B.obj ⊗ M.carrier) := by monoidal

lemma modShear_comp (B : Bimonoid V) (M : LeftMod B) (f g : B.obj ⟶ B.obj) :
    modShear B M f ≫ modShear B M g = modShear B M (conv B g f) := by
  unfold modShear conv
  simp only [Category.assoc]
  calc
    (B.comul ▷ M.carrier) ≫ ((B.obj ◁ f) ▷ M.carrier) ≫ (α_ B.obj B.obj M.carrier).hom ≫
        (B.obj ◁ M.act) ≫ (B.comul ▷ M.carrier) ≫ ((B.obj ◁ g) ▷ M.carrier) ≫
        (α_ B.obj B.obj M.carrier).hom ≫ (B.obj ◁ M.act)
      = ((B.comul ≫ (B.obj ◁ f)) ▷ M.carrier) ≫ (α_ B.obj B.obj M.carrier).hom ≫
          ((B.comul ≫ (B.obj ◁ g)) ▷ (B.obj ⊗ M.carrier)) ≫
          ((B.obj ⊗ B.obj) ◁ M.act) ≫ (α_ B.obj B.obj M.carrier).hom ≫ (B.obj ◁ M.act) := by
          simp only [comp_whiskerRight, Category.assoc]
          rw [whisker_exchange_assoc, whisker_exchange_assoc]
    _ = ((B.comul ≫ (B.comul ▷ B.obj) ≫ ((B.obj ◁ g) ▷ B.obj) ≫
            ((B.obj ⊗ B.obj) ◁ f)) ▷ M.carrier) ≫
          (α_ (B.obj ⊗ B.obj) B.obj M.carrier).hom ≫
          (α_ B.obj B.obj (B.obj ⊗ M.carrier)).hom ≫
          (B.obj ◁ (B.obj ◁ M.act)) ≫ (B.obj ◁ M.act) := by
          rw [← associator_naturality_left_assoc, associator_naturality_right_assoc]
          have htop : (B.comul ≫ (B.obj ◁ f)) ≫ ((B.comul ≫ (B.obj ◁ g)) ▷ B.obj) =
              B.comul ≫ (B.comul ▷ B.obj) ≫ ((B.obj ◁ g) ▷ B.obj) ≫ ((B.obj ⊗ B.obj) ◁ f) := by
            simp only [comp_whiskerRight, Category.assoc]
            rw [whisker_exchange_assoc, whisker_exchange]
          rw [← comp_whiskerRight_assoc, htop]
    _ = ((B.comul ≫ (B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv ≫
            ((B.obj ◁ g) ▷ B.obj) ≫ ((B.obj ⊗ B.obj) ◁ f)) ▷ M.carrier) ≫
          (α_ (B.obj ⊗ B.obj) B.obj M.carrier).hom ≫
          (α_ B.obj B.obj (B.obj ⊗ M.carrier)).hom ≫
          (B.obj ◁ ((B.obj ◁ M.act) ≫ M.act)) := by
          rw [reassoc_of% B.comul_coassoc, whiskerLeft_comp]
    _ = ((B.comul ≫ (B.obj ◁ (B.comul ≫ (g ⊗ₘ f) ≫ B.mul))) ▷ M.carrier) ≫
          (α_ B.obj B.obj M.carrier).hom ≫ (B.obj ◁ M.act) := by
          have hmid : (α_ B.obj B.obj B.obj).inv ≫ ((B.obj ◁ g) ▷ B.obj) ≫
              ((B.obj ⊗ B.obj) ◁ f) =
              (B.obj ◁ (g ⊗ₘ f)) ≫ (α_ B.obj B.obj B.obj).inv := by
            rw [← associator_inv_naturality_middle_assoc, ← associator_inv_naturality_right,
              MonoidalCategory.tensorHom_def, whiskerLeft_comp, Category.assoc]
          have hmid' : ((α_ B.obj B.obj B.obj).inv ▷ M.carrier) ≫
              (((B.obj ◁ g) ▷ B.obj) ▷ M.carrier) ≫ (((B.obj ⊗ B.obj) ◁ f) ▷ M.carrier) =
              ((B.obj ◁ (g ⊗ₘ f)) ▷ M.carrier) ≫ ((α_ B.obj B.obj B.obj).inv ▷ M.carrier) := by
            rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, hmid]
          have hact : (B.obj ◁ M.act) ≫ M.act =
              (α_ B.obj B.obj M.carrier).inv ≫ (B.mul ▷ M.carrier) ≫ M.act := by
            rw [M.act_mul, Iso.inv_hom_id_assoc]
          rw [hact]
          have hpent : ((α_ B.obj B.obj B.obj).inv ▷ M.carrier) ≫
              (α_ (B.obj ⊗ B.obj) B.obj M.carrier).hom ≫
              (α_ B.obj B.obj (B.obj ⊗ M.carrier)).hom ≫
              (B.obj ◁ (α_ B.obj B.obj M.carrier).inv) =
              (α_ B.obj (B.obj ⊗ B.obj) M.carrier).hom := by monoidal
          have hpent' : ((α_ B.obj B.obj B.obj).inv ▷ M.carrier) ≫
              (α_ (B.obj ⊗ B.obj) B.obj M.carrier).hom ≫
              (α_ B.obj B.obj (B.obj ⊗ M.carrier)).hom ≫
              (B.obj ◁ (α_ B.obj B.obj M.carrier).inv) ≫
              (B.obj ◁ (B.mul ▷ M.carrier)) =
              ((B.obj ◁ B.mul) ▷ M.carrier) ≫ (α_ B.obj B.obj M.carrier).hom := by
            rw [reassoc_of% hpent, ← associator_naturality_middle]
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          rw [reassoc_of% hmid', reassoc_of% hpent']
    _ = (B.comul ▷ M.carrier) ≫ ((B.obj ◁ (B.comul ≫ (g ⊗ₘ f) ≫ B.mul)) ▷ M.carrier) ≫
          (α_ B.obj B.obj M.carrier).hom ≫ (B.obj ◁ M.act) := by
          simp only [comp_whiskerRight, Category.assoc]

lemma hasAntipode_to_isIso_modFusion (B : Bimonoid V) (h : HasAntipode B) (M : LeftMod B) :
    IsIso (modFusion B M) := by
  rcases h with ⟨S, hS⟩
  rw [isAntipode_iff_conv] at hS
  refine ⟨⟨modShear B M S, ?_, ?_⟩⟩
  · rw [← modShear_id, modShear_comp, hS.1, modShear_unit]
  · rw [← modShear_id, modShear_comp, hS.2, modShear_unit]

/-- The regular left `B`-module on `B.obj` with action `B.mul`. -/
def regularLeftMod (B : Bimonoid V) : LeftMod B where
  carrier := B.obj
  act := B.mul
  act_one := B.one_mul
  act_mul := B.mul_assoc

/-- Generalized right shear morphism `a ⊗ b ↦ a_(1) ⊗ f(a_(2)) b`. -/
def rightShear (B : Bimonoid V) (f : B.obj ⟶ B.obj) : B.obj ⊗ B.obj ⟶ B.obj ⊗ B.obj :=
  (B.comul ▷ B.obj) ≫ ((B.obj ◁ f) ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul)

lemma rightShear_id (B : Bimonoid V) : rightShear B (𝟙 B.obj) = rightFusion B :=
  modShear_id B (regularLeftMod B)

lemma rightShear_unit (B : Bimonoid V) :
    rightShear B (B.counit ≫ B.one) = 𝟙 (B.obj ⊗ B.obj) :=
  modShear_unit B (regularLeftMod B)

lemma rightShear_comp (B : Bimonoid V) (f g : B.obj ⟶ B.obj) :
    rightShear B f ≫ rightShear B g = rightShear B (conv B g f) :=
  modShear_comp B (regularLeftMod B) f g

lemma rightShear_retract (B : Bimonoid V) (f : B.obj ⟶ B.obj) :
    (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ rightShear B f ≫
      (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom = f := by
  unfold rightShear
  calc
    (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫
        ((B.comul ▷ B.obj) ≫ ((B.obj ◁ f) ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫
          (B.obj ◁ B.mul)) ≫ (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom
      = (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫
          ((B.comul ≫ (B.obj ◁ f) ≫ (B.counit ▷ B.obj)) ▷ B.obj) ≫
          (α_ (𝟙_ V) B.obj B.obj).hom ≫ (𝟙_ V ◁ B.mul) ≫ (λ_ B.obj).hom := by
          simp only [Category.assoc, comp_whiskerRight]
          rw [whisker_exchange_assoc B.counit B.mul, ← associator_naturality_left_assoc]
    _ = (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫
          ((B.comul ≫ (B.counit ▷ B.obj) ≫ (𝟙_ V ◁ f)) ▷ B.obj) ≫
          (α_ (𝟙_ V) B.obj B.obj).hom ≫ (λ_ (B.obj ⊗ B.obj)).hom ≫ B.mul := by
          rw [whisker_exchange, leftUnitor_naturality]
    _ = (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ ((f ≫ (λ_ B.obj).inv) ▷ B.obj) ≫
          (α_ (𝟙_ V) B.obj B.obj).hom ≫ (λ_ (B.obj ⊗ B.obj)).hom ≫ B.mul := by
          rw [← Category.assoc B.comul, B.counit_comul, ← leftUnitor_inv_naturality]
    _ = (ρ_ B.obj).inv ≫ (f ▷ 𝟙_ V) ≫ (B.obj ◁ B.one) ≫
          (((λ_ B.obj).inv ▷ B.obj) ≫ (α_ (𝟙_ V) B.obj B.obj).hom ≫
            (λ_ (B.obj ⊗ B.obj)).hom) ≫ B.mul := by
          simp only [comp_whiskerRight, Category.assoc]
          rw [whisker_exchange_assoc]
    _ = f ≫ (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ B.mul := by
          have hcoh : ((λ_ B.obj).inv ▷ B.obj) ≫ (α_ (𝟙_ V) B.obj B.obj).hom ≫
              (λ_ (B.obj ⊗ B.obj)).hom = 𝟙 (B.obj ⊗ B.obj) := by monoidal
          rw [hcoh, Category.id_comp, ← rightUnitor_inv_naturality_assoc]
    _ = f := by
          rw [B.mul_one, Iso.inv_hom_id, Category.comp_id]

lemma rightShear_injective (B : Bimonoid V) {f g : B.obj ⟶ B.obj}
    (h : rightShear B f = rightShear B g) : f = g := by
  have := congrArg (fun k => (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ k ≫
    (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom) h
  simpa only [rightShear_retract] using this

lemma rightFusion_rightMod_intertwine (B : Bimonoid V) :
    (B.obj ◁ B.mul) ≫ rightFusion B =
      (α_ B.obj B.obj B.obj).inv ≫ (rightFusion B ▷ B.obj) ≫
        (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) := by
  unfold rightFusion
  calc
    (B.obj ◁ B.mul) ≫ (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul)
      = (B.comul ▷ (B.obj ⊗ B.obj)) ≫ ((B.obj ⊗ B.obj) ◁ B.mul) ≫
          (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) := by
          rw [whisker_exchange_assoc]
    _ = (B.comul ▷ (B.obj ⊗ B.obj)) ≫ (α_ B.obj B.obj (B.obj ⊗ B.obj)).hom ≫
          (B.obj ◁ ((B.obj ◁ B.mul) ≫ B.mul)) := by
          rw [associator_naturality_right_assoc, whiskerLeft_comp]
    _ = (B.comul ▷ (B.obj ⊗ B.obj)) ≫ (α_ B.obj B.obj (B.obj ⊗ B.obj)).hom ≫
          (B.obj ◁ ((α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) ≫ B.mul)) := by
          have hma : (B.obj ◁ B.mul) ≫ B.mul =
              (α_ B.obj B.obj B.obj).inv ≫ (B.mul ▷ B.obj) ≫ B.mul := by
            rw [B.mul_assoc, Iso.inv_hom_id_assoc]
          rw [hma]
    _ = (α_ B.obj B.obj B.obj).inv ≫ (((B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫
          (B.obj ◁ B.mul)) ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) := by
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          have h1 : (α_ (B.obj ⊗ B.obj) B.obj B.obj).hom ≫
              (α_ B.obj B.obj (B.obj ⊗ B.obj)).hom ≫ (B.obj ◁ (α_ B.obj B.obj B.obj).inv) =
              ((α_ B.obj B.obj B.obj).hom ▷ B.obj) ≫ (α_ B.obj (B.obj ⊗ B.obj) B.obj).hom := by
            monoidal
          calc
            (B.comul ▷ (B.obj ⊗ B.obj)) ≫ (α_ B.obj B.obj (B.obj ⊗ B.obj)).hom ≫
                (B.obj ◁ (α_ B.obj B.obj B.obj).inv) ≫ (B.obj ◁ (B.mul ▷ B.obj)) ≫
                (B.obj ◁ B.mul)
              = (B.comul ▷ (B.obj ⊗ B.obj)) ≫ (α_ (B.obj ⊗ B.obj) B.obj B.obj).inv ≫
                  ((α_ (B.obj ⊗ B.obj) B.obj B.obj).hom ≫
                    (α_ B.obj B.obj (B.obj ⊗ B.obj)).hom ≫
                    (B.obj ◁ (α_ B.obj B.obj B.obj).inv)) ≫
                  (B.obj ◁ (B.mul ▷ B.obj)) ≫ (B.obj ◁ B.mul) := by
                    simp only [Category.assoc, Iso.inv_hom_id_assoc]
            _ = (α_ B.obj B.obj B.obj).inv ≫ ((B.comul ▷ B.obj) ▷ B.obj) ≫
                  ((α_ B.obj B.obj B.obj).hom ▷ B.obj) ≫
                  (α_ B.obj (B.obj ⊗ B.obj) B.obj).hom ≫ (B.obj ◁ (B.mul ▷ B.obj)) ≫
                  (B.obj ◁ B.mul) := by
                    rw [associator_inv_naturality_left_assoc, h1]
                    simp only [Category.assoc]
            _ = (α_ B.obj B.obj B.obj).inv ≫ ((B.comul ▷ B.obj) ▷ B.obj) ≫
                  ((α_ B.obj B.obj B.obj).hom ▷ B.obj) ≫ ((B.obj ◁ B.mul) ▷ B.obj) ≫
                  (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) := by
                    rw [← associator_naturality_middle_assoc]

lemma rightFusion_leftComod_intertwine (B : Bimonoid V) :
    rightFusion B ≫ (B.comul ▷ B.obj) =
      (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫
        (B.obj ◁ rightFusion B) ≫ (α_ B.obj B.obj B.obj).inv := by
  unfold rightFusion
  calc
    ((B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul)) ≫ (B.comul ▷ B.obj)
      = (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.comul ▷ (B.obj ⊗ B.obj)) ≫
          ((B.obj ⊗ B.obj) ◁ B.mul) := by
          simp only [Category.assoc, whisker_exchange]
    _ = ((B.comul ≫ (B.comul ▷ B.obj)) ▷ B.obj) ≫ (α_ (B.obj ⊗ B.obj) B.obj B.obj).hom ≫
          ((B.obj ⊗ B.obj) ◁ B.mul) := by
          rw [← associator_naturality_left_assoc, comp_whiskerRight, Category.assoc]
    _ = ((B.comul ≫ (B.obj ◁ B.comul) ≫ (α_ B.obj B.obj B.obj).inv) ▷ B.obj) ≫
          (α_ (B.obj ⊗ B.obj) B.obj B.obj).hom ≫ ((B.obj ⊗ B.obj) ◁ B.mul) := by
          rw [B.comul_coassoc]
    _ = (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫
          (B.obj ◁ ((B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul))) ≫
          (α_ B.obj B.obj B.obj).inv := by
          simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
          have h1 : ((B.obj ◁ B.comul) ▷ B.obj) ≫ ((α_ B.obj B.obj B.obj).inv ▷ B.obj) ≫
              (α_ (B.obj ⊗ B.obj) B.obj B.obj).hom =
              (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ (B.comul ▷ B.obj)) ≫
              (B.obj ◁ (α_ B.obj B.obj B.obj).hom) ≫
              (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv := by
            have hpent : ((α_ B.obj B.obj B.obj).inv ▷ B.obj) ≫
                (α_ (B.obj ⊗ B.obj) B.obj B.obj).hom =
                (α_ B.obj (B.obj ⊗ B.obj) B.obj).hom ≫
                  (B.obj ◁ (α_ B.obj B.obj B.obj).hom) ≫
                  (α_ B.obj B.obj (B.obj ⊗ B.obj)).inv := by monoidal
            rw [hpent, associator_naturality_middle_assoc]
          rw [reassoc_of% h1, ← associator_inv_naturality_right]

lemma inv_rightFusion_eq_rightShear (B : Bimonoid V) [IsIso (rightFusion B)] :
    inv (rightFusion B) =
      rightShear B
        ((ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ inv (rightFusion B) ≫
          (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom) := by
  let F := rightFusion B
  let G := inv (rightFusion B)
  let G₀ : B.obj ⟶ B.obj ⊗ B.obj := (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ G
  let S_R : B.obj ⟶ B.obj :=
    (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ G ≫ (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom
  have hGF : G ≫ F = 𝟙 (B.obj ⊗ B.obj) := IsIso.inv_hom_id F
  have hFG : F ≫ G = 𝟙 (B.obj ⊗ B.obj) := IsIso.hom_inv_id F
  have hmodG : (B.obj ◁ B.mul) ≫ G =
      (α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) := by
    have h := congrArg (fun k => ((α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫
      (α_ B.obj B.obj B.obj).hom) ≫ k ≫ G) (rightFusion_rightMod_intertwine B)
    have hL : ((α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom) ≫
        ((B.obj ◁ B.mul) ≫ F) ≫ G =
        (α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫
          (B.obj ◁ B.mul) := by
      simp only [Category.assoc]
      rw [hFG, Category.comp_id]
    have hR : ((α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom) ≫
        ((α_ B.obj B.obj B.obj).inv ≫ (F ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫
          (B.obj ◁ B.mul)) ≫ G =
        (B.obj ◁ B.mul) ≫ G := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, hGF, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
    rw [hL, hR] at h
    exact h.symm
  have hcomodG : G ≫ (B.comul ▷ B.obj) =
      (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv := by
    have h := congrArg (fun k => G ≫ k ≫
      ((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv))
      (rightFusion_leftComod_intertwine B)
    have hL : G ≫ (F ≫ (B.comul ▷ B.obj)) ≫
        ((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv) =
        (B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫
          (α_ B.obj B.obj B.obj).inv := by
      simp only [Category.assoc]
      rw [← Category.assoc G F, hGF, Category.id_comp]
    have hR : G ≫ ((B.comul ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫
        (B.obj ◁ F) ≫ (α_ B.obj B.obj B.obj).inv) ≫
        ((α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv) =
        G ≫ (B.comul ▷ B.obj) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← whiskerLeft_comp_assoc, hFG, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id,
        Category.comp_id]
    rw [hL, hR] at h
    exact h.symm
  have hG_from_G₀ : G = (G₀ ▷ B.obj) ≫ (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) := by
    have hunit : ((λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ B.mul) = 𝟙 B.obj := by
      rw [B.one_mul, Iso.inv_hom_id]
    calc
      G = (B.obj ◁ ((λ_ B.obj).inv ≫ (B.one ▷ B.obj) ≫ B.mul)) ≫ G := by
            rw [hunit, whiskerLeft_id, Category.id_comp]
      _ = (B.obj ◁ (λ_ B.obj).inv) ≫ (B.obj ◁ (B.one ▷ B.obj)) ≫
            ((B.obj ◁ B.mul) ≫ G) := by
            simp only [whiskerLeft_comp, Category.assoc]
      _ = (B.obj ◁ (λ_ B.obj).inv) ≫ (B.obj ◁ (B.one ▷ B.obj)) ≫
            (α_ B.obj B.obj B.obj).inv ≫ (G ▷ B.obj) ≫
            (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) := by
            rw [hmodG]
      _ = (((ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ G) ▷ B.obj) ≫
            (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ B.mul) := by
            simp only [comp_whiskerRight, Category.assoc]
            rw [associator_inv_naturality_middle_assoc]
            have htri : (B.obj ◁ (λ_ B.obj).inv) ≫ (α_ B.obj (𝟙_ V) B.obj).inv =
                ((ρ_ B.obj).inv ▷ B.obj) := by monoidal
            rw [reassoc_of% htri]
  have hG₀_comod : G₀ ≫ (B.comul ▷ B.obj) = B.comul ≫ (B.obj ◁ G₀) ≫ (α_ B.obj B.obj B.obj).inv := by
    calc
      G₀ ≫ (B.comul ▷ B.obj)
        = (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ (G ≫ (B.comul ▷ B.obj)) := by
            simp only [G₀, Category.assoc]
      _ = (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ (B.comul ▷ B.obj) ≫
            (α_ B.obj B.obj B.obj).hom ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv := by
            rw [hcomodG]
      _ = (ρ_ B.obj).inv ≫ (B.comul ▷ 𝟙_ V) ≫ (α_ B.obj B.obj (𝟙_ V)).hom ≫
            (B.obj ◁ (B.obj ◁ B.one)) ≫ (B.obj ◁ G) ≫ (α_ B.obj B.obj B.obj).inv := by
            rw [whisker_exchange_assoc, associator_naturality_right_assoc]
      _ = B.comul ≫ (B.obj ◁ ((ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ G)) ≫
            (α_ B.obj B.obj B.obj).inv := by
            rw [← rightUnitor_inv_naturality_assoc]
            have hcoh : (ρ_ (B.obj ⊗ B.obj)).inv ≫ (α_ B.obj B.obj (𝟙_ V)).hom =
                B.obj ◁ (ρ_ B.obj).inv := by monoidal
            rw [reassoc_of% hcoh]
            simp only [whiskerLeft_comp, Category.assoc]
  have hG₀_eq : G₀ = B.comul ≫ (B.obj ◁ S_R) := by
    have hcounit : B.comul ≫ (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom = 𝟙 B.obj := by
      rw [← Category.assoc, B.comul_counit, Iso.inv_hom_id]
    calc
      G₀ = G₀ ≫ ((B.comul ≫ (B.obj ◁ B.counit) ≫ (ρ_ B.obj).hom) ▷ B.obj) := by
            rw [hcounit, id_whiskerRight, Category.comp_id]
      _ = (G₀ ≫ (B.comul ▷ B.obj)) ≫ ((B.obj ◁ B.counit) ▷ B.obj) ≫
            ((ρ_ B.obj).hom ▷ B.obj) := by
            simp only [comp_whiskerRight, Category.assoc]
      _ = B.comul ≫ (B.obj ◁ G₀) ≫ (α_ B.obj B.obj B.obj).inv ≫
            ((B.obj ◁ B.counit) ▷ B.obj) ≫ ((ρ_ B.obj).hom ▷ B.obj) := by
            rw [hG₀_comod]
            simp only [Category.assoc]
      _ = B.comul ≫ (B.obj ◁ S_R) := by
            rw [← associator_inv_naturality_middle_assoc]
            have htri : (α_ B.obj (𝟙_ V) B.obj).inv ≫ ((ρ_ B.obj).hom ▷ B.obj) =
                B.obj ◁ (λ_ B.obj).hom := by monoidal
            rw [htri]
            have hSR : G₀ ≫ (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom = S_R := by
              simp only [S_R, G₀, Category.assoc]
            rw [← hSR]
            simp only [whiskerLeft_comp]
  change G = rightShear B S_R
  rw [hG_from_G₀, hG₀_eq, rightShear]
  simp only [comp_whiskerRight, Category.assoc]

lemma isAntipode_of_isIso_rightFusion (B : Bimonoid V) [IsIso (rightFusion B)] :
    IsAntipode B
      ((ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ inv (rightFusion B) ≫
        (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom) := by
  set S_R := (ρ_ B.obj).inv ≫ (B.obj ◁ B.one) ≫ inv (rightFusion B) ≫
    (B.counit ▷ B.obj) ≫ (λ_ B.obj).hom
  have hG : inv (rightFusion B) = rightShear B S_R := inv_rightFusion_eq_rightShear B
  rw [isAntipode_iff_conv]
  constructor
  · apply rightShear_injective B
    rw [← rightShear_comp, rightShear_id, ← hG, IsIso.hom_inv_id, rightShear_unit]
  · apply rightShear_injective B
    rw [← rightShear_comp, ← hG, rightShear_id, IsIso.inv_hom_id, rightShear_unit]

lemma hasAntipode_iff_isIso_rightFusion (B : Bimonoid V) :
    HasAntipode B ↔ IsIso (rightFusion B) :=
  ⟨fun h => hasAntipode_to_isIso_modFusion B h (regularLeftMod B),
    fun _ => ⟨_, isAntipode_of_isIso_rightFusion B⟩⟩

lemma hasAntipode_iff_forall_isIso_modFusion (B : Bimonoid V) :
    HasAntipode B ↔ ∀ M : LeftMod B, IsIso (modFusion B M) :=
  ⟨hasAntipode_to_isIso_modFusion B,
    fun h => (hasAntipode_iff_isIso_rightFusion B).2 (h (regularLeftMod B))⟩

end Part1

section Part2

open scoped TensorProduct
open OMA.S_mo_321788_c2 (IsLinearAntipode HasLinearAntipode diagAction DayHom dayToLinear hopfHomAct)

lemma sum_smul_counit {R B : Type} [CommRing R] [Ring B] [Bialgebra R B] {ι : Type*} {a : B}
    (repr : Coalgebra.Repr R a ι) :
    ∑ i ∈ repr.index, Coalgebra.counit (R := R) (repr.right i) • repr.left i = a := by
  have h := congrArg (TensorProduct.rid R B) (Coalgebra.sum_tmul_counit_eq repr)
  simp only [map_sum, TensorProduct.rid_tmul, one_smul] at h
  exact h

/-- `b ↦ b • m` as an `R`-linear map `B →ₗ[R] M`. -/
def smulRightHom (R B : Type) {M : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M] (m : M) : B →ₗ[R] M where
  toFun b := b • m
  map_add' b₁ b₂ := add_smul b₁ b₂ m
  map_smul' r b := smul_assoc r b m

lemma smul_comm_of_tower {R B N : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (r : R) (b : B) (n : N) : b • (r • n) = r • (b • n) := by
  rw [← algebraMap_smul B r n, ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul]

/-- Module action `B ⊗[R] N →ₗ[R] N` sending `b ⊗ₜ n ↦ b • n`. -/
noncomputable def modActLin (R B N : Type) [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N] :
    TensorProduct R B N →ₗ[R] N :=
  TensorProduct.lift
    (LinearMap.mk₂ R (fun b n => b • n)
      (fun b₁ b₂ n => add_smul b₁ b₂ n)
      (fun r b n => smul_assoc r b n)
      (fun b n₁ n₂ => smul_add b n₁ n₂)
      (fun r b n => smul_comm_of_tower r b n))

/-- `diagAction` as an `R`-linear map in `h : B`. -/
noncomputable def diagActionHom (R B M N : Type) [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N] :
    B →ₗ[R] (TensorProduct R M N →ₗ[R] TensorProduct R M N) :=
  (TensorProduct.lift
    (LinearMap.mk₂ R
      (fun a b =>
        TensorProduct.map (DistribSMul.toLinearMap R M a) (DistribSMul.toLinearMap R N b))
      (fun a₁ a₂ b => by
        apply TensorProduct.ext'
        intro m n
        simp [DistribSMul.toLinearMap_apply, add_smul, TensorProduct.add_tmul])
      (fun r a b => by
        apply TensorProduct.ext'
        intro m n
        simp [DistribSMul.toLinearMap_apply, smul_assoc, TensorProduct.smul_tmul])
      (fun a b₁ b₂ => by
        apply TensorProduct.ext'
        intro m n
        simp [DistribSMul.toLinearMap_apply, add_smul, TensorProduct.tmul_add])
      (fun r a b => by
        apply TensorProduct.ext'
        intro m n
        simp [DistribSMul.toLinearMap_apply, smul_assoc, TensorProduct.tmul_smul]))).comp
    (Coalgebra.comul (R := R))

lemma diagAction_tmul_repr {R B M N : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    {ι : Type*} {h : B} (repr : Coalgebra.Repr R h ι) (m : M) (n : N) :
    diagAction R B M N h (m ⊗ₜ[R] n) =
      ∑ i ∈ repr.index, (repr.left i • m) ⊗ₜ[R] (repr.right i • n) := by
  unfold diagAction
  rw [← repr.eq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [TensorProduct.lift.tmul, DistribSMul.toLinearMap_apply]

lemma diagAction_one {R B M N : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (x : TensorProduct R M N) :
    diagAction R B M N 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    unfold diagAction
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    simp [TensorProduct.lift.tmul, DistribSMul.toLinearMap_apply]
  | add x y hx hy => rw [map_add, hx, hy]

lemma diagAction_mul {R B M N : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (a b : B) (x : TensorProduct R M N) :
    diagAction R B M N (a * b) x = diagAction R B M N a (diagAction R B M N b x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    let ra := Coalgebra.Repr.arbitrary R a
    let rb := Coalgebra.Repr.arbitrary R b
    rw [diagAction_tmul_repr (ra.mul rb), diagAction_tmul_repr rb, map_sum]
    simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
      Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagAction_tmul_repr ra]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, mul_smul]
  | add x y hx hy => simp [map_add, hx, hy]

/-- `hopfHomAct` as an `R`-linear map in `h : B`. -/
noncomputable def hopfHomActHom (R B M N : Type) [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (S : B →ₗ[R] B) (g : M →ₗ[R] N) : B →ₗ[R] (M →ₗ[R] N) :=
  (TensorProduct.lift
    (LinearMap.mk₂ R
      (fun a b =>
        (DistribSMul.toLinearMap R N a).comp
          (g.comp (DistribSMul.toLinearMap R M (S b))))
      (fun a₁ a₂ b => by
        ext m
        simp [DistribSMul.toLinearMap_apply, add_smul])
      (fun r a b => by
        ext m
        simp [DistribSMul.toLinearMap_apply, smul_assoc])
      (fun a b₁ b₂ => by
        ext m
        simp [DistribSMul.toLinearMap_apply, map_add, add_smul])
      (fun r a b => by
        ext m
        simp [DistribSMul.toLinearMap_apply, map_smul, smul_assoc]))).comp
    (Coalgebra.comul (R := R))

lemma hopfHomAct_apply_repr {R B M N : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (S : B →ₗ[R] B) {ι : Type*} {h : B} (repr : Coalgebra.Repr R h ι)
    (g : M →ₗ[R] N) (m : M) :
    hopfHomAct R B M N S h g m =
      ∑ i ∈ repr.index, repr.left i • g (S (repr.right i) • m) := by
  unfold hopfHomAct
  rw [← repr.eq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [TensorProduct.lift.tmul, DistribSMul.toLinearMap_apply]

lemma hopfHomAct_one {R B M N : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (S : B →ₗ[R] B) (hS : IsLinearAntipode R B S) (g : M →ₗ[R] N) :
    hopfHomAct R B M N S 1 g = g := by
  let _ : HopfAlgebra R B :=
    { antipode := S
      mul_antipode_rTensor_comul := hS.1
      mul_antipode_lTensor_comul := hS.2 }
  have hS1 : S 1 = 1 := HopfAlgebra.antipode_one (R := R) (A := B)
  ext m
  unfold hopfHomAct
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  simp [TensorProduct.lift.tmul, DistribSMul.toLinearMap_apply, hS1]

lemma hopfHomAct_mul {R B M N : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (S : B →ₗ[R] B) (hS : IsLinearAntipode R B S) (a b : B) (g : M →ₗ[R] N) :
    hopfHomAct R B M N S (a * b) g =
      hopfHomAct R B M N S a (hopfHomAct R B M N S b g) := by
  let _ : HopfAlgebra R B :=
    { antipode := S
      mul_antipode_rTensor_comul := hS.1
      mul_antipode_lTensor_comul := hS.2 }
  have hSmul : ∀ x y : B, S (x * y) = S y * S x :=
    HopfAlgebra.antipode_mul_antidistrib (R := R) (A := B)
  ext m
  let ra := Coalgebra.Repr.arbitrary R a
  let rb := Coalgebra.Repr.arbitrary R b
  rw [hopfHomAct_apply_repr S (ra.mul rb), hopfHomAct_apply_repr S ra]
  simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hopfHomAct_apply_repr S rb, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hSmul, mul_smul, mul_smul]

lemma hopfTensorHomEquiv_toFun_compat {R B L M N : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup L] [Module R L] [Module B L] [IsScalarTower R B L]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (S : B →ₗ[R] B) (hS : IsLinearAntipode R B S)
    (f : TensorProduct R L M →ₗ[R] N)
    (hf : ∀ (h : B) (x : TensorProduct R L M), f (diagAction R B L M h x) = h • f x)
    (h : B) (l : L) :
    TensorProduct.curry f (h • l) = hopfHomAct R B M N S h (TensorProduct.curry f l) := by
  let _ : HopfAlgebra R B :=
    { antipode := S
      mul_antipode_rTensor_comul := hS.1
      mul_antipode_lTensor_comul := hS.2 }
  ext m
  let rh := Coalgebra.Repr.arbitrary R h
  let rL := fun i => Coalgebra.Repr.arbitrary R (rh.left i)
  let rR := fun i => Coalgebra.Repr.arbitrary R (rh.right i)
  let T : TensorProduct R B (TensorProduct R B B) →ₗ[R] N :=
    f ∘ₗ TensorProduct.map (smulRightHom R B l)
      (smulRightHom R B m ∘ₗ LinearMap.mul' R B ∘ₗ S.lTensor B)
  have hT_tmul : ∀ a b c : B,
      T (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = f ((a • l) ⊗ₜ[R] ((b * S c) • m)) := by
    intro a b c
    rfl
  have hco := congrArg T (Coalgebra.sum_tmul_tmul_eq rh rL rR)
  simp only [map_sum, hT_tmul] at hco
  have hLHS :
      ∑ i ∈ rh.index, ∑ j ∈ (rL i).index,
        f (((rL i).left j • l) ⊗ₜ[R] (((rL i).right j * S (rh.right i)) • m)) =
      hopfHomAct R B M N S h (TensorProduct.curry f l) m := by
    rw [hopfHomAct_apply_repr S rh]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [TensorProduct.curry_apply, ← hf (rh.left i),
      diagAction_tmul_repr (rL i), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul]
  have hRHS :
      ∑ i ∈ rh.index, ∑ j ∈ (rR i).index,
        f ((rh.left i • l) ⊗ₜ[R] (((rR i).left j * S ((rR i).right j)) • m)) =
      TensorProduct.curry f (h • l) m := by
    have hstep : ∀ i ∈ rh.index,
        ∑ j ∈ (rR i).index,
          f ((rh.left i • l) ⊗ₜ[R] (((rR i).left j * S ((rR i).right j)) • m)) =
        f (((Coalgebra.counit (R := R) (rh.right i) • rh.left i) • l) ⊗ₜ[R] m) := by
      intro i _
      rw [← map_sum, ← TensorProduct.tmul_sum, ← Finset.sum_smul]
      have hant : ∑ j ∈ (rR i).index, (rR i).left j * S ((rR i).right j) =
          Coalgebra.counit (R := R) (rh.right i) • (1 : B) :=
        HopfAlgebra.sum_mul_antipode_eq_smul (R := R) (rR i)
      rw [hant, smul_assoc, one_smul, ← TensorProduct.smul_tmul, ← smul_assoc]
    rw [Finset.sum_congr rfl hstep, ← map_sum, ← TensorProduct.sum_tmul, ← Finset.sum_smul,
      sum_smul_counit rh, TensorProduct.curry_apply]
  rw [← hLHS, ← hRHS, hco]

lemma hopfTensorHomEquiv_invFun_compat {R B L M N : Type} [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup L] [Module R L] [Module B L] [IsScalarTower R B L]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (S : B →ₗ[R] B) (hS : IsLinearAntipode R B S)
    (φ : L →ₗ[R] (M →ₗ[R] N))
    (hφ : ∀ (h : B) (l : L), φ (h • l) = hopfHomAct R B M N S h (φ l))
    (h : B) (x : TensorProduct R L M) :
    TensorProduct.lift φ (diagAction R B L M h x) = h • TensorProduct.lift φ x := by
  let _ : HopfAlgebra R B :=
    { antipode := S
      mul_antipode_rTensor_comul := hS.1
      mul_antipode_lTensor_comul := hS.2 }
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul l m =>
    let rh := Coalgebra.Repr.arbitrary R h
    let rL := fun i => Coalgebra.Repr.arbitrary R (rh.left i)
    let rR := fun i => Coalgebra.Repr.arbitrary R (rh.right i)
    let T : TensorProduct R B (TensorProduct R B B) →ₗ[R] N :=
      modActLin R B N ∘ₗ TensorProduct.map LinearMap.id
        (φ l ∘ₗ smulRightHom R B m ∘ₗ LinearMap.mul' R B ∘ₗ S.rTensor B)
    have hT_tmul : ∀ a b c : B,
        T (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = a • φ l ((S b * c) • m) := by
      intro a b c
      simp [T, modActLin, smulRightHom, TensorProduct.lift.tmul]
    have hco := congrArg T (Coalgebra.sum_tmul_tmul_eq rh rL rR)
    simp only [map_sum, hT_tmul] at hco
    have hLHS :
        ∑ i ∈ rh.index, ∑ j ∈ (rL i).index,
          (rL i).left j • φ l ((S ((rL i).right j) * rh.right i) • m) =
        TensorProduct.lift φ (diagAction R B L M h (l ⊗ₜ[R] m)) := by
      rw [diagAction_tmul_repr rh, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.lift.tmul, hφ, hopfHomAct_apply_repr S (rL i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul]
    have hRHS :
        ∑ i ∈ rh.index, ∑ j ∈ (rR i).index,
          rh.left i • φ l ((S ((rR i).left j) * (rR i).right j) • m) =
        h • TensorProduct.lift φ (l ⊗ₜ[R] m) := by
      have hstep : ∀ i ∈ rh.index,
          ∑ j ∈ (rR i).index,
            rh.left i • φ l ((S ((rR i).left j) * (rR i).right j) • m) =
          (Coalgebra.counit (R := R) (rh.right i) • rh.left i) • φ l m := by
        intro i _
        rw [← Finset.smul_sum, ← map_sum, ← Finset.sum_smul]
        have hant : ∑ j ∈ (rR i).index, S ((rR i).left j) * (rR i).right j =
            Coalgebra.counit (R := R) (rh.right i) • (1 : B) :=
          HopfAlgebra.sum_antipode_mul_eq_smul (R := R) (rR i)
        rw [hant, smul_assoc, one_smul, map_smul, smul_comm_of_tower, ← smul_assoc]
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_smul, sum_smul_counit rh,
        TensorProduct.lift.tmul]
    rw [← hLHS, ← hRHS, hco]

/-- Closed monoidal tensor-hom adjunction for left `B`-modules over a Hopf algebra `(B, S)`. -/
noncomputable def hopfTensorHomEquiv (R B L M N : Type) [CommRing R] [Ring B] [Bialgebra R B]
    [AddCommGroup L] [Module R L] [Module B L] [IsScalarTower R B L]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    (S : B →ₗ[R] B) (hS : IsLinearAntipode R B S) :
    {f : TensorProduct R L M →ₗ[R] N //
        ∀ (h : B) (x : TensorProduct R L M), f (diagAction R B L M h x) = h • f x} ≃
      {φ : L →ₗ[R] (M →ₗ[R] N) //
        ∀ (h : B) (l : L), φ (h • l) = hopfHomAct R B M N S h (φ l)} where
  toFun f := ⟨TensorProduct.curry f.1, hopfTensorHomEquiv_toFun_compat S hS f.1 f.2⟩
  invFun φ := ⟨TensorProduct.lift φ.1, hopfTensorHomEquiv_invFun_compat S hS φ.1 φ.2⟩
  left_inv f := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro l m
    simp
  right_inv φ := by
    apply Subtype.ext
    ext l m
    simp

lemma dayToLinear_bijective_of_hasLinearAntipode (R B : Type) [CommRing R] [Ring B]
    [Bialgebra R B] (hH : HasLinearAntipode R B)
    (M N : Type) [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N] :
    Function.Bijective (dayToLinear R B M N) := by
  rcases hH with ⟨S, hS⟩
  let e := hopfTensorHomEquiv R B B M N S hS
  let invMap : (M →ₗ[R] N) → DayHom R B M N := fun g =>
    e.symm ⟨hopfHomActHom R B M N S g, fun h b => by
      change hopfHomAct R B M N S (h * b) g =
        hopfHomAct R B M N S h (hopfHomAct R B M N S b g)
      exact hopfHomAct_mul S hS h b g⟩
  refine Function.bijective_iff_has_inverse.2 ⟨invMap, ?_, ?_⟩
  · intro f
    apply e.injective
    apply Subtype.ext
    ext b m
    change ((e (invMap (dayToLinear R B M N f))).1 b) m = ((e f).1 b) m
    rw [Equiv.apply_symm_apply]
    change hopfHomAct R B M N S b (dayToLinear R B M N f) m = ((e f).1 b) m
    have h1 : dayToLinear R B M N f = (e f).1 1 := by
      ext x
      rfl
    rw [h1, ← (e f).2 b 1, smul_eq_mul, mul_one]
  · intro g
    ext m
    change ((e (invMap g)).1 1) m = g m
    rw [Equiv.apply_symm_apply]
    change hopfHomAct R B M N S 1 g m = g m
    rw [hopfHomAct_one S hS]

/-- Wrapper around `B ⊗[R] B` carrying the left-factor `B`-module action `h • (a ⊗ₜ b) = (h * a) ⊗ₜ b`. -/
structure LeftFactor (R B : Type) [CommRing R] [Ring B] [Bialgebra R B] where
  val : TensorProduct R B B

namespace LeftFactor

variable {R B : Type} [CommRing R] [Ring B] [Bialgebra R B]

lemma ext {x y : LeftFactor R B} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance : AddCommGroup (LeftFactor R B) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := ext (add_assoc _ _ _)
  zero_add x := ext (zero_add _)
  add_zero x := ext (add_zero _)
  add_comm x y := ext (add_comm _ _)
  neg_add_cancel x := ext (neg_add_cancel _)
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _)
  nsmul_zero x := ext (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul _ _)
  zsmul_zero' x := ext (zero_zsmul _)
  zsmul_succ' n x := ext (show ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val by
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (show Int.negSucc n • x.val = -(((n : ℤ) + 1) • x.val) by
    rw [Int.negSucc_eq, neg_zsmul])

noncomputable instance : Module R (LeftFactor R B) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := ext (one_smul R _)
  mul_smul r s _ := ext (mul_smul r s _)
  smul_zero r := ext (smul_zero r)
  smul_add r _ _ := ext (smul_add r _ _)
  add_smul r s _ := ext (add_smul r s _)
  zero_smul _ := ext (zero_smul R _)

noncomputable instance : Module B (LeftFactor R B) where
  smul h x := ⟨(LinearMap.mulLeft R h).rTensor B x.val⟩
  one_smul x := by
    apply ext
    change (LinearMap.mulLeft R (1 : B)).rTensor B x.val = x.val
    have h1 : LinearMap.mulLeft R (1 : B) = LinearMap.id := by ext a; simp
    rw [h1, LinearMap.rTensor_id, LinearMap.id_apply]
  mul_smul h₁ h₂ x := by
    apply ext
    change (LinearMap.mulLeft R (h₁ * h₂)).rTensor B x.val =
      (LinearMap.mulLeft R h₁).rTensor B ((LinearMap.mulLeft R h₂).rTensor B x.val)
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    congr 1
    ext a
    simp
  smul_zero h := ext (map_zero _)
  smul_add h x y := ext (map_add _ _ _)
  add_smul h₁ h₂ x := by
    apply ext
    change (LinearMap.mulLeft R (h₁ + h₂)).rTensor B x.val =
      (LinearMap.mulLeft R h₁).rTensor B x.val + (LinearMap.mulLeft R h₂).rTensor B x.val
    have hadd : LinearMap.mulLeft R (h₁ + h₂) =
        LinearMap.mulLeft R h₁ + LinearMap.mulLeft R h₂ := by
      ext a; simp [add_mul]
    rw [hadd, LinearMap.rTensor_add, LinearMap.add_apply]
  zero_smul x := by
    apply ext
    change (LinearMap.mulLeft R (0 : B)).rTensor B x.val = 0
    have h0 : LinearMap.mulLeft R (0 : B) = 0 := by ext a; simp
    rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]

noncomputable instance : IsScalarTower R B (LeftFactor R B) where
  smul_assoc r h x := by
    apply ext
    change (LinearMap.mulLeft R (r • h)).rTensor B x.val =
      r • (LinearMap.mulLeft R h).rTensor B x.val
    have hsm : LinearMap.mulLeft R (r • h) = r • LinearMap.mulLeft R h := by
      ext a; simp
    rw [hsm, LinearMap.rTensor_smul, LinearMap.smul_apply]

/-- The `R`-linear equivalence `LeftFactor R B ≃ₗ[R] TensorProduct R B B`. -/
noncomputable def toTensor (R B : Type) [CommRing R] [Ring B] [Bialgebra R B] :
    LeftFactor R B ≃ₗ[R] TensorProduct R B B where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end LeftFactor

/-- Wrapper around `B ⊗[R] B` carrying the diagonal `B`-module action `diagAction`. -/
structure DiagMod (R B : Type) [CommRing R] [Ring B] [Bialgebra R B] where
  val : TensorProduct R B B

namespace DiagMod

variable {R B : Type} [CommRing R] [Ring B] [Bialgebra R B]

lemma ext {x y : DiagMod R B} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance : AddCommGroup (DiagMod R B) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := ext (add_assoc _ _ _)
  zero_add x := ext (zero_add _)
  add_zero x := ext (add_zero _)
  add_comm x y := ext (add_comm _ _)
  neg_add_cancel x := ext (neg_add_cancel _)
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _)
  nsmul_zero x := ext (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul _ _)
  zsmul_zero' x := ext (zero_zsmul _)
  zsmul_succ' n x := ext (show ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val by
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (show Int.negSucc n • x.val = -(((n : ℤ) + 1) • x.val) by
    rw [Int.negSucc_eq, neg_zsmul])

noncomputable instance : Module R (DiagMod R B) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := ext (one_smul R _)
  mul_smul r s _ := ext (mul_smul r s _)
  smul_zero r := ext (smul_zero r)
  smul_add r _ _ := ext (smul_add r _ _)
  add_smul r s _ := ext (add_smul r s _)
  zero_smul _ := ext (zero_smul R _)

noncomputable instance : Module B (DiagMod R B) where
  smul h x := ⟨diagAction R B B B h x.val⟩
  one_smul x := ext (diagAction_one x.val)
  mul_smul h₁ h₂ x := ext (diagAction_mul h₁ h₂ x.val)
  smul_zero h := ext (map_zero _)
  smul_add h x y := ext (map_add _ _ _)
  add_smul h₁ h₂ x := by
    apply ext
    change diagActionHom R B B B (h₁ + h₂) x.val =
      diagActionHom R B B B h₁ x.val + diagActionHom R B B B h₂ x.val
    rw [map_add, LinearMap.add_apply]
  zero_smul x := by
    apply ext
    change diagActionHom R B B B 0 x.val = 0
    rw [map_zero, LinearMap.zero_apply]

noncomputable instance : IsScalarTower R B (DiagMod R B) where
  smul_assoc r h x := by
    apply ext
    change diagActionHom R B B B (r • h) x.val = r • diagActionHom R B B B h x.val
    rw [map_smul, LinearMap.smul_apply]

/-- The `R`-linear equivalence `DiagMod R B ≃ₗ[R] TensorProduct R B B`. -/
noncomputable def toTensor (R B : Type) [CommRing R] [Ring B] [Bialgebra R B] :
    DiagMod R B ≃ₗ[R] TensorProduct R B B where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end DiagMod

/-- The `R`-linear right fusion map `a ⊗ₜ b ↦ ∑ a_(1) ⊗ₜ (a_(2) * b)` on `B ⊗[R] B`. -/
noncomputable def rightFusionLin (R B : Type) [CommRing R] [Ring B] [Bialgebra R B] :
    TensorProduct R B B →ₗ[R] TensorProduct R B B :=
  (LinearMap.mul' R B).lTensor B ∘ₗ (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
    (Coalgebra.comul (R := R) (A := B)).rTensor B

lemma rightFusionLin_tmul_repr {R B : Type} [CommRing R] [Ring B] [Bialgebra R B]
    {ι : Type*} {a : B} (repr : Coalgebra.Repr R a ι) (b : B) :
    rightFusionLin R B (a ⊗ₜ[R] b) =
      ∑ i ∈ repr.index, repr.left i ⊗ₜ[R] (repr.right i * b) := by
  unfold rightFusionLin
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, ← repr.eq, TensorProduct.sum_tmul,
    map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply]

lemma rightFusionLin_tmul_eq_diagAction {R B : Type} [CommRing R] [Ring B] [Bialgebra R B]
    (a b : B) :
    rightFusionLin R B (a ⊗ₜ[R] b) = diagAction R B B B a (1 ⊗ₜ[R] b) := by
  let ra := Coalgebra.Repr.arbitrary R a
  rw [rightFusionLin_tmul_repr ra, diagAction_tmul_repr ra]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_eq_mul]

lemma rightFusionLin_one_tmul {R B : Type} [CommRing R] [Ring B] [Bialgebra R B] (b : B) :
    rightFusionLin R B (1 ⊗ₜ[R] b) = 1 ⊗ₜ[R] b := by
  rw [rightFusionLin_tmul_eq_diagAction, diagAction_one]

lemma rightFusionLin_leftFactor_compat {R B : Type} [CommRing R] [Ring B] [Bialgebra R B]
    (h : B) (x : TensorProduct R B B) :
    rightFusionLin R B ((LinearMap.mulLeft R h).rTensor B x) =
      diagAction R B B B h (rightFusionLin R B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
      rightFusionLin_tmul_eq_diagAction, diagAction_mul]

lemma rightFusionLin_rightMul_compat {R B : Type} [CommRing R] [Ring B] [Bialgebra R B]
    (c : B) (x : TensorProduct R B B) :
    rightFusionLin R B ((LinearMap.mulRight R c).lTensor B x) =
      (LinearMap.mulRight R c).lTensor B (rightFusionLin R B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a b =>
    let ra := Coalgebra.Repr.arbitrary R a
    simp only [LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
      rightFusionLin_tmul_repr ra, map_sum, mul_assoc]

lemma rightFusionLin_leftComod_compat {R B : Type} [CommRing R] [Ring B] [Bialgebra R B] :
    (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := B)).rTensor B ∘ₗ rightFusionLin R B =
      (rightFusionLin R B).lTensor B ∘ₗ (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := B)).rTensor B := by
  apply TensorProduct.ext'
  intro a b
  let ra := Coalgebra.Repr.arbitrary R a
  let rL := fun i => Coalgebra.Repr.arbitrary R (ra.left i)
  let rR := fun i => Coalgebra.Repr.arbitrary R (ra.right i)
  let T : TensorProduct R B (TensorProduct R B B) →ₗ[R]
      TensorProduct R B (TensorProduct R B B) :=
    ((LinearMap.mulRight R b).lTensor B).lTensor B
  have hco := congrArg T (Coalgebra.sum_tmul_tmul_eq ra rL rR)
  simp only [T, map_sum, LinearMap.lTensor_tmul, LinearMap.mulRight_apply] at hco
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [rightFusionLin_tmul_repr ra, map_sum, map_sum]
  have hLHS :
      ∑ i ∈ ra.index,
        TensorProduct.assoc R B B B
          ((Coalgebra.comul (R := R)).rTensor B (ra.left i ⊗ₜ[R] (ra.right i * b))) =
      ∑ i ∈ ra.index, ∑ j ∈ (rL i).index,
        (rL i).left j ⊗ₜ[R] ((rL i).right j ⊗ₜ[R] (ra.right i * b)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, ← (rL i).eq, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [TensorProduct.assoc_tmul]
  have hRHS :
      (rightFusionLin R B).lTensor B
        (TensorProduct.assoc R B B B ((Coalgebra.comul (R := R)).rTensor B (a ⊗ₜ[R] b))) =
      ∑ i ∈ ra.index, ∑ j ∈ (rR i).index,
        ra.left i ⊗ₜ[R] ((rR i).left j ⊗ₜ[R] ((rR i).right j * b)) := by
    rw [LinearMap.rTensor_tmul, ← ra.eq, TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, rightFusionLin_tmul_repr (rR i),
      TensorProduct.tmul_sum]
  rw [hLHS, hRHS, hco]

lemma hasLinearAntipode_of_forall_dayToLinear_bijective (R B : Type) [CommRing R] [Ring B]
    [Bialgebra R B]
    (hbij : ∀ (M N : Type) [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
      [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N],
      Function.Bijective (dayToLinear R B M N)) :
    HasLinearAntipode R B := by
  -- Step 1: get a left inverse `G : B ⊗ B →ₗ[R] B ⊗ B` to `rightFusionLin` from `LeftFactor R B`.
  let gLF : B →ₗ[R] LeftFactor R B :=
    (LeftFactor.toTensor R B).symm.toLinearMap.comp (TensorProduct.mk R B B 1)
  rcases (hbij B (LeftFactor R B)).2 gLF with ⟨fLF, hfLF⟩
  let G : TensorProduct R B B →ₗ[R] TensorProduct R B B :=
    (LeftFactor.toTensor R B).toLinearMap.comp fLF.1
  have hG_one : ∀ b : B, G (1 ⊗ₜ[R] b) = 1 ⊗ₜ[R] b := by
    intro b
    have := LinearMap.congr_fun hfLF b
    exact congrArg LeftFactor.val this
  have hG_diag : ∀ (h : B) (x : TensorProduct R B B),
      G (diagAction R B B B h x) = (LinearMap.mulLeft R h).rTensor B (G x) := by
    intro h x
    exact congrArg LeftFactor.val (fLF.2 h x)
  have hGR : G ∘ₗ rightFusionLin R B = LinearMap.id := by
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, LinearMap.id_apply, rightFusionLin_tmul_eq_diagAction,
      hG_diag, hG_one, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one]
  -- Step 2: show `rightFusionLin ∘ₗ G = id` using injectivity of `dayToLinear` at `DiagMod R B`.
  let fDiag₁ : DayHom R B B (DiagMod R B) :=
    ⟨(DiagMod.toTensor R B).symm.toLinearMap.comp (rightFusionLin R B ∘ₗ G), fun h x => by
      apply DiagMod.ext
      change rightFusionLin R B (G (diagAction R B B B h x)) =
        diagAction R B B B h (rightFusionLin R B (G x))
      rw [hG_diag, rightFusionLin_leftFactor_compat]⟩
  let fDiag₂ : DayHom R B B (DiagMod R B) :=
    ⟨(DiagMod.toTensor R B).symm.toLinearMap, fun _ _ => rfl⟩
  have hfDiag_eq : fDiag₁ = fDiag₂ := by
    apply (hbij B (DiagMod R B)).1
    ext b
    apply DiagMod.ext
    change rightFusionLin R B (G (1 ⊗ₜ[R] b)) = 1 ⊗ₜ[R] b
    rw [hG_one, rightFusionLin_one_tmul]
  have hRG : rightFusionLin R B ∘ₗ G = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact congrArg (fun d : DayHom R B B (DiagMod R B) => (d.1 x).val) hfDiag_eq
  -- Step 3: intertwining properties of `G = rightFusionLin⁻¹`.
  have hG_rightMul : ∀ (c : B) (x : TensorProduct R B B),
      G ((LinearMap.mulRight R c).lTensor B x) = (LinearMap.mulRight R c).lTensor B (G x) := by
    intro c x
    have h1 := LinearMap.congr_fun hGR ((LinearMap.mulRight R c).lTensor B (G x))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [rightFusionLin_rightMul_compat] at h1
    have h2 := LinearMap.congr_fun hRG x
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rw [h2] at h1
    exact h1
  have hG_leftComod :
      (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := B)).rTensor B ∘ₗ G =
        G.lTensor B ∘ₗ (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := B)).rTensor B := by
    have h := congrArg (fun u => G.lTensor B ∘ₗ u ∘ₗ G) rightFusionLin_leftComod_compat
    have hL :
        G.lTensor B ∘ₗ ((TensorProduct.assoc R B B B).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := B)).rTensor B ∘ₗ rightFusionLin R B) ∘ₗ G =
        G.lTensor B ∘ₗ (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := B)).rTensor B := by
      simp only [LinearMap.comp_assoc, hRG, LinearMap.comp_id]
    have hR :
        G.lTensor B ∘ₗ ((rightFusionLin R B).lTensor B ∘ₗ
          (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := B)).rTensor B) ∘ₗ G =
        (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := B)).rTensor B ∘ₗ G := by
      simp only [← LinearMap.comp_assoc]
      rw [← LinearMap.lTensor_comp, hGR, LinearMap.lTensor_id, LinearMap.id_comp]
    rw [hL, hR] at h
    exact h.symm
  -- Step 4: define `S` and prove `G (a ⊗ₜ b) = ∑ a_(1) ⊗ₜ (S (a_(2)) * b)`.
  let epsId : TensorProduct R B B →ₗ[R] B :=
    (TensorProduct.lid R B).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := B)).rTensor B
  have hepsId_tmul : ∀ x y : B, epsId (x ⊗ₜ[R] y) = Coalgebra.counit (R := R) x • y := by
    intro x y
    simp [epsId]
  let S : B →ₗ[R] B := epsId ∘ₗ G ∘ₗ ((TensorProduct.mk R B B).flip 1)
  have hS_apply : ∀ a : B, S a = epsId (G (a ⊗ₜ[R] 1)) := fun _ => rfl
  have hepsId_cancel :
      epsId.lTensor B ∘ₗ (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := B)).rTensor B = LinearMap.id := by
    apply TensorProduct.ext'
    intro u v
    let ru := Coalgebra.Repr.arbitrary R u
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.rTensor_tmul, ← ru.eq]
    rw [TensorProduct.sum_tmul]
    simp only [map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      hepsId_tmul, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, sum_smul_counit ru]
  have hG_a_one : ∀ a : B, G (a ⊗ₜ[R] 1) = S.lTensor B (Coalgebra.comul (R := R) a) := by
    intro a
    let ra := Coalgebra.Repr.arbitrary R a
    have h1 := LinearMap.congr_fun
      (congrArg (fun u => epsId.lTensor B ∘ₗ u) hG_leftComod) (a ⊗ₜ[R] 1)
    have hL : (epsId.lTensor B ∘ₗ (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := B)).rTensor B ∘ₗ G) (a ⊗ₜ[R] 1) = G (a ⊗ₜ[R] 1) := by
      have := LinearMap.congr_fun hepsId_cancel (G (a ⊗ₜ[R] 1))
      simpa [LinearMap.comp_apply] using this
    have hR : (epsId.lTensor B ∘ₗ G.lTensor B ∘ₗ (TensorProduct.assoc R B B B).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := B)).rTensor B) (a ⊗ₜ[R] 1) =
        S.lTensor B (Coalgebra.comul (R := R) a) := by
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, ← ra.eq, TensorProduct.sum_tmul,
        map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, hS_apply]
    rw [hL, hR] at h1
    exact h1
  have hG_tmul_repr : ∀ {ι : Type} {a : B} (repr : Coalgebra.Repr R a ι) (b : B),
      G (a ⊗ₜ[R] b) = ∑ i ∈ repr.index, repr.left i ⊗ₜ[R] (S (repr.right i) * b) := by
    intro ι a repr b
    have h1 : a ⊗ₜ[R] b = (LinearMap.mulRight R b).lTensor B (a ⊗ₜ[R] 1) := by
      simp [LinearMap.mulRight_apply]
    rw [h1, hG_rightMul, hG_a_one, ← repr.eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [LinearMap.mulRight_apply]
  -- Step 5: deduce both antipode equations by applying `epsId` to `G ∘ R = id` and `R ∘ G = id`.
  refine ⟨S, ?_, ?_⟩
  · apply LinearMap.ext
    intro a
    let ra := Coalgebra.Repr.arbitrary R a
    let rL := fun i => Coalgebra.Repr.arbitrary R (ra.left i)
    let rR := fun i => Coalgebra.Repr.arbitrary R (ra.right i)
    have hGR_a := congrArg epsId (LinearMap.congr_fun hGR (a ⊗ₜ[R] 1))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hepsId_tmul, Algebra.smul_def,
      mul_one] at hGR_a
    rw [rightFusionLin_tmul_repr ra, map_sum, map_sum] at hGR_a
    have hsum :
        ∑ i ∈ ra.index, epsId (G (ra.left i ⊗ₜ[R] (ra.right i * 1))) =
        ∑ i ∈ ra.index, ∑ j ∈ (rL i).index,
          Coalgebra.counit (R := R) ((rL i).left j) • (S ((rL i).right j) * ra.right i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_one, hG_tmul_repr (rL i), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hepsId_tmul]
    rw [hsum] at hGR_a
    let T : TensorProduct R B (TensorProduct R B B) →ₗ[R] B :=
      TensorProduct.lift
        (LinearMap.mk₂ R
          (fun x yz =>
            Coalgebra.counit (R := R) x • (LinearMap.mul' R B (S.rTensor B yz)))
          (fun x₁ x₂ yz => by simp [map_add, add_smul])
          (fun r x yz => by simp [map_smul, mul_smul])
          (fun x yz₁ yz₂ => by simp [map_add, smul_add])
          (fun r x yz => by simp [map_smul, smul_comm r]))
    have hT_tmul : ∀ x y z : B,
        T (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = Coalgebra.counit (R := R) x • (S y * z) := by
      intro x y z
      simp [T, TensorProduct.lift.tmul]
    have hco := congrArg T (Coalgebra.sum_tmul_tmul_eq ra rL rR)
    simp only [map_sum, hT_tmul] at hco
    have hRHS :
        ∑ i ∈ ra.index, ∑ j ∈ (rR i).index,
          Coalgebra.counit (R := R) (ra.left i) • (S ((rR i).left j) * (rR i).right j) =
        LinearMap.mul' R B (S.rTensor B (Coalgebra.comul (R := R) a)) := by
      have hstep : ∀ i ∈ ra.index,
          ∑ j ∈ (rR i).index,
            Coalgebra.counit (R := R) (ra.left i) • (S ((rR i).left j) * (rR i).right j) =
          LinearMap.mul' R B (S.rTensor B (Coalgebra.comul (R := R)
            (Coalgebra.counit (R := R) (ra.left i) • ra.right i))) := by
        intro i _
        rw [map_smul, map_smul, map_smul, ← (rR i).eq, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [Finset.sum_congr rfl hstep, ← map_sum, ← map_sum, ← map_sum,
        Coalgebra.sum_counit_smul ra]
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
    rw [← hRHS, ← hco, hGR_a]
  · apply LinearMap.ext
    intro a
    let ra := Coalgebra.Repr.arbitrary R a
    let rL := fun i => Coalgebra.Repr.arbitrary R (ra.left i)
    let rR := fun i => Coalgebra.Repr.arbitrary R (ra.right i)
    have hRG_a := congrArg epsId (LinearMap.congr_fun hRG (a ⊗ₜ[R] 1))
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hepsId_tmul, Algebra.smul_def,
      mul_one] at hRG_a
    rw [hG_tmul_repr ra, map_sum, map_sum] at hRG_a
    have hsum :
        ∑ i ∈ ra.index, epsId (rightFusionLin R B (ra.left i ⊗ₜ[R] (S (ra.right i) * 1))) =
        ∑ i ∈ ra.index, ∑ j ∈ (rL i).index,
          Coalgebra.counit (R := R) ((rL i).left j) • ((rL i).right j * S (ra.right i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_one, rightFusionLin_tmul_repr (rL i), map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hepsId_tmul]
    rw [hsum] at hRG_a
    let T : TensorProduct R B (TensorProduct R B B) →ₗ[R] B :=
      TensorProduct.lift
        (LinearMap.mk₂ R
          (fun x yz =>
            Coalgebra.counit (R := R) x • (LinearMap.mul' R B (S.lTensor B yz)))
          (fun x₁ x₂ yz => by simp [map_add, add_smul])
          (fun r x yz => by simp [map_smul, mul_smul])
          (fun x yz₁ yz₂ => by simp [map_add, smul_add])
          (fun r x yz => by simp [map_smul, smul_comm r]))
    have hT_tmul : ∀ x y z : B,
        T (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = Coalgebra.counit (R := R) x • (y * S z) := by
      intro x y z
      simp [T, TensorProduct.lift.tmul]
    have hco := congrArg T (Coalgebra.sum_tmul_tmul_eq ra rL rR)
    simp only [map_sum, hT_tmul] at hco
    have hRHS :
        ∑ i ∈ ra.index, ∑ j ∈ (rR i).index,
          Coalgebra.counit (R := R) (ra.left i) • ((rR i).left j * S ((rR i).right j)) =
        LinearMap.mul' R B (S.lTensor B (Coalgebra.comul (R := R) a)) := by
      have hstep : ∀ i ∈ ra.index,
          ∑ j ∈ (rR i).index,
            Coalgebra.counit (R := R) (ra.left i) • ((rR i).left j * S ((rR i).right j)) =
          LinearMap.mul' R B (S.lTensor B (Coalgebra.comul (R := R)
            (Coalgebra.counit (R := R) (ra.left i) • ra.right i))) := by
        intro i _
        rw [map_smul, map_smul, map_smul, ← (rR i).eq, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [Finset.sum_congr rfl hstep, ← map_sum, ← map_sum, ← map_sum,
        Coalgebra.sum_counit_smul ra]
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
    rw [← hRHS, ← hco, hRG_a]

end Part2

section Part3

open OMA.S_mo_321788_c2 (HasLinearAntipode)

lemma not_hasLinearAntipode_monoidAlgebra_nat :
    ¬ HasLinearAntipode ℤ (MonoidAlgebra ℤ (Multiplicative ℕ)) := by
  rintro ⟨S, hS⟩
  let _ : HopfAlgebra ℤ (MonoidAlgebra ℤ (Multiplicative ℕ)) :=
    { antipode := S
      mul_antipode_rTensor_comul := hS.1
      mul_antipode_lTensor_comul := hS.2 }
  let x : MonoidAlgebra ℤ (Multiplicative ℕ) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℕ)) (1 : ℤ)
  have hx : IsGroupLikeElem ℤ x :=
    MonoidAlgebra.isGroupLikeElem_single_one (Multiplicative.ofAdd (1 : ℕ))
  have hmul : x * S x = 1 := hx.mul_antipode_cancel
  have hcoeff := congrArg (fun p : MonoidAlgebra ℤ (Multiplicative ℕ) =>
    p.coeff (Multiplicative.ofAdd (0 : ℕ))) hmul
  have hLHS : (x * S x).coeff (Multiplicative.ofAdd (0 : ℕ)) = 0 := by
    apply MonoidAlgebra.coeff_single_mul_of_forall_mul_ne
    intro d heq
    have hnat := congrArg Multiplicative.toAdd heq
    simp only [toAdd_mul, toAdd_ofAdd] at hnat
    omega
  have hRHS : (1 : MonoidAlgebra ℤ (Multiplicative ℕ)).coeff (Multiplicative.ofAdd (0 : ℕ)) = 1 := by
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  rw [hLHS, hRHS] at hcoeff
  omega

/-- Not claimed, kept as a helper: the shear map of a monoid is bijective iff the monoid is a
group. -/
lemma bijective_mul_shear_iff (M : Type) [Monoid M] :
    Function.Bijective (fun p : M × M => (p.1, p.1 * p.2)) ↔
      ∀ a : M, ∃ b : M, a * b = 1 ∧ b * a = 1 := by
  constructor
  · intro h a
    rcases h.2 (a, 1) with ⟨⟨x, b⟩, hxb⟩
    simp only [Prod.mk.injEq] at hxb
    rcases hxb with ⟨hx, hab⟩
    subst x
    have hba : b * a = 1 := by
      have hinj : (a, b * a) = (a, 1) := by
        apply h.1
        simp [← mul_assoc, hab]
      exact (Prod.mk.inj hinj).2
    exact ⟨b, hab, hba⟩
  · intro h
    choose inv hmul_inv hinv_mul using h
    refine Function.bijective_iff_has_inverse.2 ⟨fun p => (p.1, inv p.1 * p.2), ?_, ?_⟩
    · intro ⟨a, b⟩
      simp [← mul_assoc, hinv_mul]
    · intro ⟨a, c⟩
      simp [← mul_assoc, hmul_inv]

/-- Not claimed, kept as a helper: the shear map of `(N, +)` is not bijective. -/
lemma not_bijective_add_shear_nat :
    ¬ Function.Bijective (fun p : ℕ × ℕ => (p.1, p.1 + p.2)) := by
  intro h
  rcases h.2 (1, 0) with ⟨⟨a, b⟩, hab⟩
  simp only [Prod.mk.injEq] at hab
  omega

end Part3

end OMA.Proof_mo_321788_c2

theorem OMA.solution : type_of% @OMA.S_mo_321788_c2.main := by
  refine ⟨?_, ?_⟩
  · intro R B _ _ _
    refine ⟨⟨OMA.Proof_mo_321788_c2.dayToLinear_bijective_of_hasLinearAntipode R B,
      OMA.Proof_mo_321788_c2.hasLinearAntipode_of_forall_dayToLinear_bijective R B⟩, ?_⟩
    intro S hS L M N _ _ _ _ _ _ _ _ _ _ _ _
    exact
      ⟨OMA.Proof_mo_321788_c2.hopfHomAct_one S hS,
        OMA.Proof_mo_321788_c2.hopfHomAct_mul S hS,
        ⟨OMA.Proof_mo_321788_c2.hopfTensorHomEquiv R B L M N S hS, fun _ _ _ => rfl⟩⟩
  · exact OMA.Proof_mo_321788_c2.not_hasLinearAntipode_monoidAlgebra_nat
